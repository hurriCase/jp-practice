// GitHub storage for the practice page: lessons, progress and Claude's checks live as JSON files
// in a private GitHub repo (e.g. hurriCase/jp-practice-data), read and written with a token the
// user pastes once per device. It offers the small part of the claude.ai `db` API that app.js
// uses (collection().onSnapshot, doc().set/delete), so app.js treats both the same way.
//
// Repo layout: lessons/<id>.json · progress/<id>.json · reviews/<id>.json ·
//              data/vocab.json · data/lesson-rules.json
// Everything is cached in localStorage, so the page also works offline: changes wait in a queue
// and are pushed when the connection is back. Claude Code syncs the same repo with tools/sync.py.
(() => {
  const CFG_KEY = 'jp-practice:github';
  const FILE = path => `jp-gh:f:${path}`;          // {sha, text} per repo file
  const PENDING = 'jp-gh:pending';                  // {path: true} = local change not pushed yet
  const COLLECTIONS = ['lessons', 'progress', 'reviews'];
  const EXTRAS = ['data/vocab.json', 'data/lesson-rules.json'];
  // Changes are sent (one commit per changed file) 2 minutes after the last edit, or at once when
  // the page is hidden or closed; they wait in localStorage meanwhile, so nothing is lost.
  const PUSH_DELAY = 120000;
  const REFRESH_EVERY = 300000;

  const ls = {
    get(k) { try { return JSON.parse(localStorage.getItem(k)); } catch { return null; } },
    set(k, v) { try { localStorage.setItem(k, JSON.stringify(v)); return true; } catch { return false; } },
    del(k) { try { localStorage.removeItem(k); } catch {} },
  };
  const b64 = s => {
    const bytes = new TextEncoder().encode(s);
    let bin = '';
    for (let i = 0; i < bytes.length; i += 0x8000) bin += String.fromCharCode(...bytes.subarray(i, i + 0x8000));
    return btoa(bin);
  };
  const collectionOf = path => path.split('/')[0];
  const idOf = path => path.split('/')[1].replace(/\.json$/, '');
  const pathOf = (col, id) => `${col}/${id}.json`;
  const tracked = path => EXTRAS.includes(path) || (COLLECTIONS.includes(collectionOf(path)) && /^[^/]+\/[^/]+\.json$/.test(path));

  function open(cfg) {
    const repo = cfg.repo, branch = cfg.branch || 'main';
    const api = `https://api.github.com/repos/${repo}`;
    const headers = { Authorization: `Bearer ${cfg.token}`, 'X-GitHub-Api-Version': '2022-11-28' };
    const files = new Map();       // path -> {sha, text}
    const pending = ls.get(PENDING) || {};
    const listeners = {};          // collection -> [{next, error}]
    const delivered = {};          // collection -> Map(id -> text) last sent to listeners
    let refreshing = null, pushTimer = null, pushing = null, refreshedOnce = false;
    let onStatus = () => {}, onExtras = () => {};

    // Load the cache: every key jp-gh:f:<path>.
    for (let i = 0; i < localStorage.length; i++) {
      const k = localStorage.key(i);
      if (k && k.startsWith('jp-gh:f:')) { const v = ls.get(k); if (v) files.set(k.slice(8), v); }
    }
    const keep = (path, entry) => {
      if (entry) { files.set(path, entry); if (!ls.set(FILE(path), entry)) onStatus('storage full', true); }
      else { files.delete(path); ls.del(FILE(path)); }
    };
    const savePending = () => ls.set(PENDING, pending);

    async function call(url, opts = {}) {
      const r = await fetch(url, { cache: 'no-store', ...opts, headers: { ...headers, ...(opts.headers || {}) } });
      if (r.status === 401) { const e = new Error('GitHub token not accepted (expired or wrong?)'); e.code = 'unauthenticated'; throw e; }
      return r;
    }
    const contentsUrl = path => `${api}/contents/${path.split('/').map(encodeURIComponent).join('/')}`;

    function parse(text) { try { return JSON.parse(text); } catch { return null; } }

    function snapshot(col, fromCache, ownPath = null) {
      const prev = delivered[col] || new Map(), now = new Map(), docs = [], changes = [];
      for (const [path, f] of files) {
        if (collectionOf(path) !== col || f.text == null || EXTRAS.includes(path)) continue;
        const data = parse(f.text);
        if (!data || typeof data !== 'object') continue;
        const id = idOf(path);
        const doc = { id, exists: true, data: () => data, metadata: { hasPendingWrites: path === ownPath, fromCache } };
        docs.push(doc); now.set(id, f.text);
        if (!prev.has(id)) changes.push({ type: 'added', doc });
        else if (prev.get(id) !== f.text) changes.push({ type: 'modified', doc });
      }
      for (const id of prev.keys()) if (!now.has(id)) {
        const data = parse(prev.get(id));
        changes.push({ type: 'removed', doc: { id, exists: true, data: () => data, metadata: { hasPendingWrites: false, fromCache } } });
      }
      delivered[col] = now;
      docs.sort((a, b) => a.id.localeCompare(b.id));
      return { docs, size: docs.length, empty: !docs.length, docChanges: () => changes, metadata: { fromCache, hasPendingWrites: false } };
    }
    function emit(col, fromCache, ownPath = null) {
      if (!listeners[col]?.length) return;
      const snap = snapshot(col, fromCache, ownPath);
      for (const l of listeners[col]) { try { l.next(snap); } catch (e) { console.error(e); } }
    }
    function extras() {
      const get = p => { const f = files.get(p); return f && f.text != null ? parse(f.text) : null; };
      return { vocab: get('data/vocab.json'), lessonRules: get('data/lesson-rules.json') };
    }

    // Pull: compare the repo's file list with the cache, download what changed, then push local changes.
    function refresh(quiet = refreshedOnce) {
      if (refreshing) return refreshing;
      refreshing = (async () => {
        if (!navigator.onLine) { onStatus('offline — saved on this device'); return; }
        if (!quiet) onStatus('syncing…');
        const r = await call(`${api}/git/trees/${encodeURIComponent(branch)}?recursive=1`);
        if (r.status === 404 || r.status === 409) throw Object.assign(new Error(`repo ${repo} not found or empty (check the name and the token's repository access)`), { code: 'not_found' });
        if (!r.ok) throw new Error(`GitHub answered ${r.status}`);
        const tree = (await r.json()).tree.filter(t => t.type === 'blob' && tracked(t.path));
        const remote = new Map(tree.map(t => [t.path, t.sha]));
        const changed = new Set();
        const todo = tree.filter(t => !pending[t.path] && files.get(t.path)?.sha !== t.sha);
        for (let i = 0; i < todo.length; i += 6) {
          await Promise.all(todo.slice(i, i + 6).map(async t => {
            const fr = await call(`${contentsUrl(t.path)}?ref=${encodeURIComponent(branch)}`, { headers: { Accept: 'application/vnd.github.raw+json' } });
            if (!fr.ok) throw new Error(`could not read ${t.path} (${fr.status})`);
            keep(t.path, { sha: t.sha, text: await fr.text() });
            changed.add(collectionOf(t.path));
          }));
        }
        for (const path of [...files.keys()]) {
          if (!remote.has(path) && !pending[path] && files.get(path).sha) { keep(path, null); changed.add(collectionOf(path)); }
        }
        if (changed.has('data')) onExtras(extras());
        const first = !refreshedOnce;
        refreshedOnce = true;
        for (const col of COLLECTIONS) if (first || changed.has(col)) emit(col, false);
        if (Object.keys(pending).length && !pushTimer) await push();
        if (!Object.keys(pending).length) onStatus('synced');
      })().catch(e => {
        onStatus(e.code === 'unauthenticated' || e.code === 'not_found' ? e.message : `sync failed (${e.message}) — saved on this device`, true);
        // Still let the page start from what is cached.
        if (!refreshedOnce) { refreshedOnce = true; for (const col of COLLECTIONS) emit(col, false); }
      }).finally(() => { refreshing = null; });
      return refreshing;
    }

    // Push every queued change, one file at a time. Our version wins if the file moved on.
    function push() {
      clearTimeout(pushTimer); pushTimer = null;
      if (pushing) return pushing.then(() => Object.keys(pending).length && push());
      pushing = (async () => {
        if (!navigator.onLine) return;
        for (const path of Object.keys(pending)) {
          const f = files.get(path);
          const text = f ? f.text : null;
          const send = async sha => {
            if (text == null) {
              if (!sha) return { ok: true, sha: null };
              const r = await call(contentsUrl(path), { method: 'DELETE', keepalive: true,
                body: JSON.stringify({ message: `delete ${path}`, sha, branch }) });
              return { ok: r.ok || r.status === 404, status: r.status, sha: null };
            }
            const r = await call(contentsUrl(path), { method: 'PUT',
              body: JSON.stringify({ message: `page: ${path}`, content: b64(text), branch, ...(sha ? { sha } : {}) }) });
            return { ok: r.ok, status: r.status, sha: r.ok ? (await r.json()).content.sha : null };
          };
          let res = await send(f?.sha);
          if (!res.ok && (res.status === 409 || res.status === 422 || res.status === 404)) {
            // The file changed (or appeared) on GitHub since we read it: take its current sha and retry.
            const m = await call(`${contentsUrl(path)}?ref=${encodeURIComponent(branch)}`);
            res = await send(m.ok ? (await m.json()).sha : null);
          }
          if (!res.ok) throw new Error(`could not save ${path} (${res.status})`);
          const now = files.get(path);
          if (text == null) { if (!now || now.text == null) keep(path, null); }
          else if (now) keep(path, { sha: res.sha, text: now.text });
          if ((now ? now.text : null) === text) { delete pending[path]; savePending(); }
        }
      })().catch(e => onStatus(`not saved yet (${e.message}) — kept on this device`, true))
        .finally(() => { pushing = null; if (!Object.keys(pending).length) onStatus('synced'); });
      return pushing;
    }
    const schedulePush = () => { clearTimeout(pushTimer); onStatus('saved here'); pushTimer = setTimeout(push, PUSH_DELAY); };

    function write(path, data) {
      const text = data == null ? null : JSON.stringify(data);
      const old = files.get(path);
      keep(path, text == null ? (old?.sha ? { sha: old.sha, text: null } : null) : { sha: old?.sha || null, text });
      if (text == null && !old?.sha) delete pending[path]; else pending[path] = true;
      savePending();
      // Own writes go back to listeners at once, marked as pending (app.js skips those for progress).
      emit(collectionOf(path), false, path);
      schedulePush();
      return Promise.resolve();
    }

    const docRef = (col, id) => {
      const path = pathOf(col, id);
      return {
        id, path: `${col}/${id}`,
        get: async () => { const f = files.get(path); const data = f && f.text != null ? parse(f.text) : undefined; return { id, exists: !!data, data: () => data, metadata: { fromCache: true, hasPendingWrites: !!pending[path] } }; },
        set: data => write(path, data),
        update: data => { const f = files.get(path); return write(path, { ...(f && parse(f.text) || {}), ...data }); },
        delete: () => write(path, null),
      };
    };

    const db = {
      gh: true,
      repo,
      doc(p) { const [col, id] = p.split('/'); return docRef(col, id); },
      collection(col) {
        return {
          path: col,
          doc: id => docRef(col, id),
          onSnapshot(next, error) {
            const l = { next, error };
            (listeners[col] ||= []).push(l);
            // Start from the cache at once; offline, that is all there is, so call it final.
            queueMicrotask(() => { try { next(snapshot(col, navigator.onLine)); } catch (e) { console.error(e); } });
            return () => { listeners[col] = listeners[col].filter(x => x !== l); };
          },
        };
      },
      extras,
      refresh,
      push,
      pendingCount: () => Object.keys(pending).length,
      set onStatus(f) { onStatus = f; },
      set onExtras(f) { onExtras = f; },
    };

    // Keep in step with the other device: on open, when the page comes back, when online again,
    // and every minute while visible. Push before the page is hidden or closed.
    queueMicrotask(refresh);
    document.addEventListener('visibilitychange', () => { if (document.hidden) push(); else refresh(); });
    window.addEventListener('online', () => refresh());
    window.addEventListener('pagehide', () => push());
    setInterval(() => { if (!document.hidden) refresh(); }, REFRESH_EVERY);
    return db;
  }

  window.GHDB = {
    config: () => ls.get(CFG_KEY),
    configure: cfg => ls.set(CFG_KEY, cfg),
    // Forget the token and every cached file of this device (unpushed changes are lost).
    forget() {
      const keys = [];
      for (let i = 0; i < localStorage.length; i++) { const k = localStorage.key(i); if (k && (k.startsWith('jp-gh:') || k === CFG_KEY)) keys.push(k); }
      keys.forEach(k => ls.del(k));
    },
    open,
  };
})();

// Japanese reading practice engine. Lesson content lives in lessons/<id>.js (local) or in the
// artifact database (hosted on claude.ai); nothing in here is lesson-specific.
//
// Two storage modes, picked at start:
//   local  — opened from server.py or file://. Lessons from lessons/*.js plus imported ones
//            (localStorage); progress in localStorage.
//   github — connected to a private GitHub repo (gh-db.js, token pasted once per device): the
//            same db API as hosted, so it runs the hosted code path. Used by the public page
//            (GitHub Pages) and by the local page once connected. Works offline, syncs later.
//   hosted — published as a claude.ai artifact. Lessons in db collection "lessons/<id>",
//            progress in "progress/<id>"; synced live between PC and phone.
// Claude's check of the answers: reviews/<id>.json (local) or db "reviews/<id>" (hosted),
// shown under each exercise.
(() => {
  const P = window.PRACTICE;
  const $ = sel => document.querySelector(sel);
  const PREFS_KEY = 'jp-practice:prefs';
  const IMPORTED_KEY = 'jp-practice:imported';
  const FUNCTION_POS = new Set(['particle', 'aux', 'suffix', 'name']);
  const ALL_POS = new Set(['noun', 'verb', 'i-adj', 'na-adj', 'adv', 'pronoun', 'counter', 'number', 'expr', 'conj', ...FUNCTION_POS]);
  const STATE_VERSION = 2;  // v2: answers/peeks are per item (2 sentences), not per sentence
  const ID_RE = /^[A-Za-z0-9][A-Za-z0-9_-]{0,99}$/;

  const store = {
    get(key, fallback) {
      try { const v = JSON.parse(localStorage.getItem(key)); return v ?? fallback; } catch { return fallback; }
    },
    set(key, value) { try { localStorage.setItem(key, JSON.stringify(value)); } catch {} },
    remove(key) { try { localStorage.removeItem(key); } catch {} },
  };

  const prefs = Object.assign({ zoom: 100, lesson: null, showNew: false },
    store.get(PREFS_KEY, {}));
  const savePrefs = () => store.set(PREFS_KEY, prefs);

  let lesson = null;       // current lesson object
  let items = [];          // lesson sentences grouped into exercises
  let state = null;        // { v, reading: {}, answers: {}, unknown: [], peek: {}, forgot: {}, wanted: {at, n: []},
                           //   remarks: {"unknown:<key>" | "<kind>:<name>": text}, phrases: [{s, from, to, text, en?, note}],
                           //   hints: {<exercise>: [keys looked up from the English]} }
  let unknown = new Set(); // base keys
  let active = null;       // { el, token }
  let markMode = false;
  let phraseMode = false;  // top toggle: clicking / selecting words marks phrases to retry
  let phrasePick = null;   // { gi, start, startEl } after the first word of a phrase is tapped
  const againTimers = {};  // forgot key -> timer: Again goes to Anki after a short undo window
  const AGAIN_DELAY = 10000;
  let server = false;      // true when served by server.py (Obsidian + Anki actions)

  // Hosted mode
  let db = null, downloads = null, sample = null;
  const remote = {};       // lesson id -> progress as last seen in the db
  let pendingOpen = null;  // lesson id to open as soon as it arrives
  const save = { timer: null, id: null, chain: Promise.resolve(), dirty: false };

  P.reviews = {};          // lesson id -> Claude's check (see reviews/README.md)
  const checkBoxes = [];   // per exercise: the element showing Claude's remarks
  const pairChecks = [];   // per exercise: one box per sentence, for remarks tied to that sentence
  const phraseBoxes = [];  // per sentence (global index): the phrases marked for a retry

  const keyOf = t => t.b || t.s;
  // "en-ja" lessons are reversed: the English is the task, the Japanese is the hidden answer.
  const enJa = l => l?.mode === 'en-ja';
  const partMode = l => l?.mode === 'particles' || l?.mode === 'fill';
  const fillMode = l => l?.mode === 'fill';
  // Particle drill: every particle token is a blank the learner types (kana or romaji).
  // Particle lessons blank every particle; fill lessons blank the tokens marked "blank": true.
  const isBlank = (t, l) => t && typeof t === 'object' && (fillMode(l) ? t.blank === true : t.pos === 'particle');
  const PART_RO = { 'は': ['wa', 'ha'], 'を': ['o', 'wo'], 'へ': ['e', 'he'] };
  const kata2hira = x => x.replace(/[\u30a1-\u30f6]/g, c => String.fromCharCode(c.charCodeAt(0) - 0x60));
  function blankOk(t, typed) {
    const v = kata2hira(String(typed || '').trim().toLowerCase().replace(/[\s。、.,]/g, ''));
    if (!v) return null;
    for (const a of [t.s, ...(t.alt || [])]) {
      if (v === a) return true;
      const ro = PART_RO[a] || (a === t.s ? [t.ro.toLowerCase().replace(/\s/g, '')] : []);
      if (ro.includes(v)) return true;
    }
    return false;
  }
  const isKanji = c => /[一-鿿々]/.test(c);
  const kanjiOf = text => [...new Set([...text].filter(isKanji))];
  const own = (o, k) => Object.prototype.hasOwnProperty.call(o, k);
  const hasWord = w => own(P.vocab.words, w);
  const hasKanji = k => own(P.vocab.kanji, k);
  const isNew = t => !FUNCTION_POS.has(t.pos) && (!hasWord(keyOf(t)) || kanjiOf(keyOf(t)).some(k => !hasKanji(k)));
  const clone = v => JSON.parse(JSON.stringify(v));
  // JSON with sorted keys, to compare documents whatever order the store keeps keys in.
  const stable = v => JSON.stringify(v, (k, x) => x && typeof x === 'object' && !Array.isArray(x)
    ? Object.fromEntries(Object.keys(x).sort().map(key => [key, x[key]])) : x);
  const today = () => new Date().toLocaleDateString('sv');  // YYYY-MM-DD, local time
  const status = text => { $('#status').textContent = text; };
  const el = (tag, props = {}, ...kids) => {
    const node = Object.assign(document.createElement(tag), props);
    for (const k of kids) if (k != null && k !== false) node.append(k);
    return node;
  };

  // Oldest first: by date, then by the order they were added (lesson.order), then id.
  const sortIds = ids => ids.sort((a, b) => {
    const x = P.data[a], y = P.data[b];
    return String(x.created).localeCompare(String(y.created)) || (x.order ?? 0) - (y.order ?? 0) || a.localeCompare(b);
  });

  /* ---------- items: 2 sentences per exercise ---------- */
  function groupItems(l) {
    const n = l.perItem || 2, out = [];
    for (let i = 0; i < l.sentences.length; i += n) {
      const ss = l.sentences.slice(i, i + n);
      out.push({
        sentences: ss,
        tokens: ss.flatMap(s => s.tokens),
        romaji: ss.map(s => s.romaji).join(' '),
        translation: ss.map(s => s.translation).join(' '),
      });
    }
    return out;
  }
  const jpText = tokens => tokens.map(t => typeof t === 'string' ? t : t.s).join('');

  /* ---------- per-lesson state ---------- */
  const stateKey = id => `jp-practice:lesson:${id}`;
  const rawState = id => db ? clone(remote[id] || {}) : store.get(stateKey(id), {});

  function loadState(l) {
    const raw = rawState(l.id);
    const st = Object.assign({ reading: {}, answers: {}, unknown: [], peek: {}, forgot: {}, remarks: {}, phrases: [], hints: {}, blanks: {}, misses: {} }, raw);
    if (raw.answers && raw.v !== STATE_VERSION) {
      // Old per-sentence state: merge each pair of sentences into one exercise.
      const n = l.perItem || 2, answers = {}, peek = {};
      for (const [i, text] of Object.entries(raw.answers || {})) {
        const j = Math.floor(i / n);
        if (text && text.trim()) answers[j] = answers[j] ? `${answers[j]} ${text.trim()}` : text.trim();
      }
      for (const [i, p] of Object.entries(raw.peek || {})) {
        const j = Math.floor(i / n);
        peek[j] = { romaji: !!(peek[j]?.romaji || p.romaji), translation: !!(peek[j]?.translation || p.translation) };
      }
      st.answers = answers; st.peek = peek;
    }
    st.v = STATE_VERSION;
    return st;
  }

  function saveState() {
    state.unknown = [...unknown];
    if (db) scheduleWrite(lesson.id);
    else store.set(stateKey(lesson.id), state);
    updateOption(lesson.id);
  }

  // Hosted: one write per pause in typing, writes to the db strictly one after another.
  function scheduleWrite(id) {
    if (save.id && save.id !== id) flushWrite();
    save.id = id; save.dirty = true;
    if (!db.gh) setSync('saving…');      // GitHub sync reports its own state
    clearTimeout(save.timer);
    save.timer = setTimeout(flushWrite, 800);
  }
  function flushWrite() {
    clearTimeout(save.timer);
    if (!save.dirty || !save.id) return save.chain;
    const id = save.id, body = clone(lesson && lesson.id === id ? state : remote[id] || {});
    body.at = Date.now();                          // lets another device open the lesson you last worked on
    save.dirty = false;
    remote[id] = body;
    save.chain = save.chain.then(() => db.doc(`progress/${id}`).set(body)).then(
      () => { if (!save.dirty && !db.gh) setSync('synced'); },
      e => { setSync('not saved'); status(`Could not save (${e.code || e.message}). Your text is still here; keep the page open and try again.`); });
    return save.chain;
  }
  function setSync(text) {
    const s = $('#sync');
    s.textContent = db ? `☁ ${text}` : window.claude?.use ? '⚠ saves not reachable' : 'this device only';
    s.title = db?.gh ? `Progress syncs between your devices through GitHub (${db.repo}) — click for settings`
      : db ? 'Progress syncs between your devices through claude.ai' : 'Progress is saved in this browser only — click to connect GitHub sync';
  }

  function progress(id) {
    const l = P.data[id];
    // Counted per sentence (the page numbers sentences, not exercises): an exercise's answer
    // holds one line per sentence, so each non-empty line counts for its sentence.
    const its = groupItems(l);
    const st = id === lesson?.id ? state : loadState(l);
    let done = 0, total = 0;
    its.forEach((it, i) => {
      const n = it.sentences.length;
      total += n;
      if (partMode(l)) {
        it.sentences.forEach(s => {
          const gi = l.sentences.indexOf(s);
          if (s.tokens.every((t, ti) => !isBlank(t, l) || String(st.blanks?.[`${gi}:${ti}`] || '').trim())) done++;
        });
        return;
      }
      const lines = String(st.answers?.[i] || '').split('\n').filter(x => x.trim()).length;
      done += Math.min(lines, n);
    });
    return { done, total };
  }

  function optionLabel(id) {
    const l = P.data[id], { done, total } = progress(id);
    return `${done === total ? '✓ ' : ''}${enJa(l) ? 'EN→JP · ' : fillMode(l) ? 'Fill-in · ' : partMode(l) ? 'Particles · ' : ''}${l.title} · ${done}/${total}${P.reviews[id] ? ' · checked' : ''} · ${l.created}`;
  }
  function updateOption(id) {
    const opt = [...$('#lesson').options, ...$('#lesson-done').options].find(o => o.value === id);
    if (opt) opt.textContent = optionLabel(id);
  }

  // Two lists: lessons still to do, and completed ones (Claude has checked them). The first
  // option of each is a heading, shown while the open lesson is in the other list.
  const isDone = id => !!P.reviews[id];
  function rebuildSelect() {
    const ids = [...P.lessons].reverse();
    const todo = ids.filter(id => !isDone(id)), done = ids.filter(isDone);
    for (const [sel, list, head] of [[$('#lesson'), todo, 'To do'], [$('#lesson-done'), done, 'Completed']]) {
      sel.replaceChildren(el('option', { value: '', disabled: true, textContent: `${head} (${list.length})` }));
      for (const id of list) sel.append(el('option', { value: id, textContent: optionLabel(id) }));
      sel.value = lesson && list.includes(lesson.id) ? lesson.id : '';
      sel.classList.toggle('current', sel.value !== '');
      sel.disabled = !list.length;
    }
  }

  /* ---------- loading ---------- */
  function loadScript(src) {
    return new Promise(resolve => {
      const s = document.createElement('script');
      s.src = src; s.onload = resolve; s.onerror = () => { console.warn('Could not load', src); resolve(); };
      document.head.append(s);
    });
  }

  async function init() {
    const main = $('#sentences');
    main.replaceChildren(el('p', { className: 'empty', textContent: 'Loading…' }));
    if (window.claude?.use) {
      try { db = await window.claude.use('db'); } catch { db = null; }
      if (db) {
        [downloads, sample] = await Promise.all([
          window.claude.use('downloads').catch(() => null),
          window.claude.use('sample').catch(() => null)]);
      }
    }
    const gh = !db && !window.claude?.use && window.GHDB?.config();
    if (gh?.token && gh.repo) {
      db = window.GHDB.open(gh);
      db.onStatus = (text, bad) => { setSync(text); if (bad) status(`GitHub sync: ${text}`); };
      // Vocabulary and lesson rules come from the repo too (the public page has no copy of them).
      const useExtras = x => {
        if (x.vocab && !Object.keys(P.vocab.words || {}).length) P.vocab = x.vocab;
        if (x.lessonRules && !P.lessonRules) P.lessonRules = x.lessonRules;
      };
      useExtras(db.extras());
      db.onExtras = useExtras;
    }
    if (db?.gh && location.protocol.startsWith('http') && !P.github) {
      try { server = (await fetch('api/ping')).ok; } catch {}
    }
    setSync('connecting…');
    $('#lesson').onchange = $('#lesson-done').onchange = e => { if (e.target.value) openLesson(e.target.value); };
    if (db) return initHosted();
    if (P.github && !gh) setTimeout(openSync, 0);   // the public page: ask for the repo + token first
    if (window.claude?.use) {
      // On claude.ai but the saved data is not reachable (signed out here, or the browser blocks it).
      status('Your saved progress isn’t reachable in this browser, so nothing here syncs. ' +
        'Sign in to claude.ai in this browser (and allow its cookies), then reload.');
    }

    if (location.protocol.startsWith('http') && !P.github) {
      try { server = (await fetch('api/ping')).ok; } catch {}
    }
    await Promise.all(P.lessons.map(id => loadScript(`lessons/${encodeURIComponent(id)}.js`)));
    for (const [id, l] of Object.entries(store.get(IMPORTED_KEY, {}))) {
      if (P.data[id]) continue;
      P.data[id] = l;
      P.lessons.push(id);
    }
    P.lessons = P.lessons.filter(id => P.data[id]);
    if (location.protocol.startsWith('http')) {
      await Promise.all(P.lessons.map(async id => {
        try {
          const r = await fetch(`reviews/${encodeURIComponent(id)}.json`);
          if (r.ok) P.reviews[id] = await r.json();
        } catch {}
      }));
    }
    showLessons();
  }

  function showLessons() {
    rebuildSelect();
    if (!P.lessons.length) {
      lesson = null;
      $('#sentences').replaceChildren(el('p', { className: 'empty',
        textContent: P.github && !db ? 'Connect your data with Sync… (at the bottom) to see your lessons.'
          : 'No lessons yet. Ask Claude for new lessons, then use Import… to add them (or New lesson if it is shown).' }));
      if (db && !db.gh) offerStartData();
      return;
    }
    const want = [pendingOpen, lesson?.id, prefs.lesson, lastWorked()].find(id => id && P.data[id]);
    if (want === pendingOpen) pendingOpen = null;
    openLesson(want || P.lessons[P.lessons.length - 1]);
  }
  // On a device that has never opened the page: the lesson saved most recently from any device
  // (older saves have no time, so then the newest lesson that has any answers).
  function lastWorked() {
    if (!db) return null;
    const ids = P.lessons.filter(id => remote[id]);
    const timed = ids.filter(id => remote[id].at).sort((a, b) => remote[b].at - remote[a].at);
    if (timed.length) return timed[0];
    const started = ids.filter(id => Object.values(remote[id].answers || {}).some(a => a && a.trim()));
    return started[started.length - 1] || null;
  }

  function initHosted() {
    let lessonsReady = false, progressReady = false, started = false;
    const start = () => {
      if (started || !lessonsReady || !progressReady) return;
      started = true; clearTimeout(slow);
      setSync('synced');
      showLessons();
    };
    const slow = setTimeout(() => {
      setSync('offline?');
      status('Saved data can’t be reached yet — showing what is available; it may be out of date.');
      lessonsReady = progressReady = true; start();
    }, 10000);

    db.collection('lessons').onSnapshot(snap => {
      const before = lesson && P.data[lesson.id];
      P.data = {};
      for (const d of snap.docs) P.data[d.id] = d.data();
      P.lessons = sortIds(Object.keys(P.data));
      if (!snap.metadata.fromCache) lessonsReady = true;
      if (!started) return start();
      // A new lesson arrived, or the open one was changed (e.g. fixed by Claude): re-render.
      if (pendingOpen && P.data[pendingOpen]) return showLessons();
      if (!lesson || !P.data[lesson.id] || P.data[lesson.id] !== before) showLessons();
      else rebuildSelect();
    }, e => { setSync('offline'); status(`Lessons can’t be loaded (${e.code}).`); lessonsReady = true; start(); });

    db.collection('progress').onSnapshot(snap => {
      let currentChanged = false;
      for (const ch of snap.docChanges()) {
        const id = ch.doc.id;
        if (ch.doc.metadata.hasPendingWrites) continue;       // our own write coming back
        const body = ch.type === 'removed' ? undefined : clone(ch.doc.data());
        if (stable(body) === stable(remote[id])) continue;
        if (body) remote[id] = body; else delete remote[id];
        if (lesson?.id === id) currentChanged = true;
        else if (started) updateOption(id);
      }
      if (!snap.metadata.fromCache) progressReady = true;
      if (!started) return start();
      // Another device changed the open lesson: take it, unless you are typing here right now.
      if (currentChanged && !save.dirty && !document.activeElement?.matches('textarea.answer')) {
        const y = window.scrollY;
        openLesson(lesson.id);
        window.scrollTo(0, y);
        status('Updated from your other device.');
      }
    }, e => { setSync('offline'); status(`Progress can’t be loaded (${e.code}).`); progressReady = true; start(); });

    db.collection('reviews').onSnapshot(snap => {
      P.reviews = {};
      for (const d of snap.docs) P.reviews[d.id] = d.data();
      if (!started) return;
      rebuildSelect();   // a newly checked lesson moves to Completed
      if (lesson) showChecks();
    }, () => {});

    document.addEventListener('visibilitychange', () => { if (document.hidden) flushWrite(); });
    window.addEventListener('pagehide', () => flushWrite());
  }

  /* ---------- show all: one top-bar button per reveal kind (Romaji, English, Answers…) ---------- */
  // Each button opens or closes that panel in every sentence, by pressing the sentence's own
  // button, so peeks are recorded exactly as if pressed one by one.
  function buildShowAll() {
    const box = $('#show-all');
    if (!box) return;
    box.replaceChildren();
    const groups = new Map();
    for (const b of document.querySelectorAll('#sentences .pair-buttons button[class^="toggle-"]')) {
      const key = `${b.className}|${b.textContent}`;
      if (!groups.has(key)) groups.set(key, { label: b.textContent, sel: `#sentences .pair-buttons button.${b.className}` });
    }
    for (const g of groups.values()) {
      const all = el('button', { type: 'button', textContent: `All ${g.label}`,
        title: `Show or hide ${g.label.toLowerCase()} for every sentence` });
      all.dataset.sel = g.sel;
      all.setAttribute('aria-pressed', 'false');
      all.onclick = () => {
        const btns = [...document.querySelectorAll(g.sel)];
        const open = !btns.every(b => b.getAttribute('aria-expanded') === 'true');
        for (const b of btns) if ((b.getAttribute('aria-expanded') === 'true') !== open) b.click();
        refreshShowAll();
      };
      box.append(all);
    }
    refreshShowAll();
  }
  function refreshShowAll() {
    for (const all of document.querySelectorAll('#show-all button')) {
      const btns = [...document.querySelectorAll(all.dataset.sel)];
      all.setAttribute('aria-pressed', String(btns.length > 0 && btns.every(b => b.getAttribute('aria-expanded') === 'true')));
    }
  }

  /* ---------- rendering ---------- */
  function openLesson(id) {
    if (db && save.dirty) flushWrite();
    const switching = lesson?.id !== id;
    endPhrasePick();
    if (switching) sendPendingAgain();
    lesson = P.data[id];
    items = groupItems(lesson);
    prefs.lesson = id; savePrefs();
    state = loadState(lesson);
    unknown = new Set(state.unknown);
    if (!db) store.set(stateKey(id), state);
    closePanel();
    resetConfirm(false);
    const main = $('#sentences');
    main.replaceChildren();
    checkBoxes.length = 0; pairChecks.length = 0; phraseBoxes.length = 0;
    items.forEach((it, i) => main.append(renderItem(it, i)));
    showChecks();
    refreshMarks();
    renderPhrases();
    buildShowAll();
    rebuildSelect();
    status('');
    document.title = `${lesson.title} · Japanese Reading Practice`;
    if (switching) window.scrollTo(0, 0);   // a new lesson starts at its first exercise
  }

  // An exercise's answer is stored as one text, a line per sentence ("first\nsecond"), so
  // checks and older saves keep working; the page shows a box under each sentence.
  function splitLines(v, n) {
    const p = String(v || '').split('\n');
    if (p.length > n) p.splice(n - 1, p.length, p.slice(n - 1).join(' '));
    while (p.length < n) p.push('');
    return p;
  }
  function joinLines(p) {
    const q = p.slice();
    while (q.length > 1 && !q[q.length - 1].trim()) q.pop();
    return q.join('\n');
  }

  function renderItem(it, i) {
    const peek = state.peek[i] || (state.peek[i] = { romaji: false, translation: false });
    const n = it.sentences.length;

    // A box for one sentence: Enter jumps to the next box instead of adding a line.
    const field = (store, k, placeholder, label, lang) => {
      const t = el('textarea', { className: `answer ${lang === 'ja-Latn' ? 'answer-romaji' : ''} ${lang === 'ja' ? 'answer-ja' : ''}`, rows: 1, placeholder,
        value: splitLines(state[store][i], n)[k] });
      t.lang = lang || 'en';
      t.setAttribute('aria-label', `${label}, exercise ${i + 1}, sentence ${k + 1}`);
      t.addEventListener('input', () => {
        if (t.value.includes('\n')) t.value = t.value.replace(/\s*\n\s*/g, ' ');
        const p = splitLines(state[store][i], n);
        p[k] = t.value;
        state[store][i] = joinLines(p);
        saveState(); fit(t); status(''); fillCheck(i);
      });
      t.addEventListener('keydown', e => {
        if (e.key !== 'Enter' || e.shiftKey || e.isComposing) return;
        e.preventDefault();
        const all = [...document.querySelectorAll('textarea.answer')];
        all[all.indexOf(t) + 1]?.focus();
      });
      t.addEventListener('blur', () => { if (db) flushWrite(); });
      requestAnimationFrame(() => fit(t));
      return t;
    };

    const toggle = (label, panel, field) => {
      const b = el('button', { type: 'button', textContent: label, className: `toggle-${field}` });
      b.setAttribute('aria-expanded', 'false');
      b.onclick = () => {
        const open = [].concat(panel)[0].hidden;   // panel may be a list (Answers: sentence + romaji)
        setReveal(b, panel, open);
        if (open && !peek[field]) { peek[field] = true; saveState(); }
        refreshShowAll();
      };
      return b;
    };

    const pairs = it.sentences.map((s, k) => {
      const gi = lesson.sentences.indexOf(s);   // the sentence's index in the lesson (the last exercise may hold just one)
      const line = el('p', { className: 'jp-line' });
      s.tokens.forEach((t, ti) => line.append(typeof t === 'string' ? t : wordSpan(t, t.s, gi, ti)));
      const ro = el('p', { className: 'reveal romaji', lang: 'ja-Latn', textContent: s.romaji, hidden: true });
      const pc = (pairChecks[i] ||= [])[k] = el('div', { className: 'check pair-check', hidden: true });
      const ph = phraseBoxes[gi] = el('div', { className: 'phrases', hidden: true });
      if (enJa(lesson)) {
        // The English is the task; "Japanese" reveals the answer (its words stay clickable).
        // English words with an `e` link open the same word panel as a hint.
        const ans = el('div', { className: 'reveal translation reveal-jp', lang: 'ja', hidden: true }, line);
        const top = el('div', { className: 'pair-top' },
          el('span', { className: 'num', textContent: `${gi + 1}` }),
          el('div', { className: 'en-task' },
            el('div', { className: 'pair-buttons' }, toggle('Romaji', ro, 'romaji'), toggle('Japanese', ans, 'translation')),
            enLine(s, gi)));
        return el('div', { className: 'pair' }, top, ph, ro, ans,
          field('answers', k, 'Your Japanese (kana, kanji or romaji)…', 'Your Japanese', 'ja'), pc);
      }
      if (partMode(lesson)) {
        // Particles are blanks; the English meaning is hidden until "English"; "Answers" shows the full sentence.
        const pline = el('p', { className: 'jp-line' });
        s.tokens.forEach((t, ti) => pline.append(typeof t === 'string' ? t : isBlank(t, lesson) ? blankBox(t, gi, ti) : wordSpan(t, t.s, gi, ti)));
        const full = el('div', { className: 'reveal translation reveal-jp', lang: 'ja', hidden: true }, line);
        const en = el('p', { className: 'reveal en-meaning', textContent: s.translation, hidden: true });
        const top = el('div', { className: 'pair-top' },
          el('span', { className: 'num', textContent: `${gi + 1}` }),
          el('div', { className: 'jp', lang: 'ja' },
            el('div', { className: 'pair-buttons', lang: 'en' }, toggle('English', en, 'english'), toggle('Answers', [full, ro], 'translation')), pline));
        return el('div', { className: 'pair' }, top, en, ph, full, ro, pc);
      }
      const tr = el('p', { className: 'reveal translation', textContent: s.translation, hidden: true });
      // Number, sentence and its own Romaji / Translation buttons share the first row.
      const top = el('div', { className: 'pair-top' },
        el('span', { className: 'num', textContent: `${gi + 1}` }),
        el('div', { className: 'jp', lang: 'ja' },
          el('div', { className: 'pair-buttons', lang: 'en' }, toggle('Romaji', ro, 'romaji'), toggle('Translation', tr, 'translation')), line));
      return el('div', { className: 'pair' }, top, ph, ro, tr,
        field('reading', k, 'Romaji…', 'Your romaji', 'ja-Latn'),
        field('answers', k, 'Translation…', 'Your translation'), pc);
    });

    const check = checkBoxes[i] = el('div', { className: 'check', hidden: true });
    return el('section', { className: 'sentence' }, ...pairs, check);
  }

  // One particle blank. Checked on Enter / leaving the box; a wrong try is remembered.
  function blankBox(t, gi, ti) {
    const k = `${gi}:${ti}`;
    const box = el('input', { type: 'text', className: 'blank', value: state.blanks[k] || '', autocomplete: 'off', spellcheck: false });
    box.lang = 'ja';
    box.setAttribute('autocapitalize', 'off');
    box.setAttribute('aria-label', `Blank, sentence ${gi + 1}`);
    const size = () => { box.style.width = Math.max(1.6, [...(box.value || '')].length * 1.05 + .6) + 'em'; };
    const mark = () => {
      const ok = blankOk(t, box.value);
      box.classList.toggle('right', ok === true);
      box.classList.toggle('wrong', ok === false);
      if (ok === false) {
        const m = state.misses[k] || (state.misses[k] = []);
        const v = box.value.trim();
        if (!m.includes(v)) { m.push(v); saveState(); }
      }
    };
    box.addEventListener('input', () => {
      state.blanks[k] = box.value; size();
      box.classList.remove('right', 'wrong');
      saveState(); status('');
    });
    box.addEventListener('keydown', e => {
      if (e.key !== 'Enter' || e.isComposing) return;
      e.preventDefault(); mark();
      const all = [...document.querySelectorAll('input.blank')];
      all[all.indexOf(box) + 1]?.focus();
    });
    box.addEventListener('blur', () => { mark(); if (db) flushWrite(); });
    size();
    if (box.value) requestAnimationFrame(mark);
    return box;
  }

  function setReveal(button, panels, open) {
    for (const p of [].concat(panels)) p.hidden = !open;
    button.setAttribute('aria-expanded', String(open));
  }

  function fit(t) { t.style.height = 'auto'; t.style.height = t.scrollHeight + 2 + 'px'; }

  // A clickable word: `gi` = sentence index in the lesson, `ti` = token index in that sentence.
  function wordSpan(t, text, gi, ti, extra) {
    const w = el('span', { className: `word${extra ? ' ' + extra : ''}`, textContent: text, tabIndex: 0 });
    w.setAttribute('role', 'button');
    w.dataset.key = keyOf(t);
    w.dataset.s = gi; w.dataset.ti = ti;
    if (isNew(t)) w.classList.add('new');
    w.addEventListener('click', () => onWord(w, t));
    w.addEventListener('keydown', e => { if (e.key === 'Enter' || e.key === ' ') { e.preventDefault(); onWord(w, t); } });
    return w;
  }

  // Start of the nth whole-word occurrence of `e` in `text` (no letter may touch it), or -1.
  // tools/check_lesson.py find_en() matches the same way.
  function findEn(text, e, nth = 1) {
    const letter = c => !!c && /\p{L}/u.test(c);
    for (let pos = 0, seen = 0; ;) {
      const i = text.indexOf(e, pos);
      if (i < 0) return -1;
      if (!letter(text[i - 1]) && !letter(text[i + e.length]) && ++seen === nth) return i;
      pos = i + 1;
    }
  }
  // English → Japanese task line: tokens with `e` (their English words) become clickable hints.
  function enLine(s, gi) {
    const p = el('p', { className: 'en-line' });
    const text = String(s.translation || ''), spans = [];
    s.tokens.forEach((t, ti) => {
      if (typeof t === 'string' || !t.e) return;
      const a = findEn(text, t.e, +t.ei || 1);
      if (a < 0 || spans.some(x => x.a < a + t.e.length && a < x.b)) return;
      spans.push({ a, b: a + t.e.length, t, ti });
    });
    spans.sort((x, y) => x.a - y.a);
    let at = 0;
    for (const x of spans) {
      p.append(text.slice(at, x.a), wordSpan(x.t, text.slice(x.a, x.b), gi, x.ti, 'en-word'));
      at = x.b;
    }
    p.append(text.slice(at));
    return p;
  }

  /* ---------- phrases to retry ---------- */
  // "Phrase" → tap the first and the last word; Claude later writes a new sentence around it.
  function setPhraseMode(on) {
    endPhrasePick();
    phraseMode = on;
    if (on && markMode) setMarkMode(false);
    $('#phrase-mode').setAttribute('aria-pressed', String(on));
    document.body.classList.toggle('picking-phrase', on);
    if (on) closePanel();
    status(on ? 'Phrase mode: select a phrase with the mouse, or tap its first and last word (the same word twice for one word). Press Phrase mode again to go back.' : '');
  }
  function endPhrasePick() {
    if (!phrasePick) return;
    phrasePick.startEl?.classList.remove('phrase-start');
    phrasePick = null;
  }
  // Two taps: the first word, then the last word of the same sentence.
  function pickPhraseWord(w) {
    const gi = +w.dataset.s, ti = +w.dataset.ti;
    if (!phrasePick || gi !== phrasePick.gi) {   // first tap, or a tap in another sentence starts over
      endPhrasePick();
      phrasePick = { gi, start: ti, startEl: w };
      w.classList.add('phrase-start');
      status('Now tap the last word of the phrase (Esc cancels).');
      return;
    }
    const { start, startEl } = phrasePick;
    endPhrasePick();
    addPhrase(gi, Math.min(start, ti), Math.max(start, ti), enBetween(startEl, w));
  }
  // EN→JP sentences: the English words between two hint words, as the phrase's English.
  function enBetween(x, y) {
    if (!x.classList.contains('en-word') || !y.classList.contains('en-word')) return null;
    const [a, b] = x.compareDocumentPosition(y) & Node.DOCUMENT_POSITION_FOLLOWING ? [x, y] : [y, x];
    const r = document.createRange();
    r.setStartBefore(a); r.setEndAfter(b);
    return r.toString();
  }
  // Mouse selection: every word the selection touches, within one sentence.
  let skipClick = false;
  function phraseFromSelection() {
    const sel = window.getSelection();
    if (!phraseMode || !sel || sel.isCollapsed) return;
    const words = [...document.querySelectorAll('.word[data-s]')].filter(w => sel.containsNode(w, true));
    if (!words.length) return;
    const gi = +words[0].dataset.s;
    if (words.some(w => +w.dataset.s !== gi)) { status('Select words from one sentence only.'); sel.removeAllRanges(); return; }
    const tis = words.map(w => +w.dataset.ti);
    endPhrasePick();
    sel.removeAllRanges();
    skipClick = true; setTimeout(() => { skipClick = false; }, 0);
    addPhrase(gi, Math.min(...tis), Math.max(...tis), enBetween(words[0], words[words.length - 1]));
  }
  document.addEventListener('mouseup', () => setTimeout(phraseFromSelection, 0));
  document.addEventListener('touchend', () => setTimeout(phraseFromSelection, 0));
  function addPhrase(gi, from, to, en) {
    const text = jpText(lesson.sentences[gi].tokens.slice(from, to + 1));
    state.phrases.push({ s: gi, from, to, text, ...(en ? { en } : {}), note: '' });
    saveState();
    renderPhrases();
    status(`Phrase saved — Claude will use it in a new sentence. Add what was unclear if you like.`);
    phraseBoxes[gi]?.querySelector('.phrase:last-child .phrase-note')?.focus();
  }
  function renderPhrases() {
    document.querySelectorAll('.word.in-phrase').forEach(w => w.classList.remove('in-phrase'));
    for (const b of phraseBoxes) if (b) { b.replaceChildren(); b.hidden = true; }
    (state.phrases || []).forEach((p, idx) => {
      const box = phraseBoxes[p.s];
      if (!box) return;
      box.hidden = false;
      document.querySelectorAll(`.word[data-s="${p.s}"]`).forEach(w => {
        const ti = +w.dataset.ti;
        if (ti >= p.from && ti <= p.to) w.classList.add('in-phrase');
      });
      // In English → Japanese lessons the Japanese is the answer, so only the English is shown.
      const label = enJa(lesson) ? el('span', { className: 'phrase-text', textContent: `↺ “${p.en || lesson.sentences[p.s].translation}”` })
        : el('span', { className: 'phrase-text', lang: 'ja', textContent: `↺ 「${p.text}」` });
      const note = el('textarea', { className: 'answer phrase-note', rows: 1, value: p.note || '',
        placeholder: 'What was unclear or wrong (optional)…' });
      note.setAttribute('aria-label', 'Remark on this phrase');
      note.addEventListener('input', () => { p.note = note.value; saveState(); fit(note); });
      note.addEventListener('blur', () => { if (db) flushWrite(); });
      requestAnimationFrame(() => fit(note));
      const del = el('button', { type: 'button', className: 'phrase-del', textContent: '×', title: 'Remove this phrase' });
      del.setAttribute('aria-label', 'Remove this phrase');
      del.onclick = () => { state.phrases.splice(idx, 1); saveState(); renderPhrases(); };
      box.append(el('div', { className: 'phrase' }, el('div', { className: 'phrase-head' }, label, del), note));
    });
  }

  /* ---------- Claude's check ---------- */
  // Review shape: { lesson, checkedAt, summary, exercises: { "<i>": { ok, reading, answer,
  //   remarks: [{n, mine, text}], better } }, words: [{n, word, reading, meaning, note}] } — written by
  //   Claude. `reading`/`answer` are the user's romaji/translation as checked; `mine` quotes the
  //   part of their answer a remark is about, with the wrong bits in **double stars**; a wrong
  //   bit may carry its own note, shown on hover/tap: **irutte||入って = haitte, from 入る**.
  const same = (a, b) => String(a || '').trim().replace(/\s+/g, ' ') === String(b || '').trim().replace(/\s+/g, ' ');

  // **text** → highlighted span, **text||note** → highlight with a hover/tap note
  // (built as elements, never as HTML).
  function rich(text, kind) {
    const frag = document.createDocumentFragment();
    String(text).split('**').forEach((part, j) => {
      if (!part) return;
      if (!(j % 2)) { frag.append(part); return; }
      const [shown, note] = part.split('||');
      const node = el(kind === 'wrong' ? 'mark' : 'strong', { className: kind, textContent: shown });
      if (note) {
        node.dataset.note = note.trim();
        node.classList.add('has-note');
        node.tabIndex = 0;
        node.setAttribute('aria-label', `${shown}: ${note.trim()}`);
      }
      frag.append(node);
    });
    return frag;
  }

  // One floating note for all highlights: hover on PC, tap on phone, focus by keyboard.
  const tip = el('div', { className: 'tip', hidden: true, role: 'tooltip' });
  document.body.append(tip);
  let tipFor = null;
  function showTip(target) {
    tipFor = target;
    tip.textContent = target.dataset.note;
    tip.hidden = false;
    const r = target.getBoundingClientRect(), t = tip.getBoundingClientRect();
    const left = Math.max(8, Math.min(r.left, window.innerWidth - t.width - 8));
    const above = r.top - t.height - 8;
    tip.style.left = `${left}px`;
    tip.style.top = `${above >= 8 ? above : r.bottom + 8}px`;
  }
  function hideTip() { tip.hidden = true; tip.classList.remove('pinned'); tipFor = null; }
  const noteOf = e => e.target.closest?.('.has-note');
  document.addEventListener('mouseover', e => { const n = noteOf(e); if (n) showTip(n); });
  document.addEventListener('mouseout', e => { if (noteOf(e) && !noteOf(e).contains(e.relatedTarget) && !tip.classList.contains('pinned')) hideTip(); });
  document.addEventListener('focusin', e => { const n = noteOf(e); if (n) showTip(n); });
  document.addEventListener('focusout', e => { if (noteOf(e)) hideTip(); });
  // Clicking a highlight also copies its note.
  document.addEventListener('click', async e => {
    const n = noteOf(e);
    if (!n) { if (tipFor && !e.target.closest?.('.tip')) hideTip(); return; }
    showTip(n);
    let ok = true;
    try { await navigator.clipboard.writeText(n.dataset.note); } catch { ok = false; }
    if (tipFor !== n) return;
    tip.append(el('span', { className: 'tip-copied', textContent: ok ? '  ✓ copied' : '  (copy blocked — select the text)' }));
    tip.classList.toggle('pinned', !ok);
  });
  window.addEventListener('scroll', () => { if (tipFor) hideTip(); }, { passive: true });

  function remarkList(remarks) {
    const ul = el('ul', { className: 'check-list' });
    for (const r of remarks) {
      const li = el('li');
      const n = +r.n;
      if (r.noted) li.append(el('span', { className: 'note-done', textContent: '✓', title: `note: ${r.noted}` }));
      else if (Number.isFinite(n)) li.append(notePick(n));
      const body = el('div', { className: 'check-body' });
      if (r.mine) body.append(el('div', { className: 'check-mine' }, el('span', { className: 'check-label', textContent: 'You: ' }), rich(r.mine, 'wrong')));
      const text = r.text ?? (typeof r === 'string' ? r : '');
      if (text) body.append(el('div', { className: 'check-why' }, rich(text, 'strong')));
      if (r.noted) body.append(el('div', { className: 'note-done', textContent: `note made: ${r.noted}` }));
      else if (Number.isFinite(n)) body.append(noteExtra(n));
      li.append(body);
      ul.append(li);
    }
    return ul;
  }

  function fillCheck(i) {
    const box = checkBoxes[i];
    const ex = P.reviews[lesson.id]?.exercises?.[i];
    if (!box) return;
    const boxes = pairChecks[i] || [];
    for (const b of boxes) { b.replaceChildren(); b.hidden = true; }
    box.replaceChildren();
    box.hidden = !ex;
    if (!ex) return;
    const remarks = Array.isArray(ex.remarks) ? ex.remarks : [];
    // Newer checks tie each remark to its sentence (s: 0, 1); those show right under that sentence.
    const perSentence = remarks.some(r => r && r.s != null) && boxes.length;
    const stale = (ex.answer != null && !same(ex.answer, state.answers[i])) || (ex.reading != null && !same(ex.reading, state.reading[i]));
    box.classList.toggle('ok', !!ex.ok);
    box.append(el('div', { className: 'check-head', textContent: ex.ok ? '✓ Claude: correct' : 'Claude’s check' }));
    if (stale) box.append(el('p', { className: 'check-stale', textContent: 'You changed this answer after the check — ask Claude to check again.' }));
    if (perSentence) {
      const sents = items[i].sentences;
      boxes.forEach((b, k) => {
        const mine = remarks.filter(r => +r.s === k);
        b.hidden = false;
        b.classList.toggle('ok', !mine.length);
        b.append(el('div', { className: 'check-head', textContent: mine.length ? 'Claude’s check' : '✓ Claude: correct' }));
        if (mine.length) b.append(remarkList(mine));
        const better = enJa(lesson) ? sents[k] && `${jpText(sents[k].tokens)} (${sents[k].romaji})` : sents[k]?.translation;
        if (better) b.append(el('p', { className: 'check-better' }, el('strong', { textContent: 'Better: ' }), String(better)));
      });
      const rest = remarks.filter(r => !r || r.s == null);
      if (rest.length) box.append(remarkList(rest));
      else if (!stale) box.hidden = true;
      return;
    }
    if (remarks.length) box.append(remarkList(remarks));
    if (ex.better) box.append(el('p', { className: 'check-better' }, el('strong', { textContent: 'Better: ' }), String(ex.better)));
  }

  // Corrections picked for a note. Remark numbers belong to one check, so the picks
  // are kept together with that check's time and dropped when a new check arrives.
  function wantedNotes() {
    const at = P.reviews[lesson.id]?.checkedAt || '';
    const w = state.wanted;
    return w && w.at === at && Array.isArray(w.n) ? w.n : [];
  }
  function wantedExtra() {
    const at = P.reviews[lesson.id]?.checkedAt || '';
    return state.wanted?.at === at && state.wanted.extra ? state.wanted.extra : {};
  }
  function setWanted(n, on, extraText) {
    const list = wantedNotes().filter(x => x !== n);
    if (on) list.push(n);
    const extra = { ...wantedExtra() };
    if (extraText !== undefined) { if (extraText.trim()) extra[n] = extraText; else delete extra[n]; }
    state.wanted = { at: P.reviews[lesson.id]?.checkedAt || '', n: list.sort((a, b) => a - b), extra };
    saveState(); showWantedLine();
  }
  function notePick(n) {
    const box = el('input', { type: 'checkbox', checked: wantedNotes().includes(n) });
    box.setAttribute('aria-label', 'Make a note for this correction');
    const label = el('label', { className: 'note-pick', title: 'Make a note for the rule behind this correction' }, box);
    box.onchange = () => {
      setWanted(n, box.checked);
      const extra = label.closest('li')?.querySelector('.note-extra');
      if (extra) { extra.hidden = !box.checked; if (box.checked) { fit(extra); extra.focus(); } }
    };
    return label;
  }
  // Optional words for Claude about the note: what to cover, a question, another idea.
  function noteExtra(n) {
    const t = el('textarea', { className: 'note-extra answer', rows: 1, hidden: !wantedNotes().includes(n),
      placeholder: 'Anything about this note (optional): what to cover, a question…',
      value: wantedExtra()[n] || '' });
    t.setAttribute('aria-label', 'Extra information for this note');
    t.addEventListener('input', () => { setWanted(n, true, t.value); fit(t); });
    t.addEventListener('blur', () => { if (db) flushWrite(); });
    requestAnimationFrame(() => fit(t));
    return t;
  }
  function showWantedLine() {
    const box = $('#review-summary'), line = box.querySelector('.wanted-line');
    const n = wantedNotes().length;
    const text = n ? `${n} correction${n > 1 ? 's' : ''} ticked for notes — press “Copy for notes” and paste it to Claude (or just say “check”).` : '';
    if (line) { line.textContent = text; line.hidden = !text; }
  }

  function showChecks() {
    items.forEach((_, i) => fillCheck(i));
    const r = P.reviews[lesson.id], box = $('#review-summary');
    box.replaceChildren();
    box.hidden = !r;
    if (!r) return;
    box.append(el('h2', { textContent: `Claude’s check${r.checkedAt ? ' · ' + String(r.checkedAt).slice(0, 10) : ''}` }));
    if (r.summary) box.append(el('p', { textContent: String(r.summary) }));
    box.append(el('p', { className: 'wanted-line check-head', hidden: true }));
    showWantedLine();
    if (Array.isArray(r.words) && r.words.length) {
      box.append(el('p', { className: 'check-head', textContent: 'Words' }));
      const ol = el('ol', { className: 'check-list' });
      for (const w of r.words) {
        const li = el('li', {},
          el('span', { className: 'ja', lang: 'ja', textContent: String(w.word || '') }),
          w.reading ? ` (${w.reading})` : '', w.meaning ? ` — ${w.meaning}` : '',
          w.note ? el('small', { className: 'muted', textContent: ` · ${w.note}` }) : '');
        if (Number.isFinite(+w.n)) li.value = +w.n;
        ol.append(li);
      }
      box.append(ol);
    }
  }

  /* ---------- words ---------- */
  function onWord(w, t) {
    if (skipClick) return;
    if (phraseMode) { pickPhraseWord(w); return; }
    if (markMode) toggleUnknown(keyOf(t));
    else if (active && active.el === w) { closePanel(); return; } // second click deselects
    if (w.classList.contains('en-word')) noteHint(w, t);
    showPanel(w, t);
  }

  // English → Japanese: which words were looked up, per exercise (shown in the copy for Claude).
  function noteHint(w, t) {
    const i = Math.floor(+w.dataset.s / (lesson.perItem || 2));
    const list = state.hints[i] ||= [];
    if (!list.includes(keyOf(t))) { list.push(keyOf(t)); saveState(); }
  }

  function toggleUnknown(key) {
    if (unknown.has(key)) { unknown.delete(key); delete state.remarks[`unknown:${key}`]; } else unknown.add(key);
    saveState();
    refreshMarks();
    if (active) { updateMarkButton(); fillPanelRemarks(); }
    status('');
  }

  // Optional words for Claude about an unknown or forgotten word (a question, what confused you).
  function remarkBox(key, label) {
    const t = el('textarea', { className: 'answer word-remark', rows: 1, placeholder: label, value: state.remarks[key] || '' });
    t.setAttribute('aria-label', label);
    t.addEventListener('input', () => {
      if (t.value.trim()) state.remarks[key] = t.value; else delete state.remarks[key];
      saveState(); fit(t);
    });
    t.addEventListener('blur', () => { if (db) flushWrite(); });
    requestAnimationFrame(() => fit(t));
    return t;
  }
  const remarkOf = key => {
    const r = String(state.remarks?.[key] || '').trim().replace(/\s*\n\s*/g, ' ');
    return r ? ` — my remark: ${r}` : '';
  };
  function fillPanelRemarks() {
    const box = active?.remarks, st = active?.st;
    if (!box) return;
    box.replaceChildren();
    if (unknown.has(st.base)) box.append(remarkBox(`unknown:${st.base}`, `Remark on unknown ${st.base} (optional)…`));
    box.hidden = !box.childNodes.length;
    // A forgotten word / kanji gets its remark right under its own line.
    for (const [key, slot] of Object.entries(active.slots || {})) {
      const f = state.forgot[key];
      slot.replaceChildren(...(f ? [remarkBox(key, `Remark on forgot ${f.name} (optional)…`)] : []));
      slot.hidden = !f;
    }
  }

  function refreshMarks() {
    const forgotWords = new Set(Object.values(state.forgot).filter(f => f.kind === 'words').map(f => f.name));
    document.querySelectorAll('.word').forEach(w => {
      w.classList.toggle('unknown', unknown.has(w.dataset.key));
      w.classList.toggle('forgot', forgotWords.has(w.dataset.key));
    });
    const box = $('#unknown-summary');
    box.replaceChildren();
    const line = (label, list) => {
      if (!list.length) return;
      box.append(el('div', {}, el('strong', { textContent: `${label} (${list.length}): ` }),
        el('span', { className: 'ja', lang: 'ja', textContent: list.join('、') })));
    };
    line('Unknown words', [...unknown]);
    line('Forgot (Again in Anki)', Object.values(state.forgot).map(f => f.name));
  }

  function findToken(key) {
    for (const s of lesson.sentences) for (const t of s.tokens) if (typeof t !== 'string' && keyOf(t) === key) return t;
    return null;
  }

  function itemOf(key) {
    return items.findIndex(it => it.tokens.some(t => typeof t !== 'string' && keyOf(t) === key)) + 1;
  }

  function noteStatus(t) {
    const base = keyOf(t);
    return { base, word: hasWord(base), kanji: kanjiOf(base).map(k => ({ k, ok: hasKanji(k), info: P.vocab.kanji[k] })) };
  }

  /* ---------- Obsidian + Anki ---------- */
  function obsidianUri(kind, name) {
    const o = P.vocab.obsidian;
    return o && `obsidian://open?vault=${encodeURIComponent(o.vault)}&file=${encodeURIComponent(`${o[kind]}/${name}`)}`;
  }

  function obsidianLink(kind, name, content, className) {
    const a = el('a', { className, title: `Open ${name} in Obsidian` });
    const uri = obsidianUri(kind, name);
    if (uri) a.href = uri;
    // On claude.ai the page sits in a sandboxed frame that may not leave for another app,
    // so open the link as a new window, which hands it to Obsidian.
    if (window.claude?.use) { a.target = '_blank'; a.rel = 'noopener'; }
    a.addEventListener('click', async e => {
      if (!server) {   // plain link: the browser hands it to Obsidian (if it can)
        if (uri) status(`Opening ${name} in Obsidian… If nothing happens, this browser blocks app links here — use the PC page (localhost:8791).`);
        return;
      }
      e.preventDefault();
      try {
        const r = await fetch('api/open', { method: 'POST', body: JSON.stringify({ uri }) });
        if (!r.ok) throw new Error((await r.json()).error);
        status(`Opened ${name} in Obsidian.`);
      } catch (err) { status(`Could not open Obsidian: ${err.message}`); }
    });
    a.append(...[].concat(content));
    return a;
  }

  // "Forgot": queue the note for Again in Anki. On the PC page (server.py) Again is pressed after a
  // short undo window; elsewhere Claude presses it with the review. Until then Undo takes it back.
  function forgot(kind, name) {
    const info = P.vocab[kind][name];
    const key = `${kind}:${name}`;
    if (!info?.id || state.forgot[key]) return;
    state.forgot[key] = { kind, name, id: info.id, sent: false };
    if (server) {
      const st = state, id = lesson.id;
      againTimers[key] = { timer: setTimeout(() => sendAgain(st, id, key), AGAIN_DELAY), st, id };
      status(`${name}: Again goes to Anki in ${AGAIN_DELAY / 1000} s — press Undo if that was a mistake.`);
    } else {
      status(`${name} noted — Claude presses Again in Anki when you send the review. Undo takes it back.`);
    }
    saveState();
    refreshMarks();
    if (active) showPanel(active.el, active.token);
  }

  async function sendAgain(st, id, key) {
    if (againTimers[key]?.st === st) { clearTimeout(againTimers[key].timer); delete againTimers[key]; }
    const f = st.forgot[key];
    if (!f || f.sent) return;
    try {
      const r = await fetch('api/again', { method: 'POST', body: JSON.stringify({ noteId: f.id }) });
      const body = await r.json();
      if (!r.ok) throw new Error(body.error);
      f.sent = true;
      status(`${f.name}: pressed Again in Anki — it will come back soon.`);
    } catch (err) {
      status(`Anki not reachable (${err.message}) — ${f.name} stays in the list for review.`);
    }
    if (lesson?.id === id && state === st) {
      saveState(); refreshMarks();
      if (active) showPanel(active.el, active.token);
    } else store.set(stateKey(id), st);   // the lesson was switched meanwhile (local mode only)
  }
  // Leaving the lesson: what is still waiting goes to Anki now.
  function sendPendingAgain() {
    for (const [key, p] of Object.entries(againTimers)) sendAgain(p.st, p.id, key);
  }

  function undoForgot(key) {
    const f = state.forgot[key];
    if (!f || f.sent) return;
    if (againTimers[key]) { clearTimeout(againTimers[key].timer); delete againTimers[key]; }
    delete state.forgot[key];
    delete state.remarks[key];
    saveState();
    refreshMarks();
    status(`${f.name}: Forgot taken back.`);
    if (active) showPanel(active.el, active.token);
  }

  function forgotButton(kind, name) {
    const info = P.vocab[kind][name];
    if (!info?.id) return null;
    const key = `${kind}:${name}`, f = state.forgot[key];
    const b = el('button', { type: 'button', className: 'forgot-btn' });
    if (f && !f.sent) {
      b.textContent = '↶ Undo forgot';
      b.title = 'Pressed Forgot by mistake? Take it back (Again has not reached Anki yet)';
      b.classList.add('undo');
      b.onclick = e => { e.stopPropagation(); undoForgot(key); };
    } else {
      b.textContent = f ? '↻ Again sent' : '↻ Forgot';
      b.title = f ? 'Again was already pressed in Anki' : 'I knew this card but forgot it: press Again in Anki';
      b.disabled = !!f;
      b.onclick = e => { e.stopPropagation(); forgot(kind, name); };
    }
    return b;
  }

  /* ---------- panel ---------- */
  function showPanel(w, t) {
    if (active) { active.el.classList.remove('active'); active.remarks.remove(); }
    active = { el: w, token: t, remarks: el('div', { className: 'panel-remarks', hidden: true }), slots: {} };
    const slot = key => (active.slots[key] = el('div', { className: 'forgot-remark', hidden: true }));
    w.classList.add('active');
    const body = $('#panel-body');
    body.replaceChildren();
    body.append(el('div', { className: 'head' },
      el('div', { className: 'surface ja', lang: 'ja', textContent: t.s }),
      el('div', { className: 'reading' }, el('span', { lang: 'ja', textContent: t.r }), ` · ${t.ro}`),
      el('div', { className: 'meaning', textContent: t.m })));

    const dl = el('dl');
    const row = (label, ...value) => dl.append(el('dt', { textContent: label }), el('dd', {}, ...value.filter(Boolean)));
    if (t.pos) row('Type', t.pos);
    if (t.b && t.b !== t.s) {
      row('Dictionary', el('span', { lang: 'ja', className: 'ja', textContent: t.b }),
        t.br ? el('span', { lang: 'ja', textContent: ` (${t.br})` }) : '', t.bm ? ` — ${t.bm}` : '');
    }
    if (t.n) row('Note', t.n);
    const st = noteStatus(t);
    active.st = st;
    if (!FUNCTION_POS.has(t.pos)) {
      row('My notes', st.word
        ? obsidianLink('words', st.base, el('span', { className: 'ok', textContent: `✓ ${st.base} ↗` }), 'note-link')
        : el('span', { className: 'missing', textContent: `no note for ${st.base}` }),
        st.word ? forgotButton('words', st.base) : null,
        st.word ? slot(`words:${st.base}`) : null);
    }
    if (st.kanji.length) {
      const list = el('div', { className: 'kanji-list' });
      for (const { k, ok, info } of st.kanji) {
        // One line per kanji: the character (opens its note), all its meanings, and its reading —
        // the one tagged with this word when the note has it ("toko (床屋)"), else all of them.
        const kanjiChip = el('span', { className: 'k ja', lang: 'ja', textContent: k });
        const chip = ok ? obsidianLink('kanji', k, kanjiChip, 'chip note-link') : el('span', { className: 'chip' }, kanjiChip);
        const info2 = el('span', { className: 'kanji-info' });
        if (ok) {
          const readings = (info.romaji || []).map(String);
          const here = readings.filter(r => r.includes(st.base));
          const shown = (here.length ? here : readings).map(r => r.replace(/\s*\(.*\)\s*$/, '')).join(', ');
          info2.append(el('span', { className: 'kanji-meaning', textContent: (info.translation || []).join('; ') || '—' }),
            shown ? el('span', { className: 'kanji-reading', lang: 'ja-Latn', textContent: shown }) : '');
        } else info2.append(el('span', { className: 'missing', textContent: 'no note yet' }));
        list.append(el('div', { className: 'kanji-item' }, chip, info2, ok ? forgotButton('kanji', k) || '' : '',
          ok ? slot(`kanji:${k}`) : ''));
      }
      row('Kanji', list);
    }
    body.append(dl);
    // Remarks get their own full-width row under the Mark button.
    $('#panel').append(active.remarks);
    fillPanelRemarks();
    updateMarkButton();
    $('#panel').hidden = false;
    document.body.classList.add('panel-open');
    // Keep the clicked word visible above the bottom sheet.
    requestAnimationFrame(() => {
      const top = $('#panel').getBoundingClientRect().top;
      const r = w.getBoundingClientRect();
      if (r.bottom > top - 12) window.scrollBy({ top: r.bottom - top + 24, behavior: 'smooth' });
    });
  }

  // Swiping or wheeling on the word popup moves neither the popup nor the lesson behind it
  // (only a popup taller than the screen scrolls, and then only itself).
  for (const type of ['wheel', 'touchmove']) {
    $('#panel').addEventListener(type, e => {
      const p = $('#panel');
      if (p.scrollHeight <= p.clientHeight + 1) e.preventDefault();
    }, { passive: false });
  }

  // Reserve room under the content so the sheet never hides the last exercise.
  new ResizeObserver(([e]) => {
    document.documentElement.style.setProperty('--panel-h', `${e.target.offsetHeight + 24}px`);
  }).observe($('#panel'));

  function updateMarkButton() {
    const key = keyOf(active.token);
    const b = $('#panel-mark');
    const on = unknown.has(key);
    b.textContent = on ? `Unmark ${key}` : `Mark ${key} as unknown`;
    b.classList.toggle('is-unknown', on);
  }

  function closePanel() {
    if (active) { active.el.classList.remove('active'); active.remarks.remove(); }
    active = null;
    $('#panel').hidden = true;
    document.body.classList.remove('panel-open');
  }

  /* ---------- copy for review ---------- */
  function reviewText() {
    const out = [`# Japanese practice review — lesson ${lesson.id}`, `(${lesson.title})`, ''];
    if (enJa(lesson)) out.splice(2, 0, 'Mode: English → Japanese (I wrote the Japanese; JP is the answer key)');
    if (partMode(lesson)) out.splice(2, 0, fillMode(lesson) ? 'Mode: Fill-in (I typed each missing word: [key] mine ✓/✗, and wrong first tries)' : 'Mode: Particles (I typed each missing particle: [key] mine ✓/✗, and wrong first tries)');
    items.forEach((it, i) => {
      const p = state.peek[i] || {};
      if (enJa(lesson)) {
        const peeked = [p.romaji && 'romaji', p.translation && 'Japanese'].filter(Boolean).join(', ') || 'nothing';
        out.push(`## Exercise ${i + 1}`, `EN: ${it.sentences.map(s => s.translation).join('\n')}`, `JP: ${jpText(it.tokens)}`,
          `Mine (Japanese): ${(state.answers[i] || '').trim() || '(blank)'}`, `Peeked: ${peeked}`);
        const looked = state.hints?.[i] || [];
        if (looked.length) out.push(`Looked up: ${looked.join(', ')}`);
        out.push('');
        return;
      }
      if (partMode(lesson)) {
        out.push(`## Exercise ${i + 1}`, `JP: ${jpText(it.tokens)}`, `EN: ${it.sentences.map(s => s.translation).join(' ')}`);
        it.sentences.forEach(s => {
          const gi = lesson.sentences.indexOf(s);
          s.tokens.forEach((t, ti) => {
            if (!isBlank(t, lesson)) return;
            const k = `${gi}:${ti}`, mine = String(state.blanks[k] || '').trim(), ok = blankOk(t, mine);
            const before = s.tokens.slice(Math.max(0, ti - 2), ti).map(x => typeof x === 'string' ? x : x.s).join('');
            const misses = (state.misses[k] || []).filter(m => m !== mine);
            out.push(`- …${before}[${t.s}${t.alt ? '/' + t.alt.join('/') : ''}] mine: ${mine || '(blank)'} ${ok ? '✓' : '✗'}${misses.length ? ` (first tried: ${misses.join(', ')})` : ''}`);
          });
        });
        out.push(`Peeked: ${[p.english && 'English', p.translation && 'answers'].filter(Boolean).join(', ') || 'nothing'}`, '');
        return;
      }
      const peeked = [p.romaji && 'romaji', p.translation && 'translation'].filter(Boolean).join(', ') || 'nothing';
      out.push(`## Exercise ${i + 1}`, `JP: ${jpText(it.tokens)}`, `Romaji (mine): ${(state.reading[i] || '').trim() || '(blank)'}`, `Mine: ${(state.answers[i] || '').trim() || '(blank)'}`, `Peeked: ${peeked}`, '');
    });
    out.push('## Unknown words');
    if (!unknown.size) out.push('(none)');
    for (const key of unknown) {
      const t = findToken(key);
      if (!t) continue;
      const st = noteStatus(t);
      const shown = t.b && t.b !== t.s ? `${t.s} → ${t.b} (${t.br || t.r})` : `${t.s} (${t.r}, ${t.ro})`;
      const kanji = st.kanji.map(x => `kanji ${x.k}: ${x.ok ? 'exists' : 'missing'}`).join(' · ');
      out.push(`- [ex ${itemOf(key)}] ${shown} — ${t.bm || t.m} · word note: ${st.word ? 'exists' : 'missing'}${kanji ? ' · ' + kanji : ''}${remarkOf(`unknown:${key}`)}`);
    }
    out.push(...phrasesText());
    // One button for everything: the ticked corrections come in full (Claude's notes + the
    // user's extra words), so the same paste serves a new check and the notes.
    out.push(...wantedText(true), ...forgotText(false));
    return out.join('\n');
  }
  const plain = s => String(s || '').replace(/\*\*([^*]*?)(\|\|[^*]*)?\*\*/g, '$1');
  function wantedText(full) {
    const wanted = wantedNotes();
    if (!wanted.length) return [];
    const out = ['', '## Notes wanted (corrections from the last check)'];
    const exs = P.reviews[lesson.id]?.exercises || {};
    const extras = wantedExtra();
    for (const n of wanted) {
      const i = Object.keys(exs).find(k => (exs[k].remarks || []).some(x => +x.n === n));
      const r = i != null ? exs[i].remarks.find(x => +x.n === n) : null;
      const extra = String(extras[n] || '').trim();
      if (!full) { out.push(`- ${n}${r ? ': ' + plain(r.mine || r.text).slice(0, 140) : ''}${extra ? ' — I add: ' + extra : ''}`); continue; }
      out.push('', `### ${n}${i != null ? ` · exercise ${+i + 1}${r?.s != null ? ', sentence ' + (+r.s + 1) : ''}` : ''}`);
      const it = i != null ? items[+i] : null;
      if (it) {
        const sent = r?.s != null ? it.sentences[+r.s] : null;
        out.push(`JP: ${sent ? jpText(sent.tokens) : jpText(it.tokens)}`);
      }
      if (r?.mine) out.push(`Mine: ${plain(r.mine)}`);
      for (const m of String(r?.mine || '').matchAll(/\*\*([^*]*?)\|\|([^*]*)\*\*/g)) out.push(`Claude: ${m[1]} → ${m[2].trim()}`);
      if (r?.text) out.push(`Claude: ${plain(r.text)}`);
      if (extra) out.push(`I add: ${extra}`);
    }
    return out;
  }
  function forgotText(pendingOnly) {
    const list = Object.values(state.forgot || {}).filter(f => !pendingOnly || !f.sent);
    if (!list.length) return [];
    return ['', '## Forgot (Anki "Again")',
      ...list.map(f => `- ${f.kind === 'kanji' ? 'kanji' : 'word'} ${f.name} · note ${f.id} · ${f.sent ? 'Again already pressed' : 'PENDING — press Again'}${remarkOf(`${f.kind}:${f.name}`)}`)];
  }
  // Phrases the user misunderstood: Claude writes one new sentence around each (see SKILL.md).
  function phrasesText() {
    const list = state.phrases || [];
    if (!list.length) return [];
    const n = lesson.perItem || 2;
    return ['', '## Phrases to practise again (I got these wrong — use each in a new sentence)',
      ...list.map(p => {
        const i = Math.floor(p.s / n), k = p.s % n, s = lesson.sentences[p.s];
        const mine = splitLines(state.answers[i], n)[k].trim() || '(blank)';
        return `- [ex ${i + 1}, sentence ${k + 1}] 「${p.text}」${p.en ? ` (“${p.en}”)` : ''} · sentence: ${jpText(s.tokens)} · ` +
          `${enJa(lesson) ? 'my Japanese' : 'my translation'}: ${mine}${p.note?.trim() ? ` — my remark: ${p.note.trim().replace(/\s*\n\s*/g, ' ')}` : ''}`;
      })];
  }

  async function copyText(text, done) {
    const fb = $('#copy-fallback');
    try {
      await navigator.clipboard.writeText(text);
      fb.hidden = true;
      status(done);
    } catch {
      fb.value = text; fb.hidden = false; fb.select();
      status('Clipboard blocked — the text is selected below, copy it from there.');
    }
  }

  /* ---------- lessons: validate, add ---------- */
  // Accepts a lesson as JSON or as the lessons/<id>.js file text: PRACTICE.addLesson({...});
  function parseJson(text) {
    let t = text.trim().replace(/^```(?:json|js|javascript)?\s*|\s*```$/g, '');
    const m = t.match(/^PRACTICE\.addLesson\(([\s\S]*)\);?\s*$/);
    if (m) t = m[1];
    return JSON.parse(t);
  }

  function lessonErrors(l) {
    const errs = [];
    if (!l || typeof l !== 'object' || Array.isArray(l)) return ['not a JSON object'];
    if (typeof l.id !== 'string' || !ID_RE.test(l.id)) errs.push('id: letters, digits, - and _ only');
    if (typeof l.title !== 'string' || !l.title) errs.push('title missing');
    if (!Array.isArray(l.sentences) || !l.sentences.length) return [...errs, 'sentences missing'];
    l.sentences.forEach((s, i) => {
      const at = `sentence ${i + 1}`;
      if (typeof s?.romaji !== 'string') errs.push(`${at}: romaji missing`);
      if (typeof s?.translation !== 'string') errs.push(`${at}: translation missing`);
      if (!Array.isArray(s?.tokens) || !s.tokens.length) { errs.push(`${at}: tokens missing`); return; }
      s.tokens.forEach((t, j) => {
        if (typeof t === 'string') return;
        const where = `${at}, token ${j + 1}`;
        if (!t || typeof t !== 'object') { errs.push(`${where}: not a token`); return; }
        for (const f of ['s', 'r', 'ro', 'm']) if (typeof t[f] !== 'string' || !t[f]) errs.push(`${where} (${t.s || '?'}): "${f}" missing`);
        if (t.pos && !ALL_POS.has(t.pos)) errs.push(`${where} (${t.s}): unknown pos "${t.pos}"`);
      });
    });
    return errs.slice(0, 12);
  }

  async function addLesson(l) {
    l = clone(l);
    l.created = typeof l.created === 'string' && l.created ? l.created : today();
    if (typeof l.order !== 'number') l.order = Date.now();
    if (db) {
      await db.doc(`lessons/${l.id}`).set(l);
      pendingOpen = l.id;
      if (P.data[l.id]) showLessons();   // replaced an existing lesson: the snapshot may not differ in order
    } else {
      const imported = store.get(IMPORTED_KEY, {});
      imported[l.id] = l;
      store.set(IMPORTED_KEY, imported);
      if (!P.data[l.id]) P.lessons.push(l.id);
      P.data[l.id] = l;
      pendingOpen = l.id;
      showLessons();
    }
  }

  /* ---------- sheet (in-page dialog) ---------- */
  function openSheet({ title, help, text = '', readonly = false, file = false, input = null, form = null, actions }) {
    const sheet = $('#sheet');
    $('#sheet-title').textContent = title;
    $('#sheet-help').textContent = help || '';
    const ta = $('#sheet-text');
    ta.value = text; ta.readOnly = readonly; ta.hidden = !!input || !!form;
    const box = $('#sheet-form');
    box.replaceChildren(...(form ? [form] : []));
    box.hidden = !form;
    const field = $('#sheet-input');
    field.hidden = !input;
    if (input) { field.value = ''; field.placeholder = input; }
    $('#sheet-file').hidden = !file;
    $('#sheet-file').value = '';
    $('#sheet-msg').textContent = '';
    const row = $('#sheet-actions');
    row.replaceChildren();
    for (const a of actions) {
      const b = el('button', { type: 'button', textContent: a.label, className: a.primary ? 'primary' : '' });
      b.onclick = () => a.run(b);
      row.append(b);
    }
    row.append(el('button', { type: 'button', textContent: 'Close', onclick: closeSheet }));
    sheet.hidden = false;
    document.documentElement.classList.add('sheet-open');   // the lesson behind stays put
    (input ? field : form ? form.querySelector('input, select') : ta).focus();
  }
  function closeSheet() {
    $('#sheet').hidden = true;
    document.documentElement.classList.remove('sheet-open');
    sheetAbort?.abort();
  }
  const sheetMsg = text => { $('#sheet-msg').textContent = text; };
  let sheetAbort = null;

  $('#sheet-file').onchange = async e => {
    const f = e.target.files[0];
    if (f) $('#sheet-text').value = await f.text();
  };

  /* ---------- GitHub sync settings ---------- */
  // The data repo and a fine-grained token (Contents: read and write, that repo only), once per device.
  function openSync() {
    const cfg = window.GHDB?.config() || {};
    const row = (label, ...kids) => el('label', { className: 'sheet-row' }, el('span', { className: 'sheet-label', textContent: label }), ...kids);
    const repo = el('input', { type: 'text', value: cfg.repo || P.github?.repo || '', placeholder: 'owner/repo', autocomplete: 'off', spellcheck: false });
    const token = el('input', { type: 'password', value: cfg.token || '', placeholder: 'github_pat_…', autocomplete: 'off', spellcheck: false });
    const link = el('a', { href: 'https://github.com/settings/personal-access-tokens/new', target: '_blank', rel: 'noopener',
      textContent: 'Make a token on GitHub' });
    const form = el('div', {},
      row('Data repo', repo),
      row('Token', token),
      el('p', { className: 'sheet-note' }, link,
        ' — Repository access: Only select repositories → the data repo · Permissions: Add permissions → tick Contents, then set its Access to Read and write · any expiry. ',
        'The token stays in this browser only. Lessons, answers and Claude’s checks then sync through that repo, also offline (saved here, sent later).'));
    const connected = !!db?.gh;
    openSheet({
      title: connected ? `GitHub sync · ${db.repo}` : 'Connect your GitHub data',
      help: connected ? `${db.pendingCount()} change(s) waiting to be sent.` : 'Your lessons and progress live in a private GitHub repo.',
      form,
      actions: [
        { label: connected ? 'Save and reload' : 'Connect', primary: true, run: () => {
          const r = repo.value.trim(), tk = token.value.trim();
          if (!/^[\w.-]+\/[\w.-]+$/.test(r)) return sheetMsg('Repo must look like owner/name.');
          if (!tk) return sheetMsg('Paste the token.');
          window.GHDB.configure({ repo: r, token: tk, branch: 'main' });
          location.reload();
        } },
        ...(connected ? [{ label: 'Sync now', run: async () => { await db.push(); await db.refresh(false); sheetMsg(`${db.pendingCount()} change(s) waiting.`); } },
          { label: 'Disconnect this device', run: b => {
            if (!b.dataset.confirm) { b.dataset.confirm = '1'; b.textContent = db.pendingCount() ? `Unsent changes will be lost — click again` : 'Click again to disconnect'; return; }
            window.GHDB.forget(); location.reload();
          } }] : []),
      ],
    });
  }

  /* ---------- import / export ---------- */
  function openImport() {
    openSheet({
      title: 'Import a lesson or a backup',
      help: 'Paste a lesson (JSON, or a whole lessons/<id>.js file) or a progress backup from Export, or pick the file.',
      file: true,
      actions: [{ label: 'Import', primary: true, run: async b => {
        let data;
        try { data = parseJson($('#sheet-text').value); } catch (e) { return sheetMsg(`Not valid JSON: ${e.message}`); }
        b.disabled = true;
        try {
          if (data && data.app === 'jp-practice') await importBackup(data);
          else {
            const errs = lessonErrors(data);
            if (errs.length) return sheetMsg('Not a valid lesson:\n• ' + errs.join('\n• '));
            await addLesson(data);
            status(`Added lesson “${data.title}”.`);
          }
          closeSheet();
        } catch (e) { sheetMsg(`Could not save: ${e.code || e.message}`); }
        finally { b.disabled = false; }
      } }],
    });
  }

  function backupData() {
    const progressAll = {};
    for (const id of P.lessons) {
      const st = id === lesson?.id ? state : rawState(id);
      if (st && Object.keys(st).length) progressAll[id] = st;
    }
    return { app: 'jp-practice', v: STATE_VERSION, exported: new Date().toISOString(),
      lessons: Object.fromEntries(P.lessons.map(id => [id, P.data[id]])), progress: progressAll, reviews: P.reviews };
  }

  async function importBackup(data) {
    let lessons = 0, progressCount = 0;
    for (const [id, l] of Object.entries(data.lessons || {})) {
      if (P.data[id] || lessonErrors(l).length) continue;
      if (db) await db.doc(`lessons/${id}`).set(clone(l));
      else { const imp = store.get(IMPORTED_KEY, {}); imp[id] = l; store.set(IMPORTED_KEY, imp); P.data[id] = l; P.lessons.push(id); }
      lessons++;
    }
    for (const [id, st] of Object.entries(data.progress || {})) {
      if (!ID_RE.test(id) || !st || typeof st !== 'object') continue;
      if (db) { await db.doc(`progress/${id}`).set(clone(st)); remote[id] = clone(st); }
      else store.set(stateKey(id), st);
      progressCount++;
    }
    // Claude's checks travel with a backup too (hosted page only: the local page reads reviews/*.json).
    for (const [id, r] of Object.entries(data.reviews || {})) {
      if (!db || !ID_RE.test(id) || !r || typeof r !== 'object' || P.reviews[id]) continue;
      await db.doc(`reviews/${id}`).set(clone(r));
    }
    if (!db) sortIds(P.lessons);
    if (lesson) openLesson(lesson.id);
    rebuildSelect();
    status(`Imported ${lessons} new lesson(s) and progress for ${progressCount} lesson(s).`);
  }

  // A fresh hosted page can ship its starting data as start-data.json (a backup): offer to load it.
  async function offerStartData() {
    let data;
    try {
      const r = await fetch('start-data.json');
      if (!r.ok) return;
      data = await r.json();
    } catch { return; }
    if (data?.app !== 'jp-practice' || P.lessons.length) return;
    const n = Object.keys(data.lessons || {}).length;
    const b = el('button', { type: 'button', className: 'primary big',
      textContent: `Load my data (${n} lessons, saved ${String(data.exported || '').slice(0, 10)})` });
    b.onclick = async () => {
      b.disabled = true; b.textContent = 'Loading…';
      try { await importBackup(data); b.remove(); }
      catch (e) { b.disabled = false; b.textContent = 'Load my data'; status(`Could not load (${e.code || e.message}). Try again.`); }
    };
    $('#sentences').append(b);
  }

  async function exportBackup() {
    if (db) await flushWrite();
    const text = JSON.stringify(backupData(), null, 1);
    const filename = `jp-practice-backup-${today()}.json`;
    if (downloads) {
      try { await downloads.save({ filename, data: text }); status('Backup saved.'); return; }
      catch (e) { if (e.code === 'declined') return; }
    } else if (!window.claude?.use) {
      const a = el('a', { href: URL.createObjectURL(new Blob([text], { type: 'application/json' })), download: filename });
      document.body.append(a); a.click(); a.remove();
      status('Backup downloaded.');
      return;
    }
    openSheet({ title: 'Backup', help: 'Copy this text and keep it; Import… reads it back.', text, readonly: true,
      actions: [{ label: 'Copy', primary: true, run: () => copyText(text, 'Backup copied.') }] });
  }

  /* ---------- new lesson written by Claude (hosted page with sample) ---------- */
  function knownList() {
    const words = Object.entries(P.vocab.words).map(([w, d]) => `${w} | ${d.romaji.join(', ')} | ${d.translation.join('; ')}`);
    return [`## Words (${words.length})`, ...words, '', '## Kanji', Object.keys(P.vocab.kanji).join(' '),
      '', '## Grammar', ...P.vocab.grammar].join('\n');
  }

  // What the "New lessons" form asks for. Kept in prefs so the form opens as you left it.
  // jaEn / enJa: how many lessons of each type.
  function lessonAsk() {
    const a = Object.assign({ newWords: 3, jaEn: 1, enJa: 0, remark: '' }, prefs.lessonAsk || {});
    delete a.topic;
    if (a.mode) { a.jaEn = a.mode === 'en-ja' ? 0 : a.count || 1; a.enJa = a.mode === 'en-ja' ? a.count || 1 : 0; delete a.mode; delete a.count; }
    return a;
  }
  const lessonModes = ask => [...Array(ask.jaEn).fill('ja-en'), ...Array(ask.enJa).fill('en-ja')];
  const lessonsOf = (n, mode) => `${n} ${modeName(mode)} lesson${n > 1 ? 's' : ''}`;
  const modeName = m => m === 'en-ja' ? 'English → Japanese' : 'Japanese → English';
  const newWordsText = n => n === 0 ? 'only words I already know' : `about ${n} new word${n > 1 ? 's' : ''}`;

  function lessonPrompt(ask, mode, made = []) {
    const line = l => `- ${l.title}: ${l.sentences.map(s => jpText(s.tokens)).join(' ')}`;
    const earlier = [...P.lessons.slice(-15).map(id => line(P.data[id])), ...made.map(line)];
    return [
      'Write one new Japanese lesson. Follow these rules exactly.', '',
      P.lessonRules || '', '',
      `Today is ${today()}.`, '',
      '# Known vocabulary', knownList(), '',
      '# Earlier lessons (choose a different topic; never reuse these sentences)', ...(earlier.length ? earlier : ['(none)']), '',
      '# This request (overrides the default numbers in the rules)',
      `- Type: ${modeName(mode)}.${mode === 'en-ja' ? ' Add "mode": "en-ja" and follow the "English → Japanese lessons" rules.' : ''}`,
      `- New words: ${newWordsText(ask.newWords)} (words not in the known list). This is approximate: natural, ` +
        'meaningful sentences matter more than hitting the number. Never twist a sentence to add or avoid a word.',
      '- Topic: your choice, different from the earlier lessons.',
      ...(ask.remark?.trim() ? [`- My wish for these lessons: ${ask.remark.trim()}`] : []), '',
      'Reply with only the lesson JSON object.',
    ].join('\n');
  }

  // The request as plain text, for Claude Code or any chat (when this page can't ask Claude itself).
  function lessonRequestText(ask) {
    const kinds = [ask.jaEn && lessonsOf(ask.jaEn, 'ja-en'), ask.enJa && lessonsOf(ask.enJa, 'en-ja')].filter(Boolean);
    return `Create ${kinds.join(' and ')} for japanese-practice, ` +
      `${newWordsText(ask.newWords)} each (approximate — natural sentences matter more)` +
      `${ask.remark?.trim() ? `. My wish for these lessons: ${ask.remark.trim()}` : ''}.`;
  }

  function newLessonForm(ask) {
    const keep = () => { prefs.lessonAsk = ask; savePrefs(); };
    const out = el('output', { className: 'nw-value' });
    const showN = () => { out.textContent = ask.newWords === 0 ? 'none — only known words' : `≈ ${ask.newWords}`; };
    const slider = el('input', { type: 'range', min: 0, max: 10, step: 1, value: ask.newWords });
    slider.setAttribute('aria-label', 'New words per lesson');
    slider.oninput = () => { ask.newWords = +slider.value; showN(); keep(); };
    showN();
    const count = (key, label) => {
      const c = el('input', { type: 'number', min: 0, max: 10, step: 1, value: ask[key], inputMode: 'numeric' });
      c.setAttribute('aria-label', label);
      c.oninput = () => { ask[key] = Math.max(0, Math.min(10, Math.round(+c.value) || 0)); keep(); };
      c.onchange = () => { c.value = ask[key]; };
      return c;
    };
    const remark = el('textarea', { className: 'ask-remark', value: ask.remark, rows: 2,
      placeholder: 'optional, e.g. use more past tense, or the passive form' });
    remark.setAttribute('aria-label', 'Remark for Claude');
    remark.oninput = () => { ask.remark = remark.value; keep(); };
    const row = (label, ...kids) => el('label', { className: 'sheet-row' }, el('span', { className: 'sheet-label', textContent: label }), ...kids);
    return el('div', {},
      row('JP → EN', count('jaEn', 'Japanese → English lessons'), el('span', { className: 'sheet-hint', textContent: 'read Japanese, write English' })),
      row('EN → JP', count('enJa', 'English → Japanese lessons'), el('span', { className: 'sheet-hint', textContent: 'read English, write Japanese' })),
      row('New words', el('span', { className: 'nw' }, slider, out)),
      el('p', { className: 'sheet-note', textContent: 'Per lesson, approximate: sentences that make sense come first, the number second.' }),
      el('div', { className: 'sheet-row' }, el('span', { className: 'sheet-label', textContent: 'Remark for Claude' }), remark));
  }

  function openNewLesson() {
    const ask = lessonAsk();
    const copy = { label: sample ? 'Copy request instead' : 'Copy request for Claude', primary: !sample,
      run: async () => {
        if (!lessonModes(ask).length) return sheetMsg('Pick at least one lesson.');
        await copyText(lessonRequestText(ask), 'Request copied — paste it to Claude.'); sheetMsg($('#status').textContent);
      } };
    openSheet({
      title: 'New lessons',
      help: sample
        ? 'Claude writes the lessons from your notes right here (uses your Claude plan; a minute or two each).'
        : 'This page can’t ask Claude itself. Copy the request and paste it to Claude Code; the lessons show up here when they’re done.',
      form: newLessonForm(ask),
      actions: sample
        ? [{ label: 'Write lessons', primary: true, run: b => writeLessons(b, ask) }, { label: 'Stop', run: () => sheetAbort?.abort() }, copy]
        : [copy],
    });
  }

  async function writeLessons(b, ask) {
    const modes = lessonModes(ask);
    if (!modes.length) return sheetMsg('Pick at least one lesson.');
    b.disabled = true;
    sheetAbort = new AbortController();
    const made = [];
    const done = () => made.length ? `${made.length} lesson(s) added. ` : '';
    try {
      for (let k = 1; k <= modes.length; k++) {
        const mode = modes[k - 1];
        const of = modes.length > 1 ? ` (${k} of ${modes.length})` : '';
        sheetMsg(`Thinking…${of}`);
        const l = await sample.json(lessonPrompt(ask, mode, made), {
          modelTier: 'complex', cache: false, signal: sheetAbort.signal,
          onText: ({ text }) => sheetMsg(`Writing${of}… ${text.length} characters`),
        });
        if (l && typeof l === 'object') {
          if (typeof l.id !== 'string' || !ID_RE.test(l.id)) l.id = `${today()}-lesson`;
          while (P.data[l.id] || made.some(m => m.id === l.id)) l.id += '-2';
          if (mode === 'en-ja') l.mode = 'en-ja'; else delete l.mode;
        }
        const errs = lessonErrors(l);
        if (errs.length) {
          $('#sheet-form').hidden = true;
          const ta = $('#sheet-text'); ta.hidden = false; ta.value = JSON.stringify(l, null, 1);
          return sheetMsg(`${done()}This one has problems (fix the text and use Import…):\n• ` + errs.join('\n• '));
        }
        await addLesson(l);
        made.push(l);
      }
      status(made.length > 1 ? `${made.length} new lessons added.` : `New lesson “${made[0].title}” added.`);
      closeSheet();
    } catch (e) {
      if (e.code === 'cancelled') sheetMsg(`${done()}Stopped.`);
      else if (e.code === 'not_granted' || e.code === 'sampling_disabled') sheetMsg(`${done()}Claude isn’t allowed here — use “Copy request instead”.`);
      else if (e.code === 'invalid_json') sheetMsg(`${done()}Claude’s answer wasn’t a lesson. Try again.`);
      else if (e.code === 'rate_limited') sheetMsg(`${done()}Usage limit reached — try later, or copy the request.`);
      else sheetMsg(`${done()}Didn’t work (${e.code || e.message}). Try again.`);
    } finally { b.disabled = false; sheetAbort = null; }
  }

  /* ---------- reset with in-page confirmation ---------- */
  let resetTimer = null;
  function resetConfirm(on) {
    const b = $('#reset');
    clearTimeout(resetTimer);
    b.dataset.confirm = on ? '1' : '';
    b.textContent = on ? 'Click again to clear this lesson' : 'Reset this lesson';
    b.classList.toggle('danger', on);
    if (on) resetTimer = setTimeout(() => resetConfirm(false), 4000);
  }
  async function onReset() {
    if (!$('#reset').dataset.confirm) return resetConfirm(true);
    resetConfirm(false);
    const id = lesson.id;
    for (const [k, p] of Object.entries(againTimers)) if (p.id === id) { clearTimeout(p.timer); delete againTimers[k]; }
    if (db) {
      clearTimeout(save.timer); save.dirty = false;
      await save.chain;
      delete remote[id];
      try { await db.doc(`progress/${id}`).delete(); } catch (e) { status(`Could not reset (${e.code}).`); }
    } else store.remove(stateKey(id));
    openLesson(id);
    updateOption(id);
  }

  /* ---------- zoom ---------- */
  function setZoom(z) {
    z = Math.max(75, Math.min(400, Math.round(z / 5) * 5));
    prefs.zoom = z; savePrefs();
    document.documentElement.style.setProperty('--zoom', z / 100);
    $('#zoom').value = z;
    $('#zoom-value').textContent = z + '%';
    document.querySelectorAll('.answer').forEach(fit);
  }

  /* ---------- wiring ---------- */
  $('#zoom').oninput = e => setZoom(+e.target.value);
  $('#zoom-in').onclick = () => setZoom(prefs.zoom + 10);
  $('#zoom-out').onclick = () => setZoom(prefs.zoom - 10);
  $('#panel-close').onclick = closePanel;
  $('#panel-mark').onclick = () => active && toggleUnknown(keyOf(active.token));
  $('#copy').onclick = () => lesson && copyText(reviewText(), 'Copied — paste it into the Claude chat.');
  $('#reset').onclick = () => lesson && onReset();
  $('#import').onclick = openImport;
  $('#sync-settings').onclick = () => window.GHDB ? openSync() : status('Sync needs gh-db.js.');
  $('#sync').onclick = () => { if (!window.claude?.use && window.GHDB) openSync(); };
  // Offline app (installable) where the page is served over https by itself, e.g. GitHub Pages.
  if ('serviceWorker' in navigator && location.protocol === 'https:' && !window.claude?.use && P.github) {
    navigator.serviceWorker.register('sw.js').catch(() => {});
  }
  $('#export').onclick = exportBackup;
  $('#new-lesson').onclick = openNewLesson;
  const markBtn = $('#mark-mode');
  function setMarkMode(on) { markMode = on; markBtn.setAttribute('aria-pressed', String(on)); if (on && phraseMode) setPhraseMode(false); }
  $('#phrase-mode').onclick = () => setPhraseMode(!phraseMode);
  markBtn.onclick = () => setMarkMode(!markMode);
  const newBtn = $('#show-new');
  const setShowNew = on => { prefs.showNew = on; savePrefs(); newBtn.setAttribute('aria-pressed', String(on)); document.body.classList.toggle('show-new', on); };
  newBtn.onclick = () => setShowNew(!prefs.showNew);
  // Small screens: the menu (text size, modes, new lessons) folds into ☰.
  const menuBtn = $('#menu-btn');
  const setMenu = open => { document.body.classList.toggle('menu-open', open); menuBtn.setAttribute('aria-expanded', String(open)); };
  menuBtn.onclick = e => { e.stopPropagation(); setMenu(!document.body.classList.contains('menu-open')); };
  $('#menu').addEventListener('click', e => { if (e.target.closest('button') && !e.target.closest('.zoom')) setMenu(false); });
  document.addEventListener('click', e => { if (!e.target.closest('#menu, #menu-btn')) setMenu(false); });

  // Phones: the header slides away once you scroll down; ↑ brings you (and it) back to the top.
  const phone = matchMedia('(max-width: 720px)');
  const toTop = $('#to-top');
  let barHidden = false;
  const onScroll = () => {
    const hide = phone.matches && window.scrollY > $('.bar').offsetHeight + 40;
    if (hide === barHidden) return;
    barHidden = hide;
    document.body.classList.toggle('bar-hidden', hide);
    toTop.hidden = !hide;
    if (hide) setMenu(false);
  };
  window.addEventListener('scroll', onScroll, { passive: true });
  phone.addEventListener('change', onScroll);
  toTop.onclick = () => window.scrollTo({ top: 0, behavior: 'smooth' });

  // Chrome/Edge on Windows flip a text box to right-to-left on Ctrl + right Shift — the same keys
  // many people use to switch keyboard layout. Every box here is for left-to-right text, so undo it.
  const keepLtr = e => {
    const t = e.target;
    if (t && /^(TEXTAREA|INPUT)$/.test(t.tagName) && (t.dir === 'rtl' || t.style.direction === 'rtl')) {
      t.dir = 'ltr'; t.style.direction = '';
    }
  };
  document.addEventListener('keyup', keepLtr, true);
  document.addEventListener('input', keepLtr, true);
  document.addEventListener('focusin', keepLtr, true);

  document.addEventListener('keydown', e => {
    // Esc closes the dialog or the word bar from anywhere, even while typing.
    if (e.key === 'Escape' && tipFor) { e.preventDefault(); hideTip(); return; }
    if (e.key === 'Escape' && document.body.classList.contains('menu-open')) { e.preventDefault(); setMenu(false); return; }
    if (e.key === 'Escape' && phrasePick) { e.preventDefault(); endPhrasePick(); status('Phrase start cancelled.'); return; }
    if (e.key === 'Escape' && !$('#sheet').hidden) { e.preventDefault(); closeSheet(); return; }
    if (e.key === 'Escape' && !$('#panel').hidden) { e.preventDefault(); closePanel(); return; }
    if (!$('#sheet').hidden) return;
    if (e.target.matches('textarea, input, select') || e.ctrlKey || e.metaKey || e.altKey) return;
    if (e.key === '+' || e.key === '=') setZoom(prefs.zoom + 10);
    else if (e.key === '-') setZoom(prefs.zoom - 10);
    else if (e.key === '0') setZoom(100);
    else if (e.key === 'm' || e.key === 'M') setMarkMode(!markMode);
    else if (e.key === 'p' || e.key === 'P') setPhraseMode(!phraseMode);
    else if ((e.key === 'u' || e.key === 'U') && active) toggleUnknown(keyOf(active.token));
    else return;
    e.preventDefault();
  });

  setZoom(prefs.zoom);
  setShowNew(prefs.showNew);
  init();
})();

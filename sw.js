// Offline app shell for the public page (GitHub Pages). Lessons and progress are not here:
// gh-db.js keeps them in localStorage. Shell files come from the network first (revalidated,
// so the page, script and style are always the same version); the cache is only for offline
// or a very slow connection.
const CACHE = 'jp-practice-shell-595ac12dbc';
const SHELL = ['./', 'index.html', 'app.js', 'gh-db.js', 'style.css', 'manifest.webmanifest',
  'icons/icon-192.png', 'icons/icon-512.png', 'icons/icon-180.png'];
const SLOW_MS = 4000;

self.addEventListener('install', e => {
  e.waitUntil(caches.open(CACHE)
    .then(c => c.addAll(SHELL.map(u => new Request(u, { cache: 'reload' }))))
    .then(() => self.skipWaiting()));
});
self.addEventListener('activate', e => {
  e.waitUntil(caches.keys().then(keys => Promise.all(keys.filter(k => k !== CACHE).map(k => caches.delete(k))))
    .then(() => self.clients.claim()));
});
self.addEventListener('fetch', e => {
  const url = new URL(e.request.url);
  if (e.request.method !== 'GET' || url.origin !== location.origin) return;   // GitHub API: always network
  e.respondWith(caches.open(CACHE).then(cache => {
    const fresh = fetch(e.request, { cache: 'no-cache' }).then(r => {
      if (r.ok) cache.put(e.request, r.clone());
      return r;
    });
    e.waitUntil(fresh.catch(() => {}));
    const cached = () => cache.match(e.request, { ignoreSearch: true })
      .then(hit => hit || (e.request.mode === 'navigate' ? cache.match('index.html') : undefined));
    const slow = new Promise(res => setTimeout(res, SLOW_MS)).then(cached);
    return Promise.race([fresh.catch(cached), slow.then(hit => hit || fresh)])
      .then(r => r || fresh);
  }));
});

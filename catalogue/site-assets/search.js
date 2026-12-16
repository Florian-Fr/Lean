/* Catalogue of Topological Bounds: the search box of the landing page (search.json). */
(function () {
  'use strict';
  var index = null, loading = null;

  function load() {
    if (index) return Promise.resolve(index);
    if (!loading) {
      loading = fetch((window.TopBounds ? window.TopBounds.root : '') + 'search.json')
        .then(function (r) { if (!r.ok) throw new Error(r.status); return r.json(); })
        .then(function (d) { index = d; return d; })
        .catch(function () { index = []; return index; });
    }
    return loading;
  }

  var KIND = { entry: 'Entry', space: 'Space', invariant: 'Invariant', relation: 'Relation' };

  function search(q) {
    var words = q.toLowerCase().split(/\s+/).filter(Boolean);
    if (!words.length) return [];
    var hits = [];
    index.forEach(function (it) {
      var hay = it.text || '';
      if (!words.every(function (w) { return hay.indexOf(w) >= 0; })) return;
      var title = (it.title + ' ' + (it.label || '')).toLowerCase();
      var score = words.reduce(function (s, w) { return s + (title.indexOf(w) >= 0 ? 2 : 0); }, 0);
      if (it.kind === 'entry') score += 1;
      hits.push({ it: it, score: score });
    });
    hits.sort(function (a, b) { return b.score - a.score; });
    return hits.slice(0, 8).map(function (h) { return h.it; });
  }

  document.addEventListener('topbounds:ready', function () {
    var input = document.getElementById('site-search');
    var list = document.getElementById('search-results');
    if (!input || !list) return;
    var TB = window.TopBounds, active = -1, items = [];

    function close() {
      list.hidden = true;
      input.setAttribute('aria-expanded', 'false');
      input.removeAttribute('aria-activedescendant');
      active = -1;
    }
    function mark() {
      Array.prototype.forEach.call(list.children, function (li, i) {
        li.setAttribute('aria-selected', i === active ? 'true' : 'false');
      });
      if (active >= 0) input.setAttribute('aria-activedescendant', 'sr-' + active);
    }
    function render() {
      var q = input.value.trim();
      if (!q) { close(); return; }
      items = search(q);
      if (!items.length) {
        list.innerHTML = '<li class="sr-empty">No match. Press Enter to search the entries.</li>';
      } else {
        list.innerHTML = items.map(function (it, i) {
          var label = it.kind === 'entry' ? '<code>' + TB.escapeHtml(it.label) + '</code>'
            : it.kind === 'relation' ? TB.escapeHtml(it.label)
            : (it.label ? '\\(' + TB.escapeHtml(it.label) + '\\)' : '');
          return '<li role="option" id="sr-' + i + '" aria-selected="false"><a href="' +
            TB.root + TB.escapeHtml(it.url) + '"><span class="sr-kind">' + KIND[it.kind] +
            '</span><span class="sr-title">' + TB.prose(it.title) + '</span>' +
            (label ? '<span class="sr-label">' + label + '</span>' : '') + '</a></li>';
        }).join('');
        TB.renderMath(list);
      }
      active = -1;
      list.hidden = false;
      input.setAttribute('aria-expanded', 'true');
    }
    input.addEventListener('focus', function () { load(); });
    input.addEventListener('input', function () { load().then(render); });
    input.addEventListener('keydown', function (ev) {
      if (list.hidden) return;
      if (ev.key === 'ArrowDown' || ev.key === 'ArrowUp') {
        if (!items.length) return;
        active = (active + (ev.key === 'ArrowDown' ? 1 : -1) + items.length + 1) % (items.length + 1);
        if (active === items.length) active = -1;
        mark();
        ev.preventDefault();
      } else if (ev.key === 'Enter' && active >= 0) {
        window.location.href = TB.root + items[active].url;
        ev.preventDefault();
      } else if (ev.key === 'Escape') {
        close();
      }
    });
    document.addEventListener('click', function (ev) {
      if (!ev.target.closest('.search')) close();
    });
  });
})();

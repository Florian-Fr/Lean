/* Catalogue of Topological Bounds: formulas, copy buttons, tabs and the filters of the entries.
   No dependencies besides the bundled KaTeX. */
(function () {
  'use strict';
  var root = document.body ? (document.body.getAttribute('data-root') || '') : '';

  var DELIMITERS = [
    { left: '$$', right: '$$', display: true },
    { left: '\\[', right: '\\]', display: true },
    { left: '$', right: '$', display: false },
    { left: '\\(', right: '\\)', display: false }
  ];

  function renderMath(el) {
    if (!el || typeof window.renderMathInElement !== 'function') return;
    window.renderMathInElement(el, {
      delimiters: DELIMITERS,
      throwOnError: false,
      strict: 'ignore',
      ignoredClasses: ['nomath']
    });
  }

  function escapeHtml(s) {
    return String(s == null ? '' : s).replace(/[&<>"']/g, function (c) {
      return { '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;', "'": '&#39;' }[c];
    });
  }

  /* Prose of the data: escaped, `code`, formulas left for KaTeX. */
  function prose(s) {
    return escapeHtml(s).replace(/`([^`]+)`/g, '<code>$1</code>');
  }

  var toastTimer = null;
  function toast(msg) {
    var t = document.querySelector('.toast');
    if (!t) return;
    t.textContent = msg;
    t.classList.add('show');
    clearTimeout(toastTimer);
    toastTimer = setTimeout(function () { t.classList.remove('show'); }, 1600);
  }

  function copyText(text) {
    if (navigator.clipboard && window.isSecureContext) {
      return navigator.clipboard.writeText(text);
    }
    return new Promise(function (resolve, reject) {
      var ta = document.createElement('textarea');
      ta.value = text;
      ta.setAttribute('readonly', '');
      ta.style.position = 'fixed';
      ta.style.opacity = '0';
      document.body.appendChild(ta);
      ta.select();
      try { document.execCommand('copy') ? resolve() : reject(new Error('copy failed')); }
      catch (e) { reject(e); }
      document.body.removeChild(ta);
    });
  }

  function initCopy() {
    document.addEventListener('click', function (ev) {
      var btn = ev.target.closest('button.copy');
      if (!btn) return;
      var sel = btn.getAttribute('data-copy');
      var src = sel && sel.charAt(0) === '#' ? document.querySelector(sel) : null;
      var text = src ? src.textContent : sel;
      copyText(text).then(function () {
        var label = btn.querySelector('span');
        var old = label ? label.textContent : '';
        btn.classList.add('copied');
        if (label) label.textContent = 'Copied';
        toast('Copied to the clipboard');
        setTimeout(function () {
          btn.classList.remove('copied');
          if (label) label.textContent = old;
        }, 1600);
      }, function () { toast('Could not copy; select the text instead'); });
    });
  }

  function initTabs() {
    document.querySelectorAll('[role="tablist"]').forEach(function (list) {
      var tabs = Array.prototype.slice.call(list.querySelectorAll('[role="tab"]'));
      function select(tab) {
        tabs.forEach(function (t) {
          var on = t === tab;
          t.setAttribute('aria-selected', on ? 'true' : 'false');
          t.tabIndex = on ? 0 : -1;
          var panel = document.getElementById(t.getAttribute('aria-controls'));
          if (panel) panel.hidden = !on;
        });
      }
      tabs.forEach(function (t, i) {
        t.tabIndex = t.getAttribute('aria-selected') === 'true' ? 0 : -1;
        t.addEventListener('click', function () { select(t); });
        t.addEventListener('keydown', function (ev) {
          var k = ev.key === 'ArrowRight' ? 1 : ev.key === 'ArrowLeft' ? -1 : 0;
          if (!k) return;
          var next = tabs[(i + k + tabs.length) % tabs.length];
          select(next);
          next.focus();
          ev.preventDefault();
        });
      });
    });
  }

  /* The entries: search and filters, kept in the address. */
  function initFilters() {
    var form = document.getElementById('filters');
    if (!form) return;
    var q = form.querySelector('#q');
    var selects = Array.prototype.slice.call(form.querySelectorAll('select'));
    var cards = Array.prototype.slice.call(document.querySelectorAll('#entries .entry-card'));
    var count = document.getElementById('count');
    var empty = document.getElementById('empty');
    var params = new URLSearchParams(window.location.search);
    if (params.get('q')) q.value = params.get('q');
    selects.forEach(function (s) { if (params.get(s.name)) s.value = params.get(s.name); });

    function apply() {
      var words = q.value.toLowerCase().split(/\s+/).filter(Boolean);
      var shown = 0;
      cards.forEach(function (c) {
        var hay = c.getAttribute('data-search') || '';
        var ok = words.every(function (w) { return hay.indexOf(w) >= 0; });
        selects.forEach(function (s) {
          if (s.value && (c.getAttribute('data-' + s.name) || '').split(' ').indexOf(s.value) < 0) ok = false;
        });
        c.hidden = !ok;
        if (ok) shown++;
      });
      count.textContent = shown === cards.length ? cards.length + ' entries'
        : shown + ' of ' + cards.length + ' entries';
      empty.hidden = shown > 0;
      var p = new URLSearchParams();
      if (q.value) p.set('q', q.value);
      selects.forEach(function (s) { if (s.value) p.set(s.name, s.value); });
      var qs = p.toString();
      history.replaceState(null, '', window.location.pathname + (qs ? '?' + qs : ''));
    }
    form.addEventListener('input', apply);
    form.addEventListener('change', apply);
    form.addEventListener('reset', function () { setTimeout(apply, 0); });
    apply();
  }

  function initShortcuts() {
    document.addEventListener('keydown', function (ev) {
      if (ev.key !== '/' || ev.ctrlKey || ev.metaKey || ev.altKey) return;
      var t = ev.target;
      if (t && (t.isContentEditable || /^(INPUT|TEXTAREA|SELECT)$/.test(t.tagName))) return;
      var input = document.getElementById('site-search') || document.getElementById('q');
      if (input) { ev.preventDefault(); input.focus(); input.select(); }
    });
  }

  window.TopBounds = { renderMath: renderMath, escapeHtml: escapeHtml, prose: prose, root: root,
    toast: toast, copyText: copyText };

  document.addEventListener('DOMContentLoaded', function () {
    renderMath(document.body);
    initCopy();
    initTabs();
    initFilters();
    initShortcuts();
    document.dispatchEvent(new CustomEvent('topbounds:ready'));
  });
})();

// Aggregate public page counts. No external script, storage, session identifier,
// referrer, query string, fragment, or credentials. Do not count local previews.
(() => {
  if (location.protocol !== "https:" || location.hostname !== "topcomb.org") return;
  if (navigator.globalPrivacyControl === true ||
      [navigator.doNotTrack, window.doNotTrack, navigator.msDoNotTrack].some(v => v === "1" || v === "yes")) return;
  const path = location.pathname.replace(/\/index\.html$/, "/");
  // The endpoint accepts GET requests without running GoatCounter's standard script.
  void fetch("https://topcomb.goatcounter.com/count?p=" + encodeURIComponent(path), {
    mode: "no-cors", credentials: "omit", referrerPolicy: "no-referrer",
    cache: "no-store", keepalive: true
  }).catch(() => {});
})();

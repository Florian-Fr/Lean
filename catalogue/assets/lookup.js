/* Catalogue of Topological Bounds: look up every bound known for a space, from catalogue.json:
   the entries about the space, and the bounds derived from them through the relations. Bounds
   that are explicit formulas in the parameters are evaluated for the values entered. */
(function () {
  'use strict';
  var REL = { eq: '=', le: '\\le', ge: '\\ge' };
  var KIND_ORDER = { eq: 0, ge: 1, le: 2 };

  /* ---- evaluation of simple TeX formulas ------------------------------------------------ */
  function tokenize(tex) {
    var toks = [], i = 0, m;
    while (i < tex.length) {
      var s = tex.slice(i);
      if ((m = /^(\s+|\\[,;! ]|\\left|\\right|\\bigl|\\bigr)/.exec(s))) { i += m[0].length; continue; }
      if ((m = /^\d+(\.\d+)?/.exec(s))) { toks.push({ t: 'num', v: parseFloat(m[0]) }); i += m[0].length; continue; }
      if ((m = /^\\(lfloor|rfloor|lceil|rceil|cdot|times|pi)\b/.exec(s))) {
        var name = m[1];
        toks.push(name === 'cdot' || name === 'times' ? { t: 'op', v: '*' }
          : name === 'pi' ? { t: 'num', v: Math.PI } : { t: name });
        i += m[0].length; continue;
      }
      if (s[0] === '\\') return null;
      if (/[A-Za-z]/.test(s[0])) {
        if (s[1] === '_') return null;
        toks.push({ t: 'var', v: s[0] }); i++; continue;
      }
      if ('+-*/^'.indexOf(s[0]) >= 0) { toks.push({ t: 'op', v: s[0] }); i++; continue; }
      if ('({'.indexOf(s[0]) >= 0) { toks.push({ t: '(' }); i++; continue; }
      if (')}'.indexOf(s[0]) >= 0) { toks.push({ t: ')' }); i++; continue; }
      if (s[0] === '−') { toks.push({ t: 'op', v: '-' }); i++; continue; }
      return null;
    }
    return toks;
  }

  function evaluate(tex, vars) {
    var toks = tokenize(tex);
    if (!toks || !toks.length) return null;
    var p = 0, missing = false;
    function peek() { return toks[p]; }
    function startsAtom(t) { return t && (t.t === 'num' || t.t === 'var' || t.t === '(' || t.t === 'lfloor' || t.t === 'lceil'); }
    function atom() {
      var t = toks[p++];
      if (!t) throw 0;
      if (t.t === 'num') return t.v;
      if (t.t === 'var') {
        if (!(t.v in vars)) { missing = true; return 0; }
        return vars[t.v];
      }
      if (t.t === '(') { var v = expr(); if (!toks[p] || toks[p].t !== ')') throw 0; p++; return v; }
      if (t.t === 'lfloor' || t.t === 'lceil') {
        var w = expr(), close = t.t === 'lfloor' ? 'rfloor' : 'rceil';
        if (!toks[p] || toks[p].t !== close) throw 0;
        p++;
        return t.t === 'lfloor' ? Math.floor(w + 1e-9) : Math.ceil(w - 1e-9);
      }
      throw 0;
    }
    function power() {
      var b = atom();
      if (peek() && peek().t === 'op' && peek().v === '^') { p++; return Math.pow(b, factor()); }
      return b;
    }
    function factor() {
      if (peek() && peek().t === 'op' && peek().v === '-') { p++; return -factor(); }
      return power();
    }
    function term() {
      var v = factor();
      for (;;) {
        var t = peek();
        if (t && t.t === 'op' && (t.v === '*' || t.v === '/')) { p++; var r = factor(); v = t.v === '*' ? v * r : v / r; }
        else if (startsAtom(t)) { v *= factor(); }
        else return v;
      }
    }
    function expr() {
      var v = term();
      for (;;) {
        var t = peek();
        if (t && t.t === 'op' && (t.v === '+' || t.v === '-')) { p++; var r = term(); v = t.v === '+' ? v + r : v - r; }
        else return v;
      }
    }
    try {
      var v = expr();
      if (p !== toks.length || missing || !isFinite(v)) return null;
      return Math.abs(v - Math.round(v)) < 1e-9 ? String(Math.round(v)) : v.toFixed(4).replace(/0+$/, '');
    } catch (e) { return null; }
  }

  /* ---- helpers ----------------------------------------------------------------------------- */
  function anchor(s) { return s.replace(/[^A-Za-z0-9_.-]+/g, '-').replace(/^-+|-+$/g, ''); }

  function invOnSpace(sym, spaceTex) {
    if (!spaceTex) return sym;
    var m = /^(.*\S)\s+X$/.exec(sym);
    if (m) {
      var arg = /\s(\\times|\\cdots|\+|\\setminus)\s/.test(spaceTex) ? '\\left(' + spaceTex + '\\right)' : spaceTex;
      return m[1] + ' ' + arg;
    }
    return sym.replace(/(^|[^\\A-Za-z])X(?![A-Za-z])/, function (_, a) { return a + spaceTex; });
  }

  function numericParams(params) {
    var out = {};
    Object.keys(params || {}).forEach(function (k) {
      var d = params[k] || '';
      if (/^\s*(integer|real)\b/.test(d) && /^[A-Za-z]$/.test(k)) out[k] = d;
    });
    return out;
  }

  document.addEventListener('topbounds:ready', function () {
    var TB = window.TopBounds;
    var famSel = document.getElementById('lk-family');
    var spaceSel = document.getElementById('lk-space');
    var paramBox = document.getElementById('lk-params');
    var paramFields = document.getElementById('lk-param-fields');
    var result = document.getElementById('lk-result');
    if (!famSel) return;
    var esc = TB.escapeHtml, prose = TB.prose, root = TB.root;
    var cat = null;

    fetch(root + 'catalogue.json').then(function (r) {
      if (!r.ok) throw new Error(r.status);
      return r.json();
    }).then(function (d) { cat = d; init(); }).catch(function () {
      result.innerHTML = '<p>The catalogue could not be loaded. The look-up reads ' +
        '<a href="catalogue.json">catalogue.json</a>, which browsers do not let a page opened ' +
        'from a file read: serve the site over HTTP, or use the <a href="families.html">pages of ' +
        'the space families</a>.</p>';
    });

    function entriesFor(sid) {
      return cat.entries.filter(function (e) { return e.space === sid || e.target === sid; });
    }

    function init() {
      var params = new URLSearchParams(window.location.search);
      var sid = params.get('space');
      if (!sid || !cat.spaces[sid]) sid = 'sphere' in cat.spaces ? 'sphere' : Object.keys(cat.spaces)[0];
      famSel.innerHTML = Object.keys(cat.families).map(function (f) {
        var n = Object.keys(cat.spaces).filter(function (s) { return cat.spaces[s].family === f; }).length;
        return '<option value="' + esc(f) + '">' + esc(cat.families[f]) + ' (' + n + ')</option>';
      }).join('');
      famSel.value = cat.spaces[sid].family;
      fillSpaces(sid);
      spaceSel.value = sid;
      buildParams(params);
      show();
      famSel.addEventListener('change', function () { fillSpaces(null); buildParams(null); show(); });
      spaceSel.addEventListener('change', function () { buildParams(null); show(); });
      paramFields.addEventListener('input', show);
    }

    function fillSpaces(selected) {
      var f = famSel.value;
      var ids = Object.keys(cat.spaces).filter(function (s) { return cat.spaces[s].family === f; })
        .sort(function (a, b) { return entriesFor(b).length - entriesFor(a).length || a.localeCompare(b); });
      spaceSel.innerHTML = ids.map(function (s) {
        var n = entriesFor(s).length;
        return '<option value="' + esc(s) + '">' + esc(cat.spaces[s].name) +
          (n ? ' (' + n + (n === 1 ? ' entry' : ' entries') + ')' : '') + '</option>';
      }).join('');
      if (selected) spaceSel.value = selected;
    }

    function buildParams(urlParams) {
      var sid = spaceSel.value, sp = cat.spaces[sid];
      var all = numericParams(sp.parameters);
      entriesFor(sid).forEach(function (e) {
        var p = numericParams(e.parameters);
        Object.keys(p).forEach(function (k) { if (!(k in all)) all[k] = p[k]; });
      });
      var keys = Object.keys(all);
      paramBox.hidden = !keys.length;
      paramFields.innerHTML = keys.map(function (k) {
        var v = urlParams && urlParams.get(k) !== null ? urlParams.get(k) : '';
        return '<div class="param-field"><label for="lk-p-' + esc(k) + '">\\(' + esc(k) +
          '\\)</label><input type="number" step="any" id="lk-p-' + esc(k) + '" data-var="' +
          esc(k) + '" value="' + esc(v) + '"><span class="hint">' + prose(all[k]) + '</span></div>';
      }).join('');
      TB.renderMath(paramFields);
    }

    function values() {
      var v = {};
      paramFields.querySelectorAll('input[data-var]').forEach(function (inp) {
        if (inp.value !== '' && isFinite(parseFloat(inp.value))) v[inp.getAttribute('data-var')] = parseFloat(inp.value);
      });
      return v;
    }

    function leanLinks(e) {
      var x = (e.lean || [])[0];
      var out = '<a href="entries/' + esc(e.label) + '.html"><code>' + esc(e.label) + '</code></a>';
      if (x) {
        out += '<a href="entries/' + esc(e.label) + '.html#lean-' + esc(anchor(x.decl)) +
          '" title="' + esc(x.decl) + '">Lean</a>';
        if (x.url) out += '<a class="ext" href="' + esc(x.url) + '">source</a>';
      }
      return '<span class="lk-links">' + out + '</span>';
    }

    function boundItem(tex, rel, rhs, vals, links, extra) {
      var val = evaluate(rhs, vals);
      return '<div class="lk-bound">\\(' + esc(tex) + '\\)' +
        (val !== null ? '<span class="lk-value" title="for the values entered">' +
          (rel === 'eq' ? '=' : rel === 'ge' ? '≥' : '≤') + ' ' + esc(val) + '</span>' : '') +
        links + (extra || '') + '</div>';
    }

    function show() {
      var sid = spaceSel.value, sp = cat.spaces[sid], vals = values();
      var q = new URLSearchParams();
      q.set('space', sid);
      Object.keys(vals).forEach(function (k) { q.set(k, vals[k]); });
      history.replaceState(null, '', window.location.pathname + '?' + q.toString());

      var ents = entriesFor(sid);
      var rows = {}, maps = [];
      ents.forEach(function (e) {
        if (REL[e.relation] && e.space === sid) {
          (e.bounds || []).forEach(function (b) {
            var sym = invOnSpace((cat.invariants[b.invariant] || {}).symbol_tex || b.invariant, sp.symbol_tex || '');
            (rows[b.invariant] = rows[b.invariant] || { direct: [], derived: [] }).direct.push({
              order: KIND_ORDER[b.relation], status: e.status,
              html: boundItem(sym + ' ' + REL[b.relation] + ' ' + b.bound, b.relation, b.bound, vals, leanLinks(e))
            });
          });
          (e.derived || []).forEach(function (d) {
            if (ents.some(function (f) {
              return f.space === sid && (f.bounds || []).some(function (b) {
                return b.invariant === d.invariant && b.bound === d.bound &&
                  (b.relation === 'eq' || b.relation === d.relation);
              });
            })) return;
            var sym = invOnSpace((cat.invariants[d.invariant] || {}).symbol_tex || d.invariant, sp.symbol_tex || '');
            var via = d.via.map(function (r) {
              return '<a class="chip chip-rel" href="relations/' + esc(r) + '.html" title="' +
                esc((cat.relations[r] || {}).name || '') + '">' + esc(r) + '</a>';
            }).join(' ');
            (rows[d.invariant] = rows[d.invariant] || { direct: [], derived: [] }).derived.push({
              order: KIND_ORDER[d.relation],
              html: boundItem(sym + ' ' + REL[d.relation] + ' ' + d.bound, d.relation, d.bound, vals,
                '<span class="lk-links">from <a href="entries/' + esc(e.label) + '.html"><code>' +
                esc(e.label) + '</code></a> by ' + via + '</span>')
            });
          });
        } else {
          maps.push(e);
        }
      });

      var html = '<div class="lk-space-head"><div><p class="eyebrow">' + esc(cat.families[sp.family]) +
        '</p><h2>' + prose(sp.name.charAt(0).toUpperCase() + sp.name.slice(1)) + '</h2></div>' +
        (sp.symbol_tex ? '<div class="lk-space-sym">\\[' + esc(sp.symbol_tex) + '\\]</div>' : '') + '</div>' +
        '<p>' + prose(sp.definition) + '</p>' +
        '<p class="muted small"><a href="families/' + esc(sp.family) + '.html#' + esc(sid) +
        '">The space in its family →</a></p>';

      var invIds = Object.keys(rows).sort(function (a, b) {
        var order = ['conn', 'coind', 'ht', 'ind', 'genus', 'chromatic'];
        var ia = order.indexOf(a), ib = order.indexOf(b);
        return (ia < 0 ? 99 : ia) - (ib < 0 ? 99 : ib) || a.localeCompare(b);
      });
      if (invIds.length) {
        html += '<h3 class="h-small">Bounds by invariant</h3><div class="table-wrap"><table class="table lk-table">' +
          '<thead><tr><th scope="col">Invariant</th><th scope="col">Stated in an entry</th>' +
          '<th scope="col">Derived by the relations</th></tr></thead><tbody>' +
          invIds.map(function (inv) {
            var r = rows[inv], I = cat.invariants[inv] || {};
            function cell(list) {
              if (!list.length) return '<span class="lk-none">—</span>';
              return '<div class="lk-bounds">' + list.sort(function (a, b) { return a.order - b.order; })
                .map(function (x) { return x.html; }).join('') + '</div>';
            }
            return '<tr><th scope="row"><a href="invariants/' + esc(inv) + '.html">' + prose(I.name || inv) +
              '</a></th><td>' + cell(r.direct) + '</td><td>' + cell(r.derived) + '</td></tr>';
          }).join('') + '</tbody></table></div>';
      }
      if (maps.length) {
        html += '<h3 class="h-small">Maps, zeros and coincidences</h3><ul class="lk-maps">' +
          maps.map(function (e) {
            return '<li><div class="card-top"><a href="entries/' + esc(e.label) + '.html">' +
              prose(e.title) + '</a><span class="badge badge-sm badge-' + esc(e.status) +
              '"><span class="dot" aria-hidden="true"></span>' + esc(e.status) + '</span></div>' +
              '\\[' + esc(e.bound_display || '') + '\\]' + leanLinks(e) +
              (e.target === sid && e.space !== sid ? ' <span class="muted small">(as the target)</span>' : '') +
              '</li>';
          }).join('') + '</ul>';
      }
      if (!invIds.length && !maps.length) {
        var withEntries = Object.keys(cat.spaces).filter(function (s) { return entriesFor(s).length; }).length;
        html += '<div class="card"><p><strong>No entry for this space yet.</strong> ' + withEntries +
          ' of the ' + Object.keys(cat.spaces).length + ' spaces of the catalogue have entries; ' +
          'the spaces with entries are listed first in each family.</p><p class="muted small">' +
          'Contributions are welcome: a literature entry needs a YAML file and a source.</p></div>';
      }
      result.innerHTML = html;
      TB.renderMath(result);
    }
  });
})();

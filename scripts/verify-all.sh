#!/usr/bin/env bash
# Verify the whole repository: the library lib/, every paper package under papers/ and every book
# package under books/, and the example projects under examples/ (built only). Each step
# builds its package, checks the axioms of its results (Audit.lean, lib/Audit/*.lean for the
# library, with warnings as errors) and replays its own modules through Lean's kernel.
# LEANCHECKER may name another command for the replay of one module, called as `leanchecker -v MODULE`
# inside `lake env`; without it every module is replayed with `leanchecker`.
set -euo pipefail
root="$(cd "$(dirname "$0")/.." && pwd)"
# `leanchecker A` replays every module whose name has `A` as a prefix, so a module `A` next to a
# directory `A/` of modules `A.B` makes the replay of `A` replay `A.B` too (leanchecker crashed on
# `TopComb.BorsukUlam` this way). Check the library and every package before any replay. The
# modules are the files below each package directory (its root modules, which only import, are
# skipped by the replay and here). Vendored code is not checked: it keeps the upstream names, and
# `lib/scripts/replay-modules.sh` replays such a module `A` alone.
modules() {  # the modules of the package directory $1, one per line
  (cd "$1" && find . -mindepth 2 -name "*.lean" -not -path "./.lake/*" -not -path "./Vendor/*" |
    sed -e "s|^\./||" -e "s/\.lean$//" -e "s|/|.|g")
}
collisions=$(
  for p in "$root"/lib/ "$root"/papers/*/ "$root"/books/*/ "$root"/catalogue/; do
    if [[ -d "$p" ]]; then
      modules "$p" | awk -v pkg="${p#"$root"/}" '{ m[$0] = 1; n[NR] = $0 }
        END { for (i = 1; i <= NR; i++) { s = n[i]
          while ((j = match(s, /\.[^.]*$/)) > 0) {
            s = substr(s, 1, j - 1); if (s in m) print "  " pkg ": " s " and " n[i] } } }'
    fi
  done)
if [[ -n "$collisions" ]]; then
  echo "Module name collision: a module is a name prefix of another module, so leanchecker" >&2
  echo "would replay both; rename the longer modules (e.g. A.B to AB):" >&2
  echo "$collisions" >&2
  exit 1
fi
"$root/lib/scripts/verify.sh"
shopt -s nullglob
for p in "$root"/papers/*/ "$root"/books/*/ "$root"/examples/*/; do
  "$p/scripts/verify.sh"
done
echo "All verifications passed."

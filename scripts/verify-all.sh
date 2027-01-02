#!/usr/bin/env bash
# Verify the whole repository: the library lib/, every package under papers/, books/ and
# new-results/, and the example projects under examples/ (built only). Each step
# builds its package, checks the axioms of its results (Audit.lean, lib/Audit/*.lean for the
# library, with warnings as errors) and replays its own modules through Lean's kernel.
# LEANCHECKER may name another command for the replay of one module, called as `leanchecker -v MODULE`
# inside `lake env`; without it every module is replayed with `leanchecker`.
# With KEEP_GOING=1 a failure does not stop the run: the other packages are checked too, and the
# script ends with the list of those that failed and exit code 1.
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
  for p in "$root"/lib/ "$root"/papers/*/ "$root"/books/*/ "$root"/new-results/*/ \
    "$root"/catalogue/; do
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
failed=()
verify() {
  if [[ -z "${KEEP_GOING:-}" ]]; then
    "$1/scripts/verify.sh"
  elif ! "$1/scripts/verify.sh"; then
    echo "FAILED: ${1#"$root"/}"
    failed+=("${1#"$root"/}")
  fi
}
verify "$root/lib"
shopt -s nullglob
if [[ -n "${PACKAGE_VERIFIER:-}" ]]; then
  package_dirs=()
  for p in "$root"/papers/*/ "$root"/books/*/ "$root"/new-results/*/ "$root"/examples/*/; do
    package_dirs+=("${p%/}")
  done
  if [[ -z "${KEEP_GOING:-}" ]]; then
    "$PACKAGE_VERIFIER" "${package_dirs[@]}"
  elif ! "$PACKAGE_VERIFIER" "${package_dirs[@]}"; then
    failed+=(packages)
  fi
else
  for p in "$root"/papers/*/ "$root"/books/*/ "$root"/new-results/*/ "$root"/examples/*/; do
    verify "${p%/}"
  done
fi
if [[ ${#failed[@]} -gt 0 ]]; then
  echo "Failed verifications: ${failed[*]}"
  exit 1
fi
echo "All verifications passed."

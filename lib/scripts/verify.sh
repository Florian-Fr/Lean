#!/usr/bin/env bash
# Build the library, check the axioms of its main results, and replay all library modules
# (including the vendored libraries) through Lean's kernel.
set -euo pipefail
cd "$(dirname "$0")/.."
unset LEAN_PATH
export LAKE_CONFIG="$PWD/../scripts/lake-cache.toml"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
echo "Toolchain"
lake env lean --version
targets=(TopComb)
for vendor in PaperLib Cslib CslibFrontier TopCombDG DifferentialGeometry; do
  if [[ -d "Vendor/$vendor" ]]; then
    targets+=("$vendor")
  fi
done
lake build "${targets[@]}"
echo "Declarations and transitive axioms"
# One audit file per area; each imports only the modules it checks (not the root `TopComb`).
if [[ -n "${AUDIT_BATCH:-}" ]]; then
  lake env "$AUDIT_BATCH" -DwarningAsError=true Audit/*.lean
else
  for audit in Audit/*.lean; do
    echo "$audit"
    lake env lean -DwarningAsError=true "$audit"
  done
fi
echo "Replaying the library modules through Lean's kernel"
# Use a separate process for each module to limit peak memory. The root module `TopComb` only
# re-exports imports and has no declarations of its own (leanchecker segfaults on such modules),
# so it is skipped.
modules=$(
  { find TopComb -name "*.lean";
    if [ -d Vendor ]; then
      (cd Vendor
       for vendor in PaperLib Cslib CslibFrontier TopCombDG DifferentialGeometry; do
         if [ -d "$vendor" ]; then
           find "$vendor" -name "*.lean"
         fi
       done)
    fi; } |
    sed -e "s/\.lean$//" -e "s|/|.|g" | sort)
# `leanchecker A` replays every module whose name has `A` as a prefix, so a module `A` next to a
# directory `A/` of modules `A.B` makes the replay of `A` replay `A.B` too (leanchecker crashed on
# `TopComb.BorsukUlam` this way). Such a directory's modules need names of their own in TopComb;
# vendored code keeps the upstream names and `scripts/replay-modules.sh` replays such `A` alone.
collisions=$(awk '{ m[$0] = 1; p[NR] = $0 }
  END { for (i = 1; i <= NR; i++) { s = p[i]
    while ((j = match(s, /\.[^.]*$/)) > 0) {
      s = substr(s, 1, j - 1); if (s in m) print "  " s " and " p[i] } } }' <<<"$modules" |
  grep '^  TopComb[. ]' || true)
if [[ -n "$collisions" ]]; then
  echo "Module name collision: a module is a name prefix of another module, so leanchecker" >&2
  echo "would replay both; rename the longer modules (e.g. A.B to AB):" >&2
  echo "$collisions" >&2
  exit 1
fi
lake env bash -eu scripts/replay-modules.sh <<<"$modules"
echo "Library verification passed."

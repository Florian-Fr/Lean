#!/usr/bin/env bash
# Build the library, check the axioms of its main results, and replay all library modules
# (including the vendored PaperLib closure) through Lean's kernel.
set -euo pipefail
cd "$(dirname "$0")/.."
unset LEAN_PATH
export LAKE_CONFIG="$PWD/../scripts/lake-cache.toml"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
echo "Toolchain"
lake env lean --version
targets=(TopComb)
for vendor in PaperLib Cslib CslibFrontier; do
  if [[ -d "Vendor/$vendor" ]]; then
    targets+=("$vendor")
  fi
done
lake build "${targets[@]}"
echo "Declarations and transitive axioms"
# One audit file per area; each imports only the modules it checks (not the root `TopComb`).
for audit in Audit/*.lean; do
  echo "$audit"
  lake env lean -DwarningAsError=true "$audit"
done
echo "Replaying the library modules through Lean's kernel"
# Use a separate process for each module to limit peak memory. The root module `TopComb` only
# re-exports imports and has no declarations of its own (leanchecker segfaults on such modules),
# so it is skipped.
lake env bash -eu -c '
  { find TopComb -name "*.lean";
    if [ -d Vendor ]; then
      (cd Vendor
       for vendor in PaperLib Cslib CslibFrontier; do
         if [ -d "$vendor" ]; then
           find "$vendor" -name "*.lean"
         fi
       done)
    fi; } |
    sed -e "s/\.lean$//" -e "s|/|.|g" | sort |
    xargs -n 1 -P "${REPLAY_JOBS:-1}" leanchecker -v
'
echo "Library verification passed."

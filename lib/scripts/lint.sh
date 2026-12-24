#!/usr/bin/env bash
# Run Mathlib's environment linters over the library and compare the findings with the accepted
# exceptions in scripts/nolints.txt. Fails if there is a finding that is not in that file.
#
#   scripts/lint.sh                 lint all modules (the library must be built)
#   scripts/lint.sh --update        the same, and rewrite scripts/nolints.txt
#   scripts/lint.sh Module.A ...    lint only these modules
#
# LINT_JOBS (default 2) parts run at the same time, each with up to about 3 GB of memory.
set -euo pipefail
cd "$(dirname "$0")/.."
unset LEAN_PATH
export LAKE_CONFIG="$PWD/../scripts/lake-cache.toml"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
export LC_ALL=C.UTF-8
update=0
if [[ "${1:-}" == --update ]]; then update=1; shift; fi
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
if (( $# > 0 )); then
  if (( update )); then echo "--update lints all modules; give no module names" >&2; exit 2; fi
  printf '%s\n' "$@" > "$work/modules"
else
  find TopComb -name '*.lean' | sed -e 's/\.lean$//' -e 's|/|.|g' | sort > "$work/modules"
fi
split -l "${LINT_PART:-150}" -d -a 3 "$work/modules" "$work/part."
ls "$work"/part.* | xargs -P "${LINT_JOBS:-2}" -I{} \
  lake env lean --run scripts/lint.lean {} {}.out
cat "$work"/part.*.out | sort -u > "$work/found"
cut -f1-3 "$work/found" | sort -u > "$work/names"
if (( update )); then
  cp "$work/names" scripts/nolints.txt
  echo "scripts/nolints.txt: $(wc -l < scripts/nolints.txt) accepted exceptions"
  exit 0
fi
sort -u scripts/nolints.txt > "$work/accepted"
awk -F'\t' 'NR == FNR { ok[$1 FS $2 FS $3] = 1; next } !(($1 FS $2 FS $3) in ok)' \
  "$work/accepted" "$work/found" > "$work/new"
if (( $# == 0 )); then
  comm -13 "$work/names" "$work/accepted" > "$work/unused"
  if [[ -s "$work/unused" ]]; then
    echo "No longer needed in scripts/nolints.txt:"
    cat "$work/unused"
  fi
fi
if [[ -s "$work/new" ]]; then
  echo "New findings (linter, declaration, module, message):" >&2
  cat "$work/new" >&2
  exit 1
fi
echo "Lint passed: $(wc -l < "$work/modules") modules, $(wc -l < "$work/found") accepted findings."

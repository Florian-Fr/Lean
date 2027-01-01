#!/usr/bin/env bash
# Build the catalogue (and the library it requires), check the axioms of its entries, replay its
# own modules through Lean's kernel, and check the data against the Lean export in both
# directions. The library (../lib) is checked by its own script, ../lib/scripts/verify.sh.
# The data checks need Python 3 with PyYAML and jsonschema.
set -euo pipefail
cd "$(dirname "$0")/.."
unset LEAN_PATH
export LAKE_CONFIG="$PWD/../scripts/lake-cache.toml"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
echo "Toolchain"
lake env lean --version
lake build TopBounds topbounds-export
echo "Declarations and transitive axioms"
lake env "${AUDITCHECKER:-lean}" -DwarningAsError=true Audit.lean
echo "Replaying the catalogue's modules through Lean's kernel"
# One process per module, to limit peak memory. The root module `TopBounds` only re-exports
# imports and has no declarations of its own, so it is skipped.
lake env bash -eu -c '
  find TopBounds -name "*.lean" |
    sed -e "s/\.lean$//" -e "s|/|.|g" | sort |
    xargs -n "${REPLAY_BATCH_SIZE:-1}" -P "${REPLAY_OUTER_JOBS:-${REPLAY_JOBS:-1}}" "${LEANCHECKER:-leanchecker}" -v
'
echo "The data against the Lean export"
out="$(mktemp -d)"
trap 'rm -rf "$out"' EXIT
# The temporary directory is printed as `$TMPDIR`, so that the log names no local path.
hide() { sed -e "s|$out|\$TMPDIR|g"; }
python3 scripts/check.py --write-refs "$out/refs.txt" --quiet | hide
# shellcheck disable=SC2046
lake build $(cat "$out/refs.modules.txt")
lake exe topbounds-export --refs "$out/refs.txt" --out "$out/entries.json" 2>&1 | hide
python3 scripts/check.py --export "$out/entries.json" --quiet
echo "Catalogue verification passed."

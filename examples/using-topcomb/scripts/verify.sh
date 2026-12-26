#!/usr/bin/env bash
# Build the examples with warnings as errors.
set -euo pipefail
cd "$(dirname "$0")/.."
unset LEAN_PATH
export LAKE_CONFIG="$PWD/../../scripts/lake-cache.toml"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
lake --wfail build UsingTopComb
echo "The examples build."

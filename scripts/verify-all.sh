#!/usr/bin/env bash
# Verify the whole repository: the library lib/ and every paper package under papers/. Each step
# builds its package, checks the axioms of its results (Audit.lean, lib/Audit/*.lean for the
# library, with warnings as errors) and replays its own modules through Lean's kernel.
set -euo pipefail
root="$(cd "$(dirname "$0")/.." && pwd)"
"$root/lib/scripts/verify.sh"
for p in "$root"/papers/*/; do
  "$p/scripts/verify.sh"
done
echo "All verifications passed."

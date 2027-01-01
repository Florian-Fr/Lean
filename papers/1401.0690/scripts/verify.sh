#!/usr/bin/env bash
# Build, audit, and replay the paper and all shared constraint-method modules.
set -euo pipefail
cd "$(dirname "$0")/.."
unset LEAN_PATH
export LAKE_CONFIG="$PWD/../../scripts/lake-cache.toml"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
echo "Toolchain"
lake env lean --version
lake build TverbergConstraints
echo "Declarations and transitive axioms"
lake env "${AUDITCHECKER:-lean}" -DwarningAsError=true Audit.lean
lake env "${AUDITCHECKER:-lean}" -DwarningAsError=true AuditTypeBNumber.lean
lake env "${AUDITCHECKER:-lean}" -DwarningAsError=true ../../lib/Audit/TverbergConstraints.lean
echo "Replaying the shared and paper modules through Lean's kernel"
# Use one exact proof-module name per process: leanchecker starts concurrent
# import tasks for all modules matching a prefix, which can exhaust memory.
for source in ../../lib/TopComb/Tverberg/Constraints/*.lean; do
  module="${source#../../lib/}"
  module="${module%.lean}"
  module="${module//\//.}"
  lake env "${LEANCHECKER:-leanchecker}" -v "$module"
done
for source in TverbergConstraints/*.lean; do
  module="${source%.lean}"
  module="${module//\//.}"
  lake env "${LEANCHECKER:-leanchecker}" -v "$module"
done
# The import-only root is checked by lake build; it introduces no proof terms.
echo "Paper verification passed."


#!/usr/bin/env bash
# Build the package, audit its axioms, and replay the paper and cyclic obstruction modules.
set -euo pipefail
cd "$(dirname "$0")/.."
unset LEAN_PATH
export LAKE_CONFIG="$PWD/../../scripts/lake-cache.toml"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"

echo "Toolchain"
lake env lean --version
echo "Build"
lake --wfail build SplittingLoops

echo "Paper declarations and transitive axioms"
lake env "${AUDITCHECKER:-lean}" -DwarningAsError=true Audit.lean
echo "Cyclic obstruction library declarations and transitive axioms"
lake env "${AUDITCHECKER:-lean}" -DwarningAsError=true ../../lib/Audit/CyclicObstruction.lean

echo "Replaying the paper and cyclic obstruction modules through Lean's kernel"
# Each module is replayed in a separate process. SplittingLoops only re-exports imports.
lake env bash -euo pipefail -c '
  {
    find SplittingLoops -type f -name "*.lean" |
      sed -e "s/\.lean$//" -e "s|/|.|g"
    printf "%s\n" \
      TopComb.Obstruction.SubgroupDefs \
      TopComb.Obstruction.SubgroupGeneric \
      TopComb.Obstruction.SubgroupDegree \
      TopComb.Obstruction.SubgroupHomotopy \
      TopComb.ColoredTverberg.SubgroupOrbit \
      TopComb.ColoredTverberg.CyclicArithmetic \
      TopComb.ColoredTverberg.CyclicCycle \
      TopComb.ColoredTverberg.CyclicNonCoboundary \
      TopComb.ColoredTverberg.CyclicCore \
      TopComb.Necklace.ColoredCyclic
  } |
    LC_ALL=C sort |
    xargs -n "${REPLAY_BATCH_SIZE:-1}" -P "${REPLAY_OUTER_JOBS:-${REPLAY_JOBS:-1}}" "${LEANCHECKER:-leanchecker}" -v
'
echo "Paper verification passed."

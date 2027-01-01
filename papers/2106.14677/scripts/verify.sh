#!/usr/bin/env bash
# Build the paper package (and the packages it requires), check the axioms of the paper's results
# and of the library results on metric thickenings, the cohomological index, projective codes,
# Bukh–Cox codes and circular colorings (eight library audits), and replay through Lean's kernel
# the paper's modules together with the library's metric-thickening and Bukh–Cox modules and their
# index, projective-code, orthogonal-circle and circular-coloring support modules. The rest of
# the library (../../lib) is checked by its own script, ../../lib/scripts/verify.sh
# (../../scripts/verify-all.sh runs both).
set -euo pipefail
cd "$(dirname "$0")/.."
unset LEAN_PATH
export LAKE_CONFIG="$PWD/../../scripts/lake-cache.toml"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
# The same module lists are used for the build and for the kernel replay.
mapfile -t paper_modules < <(
  find ProjectiveCodes -name "*.lean" |
    sed -e "s/\.lean$//" -e "s|/|.|g" | sort
)
mapfile -t library_modules < <(
  {
    find ../../lib/TopComb/MetricThickening ../../lib/TopComb/OddMaps/BukhCox -name "*.lean" |
      sed -e "s|^../../lib/||" -e "s/\.lean$//" -e "s|/|.|g"
    printf "%s\n" TopComb.Index.Cohomological TopComb.Index.OddSphereMap \
      TopComb.OddMaps.ProjCodeDimension TopComb.OddMaps.NormalizedFamily \
      TopComb.OddMaps.BlockSimplex TopComb.OddMaps.CaratheodoryRips \
      TopComb.Rips.OrthogonalCircles TopComb.Index.BoxComplexRadon TopComb.Index.SimonyiTardos
  } | sort
)
echo "Toolchain"
lake env lean --version
lake --wfail build ProjectiveCodes TopComb.MetricThickening.Measure \
  TopComb.MetricThickening.Isometry "${paper_modules[@]}" "${library_modules[@]}"
echo "Declarations and transitive axioms"
lake env "${AUDITCHECKER:-lean}" -DwarningAsError=true Audit.lean
echo "Metric-thickening and index library audits"
for area in Thickening ThickeningMeasure Cohomological OddMaps CircularColoring \
    SphereSmall CircleThickening BukhCox; do
  lake env "${AUDITCHECKER:-lean}" -DwarningAsError=true "../../lib/Audit/$area.lean"
done
echo "Replaying the paper's modules through Lean's kernel"
# Use a separate process for each module to limit peak memory. The root module
# `ProjectiveCodes` only re-exports imports and has no declarations of its own, so it is
# skipped.
printf '%s\n' "${paper_modules[@]}" |
  lake env xargs -n "${REPLAY_BATCH_SIZE:-1}" -P "${REPLAY_OUTER_JOBS:-${REPLAY_JOBS:-1}}" \
    sh -c 'if [ -n "${LEANCHECKER:-}" ]; then exec "$LEANCHECKER" -v "$1"; fi; PROJECTIVE_CODES_REPLAY_MODULE="$1" lean KernelReplay.lean' _
echo "Replaying the metric-thickening, Bukh–Cox and supporting library modules"
printf '%s\n' "${library_modules[@]}" |
  lake env xargs -n "${REPLAY_BATCH_SIZE:-1}" -P "${REPLAY_OUTER_JOBS:-${REPLAY_JOBS:-1}}" \
    sh -c 'if [ -n "${LEANCHECKER:-}" ]; then exec "$LEANCHECKER" -v "$1"; fi; PROJECTIVE_CODES_REPLAY_MODULE="$1" lean KernelReplay.lean' _
echo "Paper verification passed."

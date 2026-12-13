#!/usr/bin/env bash
# Build the paper package (and the packages it requires), check the axioms of the paper's results
# and of the library results on metric thickenings, the cohomological index and projective codes
# (four library audits), and replay through Lean's kernel the paper's modules together with the
# library's metric-thickening modules and their index and projective-code support modules. The
# rest of the library (../../lib) is checked by its own script, ../../lib/scripts/verify.sh
# (../../scripts/verify-all.sh runs both).
set -euo pipefail
cd "$(dirname "$0")/.."
unset LEAN_PATH
export LAKE_CONFIG="$PWD/../../scripts/lake-cache.toml"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
echo "Toolchain"
lake env lean --version
lake --wfail build ProjectiveCodes TopComb.MetricThickening.Measure TopComb.MetricThickening.Isometry
echo "Declarations and transitive axioms"
lake env lean -DwarningAsError=true Audit.lean
echo "Metric-thickening and index library audits"
for area in Thickening ThickeningMeasure Cohomological OddMaps; do
  lake env lean -DwarningAsError=true "../../lib/Audit/$area.lean"
done
echo "Replaying the paper's modules through Lean's kernel"
# Use a separate process for each module to limit peak memory. The root module
# `ProjectiveCodes` only re-exports imports and has no declarations of its own, so it is
# skipped.
lake env bash -eu -c '
  find ProjectiveCodes -name "*.lean" |
    sed -e "s/\.lean$//" -e "s|/|.|g" | sort |
    xargs -n 1 -P "${REPLAY_JOBS:-1}" leanchecker -v
'
echo "Replaying the metric-thickening and supporting library modules"
lake env bash -eu -c '
  {
    find ../../lib/TopComb/MetricThickening -name "*.lean" |
      sed -e "s|^../../lib/||" -e "s/\.lean$//" -e "s|/|.|g"
    printf "%s\n" TopComb.Index.Cohomological TopComb.Index.OddSphereMap \
      TopComb.OddMaps.ProjCodeDimension TopComb.OddMaps.NormalizedFamily \
      TopComb.OddMaps.BlockSimplex TopComb.OddMaps.CaratheodoryRips
  } | sort | xargs -n 1 -P "${REPLAY_JOBS:-1}" leanchecker -v
'
echo "Paper verification passed."

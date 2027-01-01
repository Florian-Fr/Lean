#!/usr/bin/env bash
# Build the paper, audit its axioms, and replay its proof modules.
set -euo pipefail
cd "$(dirname "$0")/.."
unset LEAN_PATH
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
lake env lean --version
lake build OptimalBrouwer
lake env "${AUDITCHECKER:-lean}" -DwarningAsError=true Audit.lean
(
  cd ../../lib
  lake env "${AUDITCHECKER:-lean}" -DwarningAsError=true Audit/WeightedVariance.lean
)
while IFS= read -r module; do
  lake env "${LEANCHECKER:-leanchecker}" -v "$module"
done < <(find OptimalBrouwer -name '*.lean' | sed -e 's/\.lean$//' -e 's|/|.|g' | sort)
lake env "${LEANCHECKER:-leanchecker}" -v TopComb.Convex.WeightedVariance
# Tau Ceti modules used for Brouwer, Schauder and geometric realizations.
lake env "${LEANCHECKER:-leanchecker}" -v TauCeti.AlgebraicTopology.Singular.BrouwerFixedPoint
lake env "${LEANCHECKER:-leanchecker}" -v TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Map
lake env "${LEANCHECKER:-leanchecker}" -v TauCeti.Analysis.Convex.SchauderFixedPoint
echo "OptimalBrouwer verification passed."

#!/usr/bin/env bash
# Build, audit all public statements, and replay the package's and the shared fair-division proof
# modules, with the Tau Ceti and vendored PaperLib modules they rely on.
set -euo pipefail
cd "$(dirname "$0")/.."
unset LEAN_PATH
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
lake env lean --version
lake build SecretPreferences
lake env "${AUDITCHECKER:-lean}" -DwarningAsError=true Audit.lean
(
  cd ../../lib
  lake env "${AUDITCHECKER:-lean}" -DwarningAsError=true Audit/FairDivision.lean
)
while IFS= read -r module; do
  lake env "${LEANCHECKER:-leanchecker}" -v "$module"
done < <(find SecretPreferences -name '*.lean' | sed -e 's/\.lean$//' -e 's|/|.|g' | sort)
while IFS= read -r module; do
  lake env "${LEANCHECKER:-leanchecker}" -v "$module"
done < <(find ../../lib/TopComb/FairDivision -name '*.lean' | sed -e 's|^../../lib/||' -e 's/\.lean$//' -e 's|/|.|g' | sort)
lake env "${LEANCHECKER:-leanchecker}" -v TauCeti.AlgebraicTopology.Singular.BrouwerFixedPoint
lake env "${LEANCHECKER:-leanchecker}" -v TauCeti.Analysis.Convex.SimplicialComplex.Interpolation
lake env "${LEANCHECKER:-leanchecker}" -v TauCeti.Analysis.Convex.SimplicialComplex.Subdivision
while IFS= read -r module; do
  lake env "${LEANCHECKER:-leanchecker}" -v "$module"
done < <(printf 'PaperLib.AlgebraicTopology.SimplicialComplex.%s\n' \
  Pseudomanifold Sperner KuhnTriangulation.Grid KuhnTriangulation.Pseudomanifold \
  KuhnTriangulation.Boundary SimplexTriangulation.Basic SimplexTriangulation.General)
echo "SecretPreferences verification passed."

#!/usr/bin/env bash
# Build the paper package (and the packages it requires), check the axioms of the paper's results,
# and replay the paper's own modules through Lean's kernel. The library it builds on (../../lib) is
# checked by its own script, ../../lib/scripts/verify.sh (../../scripts/verify-all.sh runs both).
set -euo pipefail
cd "$(dirname "$0")/.."
unset LEAN_PATH
export LAKE_CONFIG="$PWD/../../scripts/lake-cache.toml"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
echo "Toolchain"
lake env lean --version
lake build ColorfulKomiya
echo "Declarations and transitive axioms"
lake env "${AUDITCHECKER:-lean}" -DwarningAsError=true Audit.lean
echo "Replaying the paper's modules through Lean's kernel"
# Use a separate process for each module to limit peak memory. The root module
# `ColorfulKomiya` only re-exports imports and has no declarations of its own, so it is
# skipped.
lake env bash -eu -c '
  find ColorfulKomiya -name "*.lean" |
    sed -e "s/\.lean$//" -e "s|/|.|g" | sort |
    xargs -n "${REPLAY_BATCH_SIZE:-1}" -P "${REPLAY_OUTER_JOBS:-${REPLAY_JOBS:-1}}" "${LEANCHECKER:-leanchecker}" -v
'
echo "Library modules for this package (surjectivity, fine triangulations, colorful KKMS theorem)"
# Build the library modules of this package, run their audit and replay them through the kernel
# (the whole library is checked by ../../lib/scripts/verify.sh).
(
  cd ../../lib
  export LAKE_CONFIG="$PWD/../scripts/lake-cache.toml"
  komiya_modules=(TopComb.Polytope.Surjective TopComb.Polytope.FineTriangulation
    TopComb.Polytope.DerivedColoring TopComb.Polytope.ColorfulKomiya)
  lake build "${komiya_modules[@]}"
  lake env "${AUDITCHECKER:-lean}" -DwarningAsError=true Audit/PolytopeKomiya.lean
  for m in "${komiya_modules[@]}"; do
    lake env "${LEANCHECKER:-leanchecker}" -v "$m"
  done
)
echo "Vendored hypergraph and linear-programming modules: build and kernel replay"
# Unmodified copies under ../../lib/Vendor/{PaperLib,CslibFrontier,Cslib} (see the NOTICE files
# there): the import closure of Füredi's bound for partite hypergraphs.
lake build PaperLib.Combinatorics.Hypergraph.FractionalRyser
lake env bash -eu -c '
  (cd ../../lib/Vendor
   { find PaperLib/Combinatorics/Hypergraph PaperLib/Optimization/IntegerProgramming \
       CslibFrontier Cslib -name "*.lean"; }) |
    sed -e "s/\.lean$//" -e "s|/|.|g" | sort |
    bash -eu ../../lib/scripts/replay-modules.sh
'
echo "Library module for Füredi's rank bound: build, axioms and kernel replay"
lake --wfail build TopComb.Combinatorics.Furedi
lake env "${AUDITCHECKER:-lean}" -DwarningAsError=true ../../lib/Audit/Furedi.lean
lake env "${LEANCHECKER:-leanchecker}" -v TopComb.Combinatorics.Furedi
echo "Library modules for Füredi's theorem with projective planes: build, axioms and kernel replay"
lake --wfail build TopComb.Combinatorics.FurediProjectivePlanes
lake env "${AUDITCHECKER:-lean}" -DwarningAsError=true ../../lib/Audit/FurediProjectivePlanes.lean
for m in TopComb.Combinatorics.IndependentSetBrooks TopComb.Combinatorics.FurediProjectivePlanes; do
  lake env "${LEANCHECKER:-leanchecker}" -v "$m"
done
echo "Paper verification passed."

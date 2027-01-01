#!/usr/bin/env bash
# Build the paper package with warnings as errors, check the declarations and transitive axioms of
# the paper's results and of the library results it uses, and replay through Lean's kernel the
# package's modules, the library modules written for this paper and the vendored modules it uses.
# The rest of the library (../../lib) is checked by its own script, ../../lib/scripts/verify.sh.
set -euo pipefail
cd "$(dirname "$0")/.."
unset LEAN_PATH
export LAKE_CONFIG="$PWD/../../scripts/lake-cache.toml"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
echo "Toolchain"
lake env lean --version
lake build FreeAbelianPi1
echo "Declarations and transitive axioms"
lake env "${AUDITCHECKER:-lean}" -DwarningAsError=true Audit.lean
lake env "${AUDITCHECKER:-lean}" -DwarningAsError=true ../../lib/Audit/Presentations.lean
echo "Replaying the modules through Lean's kernel"
# Use a separate process for each module to limit peak memory. The root module
# `FreeAbelianPi1` only re-exports imports and has no declarations of its own, so it is
# skipped.
lib_modules=(
  TopComb.GroupTheory.FreeAbelianDeficiency
  TopComb.Simplicial.EdgePathCocycle
  TopComb.Simplicial.EdgePathPresentation
  TopComb.LinAlg.IntegerLattice
  PaperLib.AlgebraicTopology.SimplicialComplex.EdgePathGroup.Basic
  PaperLib.AlgebraicTopology.SimplicialComplex.EdgePathGroup.Realization
  PaperLib.Combinatorics.Configuration.SylvesterGallai
  PaperLib.Combinatorics.Configuration.DesignMatrixRank
  PaperLib.Combinatorics.Configuration.SylvesterGallaiRank
)
lake env bash -eu -c '
  { printf "%s\n" "$@"
    find FreeAbelianPi1 -name "*.lean" | sed -e "s/\.lean$//" -e "s|/|.|g" | sort; } |
    xargs -n "${REPLAY_BATCH_SIZE:-1}" -P "${REPLAY_OUTER_JOBS:-${REPLAY_JOBS:-1}}" "${LEANCHECKER:-leanchecker}" -v
' _ "${lib_modules[@]}"
echo "Paper verification passed."

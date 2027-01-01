#!/usr/bin/env bash
# Build the package and its dependencies, audit the statements, and replay the paper's modules.
# Shared library results are checked by ../../lib/scripts/verify.sh.
set -euo pipefail
cd "$(dirname "$0")/.."
unset LEAN_PATH
export LAKE_CONFIG="$PWD/../../scripts/lake-cache.toml"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
echo "Toolchain"
lake env lean --version
lake --wfail build RandomInvolution
echo "Declarations and transitive axioms"
lake env "${AUDITCHECKER:-lean}" -DautoImplicit=false -DwarningAsError=true Audit.lean
echo "Replaying the paper's modules through Lean's kernel"
# The root module only re-exports imports and has no declarations of its own.
lake env bash -eu -c '
  find RandomInvolution -name "*.lean" |
    sed -e "s/\.lean$//" -e "s|/|.|g" | sort |
    xargs -n "${REPLAY_BATCH_SIZE:-1}" -P "${REPLAY_OUTER_JOBS:-${REPLAY_JOBS:-1}}" "${LEANCHECKER:-leanchecker}" -v
'
echo "Library: the nerve theorem for connectivity and clique complexes"
(
  cd ../../lib
  lake --wfail build TopComb.Connectivity.NerveConn TopComb.Connectivity.CliqueConn
  lake env "${AUDITCHECKER:-lean}" -DwarningAsError=true Audit/NerveConnectivity.lean
  lake env "${LEANCHECKER:-leanchecker}" -v TopComb.Connectivity.NerveConn
  lake env "${LEANCHECKER:-leanchecker}" -v TopComb.Connectivity.CliqueConn
)
echo "Library: set-indexed chains and Garland's method"
lake --wfail build TopComb.Simplicial.Homology.SetChains TopComb.Simplicial.Homology.Bridge \
  TopComb.Simplicial.Garland
lake env "${AUDITCHECKER:-lean}" -DwarningAsError=true ../../lib/Audit/Garland.lean
for module in TopComb.Simplicial.Homology.SetChains TopComb.Simplicial.Homology.Bridge \
    TopComb.Simplicial.Garland; do
  lake env "${LEANCHECKER:-leanchecker}" -v "$module"
done
echo "Library: the gap criterion and spectral gaps of random graphs"
lake --wfail build TopComb.Simplicial.GapCriterion TopComb.Probability.RandomGraph.Spectral
lake env "${AUDITCHECKER:-lean}" -DwarningAsError=true ../../lib/Audit/RandomGraphSpectral.lean
for module in TopComb.Simplicial.GapCriterion TopComb.Probability.RandomGraph.Spectral; do
  lake env "${LEANCHECKER:-leanchecker}" -v "$module"
done
echo "Library: the random-graph layer (TopComb.Probability.RandomGraph) and its vendored closure"
(
  cd ../../lib
  # the modules this block replays: the random-graph layer and the vendored modules it uses
  mods=$( { find TopComb/Probability/RandomGraph -name "*.lean";
            (cd Vendor
             find PaperLib/Probability -name "*.lean"
             echo PaperLib/Combinatorics/SimpleGraph/LabeledConnected.lean); } |
          sed -e "s/\.lean$//" -e "s|/|.|g" | sort )
  # shellcheck disable=SC2086
  lake --wfail build $mods
  lake env "${AUDITCHECKER:-lean}" -DwarningAsError=true Audit/RandomGraph.lean
  echo "$mods" | lake env xargs -n "${REPLAY_BATCH_SIZE:-1}" -P "${REPLAY_OUTER_JOBS:-${REPLAY_JOBS:-1}}" "${LEANCHECKER:-leanchecker}" -v
)
echo "Library: the rational Hurewicz theorem in a range"
(
  cd ../../lib
  lake --wfail build TopComb.Homotopy.RationalHurewicz
  lake env "${AUDITCHECKER:-lean}" -DwarningAsError=true Audit/RationalHurewicz.lean
  lake env "${LEANCHECKER:-leanchecker}" -v TopComb.Homotopy.RationalHurewicz
)
echo "Library: Bilu–Linial"
(
  cd ../../lib
  lake --wfail build TopComb.LinAlg.BiluLinial
  lake env "${AUDITCHECKER:-lean}" -DwarningAsError=true Audit/BiluLinial.lean
  lake env "${LEANCHECKER:-leanchecker}" -v TopComb.LinAlg.BiluLinial
)
echo "Library: joins of set-indexed chains and random bipartite gaps"
(
  cd ../../lib
  lake --wfail build TopComb.Simplicial.Homology.Join TopComb.Simplicial.Homology.BlockJoin \
    TopComb.Simplicial.GapCriterion TopComb.Probability.RandomGraph.Bipartite
  lake env "${AUDITCHECKER:-lean}" -DwarningAsError=true Audit/JoinChains.lean
  for module in TopComb.Simplicial.Homology.Join TopComb.Simplicial.Homology.BlockJoin \
      TopComb.Simplicial.GapCriterion TopComb.Probability.RandomGraph.Bipartite; do
    lake env "${LEANCHECKER:-leanchecker}" -v "$module"
  done
)
echo "Library: vanishing of the homology of flag complexes and of random induced subcomplexes"
(
  cd ../../lib
  lake --wfail build TopComb.Simplicial.Homology.FlagVanishing \
    TopComb.Probability.RandomGraph.SmallSubgraphs
  lake env "${AUDITCHECKER:-lean}" -DwarningAsError=true Audit/FlagVanishing.lean
  lake env "${LEANCHECKER:-leanchecker}" -v TopComb.Simplicial.Homology.FlagVanishing
)
echo "Library: the six-vertex real projective plane is homeomorphic to RP^2"
(
  cd ../../lib
  # The shared audit covers more embedding modules than HemiIcosahedron's import closure.
  mapfile -t embedding_modules < <(sed -n 's/^import //p' Audit/Embedding.lean)
  lake --wfail build "${embedding_modules[@]}"
  lake env "${AUDITCHECKER:-lean}" -DwarningAsError=true Audit/Embedding.lean
  lake env "${LEANCHECKER:-leanchecker}" -v TopComb.Embedding.HemiIcosahedron
)
echo "Paper verification passed."

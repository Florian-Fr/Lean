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
lake --wfail build IntersectionPatterns
echo "Declarations and transitive axioms"
# Two audit files, each importing only the modules it checks (Sections 2–4; Example 4.9 and
# Sections 5–6), so that each stays within the default limit on memory maps.
lake env "${AUDITCHECKER:-lean}" -DautoImplicit=false -DwarningAsError=true Audit.lean
lake env "${AUDITCHECKER:-lean}" -DautoImplicit=false -DwarningAsError=true AuditPart2.lean
echo "Replaying the paper's modules through Lean's kernel"
# The root module only re-exports imports and has no declarations of its own.
lake env bash -eu -c '
  find IntersectionPatterns -name "*.lean" |
    sed -e "s/\.lean$//" -e "s|/|.|g" | sort |
    xargs -n "${REPLAY_BATCH_SIZE:-1}" -P "${REPLAY_OUTER_JOBS:-${REPLAY_JOBS:-1}}" "${LEANCHECKER:-leanchecker}" -v
'
# Library modules of Sections 4–6: Kříž's width, the codimension count, the stable Kneser
# conjecture, Schrijver's vertex-criticality, polytope boundaries, cyclic and neighborly polytopes,
# Kneser graphs of spheres, and alternating subsets on the moment curve (Lemma 6.3).
shared_modules=(
  TopComb.Kneser.KrizWidth
  TopComb.LinAlg.StrongGenPosFaces
  TopComb.Kneser.StableConjecture
  TopComb.Kneser.SchrijverCritical
  TopComb.Polytope.BoundaryCx
  TopComb.Polytope.Cyclic
  TopComb.Polytope.Neighborly
  TopComb.Kneser.SphereKneser
  TopComb.Convex.MomentCurve
)
lake --wfail build "${shared_modules[@]/#/+}"
# The library audits of these areas also check the other modules they import.
mapfile -t audit_modules < <(
  sed -n 's/^import //p' ../../lib/Audit/Kneser.lean ../../lib/Audit/Polytope.lean \
    ../../lib/Audit/Convex.lean | sort -u
)
lake build "${audit_modules[@]/#/+}"
echo "Shared declarations and transitive axioms (Kneser, Polytope and Convex audits)"
for audit in Kneser Polytope Convex; do
  lake env "${AUDITCHECKER:-lean}" -DautoImplicit=false -DwarningAsError=true "../../lib/Audit/$audit.lean"
done
echo "Replaying the shared modules through Lean's kernel"
printf '%s\n' "${shared_modules[@]}" |
  lake env xargs -n "${REPLAY_BATCH_SIZE:-1}" -P "${REPLAY_OUTER_JOBS:-${REPLAY_JOBS:-1}}" "${LEANCHECKER:-leanchecker}" -v
echo "Paper verification passed."

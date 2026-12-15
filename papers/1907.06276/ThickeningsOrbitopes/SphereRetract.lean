module

public import TopComb.MetricThickening.Circle.SphereRetract
public import Batteries.Tactic.Alias

@[expose] public section

/-!
# Spaces that retract onto a sphere

If a space `S` homeomorphic to the sphere `Sⁿ`, `n ≥ 1`, is a retract of a space `Y` (continuous
maps `i : S → Y` and `q : Y → S` with `q ∘ i = id`), then the `n`-th integral singular homology
and cohomology groups of `Y` are nonzero and its `n`-th homotopy groups at the points of `i(S)`
are nontrivial (`nontrivial_of_sphere_retract`). This is the argument of Corollary 21 of
arXiv:1907.06276, where `S = ∂B_{2k}` and `Y = VR^m(S¹; r)`.

Homology and cohomology are TauCeti's singular homology and cohomology with coefficients in `ℤ`;
homotopy groups are Mathlib's `π_ n`. The groups of the sphere are nonzero by TauCeti: its
homology (`ModuleCat.finrank_singularHomology_sphere_of_finrank_eq_succ`) and cohomology
(`TauCeti.singularCohomologyTopCatSphereEquiv`), `πₙ(Sⁿ) ≠ 0` for `n ≥ 2`
(`TauCeti.nontrivial_homotopyGroup_sphere`) and the fundamental group of the circle
(`Circle.nontrivial_fundamentalGroup`).

The proofs are in the library module `TopComb.MetricThickening.Circle.SphereRetract` (namespace
`TopComb.CircleThickening`); the names here are aliases of the library names.
-/

noncomputable section

namespace ThickeningsOrbitopes

@[inherit_doc TopComb.CircleThickening.intHomology, reducible]
alias intHomology := TopComb.CircleThickening.intHomology

@[inherit_doc TopComb.CircleThickening.intCohomology, reducible]
alias intCohomology := TopComb.CircleThickening.intCohomology

@[inherit_doc TopComb.CircleThickening.not_isZero_intHomology_of_retract]
alias not_isZero_intHomology_of_retract :=
  TopComb.CircleThickening.not_isZero_intHomology_of_retract

@[inherit_doc TopComb.CircleThickening.not_isZero_intCohomology_of_retract]
alias not_isZero_intCohomology_of_retract :=
  TopComb.CircleThickening.not_isZero_intCohomology_of_retract

@[inherit_doc TopComb.CircleThickening.nontrivial_homotopyGroup_of_retract]
alias nontrivial_homotopyGroup_of_retract :=
  TopComb.CircleThickening.nontrivial_homotopyGroup_of_retract

@[inherit_doc TopComb.CircleThickening.not_isZero_intHomology_sphere]
alias not_isZero_intHomology_sphere := TopComb.CircleThickening.not_isZero_intHomology_sphere

@[inherit_doc TopComb.CircleThickening.not_isZero_intCohomology_sphere]
alias not_isZero_intCohomology_sphere := TopComb.CircleThickening.not_isZero_intCohomology_sphere

@[inherit_doc TopComb.CircleThickening.nontrivial_homotopyGroup_sphere]
alias nontrivial_homotopyGroup_sphere := TopComb.CircleThickening.nontrivial_homotopyGroup_sphere

@[inherit_doc TopComb.CircleThickening.nontrivial_of_sphere_retract]
alias nontrivial_of_sphere_retract := TopComb.CircleThickening.nontrivial_of_sphere_retract

end ThickeningsOrbitopes

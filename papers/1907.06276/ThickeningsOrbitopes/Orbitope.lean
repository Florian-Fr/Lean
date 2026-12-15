module

public import TopComb.MetricThickening.Circle.Orbitope
public import ThickeningsOrbitopes.Determinant
public import ThickeningsOrbitopes.CubicMax
public import Batteries.Tactic.Alias

@[expose] public section

/-!
# Faces of convex hulls, and the Barvinok–Novik orbitope as a convex body

Section 2 of arXiv:1907.06276 defines a *face* of a convex set `Y ⊆ ℝⁿ` as a convex set
`F ⊆ Y` such that whenever `x ∈ F` is `λy + (1 − λ)z` with `0 < λ < 1` and `y, z ∈ Y`, then
`y, z ∈ F`. This is a convex extreme subset in the sense of Mathlib (`IsExtreme`). A *proper face*
is a nonempty face other than `Y` (`IsProperFace`).

General facts on faces of convex hulls:
* `subset_convexHull_inter_of_isExtreme`: a face `F` of `conv(s)` lies in `conv(s ∩ F)`;
* `isExtreme_convexHull_of_le`: if a linear functional `ℓ` is at most `M` on `s`, then the convex
  hull of the points of `s` where `ℓ = M` is a face of `conv(s)` (an exposed face);
* `subset_of_isExtreme_of_mem_interior`: a face that meets the interior is everything;
* `exists_support_of_notMem_interior`: a supporting functional at a point that is not interior.

For the orbitope `B_{2k} = orbitope k`: it is compact (`isCompact_orbitope`), symmetric, and has
the origin in its interior (`zero_mem_interior_orbitope`; the moment vectors span `ℝ^{2k}` by the
determinant of Lemma 16). Every proper face `F` is the convex hull of the moment points it contains
(`IsProperFace.eq_convexHull_orbitope`), and finitely many of its moment points are maxima of one
raked polynomial with positive maximum (`IsProperFace.exists_rakedPoly_max`).

The proofs are in the library module `TopComb.MetricThickening.Circle.Orbitope` (namespace
`TopComb.CircleThickening`); the names here are aliases of the library names.
-/

noncomputable section

namespace ThickeningsOrbitopes

@[inherit_doc TopComb.CircleThickening.IsProperFace, reducible]
alias IsProperFace := TopComb.CircleThickening.IsProperFace

@[inherit_doc TopComb.CircleThickening.subset_convexHull_inter_of_isExtreme]
alias subset_convexHull_inter_of_isExtreme :=
  TopComb.CircleThickening.subset_convexHull_inter_of_isExtreme

@[inherit_doc TopComb.CircleThickening.eq_convexHull_inter_of_isExtreme]
alias eq_convexHull_inter_of_isExtreme := TopComb.CircleThickening.eq_convexHull_inter_of_isExtreme

@[inherit_doc TopComb.CircleThickening.convexHull_sep_eq_of_le]
alias convexHull_sep_eq_of_le := TopComb.CircleThickening.convexHull_sep_eq_of_le

@[inherit_doc TopComb.CircleThickening.isExtreme_convexHull_of_le]
alias isExtreme_convexHull_of_le := TopComb.CircleThickening.isExtreme_convexHull_of_le

@[inherit_doc TopComb.CircleThickening.subset_of_isExtreme_of_mem_interior]
alias subset_of_isExtreme_of_mem_interior :=
  TopComb.CircleThickening.subset_of_isExtreme_of_mem_interior

@[inherit_doc TopComb.CircleThickening.exists_support_of_notMem_interior]
alias exists_support_of_notMem_interior :=
  TopComb.CircleThickening.exists_support_of_notMem_interior

@[inherit_doc TopComb.CircleThickening.rakedPoly_eq_sum]
alias rakedPoly_eq_sum := TopComb.CircleThickening.rakedPoly_eq_sum

@[inherit_doc TopComb.CircleThickening.rakedPoly_two_eq]
alias rakedPoly_two_eq := TopComb.CircleThickening.rakedPoly_two_eq

@[inherit_doc TopComb.CircleThickening.rakedPoly_one_eq]
alias rakedPoly_one_eq := TopComb.CircleThickening.rakedPoly_one_eq

@[inherit_doc TopComb.CircleThickening.symTrigMoment_congr]
alias symTrigMoment_congr := TopComb.CircleThickening.symTrigMoment_congr

@[inherit_doc TopComb.CircleThickening.continuous_symTrigMoment]
alias continuous_symTrigMoment := TopComb.CircleThickening.continuous_symTrigMoment

@[inherit_doc TopComb.CircleThickening.convex_orbitope]
alias convex_orbitope := TopComb.CircleThickening.convex_orbitope

@[inherit_doc TopComb.CircleThickening.symTrigMoment_mem_orbitope]
alias symTrigMoment_mem_orbitope := TopComb.CircleThickening.symTrigMoment_mem_orbitope

@[inherit_doc TopComb.CircleThickening.isCompact_orbitope]
alias isCompact_orbitope := TopComb.CircleThickening.isCompact_orbitope

@[inherit_doc TopComb.CircleThickening.isClosed_orbitope]
alias isClosed_orbitope := TopComb.CircleThickening.isClosed_orbitope

@[inherit_doc TopComb.CircleThickening.frontier_orbitope]
alias frontier_orbitope := TopComb.CircleThickening.frontier_orbitope

@[inherit_doc TopComb.CircleThickening.neg_mem_orbitope]
alias neg_mem_orbitope := TopComb.CircleThickening.neg_mem_orbitope

@[inherit_doc TopComb.CircleThickening.zero_mem_orbitope]
alias zero_mem_orbitope := TopComb.CircleThickening.zero_mem_orbitope

@[inherit_doc TopComb.CircleThickening.eq_zero_of_forall_rakedPoly_eq_zero]
alias eq_zero_of_forall_rakedPoly_eq_zero :=
  TopComb.CircleThickening.eq_zero_of_forall_rakedPoly_eq_zero

@[inherit_doc TopComb.CircleThickening.zero_mem_interior_orbitope]
alias zero_mem_interior_orbitope := TopComb.CircleThickening.zero_mem_interior_orbitope

@[inherit_doc TopComb.CircleThickening.exists_support_orbitope]
alias exists_support_orbitope := TopComb.CircleThickening.exists_support_orbitope

@[inherit_doc TopComb.CircleThickening.IsProperFace.notMem_interior]
alias IsProperFace.notMem_interior := TopComb.CircleThickening.IsProperFace.notMem_interior

@[inherit_doc TopComb.CircleThickening.IsProperFace.eq_convexHull_orbitope]
alias IsProperFace.eq_convexHull_orbitope :=
  TopComb.CircleThickening.IsProperFace.eq_convexHull_orbitope

@[inherit_doc TopComb.CircleThickening.IsProperFace.exists_rakedPoly_max]
alias IsProperFace.exists_rakedPoly_max :=
  TopComb.CircleThickening.IsProperFace.exists_rakedPoly_max

end ThickeningsOrbitopes

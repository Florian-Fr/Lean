module

public import TopComb.Polytopes.AsymptoticUpperBound

/-!
# Chapter 5: The asymptotic upper bound theorem

J. Matoušek, *Lectures on Discrete Geometry*, Section 5.5, pp. 100–101.

The faces of a polytope `P` are the sets `F` with `Convex.IsFace P F`, among them `∅` and `P`, and
`Convex.IsKFace P k F` says that `F` is a nonempty face of dimension `k`. -/

public section

open Set Convex TopComb.Polytope TopComb.Polytopes

namespace LecturesOnDiscreteGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {P : Set E}
  {d : ℕ}

private theorem ncard_isFace_eq_succ (hP : IsPolytope P) (hdim : affineDim P = d) :
    {F | IsFace P F}.ncard = ∑ k ∈ Finset.range (d + 1), {F | IsKFace P k F}.ncard + 1 := by
  rw [ncard_isFace_eq_sum_fVector hP, hdim, Finset.sum_range_succ', fVector_zero]
  simp only [fVector_succ]

/-- **Proposition 5.5.2** (p. 100), the asymptotic upper bound theorem. A polytope of dimension
`d ≥ 1` with `n` vertices has at most `2 C(n, ⌊d/2⌋)` facets and at most `2^(d+1) C(n, ⌊d/2⌋)`
faces, also when `∅` and `P` are counted. In particular the numbers are at most `2 n^⌊d/2⌋` and
`2^(d+1) n^⌊d/2⌋`. -/
theorem proposition_5_5_2 (hP : IsPolytope P) (hdim : affineDim P = d) (hd : 1 ≤ d) :
    ({H | IsFacet P H}.ncard ≤ 2 * (P.extremePoints ℝ).ncard.choose (d / 2) ∧
      {F | IsFace P F}.ncard ≤ 2 ^ (d + 1) * (P.extremePoints ℝ).ncard.choose (d / 2)) ∧
      {H | IsFacet P H}.ncard ≤ 2 * (P.extremePoints ℝ).ncard ^ (d / 2) ∧
      {F | IsFace P F}.ncard ≤ 2 ^ (d + 1) * (P.extremePoints ℝ).ncard ^ (d / 2) := by
  subst hdim
  have h1 := ncard_isFacet_le_two_mul_choose hP hd
  have h2 := ncard_isFace_le_choose hP hd
  exact ⟨⟨h1, h2⟩, h1.trans (Nat.mul_le_mul_left _ (Nat.choose_le_pow _ _)),
    h2.trans (Nat.mul_le_mul_left _ (Nat.choose_le_pow _ _))⟩

/-- **Proposition 5.5.2 for polytopes with a given number of facets** (p. 100). A polytope of
dimension `d ≥ 1` with `n` facets has at most `2 C(n, ⌊d/2⌋)` vertices and at most
`2^(d+1) C(n, ⌊d/2⌋)` faces. -/
theorem proposition_5_5_2_dual (hP : IsPolytope P) (hdim : affineDim P = d) (hd : 1 ≤ d) :
    (P.extremePoints ℝ).ncard ≤ 2 * {H | IsFacet P H}.ncard.choose (d / 2) ∧
      {F | IsFace P F}.ncard ≤ 2 ^ (d + 1) * {H | IsFacet P H}.ncard.choose (d / 2) := by
  subst hdim
  exact ncard_isFace_le_choose_facets hP hd

/-- **Proposition 5.5.3** (p. 100). Let `P` be a simplicial polytope of dimension `d ≥ 1`, and let
`f_k` be the number of its faces of dimension `k`. Then `f_0 + ⋯ + f_d ≤ 2^d f_{d-1}` and
`f_{d-1} ≤ 2 f_{⌊d/2⌋-1}`; for `d = 1` the number `f_{-1}` is `1`. -/
theorem proposition_5_5_3 (hP : IsPolytope P) (hs : IsSimplicial P) (hdim : affineDim P = d)
    (hd : 1 ≤ d) :
    ∑ k ∈ Finset.range (d + 1), {F | IsKFace P k F}.ncard ≤
        2 ^ d * {F | IsKFace P (d - 1) F}.ncard ∧
      (2 ≤ d → {F | IsKFace P (d - 1) F}.ncard ≤ 2 * {F | IsKFace P (d / 2 - 1) F}.ncard) ∧
      (d = 1 → {F | IsKFace P (d - 1) F}.ncard ≤ 2) := by
  have h1 := ncard_isFace_le_of_isSimplicial hP hs (by omega)
  have h2 := fVector_affineDim_le_two_mul hP hs (by omega)
  have h3 : fVector P d = {F | IsKFace P (d - 1) F}.ncard := by
    rw [← fVector_succ, Nat.sub_add_cancel hd]
  rw [ncard_isFace_eq_succ hP hdim, ncard_isFacet_eq_fVector (by omega), hdim, h3] at h1
  rw [hdim, h3] at h2
  refine ⟨by omega, fun h => ?_, ?_⟩
  · rwa [← fVector_succ P (d / 2 - 1), Nat.sub_add_cancel (by omega : 1 ≤ d / 2)]
  · rintro rfl
    simpa using h2

/-- **Simple and simplicial polytopes** (p. 101). A simple polytope of dimension `d` with `n`
vertices has at most `2^d n` nonempty faces, and a simplicial polytope of dimension `d ≥ 1` with `m`
facets has at most `2^d m` faces. For `d ≥ 1` the first bound holds also when `∅` is counted. -/
theorem page_101_simple_and_simplicial (hP : IsPolytope P) (hdim : affineDim P = d) :
    (IsSimple P → ∑ k ∈ Finset.range (d + 1), {F | IsKFace P k F}.ncard ≤
      2 ^ d * (P.extremePoints ℝ).ncard) ∧
      (IsSimple P → 1 ≤ d → {F | IsFace P F}.ncard ≤ 2 ^ d * (P.extremePoints ℝ).ncard) ∧
      (IsSimplicial P → 1 ≤ d → {F | IsFace P F}.ncard ≤ 2 ^ d * {H | IsFacet P H}.ncard) := by
  subst hdim
  exact ⟨sum_ncard_isKFace_le_of_isSimple hP, ncard_isFace_le_of_isSimple hP,
    ncard_isFace_le_of_isSimplicial hP⟩

end LecturesOnDiscreteGeometry

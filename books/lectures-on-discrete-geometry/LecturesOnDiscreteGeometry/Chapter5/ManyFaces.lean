module

public import TopComb.Polytope.MomentCurveCrossings
public import TopComb.Polytopes.AsymptoticUpperBound

/-!
# Chapter 5: Polytopes with many faces

J. Matoušek, *Lectures on Discrete Geometry*, Section 5.4, pp. 96–98.

The point `(s, s^2, …, s^d)` of the moment curve is `momentPt d s`, and `cyclicPolytope d t` is the
convex hull of the `N + 1` points with the parameters `t 0 < t 1 < ⋯ < t N`. -/

public section

open Set Convex TopComb.FaceNumbers TopComb.Polytope TopComb.PolytopeTverberg TopComb.Polytopes

namespace LecturesOnDiscreteGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {P : Set E}

/-- **Polytopes of dimension three** (p. 96). A polytope of dimension three with `n` vertices has at
most `3 n - 6` edges and at most `2 n - 4` facets. Equality holds in one of the two cases, and then
in both, if and only if the polytope is simplicial. -/
theorem page_96_dimension_three (hP : IsPolytope P) (hd : affineDim P = 3) :
    ({F | IsKFace P 1 F}.ncard ≤ 3 * (P.extremePoints ℝ).ncard - 6 ∧
      {F | IsKFace P 2 F}.ncard ≤ 2 * (P.extremePoints ℝ).ncard - 4) ∧
      ({F | IsKFace P 1 F}.ncard = 3 * (P.extremePoints ℝ).ncard - 6 ↔ IsSimplicial P) ∧
      ({F | IsKFace P 2 F}.ncard = 2 * (P.extremePoints ℝ).ncard - 4 ↔ IsSimplicial P) := by
  obtain ⟨h1, h2⟩ := ncard_edges_le_and_eq_iff hP hd
  obtain ⟨h3, h4⟩ := ncard_facets_le_and_eq_iff hP hd
  rw [setOf_isFacet_eq hd] at h3 h4
  refine ⟨⟨by omega, by omega⟩, ?_, ?_⟩
  · rw [← h2]
    omega
  · rw [← h4]
    omega

/-- **Lemma 5.4.2** (p. 97). The hyperplane `{x | ⟨a, x⟩ = b}`, `a ≠ 0`, contains at most `d` points
of the moment curve in `ℝ^d`. If it contains `d` points, then at each of them the curve is not
tangent to the hyperplane and passes from one of its sides to the other. -/
theorem lemma_5_4_2 {d : ℕ} {a : EuclideanSpace ℝ (Fin d)} (ha : a ≠ 0) (b : ℝ) :
    {x ∈ range (momentPt d) | inner ℝ a x = b}.Finite ∧
      {x ∈ range (momentPt d) | inner ℝ a x = b}.ncard ≤ d ∧
      ({x ∈ range (momentPt d) | inner ℝ a x = b}.ncard = d →
        ∀ r, inner ℝ a (momentPt d r) = b →
          deriv (fun s => inner ℝ a (momentPt d s)) r ≠ 0 ∧
          ∃ ε > 0, ∀ s ∈ Ioo (r - ε) r, ∀ u ∈ Ioo r (r + ε),
            (inner ℝ a (momentPt d s) - b) * (inner ℝ a (momentPt d u) - b) < 0) := by
  have hd : 1 ≤ d := by
    by_contra h
    obtain rfl : d = 0 := by omega
    exact ha (Subsingleton.elim _ _)
  have hinj : Function.Injective (momentPt d) := fun s u h => by
    have := congrArg (fun x : EuclideanSpace ℝ (Fin d) => x ⟨0, hd⟩) h
    simpa [momentPt_apply] using this
  have hℓ : innerSL ℝ a ≠ 0 := fun h => ha (inner_self_eq_zero.1 (DFunLike.congr_fun h a))
  have himg : {x ∈ range (momentPt d) | inner ℝ a x = b} =
      momentPt d '' {s | innerSL ℝ a (momentPt d s) = b} := by
    ext x
    constructor
    · rintro ⟨⟨s, rfl⟩, hs⟩
      exact ⟨s, hs, rfl⟩
    · rintro ⟨s, hs, rfl⟩
      exact ⟨⟨s, rfl⟩, hs⟩
  rw [himg, ncard_image_of_injective _ hinj]
  exact ⟨(finite_momentPt_mem_hyperplane hℓ b).image _, ncard_momentPt_mem_hyperplane_le hℓ b,
    fun h r hr => ⟨deriv_momentPt_ne_zero_of_ncard_eq hℓ h hr,
      exists_forall_mul_neg_of_ncard_eq hℓ h hr⟩⟩

private theorem ncard_isFacet_cyclicPolytope {N d : ℕ} {t : Fin (N + 1) → ℝ} (ht : StrictMono t)
    (h1 : 1 ≤ d) (hd : d ≤ N) :
    {H | IsFacet (cyclicPolytope d t) H}.ncard = cyclicFaceNumber (N + 1) d d := by
  have hdim : affineDim (cyclicPolytope d t) = d := finrank_vectorSpan_hull_cyclicPts ht hd
  have hP := isPolytope_cyclicPolytope d t
  rcases Nat.lt_or_ge d 2 with h2 | h2
  · obtain rfl : d = 1 := by omega
    have h3 := ncard_isFacet_le_two_mul_choose hP hdim.ge
    have h4 := TopComb.Polytope.affineDim_lt_ncard_extremePoints hP
      (nonempty_of_affineDim_pos hdim.ge)
    rw [ncard_isFacet_eq_fVector hdim.ge, hdim] at h3 ⊢
    rw [fVector_one hP] at h3 ⊢
    rw [hdim] at h4
    rw [show cyclicFaceNumber (N + 1) 1 1 = 2 from
      (cyclicFaceNumber_self_odd (n := N + 1) (k := 0) (by omega)).trans (by simp)]
    norm_num at h3
    omega
  · rw [ncard_isFacet_eq_fVector (by omega), hdim, fVector_cyclicPolytope ht h2 hd le_rfl]

/-- **Theorem 5.4.5** (p. 98). Let `n = N + 1 ≥ d + 1` points on the moment curve in `ℝ^d` be given,
`d ≥ 1`. The number of facets of their convex hull, which is the cyclic polytope with these vertices
for `d ≥ 2`, is `C(n - ⌊d/2⌋, ⌊d/2⌋) + C(n - ⌊d/2⌋ - 1, ⌊d/2⌋ - 1)` for even `d` and
`2 C(n - ⌊d/2⌋ - 1, ⌊d/2⌋)` for odd `d`. -/
theorem theorem_5_4_5 {N d : ℕ} {t : Fin (N + 1) → ℝ} (ht : StrictMono t) (h1 : 1 ≤ d)
    (hd : d ≤ N) :
    (Even d → {H | IsFacet (cyclicPolytope d t) H}.ncard =
      (N + 1 - d / 2).choose (d / 2) + (N + 1 - d / 2 - 1).choose (d / 2 - 1)) ∧
      (Odd d → {H | IsFacet (cyclicPolytope d t) H}.ncard =
        2 * (N + 1 - d / 2 - 1).choose (d / 2)) := by
  rw [ncard_isFacet_cyclicPolytope ht h1 hd]
  constructor
  · intro h
    obtain ⟨k, rfl⟩ := even_iff_exists_two_mul.1 h
    rw [cyclicFaceNumber_self_even (by omega) (by omega), show 2 * k / 2 = k by omega]
  · rintro ⟨k, rfl⟩
    rw [cyclicFaceNumber_self_odd (by omega), show (2 * k + 1) / 2 = k by omega]

/-- **The order of magnitude** (p. 98). For `d ≥ 2` and `n = N + 1 ≥ 2 d` the number of facets of a
cyclic polytope of dimension `d` with `n` vertices is between `(n / (2 k)) ^ k` and `2 n ^ k`, where
`k = ⌊d/2⌋`. -/
theorem page_98_order {N d : ℕ} {t : Fin (N + 1) → ℝ} (ht : StrictMono t) (h2 : 2 ≤ d)
    (hd : 2 * d ≤ N + 1) :
    (((N + 1 : ℕ) : ℝ) / (2 * (d / 2 : ℕ))) ^ (d / 2) ≤
        {H | IsFacet (cyclicPolytope d t) H}.ncard ∧
      {H | IsFacet (cyclicPolytope d t) H}.ncard ≤ 2 * (N + 1) ^ (d / 2) := by
  rw [ncard_isFacet_cyclicPolytope ht (by omega) (by omega)]
  exact ⟨div_pow_le_cyclicFaceNumber_self h2 hd, cyclicFaceNumber_self_le_two_mul_pow (by omega)⟩

end LecturesOnDiscreteGeometry

module

public import LecturesOnDiscreteGeometry.Chapter4.LineArrangementCounts
public import LecturesOnDiscreteGeometry.Chapter4.LineArrangements
public import TopComb.Cuttings.CuttingLemma
public import TopComb.Cuttings.CuttingLowerBounds

/-!
# Chapter 4: Cuttings of the plane

J. Matoušek, *Lectures on Discrete Geometry*, Sections 4.5 and 4.6, pp. 66 and 71.

A generalized triangle is an intersection of three closed half-planes; it may be unbounded. The
predicate `IsCutting H V r 𝒞` says that the finite family `𝒞` of generalized triangles with interior
points covers the plane and that the interior of each member meets at most `|V| / r` of the lines
`H i`, `i ∈ V`. That the members have disjoint interiors is stated separately.
-/

public section

open Module TopComb.AffineArrangement TopComb.Cuttings

namespace LecturesOnDiscreteGeometry

/-- **Cuttings** (p. 66). A `1/r`-cutting for the family of the lines `H i`, `i ∈ V`, is a finite
family of generalized triangles with interior points that cover the plane, such that the interior of
each of them meets at most `|V| / r` of the lines. A generalized triangle is an intersection of
three closed half-planes. -/
theorem page_66_cutting {ι : Type*} (H : ι → Set (EuclideanSpace ℝ (Fin 2))) (V : Finset ι) (r : ℝ)
    (𝒞 : Finset (Set (EuclideanSpace ℝ (Fin 2)))) :
    IsCutting H V r 𝒞 ↔
      (∀ Δ ∈ 𝒞, (interior Δ).Nonempty ∧ ∃ g₁ g₂ g₃ : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ,
        Δ = {x | 0 ≤ g₁ x} ∩ {x | 0 ≤ g₂ x} ∩ {x | 0 ≤ g₃ x}) ∧
      ⋃ Δ ∈ 𝒞, Δ = Set.univ ∧
      ∀ Δ ∈ 𝒞, ({i ∈ (V : Set ι) | (H i ∩ interior Δ).Nonempty}.ncard : ℝ) ≤ V.card / r := by
  have hd : finrank ℝ (EuclideanSpace ℝ (Fin 2)) + 1 = 3 := by simp
  have h1 : ∀ Δ : Set (EuclideanSpace ℝ (Fin 2)), IsGeneralizedSimplex Δ ↔
      ∃ g₁ g₂ g₃ : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ,
        Δ = {x | 0 ≤ g₁ x} ∩ {x | 0 ≤ g₂ x} ∩ {x | 0 ≤ g₃ x} := by
    intro Δ
    unfold IsGeneralizedSimplex
    rw [hd]
    constructor
    · rintro ⟨g, rfl⟩
      refine ⟨g 0, g 1, g 2, ?_⟩
      ext x
      simp [Fin.forall_fin_succ, and_assoc]
    · rintro ⟨g₁, g₂, g₃, rfl⟩
      refine ⟨![g₁, g₂, g₃], ?_⟩
      ext x
      simp [Fin.forall_fin_succ, and_assoc]
  have h2 : ∀ Δ, {i ∈ (V : Set ι) | (H i ∩ interior Δ).Nonempty}.ncard =
      (meetingInterior H V Δ).card := by
    intro Δ
    rw [← Set.ncard_coe_finset]
    congr 1
    ext i
    simp
  simp only [h2, ← h1]
  constructor
  · refine fun h => ⟨fun Δ hΔ => ⟨h.2 Δ hΔ, h.1 Δ hΔ⟩, Set.eq_univ_of_forall fun x => ?_, h.4⟩
    obtain ⟨Δ, hΔ, hx⟩ := h.3 x
    exact Set.mem_iUnion₂.2 ⟨Δ, hΔ, hx⟩
  · rintro ⟨h3, h4, h5⟩
    refine ⟨fun Δ hΔ => (h3 Δ hΔ).2, fun Δ hΔ => (h3 Δ hΔ).1, fun x => ?_, h5⟩
    obtain ⟨Δ, hΔ, hx⟩ := Set.mem_iUnion₂.1 (h4.ge (Set.mem_univ x))
    exact ⟨Δ, hΔ, hx⟩

/-- **Lemma 4.5.3, the cutting lemma** (p. 66). There is a constant `C`, such that for every set `L`
of `n` lines in the plane and every `r ≥ 1` the plane has a subdivision into at most `C r^2`
generalized triangles with disjoint interiors, such that the interior of each of them meets at most
`n / r` lines of `L`. The lines need not be in general position. (In the book `1 < r < n`.) -/
theorem lemma_4_5_3 : ∃ C : ℝ, 0 < C ∧
    ∀ (L : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))),
      (∀ ℓ ∈ L, finrank ℝ ℓ.direction = 1) → ∀ r : ℝ, 1 ≤ r →
        ∃ 𝒞 : Finset (Set (EuclideanSpace ℝ (Fin 2))),
          IsCutting (fun ℓ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) =>
            (ℓ : Set (EuclideanSpace ℝ (Fin 2)))) L r 𝒞 ∧
          (𝒞.card : ℝ) ≤ C * r ^ 2 ∧ (𝒞 : Set (Set (EuclideanSpace ℝ (Fin 2)))).PairwiseDisjoint
            interior := by
  obtain ⟨C, hC, h⟩ := exists_isCutting_affineSubspace 2
  refine ⟨C, hC, fun L hL r hr => h finrank_euclideanSpace_fin _ L (fun ℓ hℓ => ⟨?_, ?_⟩) r hr⟩
  · by_contra h0
    rw [Set.not_nonempty_iff_eq_empty, AffineSubspace.coe_eq_bot_iff] at h0
    have h1 := hL ℓ hℓ
    rw [h0, AffineSubspace.direction_bot, finrank_bot] at h1
    exact zero_ne_one h1
  · rw [hL ℓ hℓ]

/-- **The lower bound for cuttings** (Section 4.6, p. 71). For `n` lines in general position and
`1 ≤ r ≤ n` every `1/r`-cutting has at least `r^2 / 4` generalized triangles. -/
theorem page_71_lower_bound {n : ℕ} {f : Fin n → EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ}
    (h1 : ∀ i, (f i).linear ≠ 0)
    (h2 : ∀ i j, i ≠ j → ∃ v, {x | f i x = 0} ∩ {x | f j x = 0} = {v})
    (h3 : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → ∀ x, ¬(f i x = 0 ∧ f j x = 0 ∧ f k x = 0))
    {r : ℝ} (hr : 1 ≤ r) (hrn : r ≤ n) {𝒞 : Finset (Set (EuclideanSpace ℝ (Fin 2)))}
    (h𝒞 : IsCutting (fun i => {x | f i x = 0}) Finset.univ r 𝒞) : r ^ 2 / 4 ≤ 𝒞.card := by
  refine h𝒞.sq_div_four_le_card_of_le_ncard_regions finrank_euclideanSpace_fin ?_ hr
    (by rwa [Fintype.card_fin])
  have h4 := (page_43_general_position h1 h2 h3).2.2
  have h5 : {σ ∈ faces f | faceDim f σ = 2} ⊆ regions f := by
    rintro σ ⟨hσ, hd⟩
    have h6 := ((page_43_cells h1).1 σ hσ).1 hd
    obtain ⟨x, rfl⟩ := hσ
    exact ⟨x, fun i hi => h6 i (signVector_eq_zero_iff.2 hi), rfl⟩
  refine le_trans (le_of_eq ?_) (h4.symm.le.trans (Set.ncard_le_ncard h5 (Set.toFinite _)))
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Fintype.card_fin,
    Nat.choose_zero_right, Nat.choose_one_right]
  ring

end LecturesOnDiscreteGeometry

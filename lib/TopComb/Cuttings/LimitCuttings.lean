module

public import TopComb.Cuttings.CuttingLemma

@[expose] public section

/-!
# Limits of cuttings

If affine forms converge pointwise to the forms of a family of hyperplanes, and if all approximating
families have `1/r`-cuttings with at most `N` members, then so has the limit. This is the reduction
to general position: a family of hyperplanes is perturbed, and the cuttings for the perturbed
families converge along a subsequence after the bounding half-spaces are normalized.

## Main results

* `exists_isCutting_of_tendsto`: **limits of cuttings**.
* `IsCutting.preimage`: cuttings under linear isomorphisms.
* `IsCutting.of_subtype`: cuttings for a subfamily.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  p. 73.
-/

noncomputable section

open Module Set Filter Topology

namespace TopComb.Cuttings

open AffineArrangement

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type*} {r : ℝ}

/-- A cutting for the family of the sets `H i` with `i` in the subtype of `V`. -/
theorem IsCutting.of_subtype {H : ι → Set E} {V : Finset ι} {𝒞 : Finset (Set E)}
    (h : IsCutting (fun i : V => H i) Finset.univ r 𝒞) : IsCutting H V r 𝒞 := by
  refine ⟨h.1, h.2, h.3, fun Δ hΔ => ?_⟩
  have h1 := h.4 Δ hΔ
  rw [Finset.card_univ, Fintype.card_coe] at h1
  refine le_trans (Nat.cast_le.2 ?_) h1
  rw [← Finset.card_map (Function.Embedding.subtype (· ∈ V))]
  refine Finset.card_le_card fun i hi => ?_
  obtain ⟨hiV, hi⟩ := mem_meetingInterior.1 hi
  exact Finset.mem_map.2 ⟨⟨i, hiV⟩, mem_meetingInterior.2 ⟨Finset.mem_univ _, hi⟩, rfl⟩

open scoped Classical in
/-- **Cuttings under linear isomorphisms.** -/
theorem IsCutting.preimage {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (e : E ≃L[ℝ] F)
    {H : ι → Set F} {V : Finset ι} {𝒞 : Finset (Set F)} (h : IsCutting H V r 𝒞) :
    IsCutting (fun i => e ⁻¹' H i) V r (𝒞.image (e ⁻¹' ·)) := by
  have hint : ∀ Δ : Set F, interior (e ⁻¹' Δ) = e ⁻¹' interior Δ := fun Δ =>
    (e.toHomeomorph.preimage_interior Δ).symm
  refine ⟨fun Δ hΔ => ?_, fun Δ hΔ => ?_, fun x => ?_, fun Δ hΔ => ?_⟩
  · obtain ⟨Γ, hΓ, rfl⟩ := Finset.mem_image.1 hΔ
    obtain ⟨g, rfl⟩ := h.1 Γ hΓ
    refine ⟨fun i => (g (finCongr (by rw [e.toLinearEquiv.finrank_eq]) i)).comp
      e.toLinearEquiv.toLinearMap.toAffineMap, ?_⟩
    ext x
    constructor
    · exact fun hx i => hx _
    · intro hx i
      have h1 := hx ((finCongr (by rw [e.toLinearEquiv.finrank_eq])).symm i)
      simpa using h1
  · obtain ⟨Γ, hΓ, rfl⟩ := Finset.mem_image.1 hΔ
    obtain ⟨y, hy⟩ := h.2 Γ hΓ
    exact ⟨e.symm y, by rw [hint]; simpa using hy⟩
  · obtain ⟨Γ, hΓ, hx⟩ := h.3 (e x)
    exact ⟨_, Finset.mem_image_of_mem _ hΓ, hx⟩
  · obtain ⟨Γ, hΓ, rfl⟩ := Finset.mem_image.1 hΔ
    refine le_trans (Nat.cast_le.2 (Finset.card_le_card fun i hi => ?_)) (h.4 Γ hΓ)
    obtain ⟨hiV, x, hx, hx'⟩ := mem_meetingInterior.1 hi
    rw [hint] at hx'
    exact mem_meetingInterior.2 ⟨hiV, e x, hx, hx'⟩

open scoped Classical in
/-- Disjoint interiors under linear isomorphisms. -/
theorem pairwiseDisjoint_interior_preimage {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : E ≃L[ℝ] F) {𝒞 : Finset (Set F)} (h : (𝒞 : Set (Set F)).PairwiseDisjoint interior) :
    ((𝒞.image (e ⁻¹' ·) : Finset (Set E)) : Set (Set E)).PairwiseDisjoint interior := by
  intro Δ hΔ Δ' hΔ' hne
  obtain ⟨Γ, hΓ, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hΔ)
  obtain ⟨Γ', hΓ', rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hΔ')
  have h1 := h hΓ hΓ' fun h => hne (by rw [h])
  have hint : ∀ Δ : Set F, interior (e ⁻¹' Δ) = e ⁻¹' interior Δ := fun Δ =>
    (e.toHomeomorph.preimage_interior Δ).symm
  change Disjoint (interior (e ⁻¹' Γ)) (interior (e ⁻¹' Γ'))
  rw [hint, hint]
  exact Disjoint.preimage _ h1

variable [FiniteDimensional ℝ E]

/-- A generalized simplex with interior points is given by forms of norm `1`. -/
private theorem exists_normalized {Δ : Set E} (h : IsGeneralizedSimplex Δ)
    (hi : (interior Δ).Nonempty) : ∃ q : Fin (finrank ℝ E + 1) → (E →L[ℝ] ℝ) × ℝ,
      (∀ i, ‖q i‖ = 1) ∧ Δ = {x | ∀ i, 0 ≤ formOfPair (q i) x} := by
  obtain ⟨g, rfl⟩ := h
  have h1 : ∀ i, ∃ p : (E →L[ℝ] ℝ) × ℝ, ‖p‖ = 1 ∧ ∀ x, 0 ≤ formOfPair p x ↔ 0 ≤ g i x := by
    intro i
    by_cases h2 : ∃ x, g i x ≠ 0
    · obtain ⟨p, hp, c, hc, h3⟩ := exists_norm_eq_one h2
      exact ⟨p, hp, fun x => by rw [h3, mul_nonneg_iff_of_pos_left hc]⟩
    · push Not at h2
      refine ⟨(0, 1), by simp, fun x => ?_⟩
      simp [formOfPair_apply, h2 x]
  choose q hq hq' using h1
  refine ⟨q, hq, ?_⟩
  ext x
  exact forall_congr' fun i => (hq' i x).symm

/-- **Limits of cuttings** (J. Matoušek, *Lectures on Discrete Geometry*, p. 73): if the affine
forms `h' n i` converge pointwise to `h i`, `i ∈ V`, and for every `n` the hyperplanes `h' n i = 0`
have a `1/r`-cutting with at most `N` members whose interiors are disjoint, then the hyperplanes
`h i = 0` have such a cutting. -/
theorem exists_isCutting_of_tendsto {h : ι → E →ᵃ[ℝ] ℝ} {V : Finset ι}
    (hV : ∀ i ∈ V, ∃ x, h i x ≠ 0) {h' : ℕ → ι → E →ᵃ[ℝ] ℝ}
    (hlim : ∀ i ∈ V, ∀ x, Tendsto (fun n => h' n i x) atTop (𝓝 (h i x))) {N : ℕ}
    (H : ∀ n, ∃ 𝒞 : Finset (Set E), IsCutting (fun i => {x | h' n i x = 0}) V r 𝒞 ∧ 𝒞.card ≤ N ∧
      (𝒞 : Set (Set E)).PairwiseDisjoint interior) :
    ∃ 𝒞 : Finset (Set E), IsCutting (fun i => {x | h i x = 0}) V r 𝒞 ∧ 𝒞.card ≤ N ∧
      (𝒞 : Set (Set E)).PairwiseDisjoint interior := by
  classical
  -- the members of the cuttings, described by `N (d + 1)` forms of norm `1`
  have h1 : ∀ n, ∃ q : Fin N → Fin (finrank ℝ E + 1) → (E →L[ℝ] ℝ) × ℝ, (∀ k i, ‖q k i‖ = 1) ∧
      (∀ x, ∃ k, ∀ i, 0 ≤ formOfPair (q k i) x) ∧
      (∀ k m, k ≠ m → Disjoint {x | ∀ i, 0 < formOfPair (q k i) x}
        {x | ∀ i, 0 < formOfPair (q m i) x}) ∧
      ∀ k, ((V.filter fun a => ∃ x, h' n a x = 0 ∧
        ∀ i, 0 < formOfPair (q k i) x).card : ℝ) ≤ V.card / r := by
    intro n
    obtain ⟨𝒞, h2, h3, h4⟩ := H n
    obtain ⟨Δ₀, hΔ₀, -⟩ := h2.3 0
    have hnn : (0 : ℝ) ≤ V.card / r := (Nat.cast_nonneg _).trans (h2.4 Δ₀ hΔ₀)
    let e : 𝒞 ↪ Fin N := 𝒞.equivFin.toEmbedding.trans (Fin.castLEEmb h3)
    have h5 : ∀ k : Fin N, ∃ q : Fin (finrank ℝ E + 1) → (E →L[ℝ] ℝ) × ℝ, (∀ i, ‖q i‖ = 1) ∧
        (∀ Δ : 𝒞, e Δ = k → (Δ : Set E) = {x | ∀ i, 0 ≤ formOfPair (q i) x}) ∧
        ((∀ Δ : 𝒞, e Δ ≠ k) → {x | ∀ i, 0 ≤ formOfPair (q i) x} = ∅) := by
      intro k
      by_cases h6 : ∃ Δ : 𝒞, e Δ = k
      · obtain ⟨Δ, rfl⟩ := h6
        obtain ⟨q, hq, hq'⟩ := exists_normalized (h2.1 Δ Δ.2) (h2.2 Δ Δ.2)
        exact ⟨q, hq, fun Γ hΓ => by rw [e.injective hΓ, hq'], fun h => absurd rfl (h Δ)⟩
      · push Not at h6
        refine ⟨fun _ => (0, -1), fun _ => by simp, fun Δ hΔ => absurd hΔ (h6 Δ), fun _ => ?_⟩
        refine Set.eq_empty_of_forall_notMem fun x hx => ?_
        have h7 := hx 0
        norm_num [formOfPair_apply] at h7
    choose q hq1 hq2 hq3 using h5
    have hsub : ∀ k, {x | ∀ i, 0 < formOfPair (q k i) x} ⊆
        {x | ∀ i, 0 ≤ formOfPair (q k i) x} := fun k x hx i => (hx i).le
    have hpos : ∀ k, (∃ Δ : 𝒞, e Δ = k ∧
        {x | ∀ i, 0 < formOfPair (q k i) x} ⊆ interior (Δ : Set E)) ∨
        ((∀ Δ : 𝒞, e Δ ≠ k) ∧ {x | ∀ i, 0 < formOfPair (q k i) x} = ∅) := by
      intro k
      by_cases h6 : ∃ Δ : 𝒞, e Δ = k
      · obtain ⟨Δ, hΔ⟩ := h6
        refine .inl ⟨Δ, hΔ, interior_maximal ?_ (isOpen_setOf_pos _)⟩
        rw [hq2 k Δ hΔ]
        exact hsub k
      · push Not at h6
        exact .inr ⟨h6, Set.eq_empty_of_subset (hsub k) (hq3 k h6)⟩
    refine ⟨q, hq1, fun x => ?_, fun k m hkm => ?_, fun k => ?_⟩
    · obtain ⟨Δ, hΔ, hx⟩ := h2.3 x
      refine ⟨e ⟨Δ, hΔ⟩, ?_⟩
      rw [show Δ = _ from hq2 _ ⟨Δ, hΔ⟩ rfl] at hx
      exact hx
    · rcases hpos k with ⟨Δ, hΔ, h6⟩ | ⟨-, h6⟩
      swap
      · rw [h6]
        exact Set.empty_disjoint _
      rcases hpos m with ⟨Γ, hΓ, h7⟩ | ⟨-, h7⟩
      swap
      · rw [h7]
        exact Set.disjoint_empty _
      refine Disjoint.mono h6 h7 (h4 Δ.2 Γ.2 fun h8 => hkm ?_)
      rw [← hΔ, ← hΓ, Subtype.ext h8]
    · rcases hpos k with ⟨Δ, hΔ, h6⟩ | ⟨-, h6⟩
      · refine le_trans (Nat.cast_le.2 (Finset.card_le_card fun a ha => ?_)) (h2.4 Δ Δ.2)
        obtain ⟨haV, x, hx, hx'⟩ := Finset.mem_filter.1 ha
        exact mem_meetingInterior.2 ⟨haV, x, hx, h6 hx'⟩
      · rw [Finset.filter_eq_empty_iff.2 fun a _ => ?_, Finset.card_empty, Nat.cast_zero]
        · exact hnn
        · rintro ⟨x, -, hx⟩
          exact (h6.subset hx : x ∈ (∅ : Set E))
  choose q hq1 hq2 hq3 hq4 using h1
  -- a convergent subsequence
  obtain ⟨p, hp, φ, hφ, hlim'⟩ := (isCompact_univ_pi fun _ : Fin N => isCompact_univ_pi
    fun _ : Fin (finrank ℝ E + 1) => isCompact_sphere (0 : (E →L[ℝ] ℝ) × ℝ) 1).tendsto_subseq
    (x := q) fun n k _ i _ => mem_sphere_zero_iff_norm.2 (hq1 n k i)
  have hp0 : ∀ k i, p k i ≠ 0 := fun k i h0 => by
    have h2 := mem_sphere_zero_iff_norm.1 (hp k trivial i trivial)
    rw [h0, norm_zero] at h2
    exact zero_ne_one h2
  have hval : ∀ k i x, Tendsto (fun n => formOfPair (q (φ n) k i) x) atTop
      (𝓝 (formOfPair (p k i) x)) := fun k i x =>
    ((continuous_formOfPair x).tendsto _).comp
      ((tendsto_pi_nhds.1 ((tendsto_pi_nhds.1 hlim') k)) i)
  let C : Fin N → Set E := fun k => {x | ∀ i, 0 ≤ formOfPair (p k i) x}
  have hC : ∀ k, interior (C k) = {x | ∀ i, 0 < formOfPair (p k i) x} := fun k =>
    interior_setOf_nonneg fun i => exists_formOfPair_ne_zero (hp0 k i)
  have hint : ∀ k x, x ∈ interior (C k) →
      ∀ᶠ n in atTop, ∀ i, 0 < formOfPair (q (φ n) k i) x := fun k x hx => by
    rw [hC] at hx
    exact eventually_all.2 fun i => (hval k i x).eventually_const_lt (hx i)
  -- the limits cover the space
  have hcov : ∀ x, ∃ k, x ∈ C k := by
    intro x
    obtain ⟨k, hk⟩ := frequently_exists.1
      (Eventually.of_forall fun n => hq2 (φ n) x : ∀ᶠ n in atTop, _).frequently
    exact ⟨k, fun i => ge_of_tendsto_of_frequently (hval k i x) (hk.mono fun n hn => hn i)⟩
  have hdis : ∀ k m, k ≠ m → Disjoint (interior (C k)) (interior (C m)) := by
    intro k m hkm
    refine Set.disjoint_left.2 fun x hx hx' => ?_
    obtain ⟨n, h2, h3⟩ := ((hint k x hx).and (hint m x hx')).exists
    exact Set.disjoint_left.1 (hq3 (φ n) k m hkm) h2 h3
  -- the hyperplanes that meet the interior of a limit
  have hcard : ∀ k, ((meetingInterior (fun i => {x | h i x = 0}) V (C k)).card : ℝ) ≤
      V.card / r := by
    intro k
    have h2 : ∀ᶠ n in atTop, ∀ a : V, ({x | h a x = 0} ∩ interior (C k)).Nonempty →
        ∃ x, h' (φ n) a x = 0 ∧ ∀ i, 0 < formOfPair (q (φ n) k i) x := by
      refine eventually_all.2 fun a => ?_
      by_cases ha : ({x | h a x = 0} ∩ interior (C k)).Nonempty
      swap
      · exact .of_forall fun n hn => absurd hn ha
      obtain ⟨x, hx0, hx⟩ := ha
      have hx0 : h a x = 0 := hx0
      obtain ⟨u, hu⟩ := exists_linear_pos (hV a a.2) hx0
      -- points on both sides of the hyperplane
      have h3 : ∀ w : E, ∀ᶠ t : ℝ in 𝓝[>] 0, x + t • w ∈ interior (C k) := fun w => by
        have hc : Continuous fun t : ℝ => x + t • w := by fun_prop
        refine nhdsWithin_le_nhds (hc.tendsto 0 |>.eventually_mem ?_)
        simpa using isOpen_interior.mem_nhds hx
      obtain ⟨t, ⟨h4, h5⟩, ht⟩ := ((h3 u).and (h3 (-u)) |>.and self_mem_nhdsWithin).exists
      have ht : 0 < t := ht
      have h6 : 0 < h a (x + t • u) := by
        rw [map_add_smul, hx0, zero_add]
        exact mul_pos ht hu
      have h7 : h a (x + t • -u) < 0 := by
        rw [map_add_smul, hx0, zero_add, map_neg]
        nlinarith [mul_pos ht hu]
      have h8 := ((hlim a a.2 (x + t • u)).comp hφ.tendsto_atTop).eventually_const_lt h6
      have h9 := ((hlim a a.2 (x + t • -u)).comp hφ.tendsto_atTop).eventually_lt_const h7
      filter_upwards [h8, h9, hint k _ h4, hint k _ h5] with n h8 h9 h10 h11 _
      obtain ⟨z, hz, hz0⟩ := (convex_setOf_pos fun i =>
        formOfPair (q (φ n) k i)).isPreconnected.intermediate_value h11 h10
        (h' (φ n) a).continuous_of_finiteDimensional.continuousOn ⟨h9.le, h8.le⟩
      exact ⟨z, hz0, hz⟩
    obtain ⟨n, hn⟩ := h2.exists
    refine le_trans (Nat.cast_le.2 (Finset.card_le_card fun i hi => ?_)) (hq4 (φ n) k)
    obtain ⟨hiV, hi⟩ := mem_meetingInterior.1 hi
    exact Finset.mem_filter.2 ⟨hiV, hn ⟨i, hiV⟩ hi⟩
  -- the limits with interior points
  refine ⟨(Finset.univ.filter fun k => (interior (C k)).Nonempty).image C, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro Δ hΔ
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hΔ
    exact ⟨fun i => formOfPair (p k i), rfl⟩
  · intro Δ hΔ
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hΔ
    exact (Finset.mem_filter_univ k).1 hk
  · intro x
    have h2 := subset_biUnion_of_interior_nonempty (X := (Set.univ : Set E)) (by simp)
      Finset.univ (F := C) (fun k _ => isClosed_setOf_nonneg _) fun x _ => by
        obtain ⟨k, hk⟩ := hcov x
        exact Set.mem_iUnion₂.2 ⟨k, Finset.mem_univ k, hk⟩
    obtain ⟨k, ⟨-, hk⟩, hxk⟩ := Set.mem_iUnion₂.1 (h2 (Set.mem_univ x))
    exact ⟨C k, Finset.mem_image_of_mem C ((Finset.mem_filter_univ k).2 hk), hxk⟩
  · intro Δ hΔ
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hΔ
    exact hcard k
  · exact Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans_eq (Finset.card_fin N))
  · intro Δ hΔ Δ' hΔ' hne
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hΔ
    obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hΔ'
    exact hdis k m fun h => hne (by rw [h])

end TopComb.Cuttings

module

public import TopComb.Subdivisions.Flips
public import TopComb.Subdivisions.Section
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Local regularity of triangulations in the plane

Let `T` be a triangulation of a point configuration `a` that spans the plane.

* `le_regularSubdivision_of_isLocallyRegular`: **local regularity implies regularity**. Let `T` use
  all points. If for every two triangles `F ∪ {r}`, `F ∪ {s}` of `T` with a common edge `F` the
  lifted point of `s` does not lie below the plane through the lifted points of `F ∪ {r}`, then `T`
  refines the regular subdivision. For the squares of the norms this is the criterion of Delaunay.
* `exists_card_eq_three`: every cell of `T` belongs to a triangle.
* `eq_or_eq_of_common_edge`: an edge belongs to at most two triangles.

The proof of the local criterion follows the linear interpolation of the heights on the segment from
a point of a triangle in general position to a point of the configuration.

## References

* C. Lawson, *Transforming triangulations* (1972).
* J. De Loera, J. Rambau, F. Santos, *Triangulations. Structures for algorithms and applications*.
-/

@[expose] public section

open MeasureTheory Finset Module Topology
open Set (range)

namespace TopComb.Subdivisions

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {a : ι → E} {h : ι → ℝ} {x y : E}

/-! ### Points outside of finitely many subspaces -/

omit [Fintype ι] in
theorem exists_mem_forall_notMem {κ : Type*} [Finite κ] {U : Set E} (hU : IsOpen U) (hne : U.Nonempty)
    (L : κ → AffineSubspace ℝ E) (hL : ∀ k, L k ≠ ⊤) : ∃ x ∈ U, ∀ k, x ∉ L k := by
  borelize E
  by_contra H
  push Not at H
  have h1 : U ⊆ ⋃ k, (L k : Set E) := fun x hx => Set.mem_iUnion.2 (H x hx)
  have h2 : (Measure.addHaar : Measure E) U = 0 :=
    measure_mono_null h1 (measure_iUnion_null fun k => Measure.addHaar_affineSubspace _ _ (hL k))
  exact (hU.measure_pos _ hne).ne' h2

omit [FiniteDimensional ℝ E] in
theorem line_ne_top (hd : finrank ℝ E = 2) (x y : E) : line[ℝ, x, y] ≠ ⊤ := by
  intro H
  have h1 := congrArg AffineSubspace.direction H
  rw [direction_affineSpan, vectorSpan_pair, AffineSubspace.direction_top] at h1
  have h2 := finrank_span_le_card (R := ℝ) ({x -ᵥ y} : Set E)
  rw [h1, finrank_top, hd] at h2
  simp at h2

omit [FiniteDimensional ℝ E] in
theorem lineMap_lineMap_right' (x y : E) (t σ : ℝ) : AffineMap.lineMap
    (AffineMap.lineMap x y t : E) y σ =
    (AffineMap.lineMap x y (t + σ * (1 - t)) : E) := by
  simp only [AffineMap.lineMap_apply_module]
  module

omit [FiniteDimensional ℝ E] in
theorem lineMap_lineMap_left' (x y : E) (t σ : ℝ) : AffineMap.lineMap
    (AffineMap.lineMap x y t : E) x σ =
    (AffineMap.lineMap x y (t - σ * t) : E) := by
  simp only [AffineMap.lineMap_apply_module]
  module

namespace Subdivision

variable {T : Subdivision a} {C D F G : Finset ι} {r s : ι}

/-! ### The linear interpolation of heights -/

/-- The value at `x` of the linear interpolation of the heights `h` on the cells of a triangulation.
-/
noncomputable def interpolation (T : Subdivision a) (h : ι → ℝ) (x : E) : ℝ := ∑ i, T.coords x i * h i

theorem le_interpolation (hT : T.IsTriangulation) (hC : C ∈ T.cells)
    (hx : x ∈ convexHull ℝ (a '' (C : Set ι))) {ℓ : E →ᵃ[ℝ] ℝ} (hℓ : ∀ i ∈ C, ℓ (a i) ≤ h i) :
    ℓ x ≤ T.interpolation h x := by
  obtain ⟨w, hw, hwC⟩ := mem_convexHull_image_iff.1 hx
  rw [interpolation, coords_eq hT hC hw hwC, hw.affineMap_eq]
  refine sum_le_sum fun i _ => ?_
  by_cases hi : w i = 0
  · simp [hi]
  · exact mul_le_mul_of_nonneg_left (hℓ i (hwC i hi)) (hw.nonneg i)

theorem interpolation_eq (hT : T.IsTriangulation) (hC : C ∈ T.cells)
    (hx : x ∈ convexHull ℝ (a '' (C : Set ι))) {ℓ : E →ᵃ[ℝ] ℝ} (hℓ : ∀ i ∈ C, ℓ (a i) = h i) :
    T.interpolation h x = ℓ x := by
  refine le_antisymm ?_ (le_interpolation hT hC hx fun i hi => (hℓ i hi).le)
  have := le_interpolation (h := -h) hT hC hx (ℓ := -ℓ) fun i hi => (neg_le_neg (hℓ i hi).ge)
  simp only [interpolation, Pi.neg_apply, mul_neg, sum_neg_distrib] at this ⊢
  have h1 : (-ℓ) x = -ℓ x := rfl
  linarith

omit [FiniteDimensional ℝ E] in
theorem exists_affineMap_eq (hT : T.IsTriangulation) (hC : C ∈ T.cells) (h : ι → ℝ) :
    ∃ ℓ : E →ᵃ[ℝ] ℝ, ∀ i ∈ C, ℓ (a i) = h i :=
  exists_affineMap_of_forall_dependence fun z hz => by
    rw [affineIndependent_cell_iff.1 (hT C hC) z hz]
    simp

theorem continuousOn_interpolation (hT : T.IsTriangulation) (h : ι → ℝ) :
    ContinuousOn (T.interpolation h) (convexHull ℝ (range a)) := by
  have := continuousOn_pi.1 (continuousOn_coords hT)
  unfold interpolation
  exact continuousOn_finsetSum _ fun i _ => (this i).mul continuousOn_const

omit [Fintype ι] in
theorem card_le_three (hd : finrank ℝ E = 2) (hT : T.IsTriangulation) (hC : C ∈ T.cells) : #C ≤ 3 := by
  have h1 := (hT C hC).card_le_finrank_succ
  have h2 := (vectorSpan ℝ (range fun i : C => a i)).finrank_le
  rw [Fintype.card_coe] at h1
  omega

omit [FiniteDimensional ℝ E] in
/-- The beginning of a segment lies in one cell. -/
theorem exists_initial_cell (T : Subdivision a) (hx : x ∈ convexHull ℝ (range a))
    (hy : y ∈ convexHull ℝ (range a)) : ∃ D ∈ T.cells, ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      ∀ σ ∈ Set.Icc 0 δ, (AffineMap.lineMap x y σ : E) ∈ convexHull ℝ (a '' (D : Set ι)) := by
  have hcont : Continuous fun σ : ℝ => (AffineMap.lineMap x y σ : E) := AffineMap.lineMap_continuous
  have hIoc : ∀ᶠ σ in 𝓝[>] (0 : ℝ), σ ∈ Set.Ioc (0 : ℝ) 1 := Ioc_mem_nhdsGT one_pos
  have hex : ∃ D ∈ T.cells, ∃ᶠ σ in 𝓝[>] (0 : ℝ),
      (AffineMap.lineMap x y σ : E) ∈ convexHull ℝ (a '' (D : Set ι)) := by
    by_contra H
    push Not at H
    have h1 : ∀ᶠ σ in 𝓝[>] (0 : ℝ), ∀ D : Finset ι, D ∈ T.cells →
        (AffineMap.lineMap x y σ : E) ∉ convexHull ℝ (a '' (D : Set ι)) := by
      refine Filter.eventually_all.2 fun D => ?_
      by_cases hD : D ∈ T.cells
      · filter_upwards [H D hD] with σ hσ _ using hσ
      · exact .of_forall fun σ h => (hD h).elim
    obtain ⟨σ, h1, h2⟩ := (h1.and hIoc).exists
    obtain ⟨D, hD, hσD⟩ := T.exists_mem ((convex_convexHull ℝ (range a)).segment_subset hx hy
      (segment_eq_image_lineMap ℝ x y ▸ Set.mem_image_of_mem _ (Set.Ioc_subset_Icc_self h2)))
    exact h1 D hD hσD
  obtain ⟨D, hD, hfreq⟩ := hex
  have hconv := convex_convexHull ℝ (a '' (D : Set ι))
  have hclosed : IsClosed (convexHull ℝ (a '' (D : Set ι))) :=
    ((Set.toFinite _).isCompact_convexHull ℝ).isClosed
  have h0 : x ∈ convexHull ℝ (a '' (D : Set ι)) := by
    have h1 : Filter.Tendsto (fun σ : ℝ => (AffineMap.lineMap x y σ : E)) (𝓝[>] 0) (𝓝 x) := by
      have := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      simpa using this
    exact hclosed.mem_of_frequently_of_tendsto hfreq h1
  obtain ⟨δ, h1, h2⟩ := (hfreq.and_eventually hIoc).exists
  refine ⟨D, hD, δ, h2.1, h2.2, fun σ hσ => ?_⟩
  have h3 : (AffineMap.lineMap x y σ : E) =
      AffineMap.lineMap x (AffineMap.lineMap x y δ : E) (σ / δ) := by
    rw [AffineMap.lineMap_lineMap_right, div_mul_cancel₀ _ h2.1.ne']
  rw [h3]
  refine hconv.segment_subset h0 h1 (segment_eq_image_lineMap ℝ x _ ▸ Set.mem_image_of_mem _ ?_)
  exact ⟨div_nonneg hσ.1 h2.1.le, (div_le_one h2.1).2 hσ.2⟩

/-! ### Local regularity -/

/-- **The local criterion for regularity** in the plane: for two triangles `F ∪ {r}` and `F ∪ {s}`
with a common edge `F` the lifted point of `s` is not below the plane through the lifted points of
`F ∪ {r}`. -/
def IsLocallyRegular [DecidableEq ι] (T : Subdivision a) (h : ι → ℝ) : Prop :=
  ∀ (F : Finset ι) (r s : ι), #F = 2 → r ∉ F → s ∉ F → r ≠ s → insert r F ∈ T.cells →
    insert s F ∈ T.cells → ∀ ℓ : E →ᵃ[ℝ] ℝ, (∀ i ∈ insert r F, ℓ (a i) = h i) → ℓ (a s) ≤ h s

/-- Two cells with a common edge have a common support function. -/
private theorem exists_common_support [DecidableEq ι] (hd : finrank ℝ E = 2) (hT : T.IsTriangulation)
    (hl : T.IsLocallyRegular h) (hF : 2 ≤ #F) (hC : C ∈ T.cells) (hD : D ∈ T.cells) (hFC : F ⊆ C)
    (hFD : F ⊆ D) : ∃ ℓ : E →ᵃ[ℝ] ℝ, (∀ i ∈ F, ℓ (a i) = h i) ∧ (∀ i ∈ C, ℓ (a i) ≤ h i) ∧
      ∀ i ∈ D, ℓ (a i) ≤ h i := by
  by_cases h1 : C ⊆ D
  · obtain ⟨ℓ, hℓ⟩ := exists_affineMap_eq hT hD h
    exact ⟨ℓ, fun i hi => hℓ i (hFD hi), fun i hi => (hℓ i (h1 hi)).le, fun i hi => (hℓ i hi).le⟩
  by_cases h2 : D ⊆ C
  · obtain ⟨ℓ, hℓ⟩ := exists_affineMap_eq hT hC h
    exact ⟨ℓ, fun i hi => hℓ i (hFC hi), fun i hi => (hℓ i hi).le, fun i hi => (hℓ i (h2 hi)).le⟩
  have h3 := card_lt_card (hFC.ssubset_of_ne fun h => h1 (h ▸ hFD))
  have h4 := card_lt_card (hFD.ssubset_of_ne fun h => h2 (h ▸ hFC))
  have h5 := card_le_three hd hT hC
  have h6 := card_le_three hd hT hD
  obtain ⟨r, hr, rfl⟩ := exists_eq_insert_iff.2 ⟨hFC, by omega⟩
  obtain ⟨s, hs, rfl⟩ := exists_eq_insert_iff.2 ⟨hFD, by omega⟩
  obtain ⟨ℓ, hℓ⟩ := exists_affineMap_eq hT hC h
  refine ⟨ℓ, fun i hi => hℓ i (hFC hi), fun i hi => (hℓ i hi).le, fun i hi => ?_⟩
  rcases mem_insert.1 hi with rfl | hi
  · exact hl F r i (by omega) hr hs (fun h => h1 (h ▸ subset_rfl)) hC hD ℓ hℓ
  · exact (hℓ i (hFC hi)).le

/-- The plane through the lifted points of a triangle is not above the other lifted points. -/
private theorem le_of_isLocallyRegular [DecidableEq ι] (hd : finrank ℝ E = 2) (hT : T.IsTriangulation)
    (hl : T.IsLocallyRegular h) (hD : D ∈ T.cells) (hD3 : #D = 3) (hs : {s} ∈ T.cells)
    {ℓ : E →ᵃ[ℝ] ℝ} (hℓ : ∀ i ∈ D, ℓ (a i) = h i) : ℓ (a s) ≤ h s := by
  by_contra H
  push Not at H
  -- a point of the triangle in general position
  have hU : (interior (convexHull ℝ (a '' (D : Set ι)))).Nonempty := by
    rw [interior_convexHull_nonempty_iff_affineSpan_eq_top]
    have h1 : range (fun i : D => a i) = a '' (D : Set ι) := by
      rw [Set.image_eq_range]; rfl
    rw [← h1]
    exact (hT D hD).affineSpan_eq_top_iff_card_eq_finrank_add_one.2 (by rw [Fintype.card_coe, hD3, hd])
  obtain ⟨x, hxU, hx⟩ := exists_mem_forall_notMem isOpen_interior hU (fun q : ι => line[ℝ, a q, a s])
    fun q => line_ne_top hd _ _
  have hconv := convex_convexHull ℝ (range a)
  have hxD := interior_subset hxU
  have hxA : x ∈ convexHull ℝ (range a) := convexHull_mono (Set.image_subset_range _ _) hxD
  have hsA : a s ∈ convexHull ℝ (range a) := subset_convexHull ℝ _ (Set.mem_range_self s)
  let X : ℝ → E := fun t => AffineMap.lineMap x (a s) t
  have hX0 : X 0 = x := AffineMap.lineMap_apply_zero _ _
  have hX1 : X 1 = a s := AffineMap.lineMap_apply_one _ _
  have hXA (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : X t ∈ convexHull ℝ (range a) :=
    hconv.segment_subset hxA hsA (segment_eq_image_lineMap ℝ x (a s) ▸ Set.mem_image_of_mem _ ht)
  -- near `x` the interpolation is `ℓ`
  obtain ⟨w, hw, hwD⟩ := mem_intrinsicInterior_convexHull_iff.1 (interior_subset_intrinsicInterior hxU)
  obtain ⟨D', hD', δ, hδ, hδ1, hδD⟩ := exists_initial_cell T hxA hsA
  have hDD' : D = D' := by
    obtain ⟨v, hv, hvD⟩ := mem_convexHull_image_iff.1 (hδD 0 ⟨le_rfl, hδ.le⟩)
    rw [AffineMap.lineMap_apply_zero] at hv
    exact eq_of_subset_of_card_le (subset_of_isRep hD hD' hw hwD hv hvD)
      ((card_le_three hd hT hD').trans hD3.ge)
  subst hDD'
  set c := ℓ (a s) - h s with hc
  have hc0 : 0 < c := by linarith
  set η := c * δ / 2 with hη
  have hη0 : 0 < η := by positivity
  let ψ : ℝ → ℝ := fun t => T.interpolation h (X t) - ℓ (X t) + c * t + η * t ^ 2
  have hψ0 : ψ 0 = 0 := by
    simp only [ψ, hX0, interpolation_eq hT hD hxD hℓ]
    ring
  have hψ1 : ψ 1 = η := by
    have h1 : T.interpolation h (a s) = h s := by
      rw [interpolation, coords_eq hT hs (isRep_single a s) fun i hi => by
        by_contra h'
        rw [mem_singleton] at h'
        simp [h'] at hi]
      simp [Pi.single_apply]
    simp only [ψ, hX1, h1]
    ring
  have hψδ : η < ψ δ := by
    have h1 := interpolation_eq hT hD (hδD δ ⟨hδ.le, le_rfl⟩) hℓ
    have h2 : ψ δ = c * δ + η * δ ^ 2 := by
      change T.interpolation h (AffineMap.lineMap x (a s) δ) - ℓ
          (AffineMap.lineMap x (a s) δ) + _ + _ = _
      rw [h1]; ring
    have h3 : 0 < c * δ := by positivity
    have h4 : 0 < η * δ ^ 2 := by positivity
    linarith
  have hXc : Continuous X := AffineMap.lineMap_continuous
  have hψc : ContinuousOn ψ (Set.Icc 0 1) := by
    have h1 : ContinuousOn (fun t => T.interpolation h (X t)) (Set.Icc 0 1) :=
      (continuousOn_interpolation hT h).comp hXc.continuousOn fun t ht => hXA t ht
    have h2 : Continuous fun t => ℓ (X t) := ℓ.continuous_of_finiteDimensional.comp hXc
    exact ((h1.sub h2.continuousOn).add (by fun_prop)).add (by fun_prop)
  obtain ⟨t, ht, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, by simp⟩ hψc
  have hmaxδ : η < ψ t := hψδ.trans_le (hmax ⟨hδ.le, hδ1⟩)
  have ht0 : 0 < t := lt_of_le_of_ne ht.1 fun h => by
    rw [← h, hψ0] at hmaxδ
    exact lt_asymm hη0 hmaxδ
  have ht1 : t < 1 := lt_of_le_of_ne ht.2 fun h => by
    rw [h, hψ1] at hmaxδ
    exact lt_irrefl _ hmaxδ
  -- the cell with the point `X t` in its relative interior is not a vertex
  obtain ⟨B, hB, hXB⟩ := T.exists_mem (hXA t ht)
  obtain ⟨F, v, hF, hv, hvF⟩ := exists_carrier hXB
  have hne : F.Nonempty := by
    obtain ⟨i, hi⟩ := hv.exists_ne_zero
    exact ⟨i, (hvF i).1 hi⟩
  have hFT := T.mem_of_isCellFace hB hF hne
  have hF2 : 2 ≤ #F := by
    by_contra H'
    have h1 : #F = 1 := by have := hne.card_pos; omega
    obtain ⟨q, rfl⟩ := card_eq_one.1 h1
    have h2 : X t = a q := by
      have h3 : ∀ j, j ≠ q → v j = 0 := fun j hj => not_not.1 fun h => hj
          (mem_singleton.1 ((hvF j).1 h))
      have h4 : v q = 1 := by rw [← hv.sum_eq, Fintype.sum_eq_single q h3]
      rw [← hv.sum_smul, Fintype.sum_eq_single q fun j hj => by rw [h3 j hj, zero_smul], h4, one_smul]
    refine hx q ?_
    have h3 : AffineMap.lineMap (a s) (a q) (1 - t)⁻¹ = x := by
      rw [← h2]
      have h4 : (1 - t)⁻¹ * (1 - t) = 1 := inv_mul_cancel₀ (by linarith)
      simp only [X, AffineMap.lineMap_apply_module, smul_add, smul_smul, h4, one_smul]
      have h5 : (1 - t)⁻¹ * t = (1 - t)⁻¹ - 1 := by linarith
      rw [h5]
      module
    rw [← h3]
    exact AffineMap.lineMap_mem _ (right_mem_affineSpan_pair ℝ _ _) (left_mem_affineSpan_pair ℝ _ _)
  -- the cells on both sides
  obtain ⟨P, hP, δ₁, hδ₁, hδ₁1, hP'⟩ := exists_initial_cell T (hXA t ht) hsA
  obtain ⟨Q, hQ, δ₂, hδ₂, hδ₂1, hQ'⟩ := exists_initial_cell T (hXA t ht) hxA
  have hsub {K : Finset ι} (hK : K ∈ T.cells) (hXK : X t ∈ convexHull ℝ
      (a '' (K : Set ι))) : F ⊆ K := by
    obtain ⟨v', hv', hvK⟩ := mem_convexHull_image_iff.1 hXK
    exact subset_of_isRep hFT hK hv hvF hv' hvK
  obtain ⟨m, hmF, hmP, hmQ⟩ := exists_common_support hd hT hl hF2 hP hQ
    (hsub hP (by simpa using hP' 0 ⟨le_rfl, hδ₁.le⟩)) (hsub hQ (by simpa using hQ' 0 ⟨le_rfl, hδ₂.le⟩))
  set τ := min (δ₁ * (1 - t)) (δ₂ * t) with hτ
  have hτ0 : 0 < τ := lt_min (mul_pos hδ₁ (by linarith)) (mul_pos hδ₂ ht0)
  have hτ1 : τ ≤ 1 - t := (min_le_left _ _).trans (mul_le_of_le_one_left (by linarith) hδ₁1)
  have hτ2 : τ ≤ t := (min_le_right _ _).trans (mul_le_of_le_one_left ht0.le hδ₂1)
  have hplus : m (X (t + τ)) ≤ T.interpolation h (X (t + τ)) := by
    refine le_interpolation hT hP ?_ hmP
    have := hP' (τ / (1 - t)) ⟨div_nonneg hτ0.le (by linarith),
      (div_le_iff₀ (by linarith)).2 (min_le_left _ _)⟩
    rwa [lineMap_lineMap_right', div_mul_cancel₀ _ (by linarith)] at this
  have hminus : m (X (t - τ)) ≤ T.interpolation h (X (t - τ)) := by
    refine le_interpolation hT hQ ?_ hmQ
    have := hQ' (τ / t) ⟨div_nonneg hτ0.le ht0.le, (div_le_iff₀ ht0).2 (min_le_right _ _)⟩
    rwa [lineMap_lineMap_left', div_mul_cancel₀ _ ht0.ne'] at this
  have hmid : T.interpolation h (X t) = m (X t) :=
    interpolation_eq hT hFT (mem_convexHull_image_iff.2 ⟨v, hv, fun i => (hvF i).1⟩) hmF
  have haff (g : E →ᵃ[ℝ] ℝ) (u : ℝ) : g (X u) = g x + u * (g (a s) - g x) := by
    have h1 : g (X u) = AffineMap.lineMap (g x) (g (a s)) u := g.apply_lineMap _ _ _
    rw [h1, AffineMap.lineMap_apply_module, smul_eq_mul, smul_eq_mul]
    ring
  have h1 := hmax (show t + τ ∈ Set.Icc (0 : ℝ) 1 from ⟨by linarith, by linarith⟩)
  have h2 := hmax (show t - τ ∈ Set.Icc (0 : ℝ) 1 from ⟨by linarith, by linarith⟩)
  change ψ (t + τ) ≤ ψ t at h1
  change ψ (t - τ) ≤ ψ t at h2
  simp only [ψ] at h1 h2
  rw [hmid] at h1 h2
  rw [haff] at hplus hminus
  rw [haff ℓ, haff ℓ, haff m] at h1 h2
  have h3 : 0 < η * τ ^ 2 := by positivity
  nlinarith

/-- **Every cell of a triangulation in the plane belongs to a triangle.** -/
theorem exists_card_eq_three (hd : finrank ℝ E = 2) (hspan : affineSpan ℝ (range a) = ⊤)
    (hT : T.IsTriangulation) (hC : C ∈ T.cells) : ∃ D ∈ T.cells, C ⊆ D ∧ #D = 3 := by
  classical
  have hU : (interior (convexHull ℝ (range a))).Nonempty :=
    interior_convexHull_nonempty_iff_affineSpan_eq_top.2 hspan
  obtain ⟨y, hyU, hy⟩ := exists_mem_forall_notMem isOpen_interior hU
    (fun q : ι × ι => line[ℝ, a q.1, a q.2]) fun q => line_ne_top hd _ _
  obtain ⟨x, w, hw, hwC⟩ := exists_isRep_pos a (T.nonempty hC)
  obtain ⟨D, hD, δ, hδ, -, hδD⟩ := exists_initial_cell T (mem_convexHull_range_iff.2 ⟨w, hw⟩)
    (interior_subset hyU)
  have hx0 := hδD 0 ⟨le_rfl, hδ.le⟩
  rw [AffineMap.lineMap_apply_zero] at hx0
  obtain ⟨v, hv, hvD⟩ := mem_convexHull_image_iff.1 hx0
  refine ⟨D, hD, subset_of_isRep hC hD hw hwC hv hvD, ?_⟩
  by_contra H
  have h1 := card_le_three hd hT hD
  obtain ⟨p, q, hpq⟩ : ∃ p q, D ⊆ {p, q} := by
    have h2 := (T.nonempty hD).card_pos
    rcases (by omega : #D = 1 ∨ #D = 2) with h3 | h3
    · obtain ⟨p, rfl⟩ := card_eq_one.1 h3
      exact ⟨p, p, by simp⟩
    · obtain ⟨p, q, -, rfl⟩ := card_eq_two.1 h3
      exact ⟨p, q, subset_rfl⟩
  have hline : convexHull ℝ (a '' (D : Set ι)) ⊆ line[ℝ, a p, a q] := by
    refine (convexHull_subset_affineSpan _).trans (affineSpan_mono ℝ ?_)
    rintro _ ⟨i, hi, rfl⟩
    have := hpq hi
    rw [mem_insert, mem_singleton] at this
    rcases this with rfl | rfl <;> simp
  refine hy (p, q) ?_
  have h2 : AffineMap.lineMap x (AffineMap.lineMap x y δ : E) δ⁻¹ = y := by
    rw [AffineMap.lineMap_lineMap_right, inv_mul_cancel₀ hδ.ne', AffineMap.lineMap_apply_one]
  rw [← h2]
  exact AffineMap.lineMap_mem _ (hline hx0) (hline (hδD δ ⟨hδ.le, le_rfl⟩))

/-- **Local regularity implies regularity**, for triangulations in the plane that use all points. -/
theorem le_regularSubdivision_of_isLocallyRegular [DecidableEq ι] (hd : finrank ℝ E = 2)
    (hspan : affineSpan ℝ (range a) = ⊤) (hT : T.IsTriangulation) (hfull : ∀ i, {i} ∈ T.cells)
    (hl : T.IsLocallyRegular h) : T ≤ regularSubdivision a h := by
  intro C hC
  obtain ⟨D, hD, hCD, hD3⟩ := exists_card_eq_three hd hspan hT hC
  obtain ⟨ℓ, hℓ⟩ := exists_affineMap_eq hT hD h
  refine ⟨univ.filter fun i => ℓ (a i) = h i, mem_regularSubdivision_iff.2 ⟨?_, ℓ,
    fun i => le_of_isLocallyRegular hd hT hl hD hD3 (hfull i) hℓ, by simp⟩,
    hCD.trans fun i hi => by simpa using hℓ i hi⟩
  obtain ⟨i, hi⟩ := T.nonempty hD
  exact ⟨i, by simpa using hℓ i hi⟩

/-! ### Two simplices with a common facet -/

/-- A dependence of the points of two simplices with a common facet `F` has the same sign at both
opposite vertices. -/
theorem pos_of_common_facet [DecidableEq ι] (hT : T.IsTriangulation) (hne : F.Nonempty) (hrF : r ∉ F)
    (hsF : s ∉ F) (hrs : r ≠ s) (hr : insert r F ∈ T.cells) (hs : insert s F ∈ T.cells) {y : ι → ℝ}
    (hy : IsDependence a (insert s (insert r F)) y) (hys : 0 < y s) : 0 < y r := by
  have hy0 (i : ι) (h1 : i ≠ r) (h2 : i ≠ s) (h3 : i ∉ F) : y i = 0 := not_not.1 fun h => by
    have := hy.2.2 i h
    simp [h1, h2, h3] at this
  rcases lt_trichotomy (y r) 0 with hyr | hyr | hyr
  · exfalso
    obtain ⟨x, u, hu, huF⟩ := exists_isRep_pos a hne
    have hpos (i : ι) (hi : i ∈ F) : 0 < u i := lt_of_le_of_ne (hu.nonneg i) ((huF i).2 hi).symm
    have hur : u r = 0 := not_not.1 fun h => hrF ((huF r).1 h)
    have hus : u s = 0 := not_not.1 fun h => hsF ((huF s).1 h)
    set m := -y r with hm
    have hm0 : 0 < m := by linarith
    have hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ i : ι, i ∈ F → 0 < (1 - δ) * u i + δ / m * y i := by
      refine Filter.eventually_all.2 fun i => ?_
      by_cases hi : i ∈ F
      · have h1 : Filter.Tendsto (fun δ : ℝ => (1 - δ) * u i + δ / m * y i) (𝓝 0) (𝓝 (u i)) := by
          have : Continuous fun δ : ℝ => (1 - δ) * u i + δ / m * y i := by fun_prop
          simpa using this.tendsto 0
        filter_upwards [(h1.mono_left nhdsWithin_le_nhds).eventually (lt_mem_nhds (hpos i hi))] with
          δ hδ _ using hδ
      · exact .of_forall fun δ h => (hi h).elim
    obtain ⟨δ, h1, hδ0, hδ1⟩ := (hev.and (Ioo_mem_nhdsGT one_pos)).exists
    have hw := hu.combo (isRep_single a r) (sub_nonneg.2 hδ1.le) hδ0.le (sub_add_cancel 1 δ)
    set w : ι → ℝ := fun i => (1 - δ) * u i + δ * (Pi.single r 1 : ι → ℝ) i with hwdef
    have hval (i : ι) : w i = (1 - δ) * u i + δ * (Pi.single r 1 : ι → ℝ) i := rfl
    have hv : IsRep a (fun i => w i + δ / m * y i) ((1 - δ) • x + δ • a r) := by
      refine ⟨fun i => ?_, ?_, ?_⟩
      · rw [hval]
        by_cases hir : i = r
        · subst hir
          have : δ / m * y i = -δ := by
            have : y i = -m := by rw [hm, neg_neg]
            rw [this]; field_simp
          simp [hur, this]
        by_cases his : i = s
        · subst his
          simp only [hus, Pi.single_eq_of_ne hir, mul_zero, zero_add]
          positivity
        by_cases hi : i ∈ F
        · have := h1 i hi
          simp only [Pi.single_eq_of_ne hir, mul_zero, add_zero]
          exact this.le
        · have : u i = 0 := not_not.1 fun h => hi ((huF i).1 h)
          simp [this, hir, hy0 i hir his hi]
      · rw [sum_add_distrib, ← mul_sum, hy.1, mul_zero, add_zero]
        exact hw.sum_eq
      · simp_rw [add_smul, mul_smul]
        rw [sum_add_distrib, ← smul_sum, hy.2.1, smul_zero, add_zero]
        exact hw.sum_smul
    have h2 := eq_of_pos hr hs hw (fun i => ?_) hv fun i => ?_
    · have := h2 ▸ mem_insert_self r F
      rw [mem_insert] at this
      exact this.elim hrs hrF
    · rw [mem_insert]
      by_cases hir : i = r
      · subst hir
        simp [hur, hδ0.ne']
      · have : 1 - δ ≠ 0 := by linarith
        simp [hir, this, huF]
    · rw [hval, mem_insert]
      by_cases hir : i = r
      · subst hir
        have : δ / m * y i = -δ := by
          have : y i = -m := by rw [hm, neg_neg]
          rw [this]; field_simp
        simp [hur, this, hrs, hrF]
      by_cases his : i = s
      · subst his
        have : 0 < δ / m * y i := by positivity
        simp [hus, hir, this.ne']
      by_cases hi : i ∈ F
      · have := h1 i hi
        simp [hir, hi, this.ne']
      · have : u i = 0 := not_not.1 fun h => hi ((huF i).1 h)
        simp [this, hir, his, hi, hy0 i hir his hi]
  · have h1 := affineIndependent_cell_iff.1 (hT _ hs) y ⟨hy.1, hy.2.1, fun i hi => by
      have h2 := hy.2.2 i hi
      rw [mem_insert, mem_insert] at h2
      rw [mem_insert]
      rcases h2 with h2 | rfl | h2
      · exact .inl h2
      · exact (hi hyr).elim
      · exact .inr h2⟩
    exact (hys.ne' (congrFun h1 s)).elim
  · exact hyr

/-- Four points in the plane are affinely dependent. -/
private theorem exists_isDependence (hd : finrank ℝ E = 2) (hC : 3 < #C) :
    ∃ y, IsDependence a C y ∧ y ≠ 0 := by
  by_contra H
  push Not at H
  have h1 := (affineIndependent_cell_iff.2 H).card_le_finrank_succ
  have h2 := (vectorSpan ℝ (range fun i : C => a i)).finrank_le
  rw [Fintype.card_coe] at h1
  omega

/-- The dependence of the four points of two triangles with a common edge, positive at the opposite
vertices. -/
theorem exists_dependence_pos [DecidableEq ι] (hd : finrank ℝ E = 2) (hT : T.IsTriangulation)
    (hF : #F = 2) (hrF : r ∉ F) (hsF : s ∉ F) (hrs : r ≠ s) (hr : insert r F ∈ T.cells)
    (hs : insert s F ∈ T.cells) :
    ∃ y, IsDependence a (insert s (insert r F)) y ∧ 0 < y r ∧ 0 < y s := by
  have hne : F.Nonempty := card_pos.1 (by omega)
  obtain ⟨y, hy, hy0⟩ := exists_isDependence (a := a) hd (C := insert s (insert r F)) (by
    rw [card_insert_of_notMem (by simp [hrs.symm, hsF]), card_insert_of_notMem hrF]
    omega)
  have hys : y s ≠ 0 := fun h => hy0 (affineIndependent_cell_iff.1 (hT _ hr) y
      ⟨hy.1, hy.2.1, fun i hi =>
    (mem_insert.1 (hy.2.2 i hi)).resolve_left fun h' => hi (h' ▸ h)⟩)
  rcases hys.lt_or_gt with h | h
  · have hy' : IsDependence a (insert s (insert r F)) (-y) :=
      ⟨by simp [hy.1], by simp [hy.2.1], fun i hi => hy.2.2 i (by simpa using hi)⟩
    have h' : 0 < (-y) s := by simpa using h
    exact ⟨-y, hy', pos_of_common_facet hT hne hrF hsF hrs hr hs hy' h', h'⟩
  · exact ⟨y, hy, pos_of_common_facet hT hne hrF hsF hrs hr hs hy h, h⟩

/-- **An edge of a triangulation in the plane belongs to at most two triangles.** -/
theorem eq_or_eq_of_common_edge [DecidableEq ι] {t : ι} (hd : finrank ℝ E = 2) (hT : T.IsTriangulation)
    (hF : #F = 2) (hrF : r ∉ F) (hsF : s ∉ F) (htF : t ∉ F) (hrs : r ≠ s) (hr : insert r F ∈ T.cells)
    (hs : insert s F ∈ T.cells) (ht : insert t F ∈ T.cells) : t = r ∨ t = s := by
  by_contra H
  push Not at H
  have hne : F.Nonempty := card_pos.1 (by omega)
  obtain ⟨y, hy, hyr, hyt⟩ := exists_dependence_pos hd hT hF hrF htF H.1.symm hr ht
  obtain ⟨z, hz, hzr, hzs⟩ := exists_dependence_pos hd hT hF hrF hsF hrs hr hs
  have hys : y s = 0 := not_not.1 fun h => by
    have := hy.2.2 s h
    simp [H.2.symm, hrs.symm, hsF] at this
  have hzt : z t = 0 := not_not.1 fun h => by
    have := hz.2.2 t h
    simp [H.2, H.1, htF] at this
  have hv : IsDependence a (insert t (insert s F)) (z r • y - y r • z) := by
    refine ⟨?_, ?_, fun i hi => ?_⟩
    · simp [← mul_sum, hy.1, hz.1]
    · simp [sub_smul, mul_smul, ← smul_sum, hy.2.1, hz.2.1]
    · by_contra h
      simp only [mem_insert, not_or] at h
      by_cases hir : i = r
      · subst hir
        exact hi (by simp [mul_comm])
      · refine hi ?_
        have h1 : y i = 0 := not_not.1 fun h' => by
          have := hy.2.2 i h'
          simp [h.1, h.2.2, hir] at this
        have h2 : z i = 0 := not_not.1 fun h' => by
          have := hz.2.2 i h'
          simp [h.2.1, h.2.2, hir] at this
        simp [h1, h2]
  have h1 := pos_of_common_facet hT hne hsF htF H.2.symm hs ht hv (by
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hzt]
    nlinarith)
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hys] at h1
  nlinarith

end Subdivision

end TopComb.Subdivisions

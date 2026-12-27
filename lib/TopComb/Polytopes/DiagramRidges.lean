module

public import TopComb.Polytopes.SchlegelDiagrams
public import TauCeti.Analysis.Convex.Intrinsic

/-!
# Cells of codimension one in a subdivision of a polytope

Let `Γ` be a finite polyhedral complex whose underlying set `Q` is a polytope of dimension `d`.

* `TopComb.GeometricPolyhedralComplex.exists_superset_affineDim_eq`: **every cell lies in a cell of
  dimension `d`.**
* `TopComb.GeometricPolyhedralComplex.eq_of_same_side`: two `d`-dimensional cells that contain the
  same cell `R` of dimension `d - 1` and lie on the same side of it are equal. Hence at most two
  cells of dimension `d` contain `R` (`TopComb.GeometricPolyhedralComplex.eq_or_eq_of_ridge`).
* `TopComb.GeometricPolyhedralComplex.exists_ne_of_ridge`: **a cell of dimension `d - 1` that meets
  the relative interior of `Q` lies in two different cells of dimension `d`.**
* `TopComb.GeometricPolyhedralComplex.eq_of_isFacet_ridge`: **a facet of `Q` lies in at most one
  cell of dimension `d`.**
* `TopComb.GeometricPolyhedralComplex.IsDiagram.subset_boundary_iff`: in a `d`-diagram the
  cells in the relative boundary are the cells below a `(d - 1)`-cell that lies in only one
  `d`-cell. So the face poset of a diagram determines the cells in the boundary.

## References

* G. M. Ziegler, *Lectures on Polytopes*, Sections 5.1 and 5.3.
-/

@[expose] public section

open Set Convex TopComb.Polytopes Filter Topology

namespace TopComb.GeometricPolyhedralComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Γ : GeometricPolyhedralComplex E} {C C' D G R : Set E} {x z : E} {d : ℕ}

/-- **Moving from a relative interior point of a cell**: if the points `x + t (z - x)` with small
`t > 0` lie in the underlying set of a finite complex, where `x` is a relative interior point of a
cell `R`, then one of these points lies in a cell that contains `R`. -/
theorem exists_superset_of_eventually (hfin : Γ.cells.Finite) (hR : R ∈ Γ.cells)
    (hx : x ∈ intrinsicInterior ℝ R)
    (h : ∀ᶠ t : ℝ in 𝓝[>] 0, x + t • (z - x) ∈ ⋃₀ Γ.cells) :
    ∃ C ∈ Γ.cells, R ⊆ C ∧ ∃ t : ℝ, 0 < t ∧ x + t • (z - x) ∈ C := by
  -- the cells that do not contain `x` have a positive distance from `x`
  have h1 : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ C ∈ Γ.cells, x ∉ C → x + t • (z - x) ∉ C := by
    refine (hfin.eventually_all).2 fun C hC => ?_
    by_cases hxC : x ∈ C
    · exact Eventually.of_forall fun _ h => (h hxC).elim
    · have hcont : Continuous fun t : ℝ => x + t • (z - x) := by fun_prop
      have h2 : ∀ᶠ t : ℝ in 𝓝 0, x + t • (z - x) ∈ Cᶜ :=
        (hcont.tendsto' 0 x (by simp)).eventually
          ((Γ.isPolytope hC).isCompact.isClosed.isOpen_compl.mem_nhds hxC)
      exact (h2.filter_mono nhdsWithin_le_nhds).mono fun _ h _ => h
  obtain ⟨t, ⟨ht, ht1⟩, ht0⟩ := ((h.and h1).and
    (self_mem_nhdsWithin : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ioi 0)).exists
  obtain ⟨C, hC, htC⟩ := ht
  have hxC : x ∈ C := by_contra fun h => ht1 C hC h htC
  exact ⟨C, hC, subset_of_mem_intrinsicInterior hR hC hx hxC, t, ht0, htC⟩

omit [FiniteDimensional ℝ E] in
/-- If `x` lies in `R` and `z` does not lie in the affine hull of `R`, then the points
`x + t (z - x)` with `t ≠ 0` do not lie in the affine hull of `R`. -/
theorem notMem_of_notMem_affineSpan (hx : x ∈ R) (hz : z ∉ affineSpan ℝ R) {t : ℝ} (ht : t ≠ 0) :
    x + t • (z - x) ∉ affineSpan ℝ R := by
  intro h
  refine hz ?_
  have h1 := AffineMap.lineMap_mem (t⁻¹) (subset_affineSpan ℝ R hx) h
  rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_sub_cancel_left, smul_smul,
    inv_mul_cancel₀ ht, one_smul, sub_add_cancel] at h1
  exact h1

/-- A subset of a polytope of the same dimension has the same affine hull. -/
theorem affineSpan_eq_of_affineDim {A B : Set E} (h : A ⊆ B) (hne : A.Nonempty)
    (hd : affineDim B ≤ affineDim A) : affineSpan ℝ A = affineSpan ℝ B := by
  refine AffineSubspace.eq_of_direction_eq_of_nonempty_of_le ?_ (hne.affineSpan ℝ)
    (affineSpan_mono ℝ h)
  rw [direction_affineSpan, direction_affineSpan]
  exact Submodule.eq_of_le_of_finrank_le (vectorSpan_mono ℝ h) hd

/-- **Every cell lies in a cell of the dimension of the underlying polytope.** -/
theorem exists_superset_affineDim_eq (hfin : Γ.cells.Finite) (hconv : Convex ℝ (⋃₀ Γ.cells))
    (hd : affineDim (⋃₀ Γ.cells) = d) (hG : G ∈ Γ.cells) :
    ∃ C ∈ Γ.cells, G ⊆ C ∧ affineDim C = d := by
  obtain ⟨C, hGC, hCm⟩ := hfin.exists_le_maximal hG
  have hC := hCm.prop
  refine ⟨C, hC, hGC, ?_⟩
  refine (hd ▸ affineDim_mono (subset_sUnion_of_mem hC)).antisymm (not_lt.1 fun hlt => ?_)
  -- otherwise a point outside of the affine hull gives a larger cell
  obtain ⟨z, hz, hzC⟩ : ∃ z ∈ ⋃₀ Γ.cells, z ∉ affineSpan ℝ C := by
    by_contra! h
    have h1 : affineDim (⋃₀ Γ.cells) ≤ affineDim C := by
      rw [affineDim_def, affineDim_def, ← direction_affineSpan, ← direction_affineSpan]
      exact Submodule.finrank_mono (AffineSubspace.direction_le (affineSpan_le.2 h))
    omega
  obtain ⟨x, hx⟩ := (Γ.nonempty hC).intrinsicInterior (convex_of_mem hC)
  have hxC := intrinsicInterior_subset hx
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, x + t • (z - x) ∈ ⋃₀ Γ.cells := by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
    exact hconv.add_smul_sub_mem ⟨C, hC, hxC⟩ hz ⟨ht.1.le, ht.2.le⟩
  obtain ⟨D, hD, hCD, t, ht, htD⟩ := exists_superset_of_eventually hfin hC hx hev
  exact notMem_of_notMem_affineSpan hxC hzC ht.ne'
    (subset_affineSpan ℝ C (hCm.le_of_ge hD hCD htD))

/-- Coordinates with respect to a facet: a point `z` of the affine hull of a polytope `C` with the
facet `R` is `s (p - x) + r` with `r` in the affine hull of `R`, for points `x` of `R` and `p` of
`C \ R`. -/
theorem exists_eq_smul_add (hRC : IsFacet C R) (hx : x ∈ R) {p : E} (hp : p ∈ C) (hpR : p ∉ R)
    (hz : z ∈ affineSpan ℝ C) : ∃ s : ℝ, ∃ r ∈ affineSpan ℝ R, z = s • (p - x) + r := by
  rw [← affineSpan_insert_facet hRC hp hpR, ← affineSpan_insert_affineSpan,
    AffineSubspace.mem_affineSpan_insert_iff (subset_affineSpan ℝ R hx)] at hz
  simpa using hz

/-- **Two cells on the same side of a common facet are equal.** Let `R` be a facet of the cells `C`
and `D`, and let `x` be a relative interior point of `R`. If `D` contains a point
`s (p - x) + r` with `p ∈ C`, `s > 0` and `r` in the affine hull of `R`, then `C = D`. -/
theorem eq_of_same_side (hC : C ∈ Γ.cells) (hD : D ∈ Γ.cells) (hRC : IsFacet C R)
    (hRD : IsFacet D R) (hx : x ∈ intrinsicInterior ℝ R) {p r : E} {s : ℝ} (hs : 0 < s)
    (hp : p ∈ C) (hpR : p ∉ R) (hr : r ∈ affineSpan ℝ R) (h : s • (p - x) + r ∈ D) : C = D := by
  have hxR := intrinsicInterior_subset hx
  have hxC := hRC.1.subset hxR
  have hxD := hRD.1.subset hxR
  have hCconv := convex_of_mem hC
  -- the point `x + (t / (1 - t s)) (r - x)` lies in `R` for small `t > 0`
  have hcont : Tendsto (fun t : ℝ => t / (1 - t * s)) (𝓝[>] 0) (𝓝 0) := by
    have h1 : ContinuousAt (fun t : ℝ => t / (1 - t * s)) 0 := by
      refine ContinuousAt.div continuousAt_id (by fun_prop) (by simp)
    have h2 := h1.tendsto
    simp only [zero_div] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  have hev1 := hcont.eventually (TauCeti.eventually_add_smul_mem_of_mem_intrinsicInterior hx
    (show r - x ∈ (affineSpan ℝ R).direction from
      AffineSubspace.vsub_mem_direction hr (subset_affineSpan ℝ R hxR)))
  have hev2 : ∀ᶠ t : ℝ in 𝓝[>] 0, t * s < 1 ∧ t ≤ 1 := by
    have h1 : ContinuousAt (fun t : ℝ => t * s) 0 := by fun_prop
    have h2 : ∀ᶠ t : ℝ in 𝓝 0, t * s < 1 := h1.eventually (gt_mem_nhds (by simp))
    exact (h2.and (Iic_mem_nhds zero_lt_one)).filter_mono nhdsWithin_le_nhds
  obtain ⟨t, ⟨ht1, ht2, ht3⟩, ht0⟩ := ((hev1.and hev2).and
    (self_mem_nhdsWithin : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ioi 0)).exists
  have ht0 : 0 < t := ht0
  -- the common point outside of `R`
  set q := x + t • (s • (p - x) + r - x) with hq
  have hqD : q ∈ D := (convex_of_mem hD).add_smul_sub_mem hxD h ⟨ht0.le, ht3⟩
  have hts : 1 - t * s ≠ 0 := by linarith
  have hq' : q = (1 - t * s) • (x + (t / (1 - t * s)) • (r - x)) + (t * s) • p := by
    rw [hq, smul_add, smul_smul, mul_div_cancel₀ _ hts]
    module
  have hqC : q ∈ C := by
    rw [hq']
    exact hCconv (hRC.1.subset ht1) hp (by linarith) (by positivity) (by ring)
  have hqR : q ∉ R := by
    intro hqR
    refine hpR (inter_affineSpan_eq hRC.1 ▸ ⟨hp, ?_⟩)
    have h1 := subset_affineSpan ℝ R ht1
    have h2 := AffineMap.lineMap_mem (t * s)⁻¹ h1 (subset_affineSpan ℝ R hqR)
    have hts0 : t * s ≠ 0 := by positivity
    have h3 : AffineMap.lineMap (x + (t / (1 - t * s)) • (r - x)) q (t * s)⁻¹ = p := by
      rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, hq']
      set w := x + (t / (1 - t * s)) • (r - x)
      have h4 : (1 - t * s) • w + (t * s) • p - w = (t * s) • (p - w) := by module
      rw [h4, smul_smul, inv_mul_cancel₀ hts0, one_smul, sub_add_cancel]
    rwa [h3] at h2
  have hRCD : R ⊆ C ∩ D := subset_inter hRC.1.subset hRD.1.subset
  have h1 : C ∩ D = C := by
    by_contra h
    exact hqR ((hRC.eq_of_subset (Γ.isPolytope hC) (Γ.isFace_inter hC hD) h hRCD).symm ▸ ⟨hqC, hqD⟩)
  have h2 : D ∩ C = D := by
    by_contra h
    exact hqR ((hRD.eq_of_subset (Γ.isPolytope hD) (Γ.isFace_inter hD hC) h
      (inter_comm C D ▸ hRCD)).symm ▸ ⟨hqD, hqC⟩)
  rw [← h1, inter_comm, h2]

omit [FiniteDimensional ℝ E] in
/-- A cell of dimension `d - 1` is a facet of the cells of dimension `d` that contain it. -/
theorem isFacet_of_affineDim (hR : R ∈ Γ.cells) (hC : C ∈ Γ.cells) (hRC : R ⊆ C)
    (hdR : affineDim R + 1 = d) (hdC : affineDim C = d) : IsFacet C R :=
  ⟨isFace_of_subset hR hC hRC, Γ.nonempty hR, fun h => by rw [h] at hdR; omega, by omega⟩

/-- **At most two cells of dimension `d` contain a given cell of dimension `d - 1`.** -/
theorem eq_or_eq_of_ridge (hd : affineDim (⋃₀ Γ.cells) = d) (hR : R ∈ Γ.cells)
    (hdR : affineDim R + 1 = d) (hC : C ∈ Γ.cells) (hRC : R ⊆ C) (hdC : affineDim C = d)
    (hC' : C' ∈ Γ.cells) (hRC' : R ⊆ C') (hdC' : affineDim C' = d) (hne : C ≠ C')
    (hD : D ∈ Γ.cells) (hRD : R ⊆ D) (hdD : affineDim D = d) : D = C ∨ D = C' := by
  obtain ⟨x, hx⟩ := (Γ.nonempty hR).intrinsicInterior (convex_of_mem hR)
  have hxR := intrinsicInterior_subset hx
  have hspan : ∀ {K}, K ∈ Γ.cells → affineDim K = d → ∀ z ∈ K, z ∈ affineSpan ℝ C := by
    intro K hK _ z hz
    rw [affineSpan_eq_of_affineDim (subset_sUnion_of_mem hC) (Γ.nonempty hC) (by omega)]
    exact subset_affineSpan ℝ _ ⟨K, hK, hz⟩
  have hfC := isFacet_of_affineDim hR hC hRC hdR hdC
  have hfC' := isFacet_of_affineDim hR hC' hRC' hdR hdC'
  have hfD := isFacet_of_affineDim hR hD hRD hdR hdD
  have hout : ∀ {K}, IsFacet K R → ∃ p ∈ K, p ∉ R := fun h => by
    by_contra! h'
    exact h.2.2.1 (h.1.subset.antisymm h')
  obtain ⟨p, hp, hpR⟩ := hout hfC
  obtain ⟨p', hp', hpR'⟩ := hout hfC'
  obtain ⟨q, hq, hqR⟩ := hout hfD
  obtain ⟨s', r', hr', hs'⟩ := exists_eq_smul_add hfC hxR hp hpR (hspan hC' hdC' p' hp')
  obtain ⟨s, r, hr, hs⟩ := exists_eq_smul_add hfC hxR hp hpR (hspan hD hdD q hq)
  have hs0 : s ≠ 0 := by
    rintro rfl
    rw [zero_smul, zero_add] at hs
    exact hqR (inter_affineSpan_eq hfD.1 ▸ ⟨hq, hs ▸ hr⟩)
  have hs0' : s' ≠ 0 := by
    rintro rfl
    rw [zero_smul, zero_add] at hs'
    exact hpR' (inter_affineSpan_eq hfC'.1 ▸ ⟨hp', hs' ▸ hr'⟩)
  have hneg : s' < 0 := by
    refine lt_of_le_of_ne (not_lt.1 fun h => hne ?_) hs0'
    exact eq_of_same_side hC hC' hfC hfC' hx h hp hpR hr' (hs' ▸ hp')
  rcases hs0.lt_or_gt with h | h
  · right
    -- coordinates with respect to `p'`
    have hrr : r - (s / s') • (r' - x) ∈ affineSpan ℝ R := by
      have h1 : r' - x ∈ (affineSpan ℝ R).direction :=
        AffineSubspace.vsub_mem_direction hr' (subset_affineSpan ℝ R hxR)
      have h2 := AffineSubspace.vadd_mem_of_mem_direction
        (Submodule.smul_mem _ (-(s / s')) h1) hr
      rw [vadd_eq_add] at h2
      convert h2 using 1
      module
    refine (eq_of_same_side hC' hD hfC' hfD hx (div_pos_of_neg_of_neg h hneg) hp' hpR' hrr ?_).symm
    convert hq using 1
    have h3 : (s / s') • (p' - x) = s • (p - x) + (s / s') • (r' - x) := by
      rw [hs', add_sub_assoc, smul_add, smul_smul, div_mul_cancel₀ _ hs0']
    rw [h3, hs]
    abel
  · left
    exact (eq_of_same_side hC hD hfC hfD hx h hp hpR hr (hs ▸ hq)).symm

/-- **A cell of dimension `d - 1` with a point in the relative interior of the underlying polytope
lies in two different cells of dimension `d`.** -/
theorem exists_ne_of_ridge (hfin : Γ.cells.Finite) (hQ : IsPolytope (⋃₀ Γ.cells))
    (hd : affineDim (⋃₀ Γ.cells) = d) (hR : R ∈ Γ.cells) (hdR : affineDim R + 1 = d)
    (hint : ¬ R ⊆ ⋃₀ Γ.cells \ intrinsicInterior ℝ (⋃₀ Γ.cells)) :
    ∃ C ∈ Γ.cells, ∃ C' ∈ Γ.cells, C ≠ C' ∧ R ⊆ C ∧ R ⊆ C' ∧ affineDim C = d ∧
      affineDim C' = d := by
  obtain ⟨C, hC, hRC, hdC⟩ := exists_superset_affineDim_eq hfin hQ.convex hd hR
  have hfC := isFacet_of_affineDim hR hC hRC hdR hdC
  obtain ⟨x, hx⟩ := (Γ.nonempty hR).intrinsicInterior (convex_of_mem hR)
  have hxR := intrinsicInterior_subset hx
  have hxQ : x ∈ ⋃₀ Γ.cells := ⟨R, hR, hxR⟩
  -- the point `x` lies in the relative interior of the underlying polytope
  have hxi : x ∈ intrinsicInterior ℝ (⋃₀ Γ.cells) := by
    by_contra h
    rw [mem_intrinsicInterior_iff hQ hxQ] at h
    push Not at h
    obtain ⟨K, hK, hxK, hKQ⟩ := h
    have h1 := (mem_intrinsicInterior_iff (Γ.isPolytope hR) hxR).1 hx _
      (hK.inter_of_subset (subset_sUnion_of_mem hR)) ⟨hxK, hxR⟩
    exact hint ((inter_eq_right.1 h1).trans (subset_diff_intrinsicInterior hQ hK hKQ))
  obtain ⟨p, hp, hpR⟩ : ∃ p ∈ C, p ∉ R := by
    by_contra! h'
    exact hfC.2.2.1 (hfC.1.subset.antisymm h')
  have hpR' : p ∉ affineSpan ℝ R := fun h => hpR (inter_affineSpan_eq hfC.1 ▸ ⟨hp, h⟩)
  -- move from `x` in the direction opposite to `p`
  set z := x - (p - x) with hz
  have hzx : z - x = -(p - x) := by rw [hz]; abel
  have hzR : z ∉ affineSpan ℝ R := by
    intro h
    have := notMem_of_notMem_affineSpan hxR hpR' (t := -1) (by norm_num)
    rw [neg_smul, one_smul, ← sub_eq_add_neg] at this
    exact this h
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, x + t • (z - x) ∈ ⋃₀ Γ.cells := by
    refine (TauCeti.eventually_add_smul_mem_of_mem_intrinsicInterior hxi ?_).filter_mono
      nhdsWithin_le_nhds
    rw [hzx]
    exact Submodule.neg_mem _ (AffineSubspace.vsub_mem_direction
      (subset_affineSpan ℝ _ ⟨C, hC, hp⟩) (subset_affineSpan ℝ _ hxQ))
  obtain ⟨C', hC', hRC', t, ht, htC'⟩ := exists_superset_of_eventually hfin hR hx hev
  have hne : R ≠ C' := fun h => notMem_of_notMem_affineSpan hxR hzR ht.ne'
    (subset_affineSpan ℝ R (h ▸ htC'))
  have hdC' : affineDim C' = d := by
    have h1 := affineDim_lt_of_isFace_ne (convex_of_mem hC') (isFace_of_subset hR hC' hRC')
      (Γ.nonempty hR) hne
    have h2 := affineDim_mono (subset_sUnion_of_mem hC')
    omega
  refine ⟨C, hC, C', hC', ?_, hRC, hRC', hdC, hdC'⟩
  rintro rfl
  -- otherwise `x` lies between two points of `C`, and both belong to the face `R`
  obtain ⟨g, hg, hRg⟩ := exists_affineMap_of_isFace hfC.1
  have hgx : g x = 0 := (hRg.subset hxR).2
  have h1 : g p ≤ 0 := hg p hp
  have h2 : g (x + t • (z - x)) = -t * g p := by
    have h3 : x + t • (z - x) = AffineMap.lineMap x p (-t) := by
      rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, hzx]
      module
    rw [h3, AffineMap.apply_lineMap, AffineMap.lineMap_apply, hgx]
    simp
  have h3 := hg _ htC'
  rw [h2] at h3
  have h4 : g p = 0 := h1.antisymm (by nlinarith)
  exact hpR (hRg.symm.subset ⟨hp, h4⟩)

/-- **A facet of the underlying polytope lies in at most one cell of dimension `d`.** -/
theorem eq_of_isFacet_ridge (hd : affineDim (⋃₀ Γ.cells) = d) (hR : R ∈ Γ.cells)
    (hRQ : IsFacet (⋃₀ Γ.cells) R) (hC : C ∈ Γ.cells) (hRC : R ⊆ C) (hdC : affineDim C = d)
    (hD : D ∈ Γ.cells) (hRD : R ⊆ D) (hdD : affineDim D = d) : C = D := by
  have hdR : affineDim R + 1 = d := by have := hRQ.2.2.2; omega
  obtain ⟨x, hx⟩ := (Γ.nonempty hR).intrinsicInterior (convex_of_mem hR)
  have hxR := intrinsicInterior_subset hx
  have hfC := isFacet_of_affineDim hR hC hRC hdR hdC
  have hfD := isFacet_of_affineDim hR hD hRD hdR hdD
  obtain ⟨p, hp, hpR⟩ : ∃ p ∈ C, p ∉ R := by
    by_contra! h'
    exact hfC.2.2.1 (hfC.1.subset.antisymm h')
  obtain ⟨q, hq, hqR⟩ : ∃ q ∈ D, q ∉ R := by
    by_contra! h'
    exact hfD.2.2.1 (hfD.1.subset.antisymm h')
  have hqC : q ∈ affineSpan ℝ C := by
    rw [affineSpan_eq_of_affineDim (subset_sUnion_of_mem hC) (Γ.nonempty hC) (by omega)]
    exact subset_affineSpan ℝ _ ⟨D, hD, hq⟩
  obtain ⟨s, r, hr, hs⟩ := exists_eq_smul_add hfC hxR hp hpR hqC
  -- the inequality of the facet shows that `s > 0`
  obtain ⟨g, hg, hRg⟩ := exists_affineMap_of_isFace hRQ.1
  have hg0 : ∀ z ∈ affineSpan ℝ R, g z = 0 := fun z hz =>
    eq_zero_of_mem_affineSpan ⟨g, g.continuous_of_finiteDimensional⟩ (S := R)
      (fun w hw => (hRg.subset hw).2) hz
  have hneg : ∀ z ∈ ⋃₀ Γ.cells, z ∉ R → g z < 0 := fun z hz hzR =>
    (hg z hz).lt_of_ne fun h => hzR (hRg.symm.subset ⟨hz, h⟩)
  have h1 : g q = s * g p := by
    have h2 : q = s • (p - x) +ᵥ r := hs
    rw [h2, g.map_vadd, map_smul, hg0 r hr, ← vsub_eq_sub, g.linear_apply_vsub, hg0 x
      (subset_affineSpan ℝ R hxR)]
    simp
  have h2 := hneg q ⟨D, hD, hq⟩ hqR
  have h3 := hneg p ⟨C, hC, hp⟩ hpR
  rw [h1] at h2
  have h4 : 0 < s := by
    by_contra! h
    linarith [mul_nonneg_of_nonpos_of_nonpos h h3.le]
  exact eq_of_same_side hC hD hfC hfD hx h4 hp hpR hr (hs ▸ hq)

/-- **The cells in the boundary of a diagram**: a cell of a `d`-diagram lies in the relative
boundary if and only if it lies in a `(d - 1)`-cell that is contained in only one
`d`-cell. -/
theorem IsDiagram.subset_boundary_iff (h : Γ.IsDiagram d) (hG : G ∈ Γ.cells) :
    G ⊆ ⋃₀ Γ.cells \ intrinsicInterior ℝ (⋃₀ Γ.cells) ↔
      ∃ R ∈ Γ.cells, G ⊆ R ∧ affineDim R + 1 = d ∧
        ∀ C ∈ Γ.cells, ∀ D ∈ Γ.cells, R ⊆ C → R ⊆ D → affineDim C = d → affineDim D = d →
          C = D := by
  constructor
  · intro hG'
    obtain ⟨h1, h2, h3⟩ := h.mem_cells_and_subset_iff.1 ⟨hG, hG'⟩
    obtain ⟨R, hR, hGR⟩ := exists_isFacet_superset h.isPolytope h1 h2 h3
    have hRΓ := (h.mem_cells_and_subset_iff.2 ⟨hR.1, hR.2.1, hR.2.2.1⟩).1
    refine ⟨R, hRΓ, hGR, ?_, fun C hC D hD hRC hRD hdC hdD =>
      eq_of_isFacet_ridge h.affineDim_eq hRΓ hR hC hRC hdC hD hRD hdD⟩
    have h4 := hR.2.2.2
    have h5 := h.affineDim_eq
    omega
  · rintro ⟨R, hR, hGR, hdR, hR1⟩
    refine hGR.trans (by_contra fun hint => ?_)
    obtain ⟨C, hC, C', hC', hne, hRC, hRC', hdC, hdC'⟩ :=
      exists_ne_of_ridge h.finite h.isPolytope h.affineDim_eq hR hdR hint
    exact hne (hR1 C hC C' hC' hRC hRC' hdC hdC')

end TopComb.GeometricPolyhedralComplex

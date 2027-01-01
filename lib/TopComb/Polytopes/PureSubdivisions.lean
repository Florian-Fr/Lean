module

public import TopComb.Polytopes.ComplexConstructions

/-!
# Polyhedral complexes with convex underlying set are pure

* `TopComb.GeometricPolyhedralComplex.affineSpan_eq_of_maximal`: if the underlying set of a finite
  polyhedral complex is convex, then every maximal cell has the affine hull of the underlying set;
* `TopComb.GeometricPolyhedralComplex.isPureOfDim_of_convex`: hence the complex is pure, of the
  dimension of its underlying set. This applies to all subdivisions of polytopes.
-/

@[expose] public section

open Set Convex Filter Topology TopComb.Polytopes

namespace TopComb.GeometricPolyhedralComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Γ : GeometricPolyhedralComplex E}

/-- Let `x` be a point of the underlying set of a finite complex with convex underlying set. For
every point `y` of the underlying set some cell contains `x` and a point `(1 - ε) x + ε y` with
`0 < ε ≤ 1`. -/
theorem exists_cell_lineMap_mem (hfin : Γ.cells.Finite) (hconv : Convex ℝ (⋃₀ Γ.cells)) {x y : E}
    (hx : x ∈ ⋃₀ Γ.cells) (hy : y ∈ ⋃₀ Γ.cells) :
    ∃ D ∈ Γ.cells, x ∈ D ∧ ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ AffineMap.lineMap x y ε ∈ D := by
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ D ∈ Γ.cells, AffineMap.lineMap x y ε ∈ D → x ∈ D := by
    refine hfin.eventually_all.2 fun D hD => ?_
    by_cases hxD : x ∈ D
    · exact Eventually.of_forall fun _ _ => hxD
    · have hc : ContinuousAt (fun ε : ℝ => AffineMap.lineMap x y ε) 0 := by fun_prop
      have h1 : ∀ᶠ ε in 𝓝 (0 : ℝ), AffineMap.lineMap x y ε ∈ Dᶜ := hc.eventually_mem
        ((Γ.isPolytope hD).isCompact.isClosed.isOpen_compl.mem_nhds (by simpa using hxD))
      exact (h1.filter_mono nhdsWithin_le_nhds).mono fun ε h h' => (h h').elim
  obtain ⟨ε, h1, h2⟩ := (hev.and (Ioc_mem_nhdsGT zero_lt_one)).exists
  obtain ⟨D, hD, hmem⟩ := hconv.lineMap_mem hx hy ⟨h2.1.le, h2.2⟩
  exact ⟨D, hD, h1 D hD hmem, ε, h2.1, h2.2, hmem⟩

variable [FiniteDimensional ℝ E]

/-- **Maximal cells have full dimension.** If the underlying set of a finite polyhedral complex is
convex, then the affine hull of every maximal cell is the affine hull of the underlying set. -/
theorem affineSpan_eq_of_maximal (hfin : Γ.cells.Finite) (hconv : Convex ℝ (⋃₀ Γ.cells)) {C : Set E}
    (hC : Maximal (· ∈ Γ.cells) C) : affineSpan ℝ C = affineSpan ℝ (⋃₀ Γ.cells) := by
  refine le_antisymm (affineSpan_mono ℝ (subset_sUnion_of_mem hC.prop)) (affineSpan_le.2 ?_)
  intro y hy
  obtain ⟨x, hx⟩ := (Γ.nonempty hC.prop).intrinsicInterior (Γ.isPolytope hC.prop).convex
  have hxC := intrinsicInterior_subset hx
  obtain ⟨D, hD, hxD, ε, hε, -, hεD⟩ :=
    exists_cell_lineMap_mem hfin hconv ⟨C, hC.prop, hxC⟩ hy
  have h1 : C ∩ D = C := (mem_intrinsicInterior_iff (Γ.isPolytope hC.prop) hxC).1 hx _
    (Γ.isFace_inter hC.prop hD) ⟨hxC, hxD⟩
  have h2 : C = D := hC.eq_of_le hD (inter_eq_left.1 h1)
  subst h2
  have h3 := AffineMap.lineMap_mem (ε⁻¹) (subset_affineSpan ℝ C hxD) (subset_affineSpan ℝ C hεD)
  rwa [AffineMap.lineMap_lineMap_right, inv_mul_cancel₀ hε.ne', AffineMap.lineMap_apply_one] at h3

/-- **Purity of subdivisions**: a finite polyhedral complex with convex underlying set is pure, and
the dimension of the maximal cells is the dimension of the underlying set. -/
theorem affineDim_eq_of_maximal (hfin : Γ.cells.Finite) (hconv : Convex ℝ (⋃₀ Γ.cells)) {C : Set E}
    (hC : Maximal (· ∈ Γ.cells) C) : affineDim C = affineDim (⋃₀ Γ.cells) := by
  rw [affineDim_def, affineDim_def, ← direction_affineSpan, ← direction_affineSpan,
    affineSpan_eq_of_maximal hfin hconv hC]

theorem isPureOfDim_of_convex (hfin : Γ.cells.Finite) (hconv : Convex ℝ (⋃₀ Γ.cells)) :
    Γ.IsPureOfDim (affineDim (⋃₀ Γ.cells)) := by
  intro F hF
  obtain ⟨C, hFC, hC⟩ := hfin.exists_le_maximal hF
  exact ⟨C, hC.prop, hFC, affineDim_eq_of_maximal hfin hconv hC⟩

end TopComb.GeometricPolyhedralComplex

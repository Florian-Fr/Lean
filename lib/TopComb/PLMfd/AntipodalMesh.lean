module

public import TopComb.PLMfd.EquivariantTriangulation

@[expose] public section

/-!
# Antipodal triangulations with controlled image mesh

A centrally symmetric compact polyhedron avoiding zero has arbitrarily fine antipodal
triangulations. Uniform continuity also controls the image of every closed simplex under a
prescribed continuous map, including radial projection to the unit sphere. Both are the case
`A = -id` of `IsCompactPolyhedron.exists_fine_affineInvolution`, whose arrangement argument is
adapted from DifferentialGeometry (see `PLMfd/EquivariantTriangulation.lean`).
-/

open Set Geometry

namespace TopComb

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A centrally symmetric compact polyhedron avoiding zero has an antipodal triangulation
with small mesh in the ambient metric and after applying a given continuous map. The
triangulation comes from DifferentialGeometry's affine-involution argument
(`LoopTheorem/ProjectedDoubleTriangulation.lean`) through
`IsCompactPolyhedron.exists_fine_affineInvolution`. -/
theorem IsCompactPolyhedron.exists_fine_antipodal_image [DecidableEq E]
    {P : Set E} (hP : IsCompactPolyhedron P) (hzero : (0 : E) ∉ P)
    (hsymm : ∀ x ∈ P, -x ∈ P)
    {Y : Type*} [PseudoMetricSpace Y] (f : E → Y) (hcont : ContinuousOn f P)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ K : SimplicialComplex ℝ E, Triangulates K P ∧
      ∀ s ∈ K.faces, s.image Neg.neg ∈ K.faces ∧
        Disjoint (convexHull ℝ (s : Set E)) (convexHull ℝ (↑(s.image Neg.neg) : Set E)) ∧
        Metric.diam (convexHull ℝ (s : Set E)) < ε ∧
        Metric.diam (f '' convexHull ℝ (s : Set E)) < ε := by
  classical
  have hne : ∀ x ∈ P, x ≠ (0 : E) := fun _ hx h => hzero (h ▸ hx)
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuousOn_iff.mp
    (hP.isCompact.uniformContinuousOn_of_continuous hcont) (ε / 2) (half_pos hε)
  let A := (-LinearMap.id : E →ₗ[ℝ] E).toAffineMap
  have hfree : ∀ x ∈ P, A x ≠ x := by
    intro x hx he
    change -x = x at he
    have hh : (2 : ℝ) • x = 0 := by
      rw [two_smul]
      exact (congrArg (fun y => y + x) he.symm).trans (neg_add_cancel x)
    exact hne x hx ((smul_eq_zero.mp hh).resolve_left two_ne_zero)
  obtain ⟨K, hK, -, hA, hm, hd⟩ := hP.exists_fine_affineInvolution A
    (fun x => neg_neg x) (fun {x} hx => hsymm x hx)
    (J := Empty) (fun j => j.elim) (fun j => j.elim) (fun j => j.elim) (lt_min hε hδ)
  refine ⟨K, hK, fun s hs => ⟨hA s hs, hd hfree s hs, (lt_min_iff.mp (hm s hs)).1, ?_⟩⟩
  have hsub : convexHull ℝ (s : Set E) ⊆ P := (K.convexHull_subset_space hs).trans hK.2.subset
  refine lt_of_le_of_lt (Metric.diam_le_of_forall_dist_le (half_pos hε).le ?_) (half_lt_self hε)
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  have hxy := Metric.dist_le_diam_of_mem (s.finite_toSet.isCompact_convexHull ℝ).isBounded hx hy
  exact (hu x (hsub hx) y (hsub hy) (hxy.trans_lt (lt_min_iff.mp (hm s hs)).2)).le

/-- A centrally symmetric compact polyhedron avoiding zero has an antipodal triangulation
whose closed simplices have small diameter even after radial projection to the unit sphere.
This is `IsCompactPolyhedron.exists_fine_antipodal_image` for `x ↦ x / ‖x‖`; the
triangulation comes from DifferentialGeometry's affine-involution argument. -/
theorem IsCompactPolyhedron.exists_fine_antipodal_radial [DecidableEq E]
    {P : Set E} (hP : IsCompactPolyhedron P) (hzero : (0 : E) ∉ P)
    (hsymm : ∀ x ∈ P, -x ∈ P) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : SimplicialComplex ℝ E, Triangulates K P ∧
      ∀ s ∈ K.faces, s.image Neg.neg ∈ K.faces ∧
        Disjoint (convexHull ℝ (s : Set E)) (convexHull ℝ (↑(s.image Neg.neg) : Set E)) ∧
        Metric.diam (convexHull ℝ (s : Set E)) < ε ∧
        Metric.diam ((fun x : E => ‖x‖⁻¹ • x) '' convexHull ℝ (s : Set E)) < ε := by
  classical
  let f : E → E := fun x => ‖x‖⁻¹ • x
  have hne : ∀ x ∈ P, x ≠ (0 : E) := fun _ hx h => hzero (h ▸ hx)
  have hcont : ContinuousOn f P :=
    (continuousOn_id.norm.inv₀ (fun x hx => norm_ne_zero_iff.mpr (hne x hx))).smul continuousOn_id
  exact hP.exists_fine_antipodal_image hzero hsymm f hcont hε

end TopComb

module

public import TopComb.PLMfd.AntipodalMesh
public import TopComb.Unknot.Model

@[expose] public section

/-!
# Antipodal mesh on the cross-polytope boundary

The cross-polytope boundary is a compact polyhedron in its standard coordinate model.
Its antipodal triangulations can have arbitrarily small mesh both in the coordinate sup norm
and, after applying `WithLp.toLp 2` and radial normalization, on the Euclidean sphere. Fine
antipodal triangulations of this kind appear in the proof of Theorem 3.3 of arXiv:2309.14539.
-/

open Set Geometry

namespace TopComb

/-- The cross-polytope boundary has antipodal triangulations with small ambient mesh and
small Euclidean mesh after radial projection. The triangulation comes from DifferentialGeometry's
affine-involution argument through `IsCompactPolyhedron.exists_fine_antipodal_image`. -/
theorem exists_fine_crossSphere_euclidean (d : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ K : SimplicialComplex ℝ (Fin (d + 1) → ℝ),
      Triangulates K {x | ∑ i, |x i| = 1} ∧
      ∀ s ∈ K.faces, s.image Neg.neg ∈ K.faces ∧
        Disjoint (convexHull ℝ (s : Set (Fin (d + 1) → ℝ)))
          (convexHull ℝ (↑(s.image Neg.neg) : Set (Fin (d + 1) → ℝ))) ∧
        Metric.diam (convexHull ℝ (s : Set (Fin (d + 1) → ℝ))) < ε ∧
        Metric.diam ((fun x : Fin (d + 1) → ℝ =>
          ‖WithLp.toLp 2 x‖⁻¹ • WithLp.toLp 2 x) ''
          convexHull ℝ (s : Set (Fin (d + 1) → ℝ))) < ε := by
  let P := {x : Fin (d + 1) → ℝ | ∑ i, |x i| = 1}
  have hP : IsCompactPolyhedron P := isCompactPolyhedron_crossSphere d
  have hz : (0 : Fin (d + 1) → ℝ) ∉ P := by simp [P]
  have hs : ∀ x ∈ P, -x ∈ P := by
    intro x hx
    simpa [P] using hx
  have h : ContinuousOn (fun x : Fin (d + 1) → ℝ => WithLp.toLp 2 x) P :=
    (PiLp.continuous_toLp 2 (fun _ : Fin (d + 1) => ℝ)).continuousOn
  refine hP.exists_fine_antipodal_image hz hs
    (fun x => ‖WithLp.toLp 2 x‖⁻¹ • WithLp.toLp 2 x) ?_ hε
  refine (h.norm.inv₀ ?_).smul h
  intro x hx
  exact norm_ne_zero_iff.mpr fun he => hz ((WithLp.toLp_eq_zero 2).mp he ▸ hx)

end TopComb

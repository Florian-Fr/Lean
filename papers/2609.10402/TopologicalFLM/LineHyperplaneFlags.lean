module

public import TopologicalFLM.FlagManifoldBound

/-! The line–hyperplane incidence variety is the space of two ordered
orthogonal lines. Its degree-two vertex estimate is full-dimensional. -/

public section
noncomputable section
namespace TopologicalFLM.Geometry

open TauCeti ContinuousMap LineConfigurations Postnikov IntegralCup
open scoped InnerProductSpace

abbrev LineHyperplanes (d : ℕ) :=
  {p : CGr 1 (d+1) × CGr d (d+1) // p.1.val ≤ p.2.val}

private theorem euclidean_le {r s N : ℕ} (U : CGr r N) (W : CGr s N) :
    U.val ≤ W.val ↔ U.toEuclidean ≤ W.toEuclidean :=
  ⟨fun h _ hx => finiteGrassmannian.mem_toEuclidean.mpr (h (finiteGrassmannian.mem_toEuclidean.mp hx)),
    fun h v hv => finiteGrassmannian.mem_toEuclidean.mp
      (h (finiteGrassmannian.mem_toEuclidean.mpr (show WithLp.ofLp (WithLp.toLp 2 v) ∈ U.val from hv)))⟩

/-- The ordered lines `L,M` determine the incident pair `L ⊆ Mᗮ`. -/
def orthogonalLinesIncidence (d : ℕ) : OrthogonalLines (d+1) 2 ≃ₜ LineHyperplanes d := by
  let l := euclideanLinesHomeomorph (d+1)
  let h := grassmannDuality ℂ (k := 1) (l := d) (by omega : 1+d=d+1)
  let f (p : OrthogonalLines (d+1) 2) : LineHyperplanes d :=
    ⟨(l (p.val 0),h (l (p.val 1))), (euclidean_le _ _).mpr (by
      change (l (p.val 0)).toEuclidean ≤ (orthogonalPlane (Nat.add_comm 1 d) (l (p.val 1))).toEuclidean
      rw [toEuclidean_orthogonalPlane]
      simpa only [l, euclideanLinesHomeomorph_plane] using (Submodule.IsOrtho.symm (p.property 0 1 (by decide))).le)⟩
  let g (p : LineHyperplanes d) : OrthogonalLines (d+1) 2 :=
    ⟨![l.symm p.val.1,l.symm (h.symm p.val.2)], by
      intro i j hij
      have hlt : i.val < j.val := hij
      have hi : i = 0 := Fin.ext (by have := j.isLt; omega)
      have hj : j = 1 := Fin.ext (by have := j.isLt; omega)
      subst i; subst j
      change (l.symm (h.symm p.val.2)).submodule ≤ (l.symm p.val.1).submoduleᗮ
      have he (v : CGr 1 (d+1)) : (l.symm v).submodule = v.toEuclidean := by
        rw [←euclideanLinesHomeomorph_plane]; exact congrArg _ (l.apply_symm_apply v)
      rw [he,he]
      change (orthogonalPlane (rfl : d+1=d+1) p.val.2).toEuclidean ≤ _
      rw [toEuclidean_orthogonalPlane]
      exact Submodule.orthogonal_le ((euclidean_le _ _).mp p.property)⟩
  let e : OrthogonalLines (d+1) 2 ≃ LineHyperplanes d := {
    toFun := f, invFun := g
    left_inv := fun p => by
      apply Subtype.ext; funext i; fin_cases i
      · exact l.symm_apply_apply _
      · exact (congrArg l.symm (h.symm_apply_apply _)).trans (l.symm_apply_apply _)
    right_inv := fun p => Subtype.ext (Prod.ext (l.apply_symm_apply _)
      ((congrArg h (l.apply_symm_apply _)).trans (h.apply_symm_apply _))) }
  exact Continuous.homeoOfEquivCompactToT2 (f := e)
    (((l.continuous.comp (line (N := d+1) (R := fun a b : Fin 2 => a<b) 0).continuous).prodMk
      (h.continuous.comp (l.continuous.comp (line 1).continuous))).subtype_mk _)

/-- For lines and hyperplanes in complex `(d+1)`-space, the degree of the
vertex estimate is `4d−2`, the real dimension of the incidence manifold. -/
theorem line_hyperplane_flag_vertices {V : Type} [Fintype V] (K : AbstractSimplicialComplex V)
    (d : ℕ) (hd : 0<d) (e : HomotopyEquiv K.Realization (LineHyperplanes d)) :
    Estimates 2 (4*d-2) (Fintype.card V) := by
  have h := orthogonal_partial_flag_vertices K d 2 (by omega)
    (e.trans (orthogonalLinesIncidence d).symm.toHomotopyEquiv)
  rwa [show 2*(2*(d+1)-2-1)=4*d-2 by omega] at h

end TopologicalFLM.Geometry

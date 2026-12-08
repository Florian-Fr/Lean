module

public import TopologicalFLM.FaceProductsAndLines

@[expose] public section
noncomputable section
namespace TopologicalFLM.Geometry
open TauCeti Postnikov ContinuousMap

/-- The flag consisting of the zero subspace and the given line. -/
def flagFromLine (L : CGr 1 2) : Flags 2 := by
  let v : (i : Fin 2) → CGr i.val 2 := Fin.cases (default : CGr 0 2)
    (fun j => Fin.cases (motive := fun k : Fin 1 => CGr k.succ.val 2) L (fun k => k.elim0) j)
  refine ⟨v, fun i j hij => ?_⟩
  fin_cases i <;> fin_cases j
  · exact le_rfl
  · change (default : CGr 0 2).val ≤ L.val
    simp
  · exact (by decide : ¬ (1 : Fin 2) ≤ 0).elim hij
  · exact le_rfl

/-- A full flag in the complex plane is determined by its line. -/
def flagsTwoHomeomorph : Flags 2 ≃ₜ CGr 1 2 where
  toFun f := f.val 1
  invFun := flagFromLine
  left_inv f := by
    apply Subtype.ext
    funext i
    fin_cases i
    · exact Subsingleton.elim _ _
    · rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_apply (1 : Fin 2)).comp continuous_subtype_val
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_const
    · exact continuous_id

/-- The first positive-dimensional full flag manifold has the projective-line vertex bound. -/
theorem flags_two_vertices {V : Type} [Fintype V] (K : AbstractSimplicialComplex V)
    (e : HomotopyEquiv K.Realization (Flags 2)) : Estimates 2 2 (Fintype.card V) :=
  complex_grassmannian_lines K 1 (e.trans flagsTwoHomeomorph.toHomotopyEquiv)

end TopologicalFLM.Geometry

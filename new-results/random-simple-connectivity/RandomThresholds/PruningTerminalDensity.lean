import RandomThresholds.PruningTerminalBound
import RandomThresholds.TopologyTerminalCollapse

/-! Density of normalized pure terminal blocks follows from the genuine
support-density condition on old face sets, since normalization preserves
every edge and face and only splits vertices. -/
set_option linter.unusedSectionVars false
namespace RandomThresholds.TriComplex
open Pruning Monoid.CoprodI SimpleGraph
variable {V E F : Type} (X : TriComplex V E F)
variable (c : X.normalize.GraphComponent)

abbrev normComponentFaceSet : Set F := {f | X.normalize.componentFace f = c}

def normComponent_supportEdgeEquiv (hf : Nonempty (X.normalize.ComponentF c)) :
    X.normalize.ComponentE c ≃ X.SupportEdge (X.normComponentFaceSet c) where
  toFun e := ⟨e.1,by
    obtain ⟨f,h⟩ := X.normalized_component_pure c (Classical.choice hf) e
    exact ⟨f.1,f.2,(X.normComponent_incident c e f).mp h⟩⟩
  invFun e := ⟨e.1,by
    obtain ⟨f,hf,i,hi⟩ := e.2
    exact (congrArg X.normalize.componentEdge hi).symm.trans
      ((X.normalize.component_side f i).trans hf)⟩
  left_inv e := Subtype.ext rfl
  right_inv e := Subtype.ext rfl

noncomputable def normComponent_supportVertexMap (hf : Nonempty (X.normalize.ComponentF c))
    (v : X.normalize.ComponentV c) : X.SupportVertex (X.normComponentFaceSet c) :=
  ⟨X.normalProjection v.1,by
    obtain ⟨d,hd⟩ := X.normComponent_every_vertex_incident c v
    exact ⟨X.normComponent_supportEdgeEquiv c hf d.1,d.2,
      congrArg (fun x : X.normalize.ComponentV c => X.normalProjection x.1) hd⟩⟩

theorem normComponent_supportVertex_surj (hf : Nonempty (X.normalize.ComponentF c)) :
    Function.Surjective (X.normComponent_supportVertexMap c hf) := by
  intro v
  obtain ⟨e,b,h⟩ := v.2
  let e' := (X.normComponent_supportEdgeEquiv c hf).symm e
  let u := (X.NormComponent c).endpoint e' b
  refine ⟨u,Subtype.ext ?_⟩
  change X.normalProjection ((X.NormComponent c).endpoint e' b).1 = v.1
  exact h

variable [Fintype V] [Fintype E] [Fintype F] [DecidableEq E] [DecidableEq V] [DecidableEq F]
variable [Fintype (X.normalize.ComponentE c)] [Fintype (X.normalize.ComponentF c)]
variable [Fintype (X.normalize.ComponentV c)] [DecidableEq (X.normalize.ComponentV c)]

theorem normComponent_flag_density (hd : X.SpineDensity true)
    (hf : Nonempty (X.normalize.ComponentF c)) :
    (Fintype.card (X.normalize.ComponentE c) : ℤ) ≤
      3 * ((Fintype.card (X.normalize.ComponentV c) : ℤ)-1) := by
  classical
  let f := Classical.choice hf
  have h := hd (X.normComponentFaceSet c) ⟨f.1,f.2⟩
  have he := Fintype.card_congr (X.normComponent_supportEdgeEquiv c hf)
  have hv := Fintype.card_le_of_surjective _ (X.normComponent_supportVertex_surj c hf)
  simp only [← Nat.card_eq_fintype_card] at h he hv ⊢
  omega

theorem normComponent_lm_density (hd : X.SpineDensity false)
    (hf : Nonempty (X.normalize.ComponentF c)) :
    (Fintype.card (X.normalize.ComponentF c) : ℤ) <
      2 * (Fintype.card (X.normalize.ComponentV c) : ℤ) := by
  classical
  let f := Classical.choice hf
  have h := hd (X.normComponentFaceSet c) ⟨f.1,f.2⟩
  have hv := Fintype.card_le_of_surjective _ (X.normComponent_supportVertex_surj c hf)
  have he : Fintype.card (X.normComponentFaceSet c) = Fintype.card (X.normalize.ComponentF c) :=
    Fintype.card_congr (Equiv.refl _)
  simp only [← Nat.card_eq_fintype_card] at h he hv ⊢
  omega

#print axioms normComponent_flag_density
#print axioms normComponent_lm_density
end RandomThresholds.TriComplex

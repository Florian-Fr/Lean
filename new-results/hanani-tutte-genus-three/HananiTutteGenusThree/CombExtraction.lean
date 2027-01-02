import HananiTutteGenusThree.ActiveEmbedding
import HananiTutteGenusThree.CombActual
import HananiTutteGenusThree.GridFaceCount

set_option linter.style.haveILetI false

namespace HananiTutteGenusThree.RotationMinor
open Equiv Equiv.Perm
variable {D : Type} [Finite D] [DecidableEq D]
set_option linter.unusedSectionVars false

theorem cycleCard_inv (p : Perm D) : cycleCard p⁻¹=cycleCard p := by
  let f : Cycles p⁻¹→Cycles p := Quotient.map id (fun _ _ h=>sameCycle_inv.1 h)
  have hs : Function.Surjective f := by
    intro z
    obtain ⟨x,hx⟩ := label_surjective p z
    exact ⟨label p⁻¹ x,hx⟩
  have hi : Function.Injective f := by
    intro x y
    refine Quotient.inductionOn₂ x y ?_
    intro a b h
    change label p a=label p b at h
    exact (label_eq_iff _ _ _).2 (sameCycle_inv.2 ((label_eq_iff _ _ _).1 h))
  exact Nat.card_eq_of_bijective f ⟨hi,hs⟩

theorem cycleCard_equiv (p q : Perm D) (e : D≃D) (h:∀ x,p (e x)=e (q x)) :
    cycleCard p=cycleCard q := by
  have hc := cycleCard_embedded_fixed p q e.toEmbedding h
    (by intro x hx; exact False.elim (hx (e.surjective x)))
  have he : IsEmpty {x : D // x∉Set.range e.toEmbedding} :=
    ⟨fun x=>x.prop (e.surjective x.val)⟩
  letI := he
  rw [Nat.card_eq_zero.mpr (.inl he),Nat.add_zero] at hc
  exact hc

theorem reversal_face_cycles (σ α : Perm D) (hα:∀ x,α (α x)=x) :
    cycleCard (σ⁻¹*α)=cycleCard (σ*α) := by
  have hα' : α⁻¹=α := by
    ext x
    apply α.injective
    change α (α.symm x)=α (α x)
    rw [apply_symm_apply,hα]
  have hc := cycleCard_equiv (σ⁻¹*α) ((σ*α)⁻¹) α (by
    intro x
    simp only [mul_apply,mul_inv_rev,hα',hα])
  exact hc.trans (cycleCard_inv _)

theorem reverse_cost_eq (P : RotationState D) (hα:∀ x,P.α (P.α x)=x) :
    (RotationState.mk P.σ⁻¹ P.α P.e P.r).cost=P.cost := by
  unfold RotationState.cost genusCost
  simp only [cycleCard_inv,reversal_face_cycles _ _ hα]

end HananiTutteGenusThree.RotationMinor

namespace HananiTutteGenusThree.Grid
open HananiTutteGenusThree.Ribbon
open HananiTutteGenusThree.RotationMinor
open HananiTutteGenusThree.Comb
open HananiTutteGenusThree.Certificate

/-- The combinatorial extraction witness from a rotation system of K to the small,
kernel-certified comb skeleton. It is constructed in `combExtraction_nonempty` for every
rotation system of K with a block of faces. -/
structure CombExtraction {F : Type} [DecidableEq F] [Fintype F] (R : GridRotation F) where
  P : RotationState Dart
  Q : RotationState CombDart
  darts : CombDart ↪ Dart
  minor : Relation.ReflTransGen MinorStep (RotationMinor.RibbonData.asState R.ribbon) P
  activeVertex : ∀ x,P.σ (darts x)=darts (Q.σ x)
  activeReverse : ∀ x,P.α (darts x)=darts (Q.α x)
  inactiveVertex : ∀ x,x∉Set.range darts→P.σ x=x
  inactiveReverse : ∀ x,x∉Set.range darts→P.α x=x
  edges : P.e=Q.e
  inactiveCount : P.r=Nat.card {x : Dart // x∉Set.range darts}
  Qedges : Q.e=28
  Qinactive : Q.r=0
  Qvertices : cycleCard Q.σ=19
  a : Fin 6
  b : Fin 6
  c : Fin 6
  reverseInvolution : ∀ x,Q.α (Q.α x)=x
  order : (∀ d, ((Q.σ*Q.α) d).val=faceNext (combRot a.val b.val c.val) d.val) ∨
    (∀ d, ((Q.σ⁻¹*Q.α) d).val=faceNext (combRot a.val b.val c.val) d.val)

theorem comb_extraction_implies_lower {F : Type} [DecidableEq F] [Fintype F]
    (R : GridRotation F) (W : CombExtraction R) :
    R.ribbon.surface.eulerChar≤-6 := by
  have hminor := minor_sequence_cost W.minor
  have heq := cost_embedded_fixed W.P W.Q W.darts W.activeVertex W.activeReverse
    W.inactiveVertex W.inactiveReverse W.edges W.Qinactive W.inactiveCount
  have hd : Fintype.card Dart=2*Fintype.card KEdge := by rw [card_darts,card_edges]
  have hcost := ribbon_state_cost R.ribbon hd
  have hl : 8≤W.Q.cost := by
    rcases W.order with ho|ho
    · exact comb_cost_bound W.Q W.a W.b W.c W.Qedges W.Qinactive W.Qvertices ho
    · let U : RotationState CombDart := ⟨W.Q.σ⁻¹,W.Q.α,W.Q.e,W.Q.r⟩
      have hv : cycleCard U.σ=19 := (cycleCard_inv W.Q.σ).trans W.Qvertices
      have hc := comb_cost_bound U W.a W.b W.c W.Qedges W.Qinactive hv ho
      have he := reverse_cost_eq W.Q W.reverseInvolution
      change U.cost=W.Q.cost at he
      rw [he] at hc
      exact hc
  omega

#print axioms comb_extraction_implies_lower
end HananiTutteGenusThree.Grid

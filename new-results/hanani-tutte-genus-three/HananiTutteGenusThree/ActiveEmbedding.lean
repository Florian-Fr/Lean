import HananiTutteGenusThree.RotationSequence
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Fintype.Sum

set_option linter.style.haveILetI false

namespace HananiTutteGenusThree.RotationMinor
open Equiv Equiv.Perm
variable {D A : Type} [Finite D] [Finite A] [DecidableEq D] [DecidableEq A]
set_option linter.unusedSectionVars false

/-- Exact cycle relation under an injective equivariant map of finite permutations. -/
theorem sameCycle_embedding (p : Perm D) (q : Perm A) (e : A ↪ D)
    (he:∀ x,p (e x)=e (q x)) (x y : A) :
    p.SameCycle (e x) (e y) ↔ q.SameCycle x y := by
  have hpow (k : Nat) (x : A) : (p^k) (e x)=e ((q^k) x) := by
    induction k with
    | zero => rfl
    | succ k ih => simp only [pow_succ',mul_apply,ih,he]
  constructor
  · intro h
    obtain ⟨k,hk⟩ := h.exists_nat_pow_eq
    exact ⟨(k:Int),by rw [zpow_natCast]; exact e.inj' ((hpow k x).symm.trans hk)⟩
  · intro h
    obtain ⟨k,hk⟩ := h.exists_nat_pow_eq
    exact ⟨(k:Int),by rw [zpow_natCast,hpow,hk]⟩

/-- A permutation obtained by extending a permutation by fixed outside darts
has exactly one additional cycle for each such outside dart. -/
theorem cycleCard_embedded_fixed (p : Perm D) (q : Perm A) (e : A ↪ D)
    (he:∀ x,p (e x)=e (q x))
    (hfix:∀ x, x∉Set.range e → p x=x) :
    cycleCard p=cycleCard q+Nat.card {x : D // x∉Set.range e} := by
  classical
  let f : Cycles q→Cycles p := descend q (label p ∘ e)
    (by intro x; change label p (e (q x))=label p (e x); rw [←he,label_apply])
  let g : Cycles q ⊕ {x : D // x∉Set.range e} → Cycles p :=
    Sum.elim f (fun x => label p x.val)
  have hs : Function.Surjective g := by
    intro z
    obtain ⟨d,hd⟩ := label_surjective p z
    by_cases h:d∈Set.range e
    · obtain ⟨x,hx⟩ := h
      exact ⟨.inl (label q x),by change label p (e x)=z; rw [hx,hd]⟩
    · exact ⟨.inr ⟨d,h⟩,hd⟩
  have hi : Function.Injective g := by
    rintro (x|x) (y|y) hh
    · apply congrArg Sum.inl
      refine Quotient.inductionOn₂ x y ?_ hh
      intro a b h
      change label p (e a)=label p (e b) at h
      exact (label_eq_iff q _ _).2 ((sameCycle_embedding p q e he a b).1 ((label_eq_iff p _ _).1 h))
    · exfalso
      refine Quotient.inductionOn x ?_ hh
      intro a h
      change label p (e a)=label p y.val at h
      have hc := (label_eq_iff p _ _).1 h.symm
      exact y.prop ⟨a,(hc.eq_of_left (hfix _ y.prop)).symm⟩
    · exfalso
      refine Quotient.inductionOn y ?_ hh
      intro b h
      change label p x.val=label p (e b) at h
      have hc := (label_eq_iff p _ _).1 h
      exact x.prop ⟨b,(hc.eq_of_left (hfix _ x.prop)).symm⟩
    · change label p x.val=label p y.val at hh
      have hc := (label_eq_iff p _ _).1 hh
      exact congrArg Sum.inr (Subtype.ext (hc.eq_of_left (hfix _ x.prop)))
  have hcard := Nat.card_eq_of_bijective g ⟨hi,hs⟩
  letI := Fintype.ofFinite (Cycles q)
  letI := Fintype.ofFinite {x : D // x∉Set.range e}
  rw [Nat.card_eq_fintype_card (α:=Cycles q ⊕ {x : D // x∉Set.range e}),
      Fintype.card_sum,←Nat.card_eq_fintype_card,←Nat.card_eq_fintype_card] at hcard
  exact hcard.symm

/-- Exact Euler genus identity between a finite active rotation and its extension
by isolated inactive darts. This allows symbolic extraction on a large fixed
dart type followed by comparison with a small finite rotation certificate. -/
theorem cost_embedded_fixed (P : RotationState D) (Q : RotationState A)
    (e : A ↪ D) (hσ:∀ x,P.σ (e x)=e (Q.σ x)) (hα:∀ x,P.α (e x)=e (Q.α x))
    (hfσ:∀ x,x∉Set.range e→P.σ x=x) (hfα:∀ x,x∉Set.range e→P.α x=x)
    (he:P.e=Q.e) (hrQ:Q.r=0) (hr:P.r=Nat.card {x : D // x∉Set.range e}) :
    P.cost=Q.cost := by
  have h1 := cycleCard_embedded_fixed P.σ Q.σ e hσ hfσ
  have h2 := cycleCard_embedded_fixed (P.σ*P.α) (Q.σ*Q.α) e
    (by intro x; simp only [mul_apply,hα,hσ])
    (by intro x hx; simp only [mul_apply,hfα _ hx,hfσ _ hx])
  unfold RotationState.cost genusCost
  omega

#print axioms cost_embedded_fixed
end HananiTutteGenusThree.RotationMinor

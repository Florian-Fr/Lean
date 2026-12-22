module

public import Mathlib.Computability.Primrec.List
public import Mathlib.GroupTheory.FreeGroup.Reduce

/-!
# Primitive recursive reduction of free group words

The reduction reads the word from right to left. When the next letter is opposite
to the first letter of the reduced suffix, the two cancel. Otherwise it is prepended.
-/

@[expose] public section

namespace NeuralCodes.Rabin

variable {I : Type} [Primcodable I] [DecidableEq I]

private def branch (p : I × Bool) (q : (I × Bool) × List (I × Bool)) :
    List (I × Bool) :=
  if p.1 = q.1.1 ∧ p.2 = !q.1.2 then q.2 else p :: q.1 :: q.2

private theorem branch_prim : Primrec₂ (branch (I := I)) := by
  unfold Primrec₂
  exact Primrec.ite
    ((Primrec.eq.comp (Primrec.fst.comp .fst) (Primrec.fst.comp (Primrec.fst.comp .snd))).and
      (Primrec.eq.comp (Primrec.snd.comp .fst)
        (Primrec.not.comp (Primrec.snd.comp (Primrec.fst.comp .snd)))))
    (Primrec.snd.comp .snd)
    (Primrec.list_cons.comp .fst (Primrec.list_cons.comp (Primrec.fst.comp .snd)
      (Primrec.snd.comp .snd)))

private def step (p : I × Bool) (l : List (I × Bool)) : List (I × Bool) :=
  List.casesOn l [p] (fun q t => branch p (q, t))

private theorem step_prim : Primrec₂ (step (I := I)) := by
  unfold Primrec₂
  exact Primrec.list_casesOn (α := (I × Bool) × List (I × Bool))
    (h := fun p q => branch p.1 q) .snd
    (Primrec.list_cons.comp .fst (.const []))
    (Primrec.to₂ (branch_prim.comp (Primrec.fst.comp .fst) .snd))

/-- Free reduction is primitive recursive for any primitively encodable alphabet. -/
theorem reduce_prim : Primrec (FreeGroup.reduce (α := I)) := by
  exact Primrec.list_rec (h := fun _ p => step p.1 p.2.2)
    .id (.const []) (Primrec.to₂ (step_prim.comp (Primrec.fst.comp .snd)
      (Primrec.snd.comp (Primrec.snd.comp .snd))))

/-- The word represents the identity precisely when its reduced form is empty. -/
theorem word_prim : PrimrecPred (fun l : List (I × Bool) => FreeGroup.mk l = 1) :=
  (Primrec.eq.comp reduce_prim (.const [])).of_eq fun l => by
    rw [← FreeGroup.toWord_eq_nil_iff, FreeGroup.toWord_mk]

end NeuralCodes.Rabin

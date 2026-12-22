module

public import TopComb.Simplicial.PresentationComplex
public import Mathlib.Computability.Primrec.List

/-!
# Primitive recursive codes of the attaching cycles

A cell is specified by its type and one or two natural numbers. The segment
containing any given index of its boundary is determined by comparisons with
affine functions of those parameters.
-/

@[expose] public section

namespace NeuralCodes.Cells

open TopComb.PresentationComplex TopComb.GridCycles Primrec

/-- Encode a cell by its constructor and parameters. -/
def specEquiv : Spec ≃ ℕ ⊕ (ℕ × ℕ) ⊕ (ℕ × ℕ) where
  toFun
    | .filler k => .inl k
    | .block a d => .inr (.inl (a, d))
    | .finger k e => .inr (.inr (k, e))
  invFun
    | .inl k => .filler k
    | .inr (.inl (a, d)) => .block a d
    | .inr (.inr (k, e)) => .finger k e
  left_inv := by rintro (_ | _ | _) <;> rfl
  right_inv := by rintro (_ | _ | _) <;> rfl

instance : Primcodable Spec := Primcodable.ofEquiv _ specEquiv

theorem filler_prim : Primrec Spec.filler :=
  (of_equiv_iff specEquiv).mp sumInl

theorem block_prim : Primrec₂ Spec.block :=
  (of_equiv_iff specEquiv (f := Function.uncurry Spec.block)).mp (sumInr.comp sumInl)

theorem finger_prim : Primrec₂ Spec.finger :=
  (of_equiv_iff specEquiv (f := Function.uncurry Spec.finger)).mp (sumInr.comp sumInr)

private theorem spec_prim {X Y : Type} [Primcodable X] [Primcodable Y]
    {s : X → Spec} (hs : Primrec s) (f : X → Spec → Y)
    (hf : Primrec₂ fun x k => f x (.filler k))
    (hb : Primrec₂ fun x (p : ℕ × ℕ) => f x (.block p.1 p.2))
    (hg : Primrec₂ fun x (p : ℕ × ℕ) => f x (.finger p.1 p.2)) :
    Primrec (fun x => f x (s x)) := by
  have he : Primrec specEquiv := of_equiv
  apply (sumCasesOn (he.comp hs) hf (sumCasesOn snd
    (hb.comp (fst.comp fst) snd).to₂ (hg.comp (fst.comp fst) snd).to₂).to₂).of_eq
  intro x
  cases s x <;> rfl

theorem len_prim : Primrec Spec.len := by
  refine spec_prim .id (fun _ s => s.len) (const 4) ?_ ?_
  · exact nat_add.comp (nat_mul.comp (const 2) (snd.comp snd)) (const 4)
  · exact nat_add.comp (nat_mul.comp (const 2) (snd.comp snd)) (const 8)

variable {X : Type} [Primcodable X] {k d i : X → ℕ}

private theorem fillerCycle_prim (hk : Primrec k) (hi : Primrec i) :
    Primrec (fun x => fillerCycle (k x) (i x)) := by
  unfold fillerCycle
  have hs := nat_add.comp hk (const 1)
  refine Primrec.ite (Primrec.eq.comp hi (const 1)) (hs.pair (const 0)) ?_
  refine Primrec.ite (Primrec.eq.comp hi (const 2)) (hk.pair (const 0)) ?_
  exact Primrec.ite (Primrec.eq.comp hi (const 3)) (hk.pair (const 1)) (hs.pair (const 1))

private theorem blockCycle_prim (hk : Primrec k) (hd : Primrec d) (hi : Primrec i) :
    Primrec (fun x => blockCycle (k x) (d x) (i x)) := by
  unfold blockCycle
  have hs := nat_add.comp hk hd
  refine Primrec.ite (Primrec.eq.comp hi (const 0)) (hs.pair (const 2)) ?_
  refine Primrec.ite (Primrec.eq.comp hi (const 1)) (hs.pair (const 1)) ?_
  refine Primrec.ite (nat_le.comp hi (nat_add.comp hd (const 2)))
    ((nat_sub.comp hs (nat_sub.comp hi (const 2))).pair (const 0)) ?_
  exact Primrec.ite (Primrec.eq.comp hi (nat_add.comp hd (const 3))) (hk.pair (const 1))
    ((nat_add.comp hk (nat_sub.comp hi (nat_add.comp hd (const 4)))).pair (const 2))

private theorem fingerCycle_prim (hk : Primrec k) (hd : Primrec d) (hi : Primrec i) :
    Primrec (fun x => fingerCycle (k x) (d x) (i x)) := by
  unfold fingerCycle
  have hs := nat_add.comp hk hd
  have ht := nat_add.comp hs (const 1)
  have hu := nat_mul.comp (const 2) hd
  have hv := (nat_add.comp hk (const 1)).pair (const 2)
  refine Primrec.ite (Primrec.eq.comp hi (const 0)) hv ?_
  refine Primrec.ite (nat_le.comp hi hd) ((nat_add.comp hk hi).pair (const 1)) ?_
  refine Primrec.ite (Primrec.eq.comp hi (nat_add.comp hd (const 1))) (hs.pair (const 2)) ?_
  refine Primrec.ite (Primrec.eq.comp hi (nat_add.comp hd (const 2))) (ht.pair (const 2)) ?_
  refine Primrec.ite (Primrec.eq.comp hi (nat_add.comp hd (const 3))) (ht.pair (const 1)) ?_
  refine Primrec.ite (nat_le.comp hi (nat_add.comp hu (const 5)))
    ((nat_sub.comp ht (nat_sub.comp hi (nat_add.comp hd (const 4)))).pair (const 0)) ?_
  refine Primrec.ite (Primrec.eq.comp hi (nat_add.comp hu (const 6))) (hk.pair (const 1)) ?_
  exact Primrec.ite (Primrec.eq.comp hi (nat_add.comp hu (const 7))) (hk.pair (const 2)) hv

theorem cyc_prim : Primrec₂ Spec.cyc := by
  refine spec_prim (X := Spec × ℕ) fst (fun p s => s.cyc p.2) ?_ ?_ ?_
  · exact fillerCycle_prim snd (snd.comp fst)
  · exact blockCycle_prim (fst.comp snd) (snd.comp snd) (snd.comp fst)
  · exact fingerCycle_prim (fst.comp snd) (snd.comp snd) (snd.comp fst)

end NeuralCodes.Cells

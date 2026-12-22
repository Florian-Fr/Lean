module

public import TopComb.Simplicial.PresentationComplex
public import NeuralCodes.WordReduction
import Mathlib.Data.Fintype.Prod

/-!
# Computing the layout of a presentation complex

Relators are given by signed words on a fixed alphabet. Free reduction computes both
the widths of their blocks in the grid and the positions of the inverse letters.
-/

@[expose] public section

namespace NeuralCodes.Cells

open TopComb.PresentationComplex Primrec

/-- A finite presentation on a fixed number of generators, encoded by its relator words. -/
abbrev Input (n : ℕ) := List (List (Fin n × Bool))

variable {n : ℕ}

/-- Interpret each input word in the free group. -/
def rels (p : Input n) := p.map FreeGroup.mk

theorem word_prim : Primrec₂ (fun p : Input n => word (rels p)) := by
  refine (Rabin.reduce_prim.comp₂ (list_getD [])).of_eq fun p j => ?_
  change _ = ((p.map FreeGroup.mk).getD j (FreeGroup.mk [])).toWord
  rw [List.getD_map, FreeGroup.toWord_mk]

theorem wlen_prim : Primrec₂ (fun p : Input n => wlen (rels p)) :=
  list_length.comp₂ word_prim

theorem width_prim : Primrec (fun p : Input n => width (rels p)) := by
  have h : Primrec (fun p : Input n => p.map fun r => (FreeGroup.reduce r).length) :=
    list_map .id ((list_length.comp Rabin.reduce_prim).comp₂ .right)
  refine (nat_add.comp h.list_sum (.const 1)).of_eq fun p => ?_
  simp [width, rels, Function.comp_def, FreeGroup.toWord_mk]

theorem relRegion_prim : Primrec (fun p : Input n => relRegion (rels p)) := by
  refine (nat_mul.comp list_length width_prim).of_eq fun p => ?_
  simp [relRegion, rels]

theorem topCount_prim : Primrec (fun p : Input n => topCount (rels p)) :=
  nat_add.comp relRegion_prim (.const (2 * n))

theorem gap_prim : PrimrecPred (fun x : Input n × ℕ => IsGap (rels x.1) x.2) :=
  nat_le.comp (wlen_prim.comp .fst (nat_div.comp .snd (width_prim.comp .fst)))
    (nat_mod.comp .snd (width_prim.comp .fst))

theorem partner_prim : Primrec₂ (fun p : Input n => partner (rels p)) := by
  let offset (a : Fin n × Bool) := if a.2 then 2 * a.1.val + 1 else 2 * a.1.val
  have h : Primrec (fun x : Input n × ℕ =>
      (word (rels x.1) (x.2 / width (rels x.1)))[x.2 % width (rels x.1)]?) :=
    list_getElem?.comp (word_prim.comp .fst (nat_div.comp .snd (width_prim.comp .fst)))
      (nat_mod.comp .snd (width_prim.comp .fst))
  have g : Primrec₂ (fun x : Input n × ℕ => fun a => relRegion (rels x.1) + offset a) :=
    nat_add.comp₂ ((relRegion_prim.comp fst).comp₂ .left) ((dom_finite offset).comp₂ .right)
  refine (h.option_casesOn (.const 0) g).to₂.of_eq fun p k => ?_
  unfold partner
  cases (word (rels p) (k / width (rels p)))[k % width (rels p)]? with
  | none => rfl
  | some a => cases e : a.2 <;> simp [offset, e, Nat.add_assoc]

end NeuralCodes.Cells

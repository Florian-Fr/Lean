module

public import NeuralCodes.CellCode
public import NeuralCodes.CellLayout

/-!
# Enumerating cones in the presentation complex

The list follows the five families in the definition of the finite set of cones.
Relator positions use the reduced words, so a relator reducing to the empty word
does not contribute a block.
-/

@[expose] public section

namespace NeuralCodes.Cells

open TopComb.PresentationComplex TopComb.GridCycles

variable {n : ℕ}

/-- The cones over bottom squares, gaps, relators, generator pairs and two-finger combs. -/
def coneList (p : Input n) : List Spec :=
  let r := rels p
  (List.range (topCount r)).map Spec.filler ++
  ((List.range (relRegion r)).filter fun k => decide (IsGap r k)).map
    (fun k => Spec.block k 1) ++
  ((List.range p.length).filter fun j => decide (0 < wlen r j)).map
    (fun j => Spec.block (j * width r) (wlen r j)) ++
  (List.range n).map (fun i => Spec.block (relRegion r + 2 * i) 2) ++
  ((List.range (relRegion r)).filter fun k => decide (¬ IsGap r k)).map
    (fun k => Spec.finger k (partner r k - k))

theorem mem_coneList (p : Input n) (s : Spec) : s ∈ coneList p ↔ s ∈ cones (rels p) := by
  have hr : (rels p).length = p.length := List.length_map _
  simp only [coneList, cones, hr, List.mem_append, List.mem_map,
    List.mem_filter, List.mem_range, decide_eq_true_eq, Finset.mem_union, Finset.mem_image,
    Finset.mem_filter, Finset.mem_range]

private theorem filter_prim {X : Type} [Primcodable X] {f : X → ℕ} {p : X × ℕ → Prop}
    [DecidablePred p] (hf : Primrec f) (hp : PrimrecPred p) :
    Primrec (fun x => (List.range (f x)).filter fun i => decide (p (x, i))) := by
  simp only [← List.filterMap_eq_filter]
  refine Primrec.listFilterMap (Primrec.list_range.comp hf) ?_
  simp only [Primrec₂, Option.guard, decide_eq_true_eq]
  exact Primrec.ite hp (Primrec.option_some.comp .snd) (.const none)

open Primrec in
theorem coneList_prim : Primrec (coneList (n := n)) := by
  unfold coneList
  repeat' apply list_append.comp
  · exact list_map (list_range.comp topCount_prim) (filler_prim.comp₂ .right)
  · exact list_map (filter_prim relRegion_prim gap_prim)
      (block_prim.comp .snd (.const 1)).to₂
  · exact list_map (filter_prim list_length (nat_lt.comp (.const 0) (wlen_prim.comp .fst .snd)))
      (block_prim.comp (nat_mul.comp .snd (width_prim.comp .fst)) (wlen_prim.comp .fst .snd)).to₂
  · exact list_map (.const (List.range n))
      (block_prim.comp (nat_add.comp (relRegion_prim.comp .fst)
        (nat_mul.comp (.const 2) .snd)) (.const 2)).to₂
  · exact list_map (filter_prim relRegion_prim gap_prim.not)
      (finger_prim.comp .snd (nat_sub.comp (partner_prim.comp .fst .snd) .snd)).to₂

end NeuralCodes.Cells

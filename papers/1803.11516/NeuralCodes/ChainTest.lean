module

public import NeuralCodes.ChainMatrix
public import NeuralCodes.ChainBoundary
public import NeuralCodes.ComputableGreat

/-!
# Testing a chain splitting in one degree

For each basis face in the given degree, check the support of its image and
the chain homotopy identity. The augmented face set includes the empty face.
-/

@[expose] public section

namespace NeuralCodes.Cells

/-- Test the two adjacent components of a chain contraction in degree `k`. -/
def Pass (k : ℕ) (x : Rows) (t : Table × Table) : Prop :=
  ∀ s ∈ codeFaces x, s.toFinset.card = k + 1 →
    TopComb.SetChain.supp ℤ (↑(wordSet ([] :: codeFaces x)) : Set (Finset ℕ)) (k + 2)
      (value (applyTable t.1 [(s, true)])) ∧
    value (boundary (applyTable t.1 [(s, true)]) ++ applyTable t.2 (boundary [(s, true)])) =
      value [(s, true)]

open Primrec in
theorem pass_prim (k : ℕ) : PrimrecRel (Pass k) := by
  let X := List ℕ × Rows × Table × Table
  have hb : Primrec (fun p : X => [(p.1, true)]) :=
    list_cons.comp (fst.pair (const true)) (const [])
  have hs : Primrec (fun p : X => [] :: codeFaces p.2.1) :=
    list_cons.comp (const []) (primrec_codeFaces.comp (fst.comp snd))
  have hu := applyTable_prim.comp (fst.comp (snd.comp snd)) hb
  have hd := applyTable_prim.comp (snd.comp (snd.comp snd)) (boundary_prim.comp hb)
  have hcard : PrimrecPred (fun p : X => p.1.toFinset.card = k + 1) :=
    Primrec.eq.comp (face_card_prim.comp fst) (const (k + 1))
  have hsup := support_prim.comp ((hs.pair (const (k + 2))).pair hu)
  have heq := value_eq_prim.comp (list_append.comp (boundary_prim.comp hu) hd) hb
  have h := (hcard.not.or (hsup.and heq)).primrecRel
  refine (h.forall_mem_list.comp (primrec_codeFaces.comp fst) .id).primrecRel.of_eq ?_
  intro x t
  simp only [Pass, id_eq, imp_iff_not_or]

end NeuralCodes.Cells

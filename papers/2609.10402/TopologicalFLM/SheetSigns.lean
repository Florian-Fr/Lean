module

public import TopologicalFLM.SimplicialSheetClass
public import TopComb.Cohomology.DoubleCover.SheetCup
import all TopologicalFLM.SheetElimination

@[expose] public section
noncomputable section
namespace TopologicalFLM.Algorithms.Sheets
open TopComb

open Height Height.DoubleCover
open scoped Simplicial
variable {V : Type} [LinearOrder V] {K : AbstractSimplicialComplex V} (t : Involution K)

private theorem bit_step (a b c : Bool) : BinaryElimination.bit (xor a b && c) = (BinaryElimination.bit b - BinaryElimination.bit a) * BinaryElimination.bit c := by
  cases a <;> cases b <;> cases c <;> decide

theorem consecutive_eq_changes (n : ℕ) (v : Fin (n+2) → V) :
    consecutive n (fun i => vertexBit t (v i)) = BinaryElimination.bit (changes t.s (List.ofFn v)) := by
  induction n with
  | zero =>
    change vertexBit t (v 1) - vertexBit t (v 0) = _
    rw [List.ofFn_succ,List.ofFn_succ,List.ofFn_zero]
    change BinaryElimination.bit _ - BinaryElimination.bit _ = BinaryElimination.bit (xor _ _ && true)
    rw [bit_step]
    exact (mul_one _).symm
  | succ n ih =>
    let w : Fin (n+2) → V := fun i => v i.succ
    have tail : List.ofFn w = v 1 :: List.ofFn (fun i : Fin (n+1) => w i.succ) := List.ofFn_succ
    change (vertexBit t (v 1) - vertexBit t (v 0)) * consecutive n (fun i => vertexBit t (w i)) = _
    rw [ih w,List.ofFn_succ (f := v)]
    change (vertexBit t (v 1) - vertexBit t (v 0)) * BinaryElimination.bit (changes t.s (List.ofFn w)) =
      BinaryElimination.bit (changes t.s (v 0 :: List.ofFn w))
    rw [tail]
    exact (bit_step _ _ _).symm

/-- On any lifted singular simplex whose vertices are the listed vertices of the complex,
the singular cup-power cocycle has exactly the Boolean value tested by the program. -/
theorem value_eq_changes (n : ℕ) (s : (Sing K.Realization) _⦋n+1⦌) (v : Fin (n+2) → V)
    (hs : ∀ i, vertexAt s i = K.vertex (v i)) :
    cycleValue (cupCycles (sheetCocycle t) n) ((singMap (OrbitCover.projection t.map)).app _ s) =
      BinaryElimination.bit (changes t.s (List.ofFn v)) := by
  let := OrbitCover.signs t.map t.map_involutive
  refine (cup_value_on_lift t.principal_cover (vertexLabel t) n s).trans ?_
  rw [← consecutive_eq_changes t n v]
  apply congrArg (consecutive n)
  funext i
  exact (congrArg (sheetLabelValue t) (hs i)).trans (sheetLabel_vertex t _)

end TopologicalFLM.Algorithms.Sheets

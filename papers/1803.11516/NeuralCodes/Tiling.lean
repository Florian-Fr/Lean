module

public import NeuralCodes.StackModel

/-!
# Square computation tableaux

The two axes index time and stack depth. A site condition can inspect the boundary
and the bit of the input word at the indicated depth. Horizontal and vertical conditions
apply to neighboring cells in the order of increasing depth and time, respectively.
-/

@[expose] public section

namespace NeuralCodes.Cook

/-- Local constraints on a square of tiles. -/
structure System (T : Type) where
  site : Bool → Bool → Bool → Bool → Option Bool → T → Prop
  horiz : T → T → Prop
  vert : T → T → Prop

/-- The square with coordinates from zero through `h` has a valid tiling. -/
def Tiles {T : Type} (R : System T) (w : List Bool) (h : ℕ) : Prop :=
  ∃ c : Fin (h + 1) → Fin (h + 1) → T,
    (∀ i j, R.site (decide (i.val = 0)) (decide (i.val = h)) (decide (j.val = 0))
      (decide (j.val = h)) w[j.val]? (c i j)) ∧
    (∀ i (j : Fin h), R.horiz (c i j.castSucc) (c i j.succ)) ∧
    (∀ (i : Fin h) j, R.vert (c i.castSucc j) (c i.succ j))

/-- A clause with three signed literals over a variable type. -/
abbrev Clause (V : Type) := Fin 3 → V × Bool

/-- Some literal in the clause is true. -/
def Holds {V : Type} (x : V → Bool) (c : Clause V) : Prop :=
  ∃ i, x (c i).1 = (c i).2

end NeuralCodes.Cook

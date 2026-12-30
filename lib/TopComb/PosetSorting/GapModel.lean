module

public import TopComb.Convex.NetworkRank
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Pi

/-!
# Encoding two prescribed gaps by three differences

The first two distinguished edges fix the internal gaps. The third fixes
the total span from bottom to top. All other edges give order constraints.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace TopComb.PosetSorting

structure GapModel (V E : Type*) where
  G : Network V E
  o : V
  t : V
  x : V
  y : V
  z : V
  a : E
  b : E
  c : E
  ab : a ≠ b
  ac : a ≠ c
  bc : b ≠ c
  sa : G.src a = y
  da : G.dst a = x
  sb : G.src b = z
  db : G.dst b = y
  sc : G.src c = t
  dc : G.dst c = o

namespace GapModel

variable {V E : Type*} (P : GapModel V E)

def B : Finset E := {P.a,P.b,P.c}

@[simp] theorem card_B : P.B.card = 3 := by simp [B,P.ab,P.ac,P.bc]

variable [Fintype V] [Fintype E]

def words (F : Finset E) (k l u : ℕ) : Finset (V → Fin (k+l+u+4)) :=
  univ.filter fun R => Function.Surjective R ∧ (R P.o).val = 0 ∧ (R P.t).val = k+l+u+3 ∧
    (R P.y).val = (R P.x).val + (k+1) ∧ (R P.z).val = (R P.y).val + (l+1) ∧
    (∀ e ∉ P.B, R (P.G.src e) ≤ R (P.G.dst e)) ∧
    ∀ e ∈ F \ P.B, R (P.G.src e) = R (P.G.dst e)

def weight {n : ℕ} (g : V → ℝ) (R : V → Fin n) : ℝ :=
  (insert (0:ℝ) ((univ.filter fun e => e ∉ P.B ∧ R (P.G.src e) = R (P.G.dst e)).image
    (P.G.grad g))).sup' (insert_nonempty _ _) id

end GapModel
end TopComb.PosetSorting

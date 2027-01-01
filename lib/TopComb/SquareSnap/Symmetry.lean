module

public import TopComb.SquareSnap.Coordinates
public import TopComb.SquareSnap.Quotient
public import TopComb.SquareSnap.Vertices

/-!
# Equivariance with respect to permutations of labels

The forward and inverse maps and both homotopies preserve every
permutation of labels. The same holds under the coordinate change
between the two rectangle conventions.
-/

@[expose] public section

noncomputable section

open Finset unitInterval

namespace TopComb.SquareSnap

variable {n w h : ℕ}

variable (e : Equiv.Perm (Fin n))

/-- Permute the labels in the cubical model. -/
def relabelD (x : Discrete n w h) : Discrete n w h :=
  ⟨x.val ∘ e,fun _ => x.property.1 _,fun _ _ h => x.property.2 _ _ (e.injective.ne h)⟩

/-- Permute the labels in the continuous model. -/
def relabelB (x : Board n w h) : Board n w h :=
  ⟨x.val ∘ e,fun _ => x.property.1 _,fun _ _ h => x.property.2 _ _ (e.injective.ne h)⟩

/-- Equivariance of both directions of the homotopy equivalence. -/
theorem equivariant (x : Discrete n w h) (y : Board n w h) :
    inclusion n w h (relabelD e x) = relabelB e (inclusion n w h x) ∧
    compress n w h (relabelB e y) = relabelD e (compress n w h y) :=
  ⟨rfl,rfl⟩

/-- Equivariance at every intermediate time. -/
theorem homotopy_equivariant (x : Discrete n w h) (y : Board n w h) (t : I) :
    discreteMotion n w h (t,relabelD e x) = relabelD e (discreteMotion n w h (t,x)) ∧
    motion n w h (t,relabelB e y) = relabelB e (motion n w h (t,y)) :=
  ⟨rfl,rfl⟩

/-- Changing coordinates commutes with relabeling. -/
theorem coordinate_equivariant (x : Discrete n w h) :
    (squareEquiv n w h (relabelD e x)).val = (squareEquiv n w h x).val ∘ e := rfl

/-- Cubical configurations using only the grid graph. -/
abbrev Graph (n w h : ℕ) := {p : Discrete n w h //
    ∀ i, (∃ k : ℕ, (p.val i).1 = k) ∨ ∃ k : ℕ, (p.val i).2 = k}

/-- Remark 4.2 as an identification of the two configuration spaces. -/
def graphEquiv (hn : (w+1)*(h+1)-2 ≤ n) : Graph n w h ≃ₜ Discrete n w h where
  toFun := Subtype.val
  invFun x := ⟨x,skeleton x hn⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_subtype_val
  continuous_invFun := continuous_id.subtype_mk _

end TopComb.SquareSnap

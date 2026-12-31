module

public import TopComb.FastReduction.Panel

/-!
# Square product tiles for the panel action

The input consists of a panel and a target list, each of length
at most the tile width. Gather the pivot rows of the target once,
then multiply by the successive row blocks of the panel.
-/

@[expose] public section

noncomputable section

open CategoryTheory Module TopComb.TowerAlgorithm
open scoped Classical

universe u

namespace TopComb.FastReduction

variable {k : Type} [Field k] {V W : Type u} [AddCommGroup W] [Module k W]
    {ι : Type u} [Finite ι] (B : Basis ι k W)

/-- Index of a row in the dense input. -/
def position (ι : Type u) [Finite ι] : ι ≃ Fin (Nat.card ι) :=
  let _ := Fintype.ofFinite ι
  Fintype.equivFinOfCardEq (Nat.card_eq_fintype_card.symm)

/-- Read one vector from the panel, with zero padding. -/
def vector (p : Panel ι W) (j : ℕ) : W :=
  (p[j]?.map Prod.snd).getD 0

/-- Read the corresponding pivot entry of a target. -/
def coefficient (p : Panel ι W) (x : W) (j : ℕ) : k :=
  (p[j]?.map fun e => B.coord e.1 x).getD 0

omit [Finite ι] in
theorem dot (p : Panel ι W) {b : ℕ} (h : p.length ≤ b) (x : W) (i : ι) :
    ∑ j : Fin b, B.coord i (vector p j.val) * coefficient B p x j.val =
      B.coord i (delta B p x) := by
  induction p generalizing b with
  | nil => simp [delta,vector,coefficient]
  | cons e p ih =>
    rcases e with ⟨a,u⟩
    cases b with
    | zero => simp at h
    | succ b =>
      rw [Fin.sum_univ_succ]
      have he (j : Fin b) :
          B.coord i (vector ((a,u)::p) j.succ.val) *
            coefficient B ((a,u)::p) x j.succ.val =
            B.coord i (vector p j.val) * coefficient B p x j.val := by
        simp [vector,coefficient]
      simp only [he]
      rw [ih (by simpa using h : p.length ≤ b)]
      simp [delta,vector,coefficient,mul_comm]

/-- The matrix containing a single row block of the panel. -/
def left (b z : ℕ) (p : Panel ι W) : Matrix (Fin b) (Fin b) k :=
  Matrix.of fun i j =>
    let r := i.val + b*z
    if h : r < Nat.card ι then B.coord ((position ι).symm ⟨r,h⟩) (vector p j.val) else 0

/-- The gathered matrix, shared among all row blocks. -/
def right (b : ℕ) (p : Panel ι W) (l : List (V × W)) : Matrix (Fin b) (Fin b) k :=
  Matrix.of fun i j => coefficient B p ((l[j.val]?.map Prod.snd).getD 0) i.val

/-- A single square multiplication for each row block. -/
def products (b : ℕ) (p : Panel ι W) (l : List (V × W)) (z : ℕ) :=
  left B b z p * right B b p l

theorem result (p : Panel ι W) (l : List (V × W)) {b : ℕ} (hp : p.length ≤ b)
    (j : Fin b) (hj : j.val < l.length) (i : Fin b) (z : ℕ) (hi : i.val + b*z < Nat.card ι) :
    products B b p l z i j =
      B.coord ((position ι).symm ⟨i.val + b*z,hi⟩) (delta B p l[j.val].2) := by
  rw [products,Matrix.mul_apply,← dot B p hp]
  apply Finset.sum_congr rfl
  intro a _
  simp only [left,right,Matrix.of_apply,dite_eq_left hi,List.getElem?_eq_getElem hj,
    Option.map_some,Option.getD_some]

end TopComb.FastReduction

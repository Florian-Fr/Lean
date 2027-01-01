module

public import TopComb.PresentationReduction.Products

/-! # Triangular inversion by two recursive calls and two products -/

@[expose] public section

noncomputable section

open Matrix

namespace TopComb.PresentationReduction

variable {κ K : Type*} [LinearOrder κ] [Fintype κ] [Field K]

/-- Upper triangular with nonzero diagonal. -/
structure Triangular (A : Matrix κ κ K) : Prop where
  /-- Every diagonal entry is invertible. -/
  diag : ∀ i, A i i ≠ 0
  /-- All entries below the diagonal vanish. -/
  upper : ∀ i j, j < i → A i j = 0

variable {A : Matrix κ κ K}

omit [Fintype κ] in
theorem Triangular.principal (h : Triangular A) (p : κ → Prop) :
    Triangular (A.submatrix (Subtype.val (p := p)) Subtype.val) where
  diag i := h.diag i.val
  upper i j hij := h.upper i.val j.val hij

theorem Triangular.base (h : Triangular A) (hc : Fintype.card κ ≤ 1) :
    A * A.map Inv.inv = 1 := by
  have hs := Fintype.card_le_one_iff_subsingleton.mp hc
  ext i j
  rw [Subsingleton.elim i j, Matrix.mul_apply,Finset.sum_eq_single j]
  · simp [h.diag]
  · exact fun k _ hn => (hn (Subsingleton.elim k j)).elim
  · simp

/-- The first diagonal block. -/
def upperLeft (A : Matrix κ κ K) (b : ℕ) : Matrix (L κ b) (L κ b) K :=
  A.submatrix Subtype.val Subtype.val

/-- The block above the diagonal. -/
def upperRight (A : Matrix κ κ K) (b : ℕ) : Matrix (L κ b) (R κ b) K :=
  A.submatrix Subtype.val Subtype.val

/-- The second diagonal block. -/
def lowerRight (A : Matrix κ κ K) (b : ℕ) : Matrix (R κ b) (R κ b) K :=
  A.submatrix Subtype.val Subtype.val

theorem Triangular.blocks (h : Triangular A) (b : ℕ) :
    A.submatrix (cut κ b) (cut κ b) =
      fromBlocks (upperLeft A b) (upperRight A b) 0 (lowerRight A b) := by
  ext (i | i) (j | j)
  · rfl
  · rfl
  · exact h.upper i.val j.val (before κ b j i)
  · rfl

theorem Triangular.merge (h : Triangular A) {b : ℕ}
    (U : Matrix (L κ b) (L κ b) K) (V : Matrix (R κ b) (R κ b) K)
    (hu : upperLeft A b * U = 1) (hv : lowerRight A b * V = 1) :
    A * pack U (-(U * upperRight A b * V)) 0 V = 1 := by
  suffices he : (A * pack U (-(U * upperRight A b * V)) 0 V).submatrix
      (cut κ b) (cut κ b) = (1 : Matrix κ κ K).submatrix (cut κ b) (cut κ b) by
    ext i j
    obtain ⟨i,rfl⟩ := (cut κ b).surjective i
    obtain ⟨j,rfl⟩ := (cut κ b).surjective j
    exact congrFun (congrFun he i) j
  rw [← Matrix.submatrix_mul_equiv _ _ _ (cut κ b),pack_cut,h.blocks,
    Matrix.fromBlocks_multiply,Matrix.submatrix_one_equiv]
  simp [← Matrix.mul_assoc,hu,hv,Matrix.fromBlocks_one]

/-- The identity matrix is independent of the decision procedure on its indices. -/
theorem identity_eq {I : Type*} {p q : DecidableEq I} {X : Matrix I I K}
    (h : letI := p; X = 1) : letI := q; X = 1 := by
  rw [Subsingleton.elim q p]
  exact h

theorem half_le {d n : ℕ} (hn : n ≤ 2^(d+1)) : n ≤ 2^d+2^d := by
  simpa [pow_succ,mul_two] using hn

/-- Block formula for the inverse of a triangular matrix. The two products
form the upper right block, with a final negation during assembly. -/
def invert (d : ℕ) {κ : Type*} [LinearOrder κ] [Fintype κ]
    (A : Matrix κ κ K) (h : Triangular A) (hc : Fintype.card κ ≤ 2^d) :
    Run {B : Matrix κ κ K // A * B = 1} :=
  match d with
  | 0 => ⟨⟨A.map Inv.inv,h.base (by simpa using hc)⟩,[.entries 1]⟩
  | d+1 =>
    let l := left_le κ (2^d)
    let r := right_le κ (2^d) (half_le hc)
    let u := invert d (upperLeft A (2^d)) (h.principal _) l
    let v := invert d (lowerRight A (2^d)) (h.principal _) r
    let x := times d u.value.val (upperRight A (2^d)) l r
    let y := times d x.value v.value.val r r
    ⟨⟨pack u.value.val (-y.value) 0 v.value.val,
      h.merge _ _ (identity_eq u.value.property) (identity_eq v.value.property)⟩,
      u.ops ++ v.ops ++ x.ops ++ y.ops ++ [.entries (Fintype.card κ ^ 2)]⟩

end TopComb.PresentationReduction

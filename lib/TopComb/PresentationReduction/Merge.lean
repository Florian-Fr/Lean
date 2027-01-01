module

public import TopComb.PresentationReduction.Clear

/-! # Combining reductions of adjacent column intervals -/

@[expose] public section

noncomputable section

open Matrix

namespace TopComb.PresentationReduction

variable {ι κ K : Type*} [LinearOrder ι] [LinearOrder κ] [Fintype κ] [Field K]

/-- No reduction is needed for at most one column. -/
def small (A : Matrix ι κ K) (hc : Fintype.card κ ≤ 1) : Reduction A where
  V := 1
  diag _ := Matrix.one_apply_eq _
  upper _ _ h := Matrix.one_apply_ne h.ne'
  reduced := by
    have := Fintype.card_le_one_iff_subsingleton.mp hc
    exact fun _ _ _ _ _ => Subsingleton.elim _ _

variable {b : ℕ} (A : Matrix ι κ K)

/-- The first interval of columns. -/
def left (b : ℕ) : Matrix ι (L κ b) K := A.submatrix id Subtype.val

/-- The second interval of columns. -/
def right (b : ℕ) : Matrix ι (R κ b) K := A.submatrix id Subtype.val

omit [Field K] [LinearOrder ι] in
theorem split_columns (b : ℕ) :
    A.submatrix id (cut κ b) = fromCols (left A b) (right A b) := by
  ext _ (_ | _) <;> rfl

variable (u : Reduction (left A b)) (c : Cleared (left A b * u.V) (right A b))
  (v : Reduction c.S)

/-- Right multiplication by the second change of basis preserves
zero rows of the cleared matrix. -/
theorem disjoint_pivots (i : ι) (j : L κ b) (k : R κ b)
    (h : Pivot (left A b * u.V) i j) (h' : Pivot (c.S * v.V) i k) : False := by
  apply h'.1
  simp [Matrix.mul_apply,c.zero i j h]

theorem blocks_reduced :
    Reduced (fromCols (left A b * u.V) (c.S * v.V)) := by
  rintro i (j | j) (k | k) hj hk
  · exact congrArg Sum.inl (u.reduced i j k hj hk)
  · exact (disjoint_pivots A u c v i j k hj hk).elim
  · exact (disjoint_pivots A u c v i k j hk hj).elim
  · exact congrArg Sum.inr (v.reduced i j k hj hk)

theorem merged_columns :
    (A * pack u.V (-(u.V * c.X * v.V)) 0 v.V).submatrix id (cut κ b) =
      fromCols (left A b * u.V) (c.S * v.V) := by
  rw [← Matrix.submatrix_mul_equiv _ _ _ (cut κ b),split_columns,pack_cut,
    Matrix.fromCols_mul_fromBlocks]
  have hs : c.S * v.V = (right A b - left A b * u.V * c.X) * v.V :=
    congrArg (· * v.V) c.eq
  rw [hs,Matrix.sub_mul]
  simp [← Matrix.mul_assoc,sub_eq_add_neg,add_comm]

omit [LinearOrder κ] [Fintype κ] in
theorem of_permuted {α : Type*} {B : Matrix ι κ K} (e : α ≃ κ)
    (h : Reduced (B.submatrix id e)) : Reduced B := by
  intro i j k hj hk
  obtain ⟨j,rfl⟩ := e.surjective j
  obtain ⟨k,rfl⟩ := e.surjective k
  exact congrArg e (h i j k hj hk)

theorem merged_reduced : Reduced (A * pack u.V (-(u.V * c.X * v.V)) 0 v.V) := by
  apply of_permuted (cut κ b)
  rw [merged_columns]
  exact blocks_reduced A u c v

/-- Multiply the change-of-basis factors and pack into the original indices. -/
def merge (d : ℕ) (hl : Fintype.card (L κ b) ≤ 2^d)
    (hr : Fintype.card (R κ b) ≤ 2^d) : Run (Reduction A) :=
  let x := times d u.V c.X hl hr
  let y := times d x.value v.V hr hr
  ⟨⟨pack u.V (-y.value) 0 v.V, pack_diag _ _ _ u.diag v.diag,
      pack_upper _ _ _ u.upper v.upper,merged_reduced A u c v⟩,
    x.ops ++ y.ops ++ [.entries (Fintype.card κ ^ 2)]⟩

end TopComb.PresentationReduction

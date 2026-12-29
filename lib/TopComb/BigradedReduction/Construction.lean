module

public import TopComb.BigradedReduction.Cancellation
public import TopComb.BigradedReduction.Rigidity

/-!
# The matrix product construction

Figure 6 and Theorem 17 of arXiv:2612.05934. The input consists of copies of the
two factors, an identity matrix, zeros and ones. Cancellation gives the negative
product bordered by ones. The grades force this presentation to be minimal.
-/

@[expose] public section

noncomputable section

open Matrix Sum

namespace TopComb.BigradedReduction

universe u

variable {K : Type u} [Field K] {n : ℕ}

/-- Ordinary indices and the distinguished index `none`, denoted by a star in Figure 6. -/
abbrev Vertex (n : ℕ) := Option (Fin n)

/-- The first summand indexes the identity block, the second the surviving basis. -/
abbrev Index (n : ℕ) := Fin n ⊕ Vertex n

theorem card_vertex (n : ℕ) : Fintype.card (Vertex n) = n + 1 := by
  simp [Vertex]

/-- Both nonzero free modules of the input have rank `2n + 1` in Theorem 17
of arXiv:2612.05934. -/
theorem card_index (n : ℕ) : Fintype.card (Index n) = 2 * n + 1 := by
  unfold Index
  rw [Fintype.card_sum, card_vertex, Fintype.card_fin]
  omega

/-- The one-based index, with zero for the distinguished index. -/
def position : Vertex n → ℕ
  | none => 0
  | some i => i.val + 1

theorem position_le (i : Vertex n) : position i ≤ n := by
  cases i with
  | none => exact Nat.zero_le _
  | some i => exact i.isLt

theorem position_injective : Function.Injective (position (n := n)) := by
  rintro (_ | i) (_ | j) <;> simp [position, Fin.ext_iff]

/-- The grades of `vᵢ` and `v∗`. -/
def rowGrade (i : Vertex n) : Grade := (position i, n - position i)

/-- The grades of `δⱼ` and `δ∗`. -/
def colGrade (j : Vertex n) : Grade := (n + position j, 2 * n - position j)

theorem rowGrade_le (i : Vertex n) : rowGrade i ≤ (n, n) :=
  ⟨position_le i, Nat.sub_le _ _⟩

theorem le_colGrade (j : Vertex n) : (n, n) ≤ colGrade j := by
  have := position_le j
  rw [colGrade, Prod.mk_le_mk]
  omega

theorem rowGrade_ne_colGrade (hn : 0 < n) (i j : Vertex n) : rowGrade i ≠ colGrade j := by
  have := position_le i
  have := position_le j
  rw [rowGrade, colGrade, ne_eq, Prod.mk.injEq]
  omega

theorem rowGrade_incomparable : Incomparable (rowGrade (n := n)) := by
  intro i j h
  have := position_le i
  have := position_le j
  rw [rowGrade, rowGrade, Prod.mk_le_mk] at h
  exact position_injective (by omega)

theorem colGrade_incomparable : Incomparable (colGrade (n := n)) := by
  intro i j h
  have := position_le i
  have := position_le j
  rw [colGrade, colGrade, Prod.mk_le_mk] at h
  exact position_injective (by omega)

variable (E D : Matrix (Fin n) (Fin n) K)

/-- The off-diagonal and lower right blocks of Figure 6(b) of arXiv:2612.05934. -/
def blocks : Blocks K (fun _ : Fin n ↦ (n, n)) (rowGrade (n := n)) (colGrade (n := n)) where
  E := Matrix.of fun i j ↦ match i with
    | none => 0
    | some i => E i j
  D := Matrix.of fun i j ↦ match j with
    | none => 0
    | some j => D i j
  F := Matrix.of fun i j ↦ match i, j with
    | some _, some _ => 0
    | _, _ => 1
  gradedE _ i h := (h (rowGrade_le i)).elim
  gradedD j _ h := (h (le_colGrade j)).elim
  gradedF j i h := (h ((rowGrade_le i).trans (le_colGrade j))).elim

/-- The input boundary in Theorem 17 of arXiv:2612.05934. The outgoing boundary is zero. -/
def input : Boundary K (Index n) (Index n) := (blocks E D).boundary

/-- The matrix `Γ` obtained by cancelling the first `n` generators and relations. -/
def reduced : Boundary K (Vertex n) (Vertex n) := (blocks E D).schur

/-- The reduced matrix presents homology of the input in Theorem 17 of arXiv:2612.05934. -/
def reducedPresentation : (reduced E D).Presentation (input E D).homology :=
  (blocks E D).cancel (input E D).presentation

theorem reduced_entry (i j : Fin n) :
    (reduced E D).mat (some i) (some j) = -(E * D) i j := by
  simp [reduced, Blocks.schur, blocks, Matrix.mul_apply]

theorem reduced_star_row (j : Vertex n) : (reduced E D).mat none j = 1 := by
  cases j <;> simp [reduced, Blocks.schur, blocks, Matrix.mul_apply]

theorem reduced_star_col (i : Vertex n) : (reduced E D).mat i none = 1 := by
  cases i <;> simp [reduced, Blocks.schur, blocks, Matrix.mul_apply]

/-- Minimality in Theorem 17 of arXiv:2612.05934. At the birth of a column, the
distinguished row reads off its coefficient since all other columns are unavailable. -/
theorem reduced_minimal (hn : 0 < n) : (reduced E D).Minimal where
  strict i j h := (rowGrade_ne_colGrade hn i j h).elim
  irredundant j x hx he := by
    have h : ∑ k, (reduced E D).mat none k * x k = 0 := congrFun he none
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _), reduced_star_row, one_mul] at h
    · exact h
    · intro k _ hk
      exact mul_eq_zero_of_right _ (hx k fun h ↦ hk (colGrade_incomparable k j h))

/-- Every presentation of the homology in Theorem 17 of arXiv:2612.05934 has at least
`n + 1` rows and at least `n + 1` columns. -/
theorem ranks_le (hn : 0 < n) {I J : Type} [Fintype I] [Fintype J]
    {Q : Boundary K I J} (q : Q.Presentation (input E D).homology) :
    n + 1 ≤ Fintype.card I ∧ n + 1 ≤ Fintype.card J := by
  rw [← card_vertex]
  exact (reducedPresentation E D).ranks_le q (reduced_minimal E D hn)
    rowGrade_incomparable colGrade_incomparable

end TopComb.BigradedReduction

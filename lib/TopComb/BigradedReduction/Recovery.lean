module

public import TopComb.BigradedReduction.Construction
public import TopComb.BigradedReduction.Cokernel
import Mathlib.Tactic.Ring

/-!
# Recovering the matrix product from any minimal presentation

The algebraic reduction of Theorem 17 of arXiv:2612.05934. The rows and columns can
be matched using their grades alone. For any such matching, four entries per output
coordinate suffice to recover the product. The nonzero denominators follow from the
border of ones, even when some entries of the product vanish.
-/

@[expose] public section

noncomputable section

open Matrix CategoryTheory

namespace TopComb.BigradedReduction

universe u

variable {K : Type u} [Field K] {n : ℕ} {I J : Type}

/-- The negative cross ratio in Theorem 17 of arXiv:2612.05934, with `none` indexing
the distinguished row and column. -/
def recover (A : Matrix I J K) (r : Vertex n → I) (c : Vertex n → J) :
    Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j ↦ -(A (r (some i)) (c (some j)) * A (r none) (c none)) /
    (A (r (some i)) (c none) * A (r none) (c (some j)))

variable (E D : Matrix (Fin n) (Fin n) K) (hn : 0 < n)
  [Fintype I] [Fintype J] {Q : Boundary K I J}
  (q : Q.Presentation (input E D).homology)

include hn q in
/-- For the homology in Theorem 17 of arXiv:2612.05934, the matrix minimality
criterion is equivalent to having minimum ranks. -/
theorem minimal_iff_card :
    Q.Minimal ↔ Fintype.card I = n + 1 ∧ Fintype.card J = n + 1 := by
  have h := (reducedPresentation E D).rigidity q (reduced_minimal E D hn)
    rowGrade_incomparable colGrade_incomparable
  constructor
  · intro hQ
    obtain ⟨s⟩ := h (.inl hQ)
    exact ⟨(Fintype.card_congr s.rows).symm.trans (card_vertex n),
      (Fintype.card_congr s.cols).symm.trans (card_vertex n)⟩
  · rintro ⟨hi, hj⟩
    obtain ⟨s⟩ := h (.inr (by rw [hi, hj, card_vertex]; exact ⟨le_rfl, le_rfl⟩))
    have hc := colGrade_incomparable.transport s.cols s.col_eq
    constructor
    · intro i j he
      obtain ⟨i, rfl⟩ := s.rows.surjective i
      obtain ⟨j, rfl⟩ := s.cols.surjective j
      rw [s.row_eq, s.col_eq] at he
      exact (rowGrade_ne_colGrade hn i j he).elim
    · intro j x hx he
      obtain ⟨j, rfl⟩ := s.cols.surjective j
      have hz : ∑ k, Q.mat (s.rows none) k * x k = 0 := congrFun he (s.rows none)
      rw [Finset.sum_eq_single_of_mem (s.cols j) (Finset.mem_univ _), s.entry,
        reduced_star_row, mul_one] at hz
      · exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero (s.r_ne _) (s.c_ne _))
      · intro k _ hk
        exact mul_eq_zero_of_right _ (hx k fun h ↦ hk (hc _ _ h))

variable (hQ : Q.Minimal)

include hn q hQ in
/-- The rows and columns of any minimal presentation in Theorem 17 of
arXiv:2612.05934 match the surviving grades in Figure 6. -/
theorem grade_matching :
    ∃ (r : Vertex n ≃ I) (c : Vertex n ≃ J),
      (∀ i, Q.row (r i) = rowGrade i) ∧ (∀ j, Q.rel (c j) = colGrade j) := by
  obtain ⟨s⟩ := (reducedPresentation E D).rigidity q (reduced_minimal E D hn)
    rowGrade_incomparable colGrade_incomparable (.inl hQ)
  exact ⟨s.rows, s.cols, s.row_eq, s.col_eq⟩

variable (r : Vertex n → I) (c : Vertex n → J)
  (hr : ∀ i, Q.row (r i) = rowGrade i) (hc : ∀ j, Q.rel (c j) = colGrade j)

include hn q hQ hr hc

private theorem matching_scalars :
    ∃ (a b : Vertex n → K), (∀ i, a i ≠ 0) ∧ (∀ j, b j ≠ 0) ∧
      ∀ i j, Q.mat (r i) (c j) = a i * (reduced E D).mat i j * b j := by
  obtain ⟨s⟩ := (reducedPresentation E D).rigidity q (reduced_minimal E D hn)
    rowGrade_incomparable colGrade_incomparable (.inl hQ)
  refine ⟨s.r, s.c, s.r_ne, s.c_ne, fun i j ↦ ?_⟩
  have hi : r i = s.rows i :=
    rowGrade_incomparable.transport s.rows s.row_eq _ _ ((hr i).trans (s.row_eq i).symm).le
  have hj : c j = s.cols j :=
    colGrade_incomparable.transport s.cols s.col_eq _ _ ((hc j).trans (s.col_eq j).symm).le
  rw [hi, hj, s.entry]

/-- The two factors in the denominator of the recovery formula in Theorem 17
of arXiv:2612.05934 have nonzero product. -/
theorem denominator_ne_zero (i j : Fin n) :
    Q.mat (r (some i)) (c none) * Q.mat (r none) (c (some j)) ≠ 0 := by
  obtain ⟨a, b, ha, hb, he⟩ := matching_scalars E D hn q hQ r c hr hc
  rw [he, he, reduced_star_col, reduced_star_row, mul_one, mul_one]
  exact mul_ne_zero (mul_ne_zero (ha _) (hb _)) (mul_ne_zero (ha _) (hb _))

/-- Theorem 17 of arXiv:2612.05934, algebraic reduction. Any minimal presentation of
the input homology yields the product, for every choice of matching by grade. -/
theorem recover_eq_mul : recover Q.mat r c = E * D := by
  obtain ⟨a, b, _, _, he⟩ := matching_scalars E D hn q hQ r c hr hc
  ext i j
  rw [recover, Matrix.of_apply, div_eq_iff (denominator_ne_zero E D hn q hQ r c hr hc i j)]
  simp only [he, reduced_entry, reduced_star_col, reduced_star_row]
  ring

omit q hQ hr hc in
/-- Theorem 17 of arXiv:2612.05934 in terms of the solver output alone. An isomorphism
of graded cokernels and minimum ranks suffice. No choice of maps between the two free
presentations enters the decoder. -/
theorem reduction (e : Q.homology ≅ (input E D).homology)
    (hi : Fintype.card I = n + 1) (hj : Fintype.card J = n + 1) :
    ∃ (r : Vertex n ≃ I) (c : Vertex n ≃ J),
      (∀ i, Q.row (r i) = rowGrade i) ∧ (∀ j, Q.rel (c j) = colGrade j) ∧
      (∀ i j : Fin n, Q.mat (r (some i)) (c none) * Q.mat (r none) (c (some j)) ≠ 0) ∧
      recover Q.mat r c = E * D := by
  let p := Q.presentation.transport e
  have h := (minimal_iff_card E D hn p).mpr ⟨hi, hj⟩
  obtain ⟨r, c, hr, hc⟩ := grade_matching E D hn p h
  exact ⟨r, c, hr, hc, denominator_ne_zero E D hn p h r c hr hc,
    recover_eq_mul E D hn p h r c hr hc⟩

end TopComb.BigradedReduction

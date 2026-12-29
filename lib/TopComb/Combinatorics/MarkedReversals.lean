module

public import Mathlib.Algebra.Order.Ring.Nat
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Order.Fin.Basic

/-!
# Reversals of a sequence with marked positions

A sequence of `n` elements is reversed by exchanges of neighbours, such that every pair is exchanged
once. Each position carries a mark `true` or `false`, and an exchange does not change the marks. Two
neighbours can be exchanged only if the marks of their positions are not `true` for the lower and
`false` for the upper position. So a position with the mark `true` next to a position with the mark
`false` is a barrier. At certain other times one mark is changed. Finally the marks are the opposite
of the mirrored first marks. The question is how many changes of marks are needed; the answer for
two sequences with opposite marks is in `TopComb.Combinatorics.MarkedReversalChanges`.

This module contains the definitions and the main tool, *borders*: a lower and an upper border that
divide the positions at each time into three parts, such that no element passes a border freely.

## Main definitions

* `TopComb.MarkedReversals.IsMarkedReversal T σ D B`: the reversal with positions `σ t r`, marks
  `D t k` and times `B` of the changes of marks.
* `TopComb.MarkedReversals.IsBorder T D L U`: the first `L t` and the last `U t` positions are cut
  off by borders.
* `TopComb.MarkedReversals.state`: the state of a position with respect to borders.
* `TopComb.MarkedReversals.IsConstantPair T D L U g g' b`: two positions `g t`, `g' t` between the
  borders that keep their states.

## Main results

* `TopComb.MarkedReversals.IsBorder.state_succ`: the state of a position changes only together with
  its mark.
* `TopComb.MarkedReversals.IsConstantPair.exists_larger_border`: **a constant pair gives a larger
  border**, for the marks or for the opposite marks.

## References

* D. Orden, P. Ramos, G. Salazar, *Balanced lines in two-coloured point sets*, arXiv:0905.3380.
-/

@[expose] public section

namespace TopComb.MarkedReversals

variable {n T : ℕ}

/-! ### Reversals -/

/-- **A reversal with marks.** At the time `t` the element `r` has the position `σ t r`, and the
position `k` has the mark `D t k`. At first `σ 0 r = r`, and at the time `T` the order is reversed
and each mark is the opposite of the first mark at the mirrored position. In one step either the
order does not change, and marks change only at the times in `B`, for one position each, or the
marks do not change and two neighbours are exchanged that were not exchanged before. If the lower
one of the two neighbouring positions has the mark `true`, then so has the upper one. -/
structure IsMarkedReversal (T : ℕ) (σ : ℕ → Equiv.Perm (Fin n)) (D : ℕ → Fin n → Bool)
    (B : Finset ℕ) : Prop where
  zero : σ 0 = 1
  last : ∀ r, σ T r = r.rev
  marks : ∀ k, D T k.rev = !D 0 k
  step : ∀ t < T, (σ (t + 1) = σ t ∧
      (D (t + 1) = D t ∨ t ∈ B ∧ ∃ k₀, ∀ k ≠ k₀, D (t + 1) k = D t k)) ∨
    (D (t + 1) = D t ∧ ∃ i j : Fin n, (j : ℕ) = i + 1 ∧ (σ t).symm i < (σ t).symm j ∧
      (D t i = true → D t j = true) ∧ σ (t + 1) = Equiv.swap i j * σ t)

/-- **Borders.** At the time `t` the first `L t` positions are below the lower border and the last
`U t` positions are above the upper border. The last position below the lower border has the mark
`true`, as well as all positions that the lower border passes in a step. The marks at the upper
border are `false`. The reversal exchanges the two borders. -/
structure IsBorder (T : ℕ) (D : ℕ → Fin n → Bool) (L U : ℕ → ℕ) : Prop where
  add_le : ∀ t ≤ T, L t + U t ≤ n
  low : ∀ t < T, ∀ k : Fin n, min (L t) (L (t + 1)) ≤ k + 1 → k + 1 ≤ max (L t) (L (t + 1)) →
    D t k = true ∧ D (t + 1) k = true
  high : ∀ t < T, ∀ k : Fin n, min (U t) (U (t + 1)) + k ≤ n → n ≤ max (U t) (U (t + 1)) + k →
    D t k = false ∧ D (t + 1) k = false
  left_last : L T = U 0
  right_last : U T = L 0

/-- **The state of a position** with respect to borders: `false` below the lower border, `true`
above the upper border, and the opposite of the mark between the borders. -/
def state (l u : ℕ) (d : Fin n → Bool) (k : Fin n) : Bool :=
  decide (n ≤ k + u) || (decide (l ≤ k) && !d k)

theorem state_eq_true {l u : ℕ} {d : Fin n → Bool} {k : Fin n} :
    state l u d k = true ↔ n ≤ k + u ∨ l ≤ k ∧ d k = false := by
  simp [state]

theorem state_eq_false {l u : ℕ} {d : Fin n → Bool} {k : Fin n} :
    state l u d k = false ↔ k + u < n ∧ (k < l ∨ d k = true) := by
  rw [← Bool.not_eq_true, state_eq_true, not_or, not_and_or, not_le, not_le, Bool.not_eq_false]

section Border

variable {D : ℕ → Fin n → Bool} {L U : ℕ → ℕ} (hb : IsBorder T D L U)
include hb

/-- The state of a position changes only if its mark changes. -/
theorem IsBorder.state_succ {t : ℕ} (ht : t < T) {k : Fin n} (h : D (t + 1) k = D t k) :
    state (L (t + 1)) (U (t + 1)) (D (t + 1)) k = state (L t) (U t) (D t) k := by
  have h1 := hb.add_le t ht.le
  have h2 := hb.add_le (t + 1) ht
  have h3 := hb.low t ht k
  have h4 := hb.high t ht k
  have hk := k.2
  rw [Bool.eq_iff_iff, state_eq_true, state_eq_true, h]
  rw [h] at h3 h4
  cases hd : D t k <;> simp only [hd, reduceCtorEq, and_true, and_false, or_false, and_self,
    imp_false, implies_true] at h3 h4 ⊢ <;> omega

/-- If two neighbours can be exchanged and the upper position has the state `true`, then so has the
lower position. -/
theorem IsBorder.state_imp {t : ℕ} (ht : t < T) {i j : Fin n} (hij : (j : ℕ) = i + 1)
    (h : D t i = true → D t j = true) (hj : state (L t) (U t) (D t) j = true) :
    state (L t) (U t) (D t) i = true := by
  have h1 := hb.add_le t ht.le
  have h3 := hb.low t ht i
  have h4 := hb.high t ht j
  have hk := j.2
  rw [state_eq_true] at hj ⊢
  cases hi : D t i <;> cases hj' : D t j <;>
    simp only [hi, hj', reduceCtorEq, and_true, and_false, or_false, false_and, true_and,
      imp_false, not_true_eq_false, forall_const] at h h3 h4 hj ⊢ <;> omega

end Border

/-! ### Larger borders -/

/-- **A constant pair**: two positions `g t < g' t` between the borders, mirrored by the reversal,
that follow the exchanges of neighbours and always have the states `b` and `!b`. -/
structure IsConstantPair (T : ℕ) (D : ℕ → Fin n → Bool) (L U : ℕ → ℕ) (g g' : ℕ → Fin n)
    (b : Bool) : Prop where
  le_zero : L 0 ≤ g 0
  lt : ∀ t ≤ T, g t < g' t
  state_left : ∀ t ≤ T, state (L t) (U t) (D t) (g t) = b
  state_right : ∀ t ≤ T, state (L t) (U t) (D t) (g' t) = !b
  step_left : ∀ t < T, (g (t + 1) = g t ∨ D (t + 1) = D t) ∧
    (g (t + 1) : ℕ) ≤ g t + 1 ∧ (g t : ℕ) ≤ g (t + 1) + 1
  step_right : ∀ t < T, (g' (t + 1) = g' t ∨ D (t + 1) = D t) ∧
    (g' (t + 1) : ℕ) ≤ g' t + 1 ∧ (g' t : ℕ) ≤ g' (t + 1) + 1
  last_left : (g T : ℕ) + g' 0 + 1 = n
  last_right : (g' T : ℕ) + g 0 + 1 = n

variable {D : ℕ → Fin n → Bool} {L U : ℕ → ℕ}

private theorem both_of_step {g : ℕ → Fin n} {t : ℕ} {k : Fin n} {c : Bool}
    (h : g (t + 1) = g t ∨ D (t + 1) = D t) (hk : k = g t ∨ k = g (t + 1))
    (h1 : k = g t → D t k = c) (h2 : k = g (t + 1) → D (t + 1) k = c) :
    D t k = c ∧ D (t + 1) k = c := by
  rcases h with h | h
  · rw [h, or_self] at hk
    exact ⟨h1 hk, h2 (hk.trans h.symm)⟩
  · rw [h] at h2 ⊢
    rw [and_self]
    exact hk.elim h1 h2

/-- The positions that the lower one of two moving positions passes. -/
private theorem of_between_left {a a' x x' k : ℕ} (h : a' ≤ a + 1 ∧ a ≤ a' + 1)
    (h1 : min (min (a + 1) (n + 1 - x)) (min (a' + 1) (n + 1 - x')) ≤ k + 1)
    (h2 : k + 1 ≤ max (min (a + 1) (n + 1 - x)) (min (a' + 1) (n + 1 - x')))
    (h3 : ¬ (min x x' + k ≤ n ∧ n ≤ max x x' + k)) :
    (k = a ∨ k = a') ∧ k + x < n ∧ k + x' < n := by
  have h4 : k + x < n ∧ k + x' < n := by
    rcases le_total x x' with h4 | h4
    · rw [min_eq_left h4, max_eq_right h4] at h3
      omega
    · rw [min_eq_right h4, max_eq_left h4] at h3
      omega
  refine ⟨?_, h4⟩
  omega

/-- The positions that the upper one of two moving positions passes. -/
private theorem of_between_right {a a' x x' k : ℕ} (ha : a < n) (ha' : a' < n) (hx : x ≤ n)
    (hx' : x' ≤ n) (h : a' ≤ a + 1 ∧ a ≤ a' + 1)
    (h1 : min (min (n - a) (n + 1 - x)) (min (n - a') (n + 1 - x')) + k ≤ n)
    (h2 : n ≤ max (min (n - a) (n + 1 - x)) (min (n - a') (n + 1 - x')) + k)
    (h3 : ¬ (min x x' ≤ k + 1 ∧ k + 1 ≤ max x x')) :
    (k = a ∨ k = a') ∧ x ≤ k ∧ x' ≤ k := by
  have h4 : x ≤ k ∧ x' ≤ k := by
    rcases le_total x x' with h4 | h4
    · rw [min_eq_left h4, max_eq_right h4] at h3
      omega
    · rw [min_eq_right h4, max_eq_left h4] at h3
      omega
  refine ⟨?_, h4⟩
  omega

/-- A constant pair with the states `false` and `true`: the borders are moved to the pair. -/
private theorem larger_border_false (hb : IsBorder T D L U) {g g' : ℕ → Fin n}
    (h : IsConstantPair T D L U g g' false) :
    ∃ L' U', IsBorder T D L' U' ∧ (∀ t ≤ T, L t ≤ L' t ∧ U t ≤ U' t) ∧ L 0 < L' 0 := by
  have h3 := h.last_left
  have h4 := h.last_right
  have h5 := hb.left_last
  have h6 := hb.right_last
  have h7 := h.le_zero
  have h9 := hb.add_le 0 (Nat.zero_le _)
  refine ⟨fun t => max (L t) (g t + 1), fun t => max (U t) (n - g' t),
    ⟨fun t ht => ?_, fun t ht k => ?_, fun t ht k => ?_, ?_, ?_⟩,
    fun t _ => ⟨le_max_left _ _, le_max_left _ _⟩, by dsimp only; omega⟩
  · have h10 := h.lt t ht
    have h11 := h.state_left t ht
    have h12 := h.state_right t ht
    have h13 := hb.add_le t ht
    rw [state_eq_false] at h11
    rw [Bool.not_false, state_eq_true] at h12
    rw [Fin.lt_def] at h10
    omega
  · intro h10 h11
    by_cases h12 : min (L t) (L (t + 1)) ≤ k + 1 ∧ k + 1 ≤ max (L t) (L (t + 1))
    · exact hb.low t ht k h12.1 h12.2
    obtain ⟨h13, h14⟩ := h.step_left t ht
    have h15 : k = g t ∨ k = g (t + 1) := by
      simp only [Fin.ext_iff]
      omega
    refine both_of_step h13 h15 (fun hk => ?_) fun hk => ?_
    · have h16 := h.state_left t ht.le
      rw [← hk, state_eq_false] at h16
      exact h16.2.resolve_left (by omega)
    · have h16 := h.state_left (t + 1) ht
      rw [← hk, state_eq_false] at h16
      exact h16.2.resolve_left (by omega)
  · intro h10 h11
    by_cases h12 : min (U t) (U (t + 1)) + k ≤ n ∧ n ≤ max (U t) (U (t + 1)) + k
    · exact hb.high t ht k h12.1 h12.2
    obtain ⟨h13, h14⟩ := h.step_right t ht
    have h15 : k = g' t ∨ k = g' (t + 1) := by
      have hkn := k.2
      simp only [Fin.ext_iff]
      omega
    refine both_of_step h13 h15 (fun hk => ?_) fun hk => ?_
    · have h16 := h.state_right t ht.le
      rw [← hk, Bool.not_false, state_eq_true] at h16
      exact (h16.resolve_left (by omega)).2
    · have h16 := h.state_right (t + 1) ht
      rw [← hk, Bool.not_false, state_eq_true] at h16
      exact (h16.resolve_left (by omega)).2
  · omega
  · omega

/-- A constant pair with the states `true` and `false`: the borders for the opposite marks are the
first position of the pair, or the upper border if it is lower, and the mirrored position. -/
private theorem larger_border_true (hb : IsBorder T D L U) {g g' : ℕ → Fin n}
    (h : IsConstantPair T D L U g g' true) :
    ∃ L' U', IsBorder T (fun t k => !D t k) L' U' ∧ (∀ t ≤ T, L t ≤ L' t ∧ U t ≤ U' t) ∧
      L 0 < L' 0 := by
  have h3 := h.last_left
  have h4 := h.last_right
  have h5 := hb.left_last
  have h6 := hb.right_last
  have h7 := h.le_zero
  have h9 := hb.add_le 0 (Nat.zero_le _)
  refine ⟨fun t => min (g t + 1) (n + 1 - U t), fun t => min (n - g' t) (n + 1 - L t),
    ⟨fun t ht => ?_, fun t ht k => ?_, fun t ht k => ?_, ?_, ?_⟩,
    fun t ht => ?_, ?_⟩
  · have h10 := h.lt t ht
    have h11 := h.state_left t ht
    have h12 := h.state_right t ht
    rw [Fin.lt_def] at h10
    omega
  · intro h10 h11
    have hkn := k.2
    simp only [Bool.not_eq_true']
    by_cases h12 : min (U t) (U (t + 1)) + k ≤ n ∧ n ≤ max (U t) (U (t + 1)) + k
    · exact hb.high t ht k h12.1 h12.2
    obtain ⟨h13, h14⟩ := h.step_left t ht
    obtain ⟨h15, h16, h17⟩ := of_between_left h14 h10 h11 h12
    rw [← Fin.ext_iff, ← Fin.ext_iff] at h15
    refine both_of_step h13 h15 (fun hk => ?_) fun hk => ?_
    · have h18 := h.state_left t ht.le
      rw [← hk, state_eq_true] at h18
      exact (h18.resolve_left (by omega)).2
    · have h18 := h.state_left (t + 1) ht
      rw [← hk, state_eq_true] at h18
      exact (h18.resolve_left (by omega)).2
  · intro h10 h11
    have hkn := k.2
    simp only [Bool.not_eq_false']
    by_cases h12 : min (L t) (L (t + 1)) ≤ k + 1 ∧ k + 1 ≤ max (L t) (L (t + 1))
    · exact hb.low t ht k h12.1 h12.2
    obtain ⟨h13, h14⟩ := h.step_right t ht
    obtain ⟨h15, h16, h17⟩ := of_between_right (g' t).2 (g' (t + 1)).2
      ((Nat.le_add_right _ _).trans (hb.add_le t ht.le))
      ((Nat.le_add_right _ _).trans (hb.add_le (t + 1) ht)) h14 h10 h11 h12
    rw [← Fin.ext_iff, ← Fin.ext_iff] at h15
    refine both_of_step h13 h15 (fun hk => ?_) fun hk => ?_
    · have h18 := h.state_right t ht.le
      rw [← hk, Bool.not_true, state_eq_false] at h18
      exact h18.2.resolve_left (by omega)
    · have h18 := h.state_right (t + 1) ht
      rw [← hk, Bool.not_true, state_eq_false] at h18
      exact h18.2.resolve_left (by omega)
  · omega
  · omega
  · have h10 := h.lt t ht
    have h11 := h.state_left t ht
    have h12 := h.state_right t ht
    have h13 := hb.add_le t ht
    rw [state_eq_true] at h11
    rw [Bool.not_true, state_eq_false] at h12
    dsimp only
    omega
  · dsimp only
    omega

/-- **A larger border.** A constant pair gives a larger border, for the marks or for the opposite
marks. -/
theorem IsConstantPair.exists_larger_border {g g' : ℕ → Fin n} {b : Bool}
    (h : IsConstantPair T D L U g g' b) (hb : IsBorder T D L U) :
    ∃ L' U', IsBorder T (if b then fun t k => !D t k else D) L' U' ∧
      (∀ t ≤ T, L t ≤ L' t ∧ U t ≤ U' t) ∧ L 0 < L' 0 := by
  cases b
  · exact larger_border_false hb h
  · exact larger_border_true hb h

end TopComb.MarkedReversals

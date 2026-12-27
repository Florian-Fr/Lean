module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TopComb.Pseudolines.WiringDiagrams

/-!
# Many simple arrangements of pseudolines

There are at least `2 ^ (m ^ 2)` isomorphism classes of simple arrangements of `n ≥ 5 m`
pseudolines, hence at least `2 ^ (n ^ 2 / 81)` for `n ≥ 5`. The lines `y = a`, `y = x - b` and
`y = 2 x - c` with `0 ≤ a, b < m` and `0 ≤ c < n - 2 m` have a common point whenever
`c = a + 2 b`. These are `m ^ 2` triple points. Near each of them the three crossings can be
separated in two ways, independently of each other: the third pseudoline passes below or above the
crossing of the first two. By `TopComb.Pseudolines.exists_crossing_eq` it is enough to write down
the abscissas of the crossings and to check the triples. The abscissas here are integers, scaled by
the factor `8`.

## Main definitions

* `Pseudolines.isomorphismClasses n`, `Pseudolines.simpleClasses n`: the isomorphism classes of
  arrangements and of simple arrangements of `n` pseudolines, as values of `crossingOrder`.

## Main results

* `Pseudolines.two_pow_le_ncard_simpleClasses`: at least `2 ^ (m ^ 2)` classes for `n ≥ 5 m`.
* `Pseudolines.two_rpow_le_ncard_simpleClasses`: **at least `2 ^ (n ^ 2 / 81)` classes**.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Section 6.2.
-/

@[expose] public section

noncomputable section

open Set Function

namespace TopComb.Pseudolines

variable {m n : ℕ}

/-- **The isomorphism classes** of the arrangements of `n` pseudolines, represented by the orders of
the crossings on the pseudolines. -/
def isomorphismClasses (n : ℕ) : Set (Fin n → Fin n → Fin n → Prop) :=
  {R | ∃ f : Fin n → ℝ → ℝ, IsPseudolineArrangement f ∧ crossingOrder f = R}

/-- **The isomorphism classes of the simple arrangements** of `n` pseudolines. -/
def simpleClasses (n : ℕ) : Set (Fin n → Fin n → Fin n → Prop) :=
  {R | ∃ f : Fin n → ℝ → ℝ, IsPseudolineArrangement f ∧ IsSimple f ∧ crossingOrder f = R}

theorem simpleClasses_subset (n : ℕ) : simpleClasses n ⊆ isomorphismClasses n :=
  fun _ ⟨f, hf, _, h⟩ => ⟨f, hf, h⟩

/-- The abscissas of the crossings of the pseudolines with the numbers `p < q`, scaled by `8`. The
numbers `p < m` belong to the lines `y = p`, the numbers `m + b` with `b < m` to the lines
`y = x - b`, and the numbers `2 m + c` to the lines `y = 2 x - c`. Lines of the same class meet far
on the left or far on the right, and `s a b` tells how the triple point of `a`, `b` and
`c = a + 2 b` is resolved. -/
def gridCrossing (m : ℕ) (L : ℤ) (s : ℕ → ℕ → ℤ) (p q : ℕ) : ℤ :=
  if q < m then 8 * (p + q) - L
  else if q < 2 * m then
    if p < m then 8 * p + 8 * (q - m : ℕ) - s p (q - m) else 8 * (p + q) + L
  else if p < m then 4 * p + 4 * (q - 2 * m : ℕ)
  else if p < 2 * m then
    8 * (q - 2 * m : ℕ) - 8 * (p - m : ℕ) +
      if 2 * (p - m) ≤ q - 2 * m ∧ q - 2 * m - 2 * (p - m) < m then
        s (q - 2 * m - 2 * (p - m)) (p - m) else 0
  else 8 * (p + q) + L

/-- Bounds for `gridCrossing` in the six cases for the classes of `p < q`. -/
private theorem gridCrossing_cases {s : ℕ → ℕ → ℤ} (hs : ∀ a b, s a b = 1 ∨ s a b = -1) {L : ℤ}
    {p q : ℕ} (hpq : p < q) :
    (q < m ∧ gridCrossing m L s p q = 8 * (p + q) - L) ∨
    (p < m ∧ m ≤ q ∧ q < 2 * m ∧ 8 * p + 8 * (q - m) - 1 ≤ gridCrossing m L s p q ∧
      gridCrossing m L s p q ≤ 8 * p + 8 * (q - m) + 1) ∨
    (m ≤ p ∧ q < 2 * m ∧ gridCrossing m L s p q = 8 * (p + q) + L) ∨
    (p < m ∧ 2 * m ≤ q ∧ gridCrossing m L s p q = 4 * p + 4 * (q - 2 * m)) ∨
    (m ≤ p ∧ p < 2 * m ∧ 2 * m ≤ q ∧
      8 * (q - 2 * m) - 8 * (p - m) - 1 ≤ gridCrossing m L s p q ∧
      gridCrossing m L s p q ≤ 8 * (q - 2 * m) - 8 * (p - m) + 1) ∨
    (2 * m ≤ p ∧ gridCrossing m L s p q = 8 * (p + q) + L) := by
  have h1 := hs p (q - m)
  have h2 := hs (q - 2 * m - 2 * (p - m)) (p - m)
  unfold gridCrossing
  split_ifs <;> omega

/-- The numbers `gridCrossing` satisfy the condition for the crossings of a simple arrangement. -/
theorem gridCrossing_pattern {s : ℕ → ℕ → ℤ} (hs : ∀ a b, s a b = 1 ∨ s a b = -1) {p q r : ℕ}
    (hpq : p < q) (hqr : q < r) (hr : r < n) :
    (gridCrossing m (100 * n + 100) s p q < gridCrossing m (100 * n + 100) s p r ∧
      gridCrossing m (100 * n + 100) s p r < gridCrossing m (100 * n + 100) s q r) ∨
    (gridCrossing m (100 * n + 100) s p r < gridCrossing m (100 * n + 100) s p q ∧
      gridCrossing m (100 * n + 100) s q r < gridCrossing m (100 * n + 100) s p r) := by
  by_cases hd : r - 2 * m = p + 2 * (q - m) ∧ p < m ∧ m ≤ q ∧ q < 2 * m ∧ 2 * m ≤ r
  · -- a triple point
    obtain ⟨hd1, hd2, hd3, hd4, hd5⟩ := hd
    have h7 : r - 2 * m - 2 * (q - m) = p := by omega
    have h8 : ¬r < m := by omega
    have h9 : ¬q < m := by omega
    have h10 : ¬r < 2 * m := by omega
    have h11 : 2 * (q - m) ≤ r - 2 * m ∧ r - 2 * m - 2 * (q - m) < m := by omega
    have h4 := hs p (q - m)
    simp only [gridCrossing, hd2, hd4, h8, h9, h10, h11, ite_true, ite_false, and_self]
    rw [h7]
    omega
  · rcases gridCrossing_cases (m := m) hs (L := 100 * n + 100) hpq with
        h1 | h1 | h1 | h1 | h1 | h1 <;>
      rcases gridCrossing_cases (m := m) hs (L := 100 * n + 100) hqr with
        h2 | h2 | h2 | h2 | h2 | h2 <;>
      rcases gridCrossing_cases (m := m) hs (L := 100 * n + 100) (hpq.trans hqr) with
        h3 | h3 | h3 | h3 | h3 | h3 <;> omega

/-- The signs that belong to a set of pairs of numbers less than `m`. -/
private def signOf (E : Fin m × Fin m → Bool) (a b : ℕ) : ℤ :=
  if h : a < m ∧ b < m then (if E (⟨a, h.1⟩, ⟨b, h.2⟩) then 1 else -1) else 1

private theorem signOf_eq (E : Fin m × Fin m → Bool) (a b : ℕ) :
    signOf E a b = 1 ∨ signOf E a b = -1 := by
  unfold signOf
  split_ifs <;> simp

/-- For every choice of the signs there is a simple arrangement with the prescribed crossings. -/
private theorem exists_gridArrangement (n : ℕ) (E : Fin m × Fin m → Bool) :
    ∃ f : Fin n → ℝ → ℝ, IsPseudolineArrangement f ∧ IsSimple f ∧ ∀ i j : Fin n, i < j →
      crossing f i j = (gridCrossing m (100 * n + 100) (signOf E) i j : ℤ) := by
  let X : Fin n → Fin n → ℝ := fun i j =>
    (gridCrossing m (100 * n + 100) (signOf E) (min i j : Fin n) (max i j : Fin n) : ℤ)
  have hX : ∀ i j : Fin n, i < j →
      X i j = (gridCrossing m (100 * n + 100) (signOf E) i j : ℤ) := fun i j h => by
    simp only [X, min_eq_left h.le, max_eq_right h.le]
  have hpat : ∀ i j k : Fin n, i < j → j < k → (X i j < X i k ∧ X i k < X j k) ∨
      (X i k < X i j ∧ X j k < X i k) := fun i j k hij hjk => by
    rw [hX i j hij, hX i k (hij.trans hjk), hX j k hjk]
    exact_mod_cast gridCrossing_pattern (m := m) (signOf_eq E) hij hjk k.2
  obtain ⟨f, hf, h⟩ := exists_crossing_eq (X := X)
    (fun i j => by simp only [X, min_comm i j, max_comm i j])
    fun i j k hij hjk => (hpat i j k hij hjk).imp_right .inr
  refine ⟨f, hf, hf.isSimple_iff.2 fun i j k hij hjk => ?_, fun i j hij => ?_⟩
  · rw [h i j hij.ne, h i k (hij.trans hjk).ne]
    rcases hpat i j k hij hjk with h1 | h1
    · exact h1.1.ne
    · exact h1.1.ne'
  · rw [h i j hij.ne, hX i j hij]

/-- **Many simple arrangements**: for `n ≥ 5 m` there are at least `2 ^ (m ^ 2)` isomorphism classes
of simple arrangements of `n` pseudolines. -/
theorem two_pow_le_ncard_simpleClasses (h : 5 * m ≤ n) :
    2 ^ m ^ 2 ≤ (simpleClasses n).ncard := by
  choose f hf hs hc using exists_gridArrangement (m := m) n
  have hinj : Injective fun E => crossingOrder (f E) := by
    intro E E' hE
    have h1 := (affinelyIsomorphic_iff_tripleSign (hf E) (hf E')).1 hE
    funext ⟨a, b⟩
    obtain ⟨a, ha⟩ := a
    obtain ⟨b, hb⟩ := b
    let i : Fin n := ⟨a, by omega⟩
    let j : Fin n := ⟨m + b, by omega⟩
    let k : Fin n := ⟨2 * m + (a + 2 * b), by omega⟩
    have hij : i < j := by simp only [i, j, Fin.mk_lt_mk]; omega
    have hjk : j < k := by simp only [j, k, Fin.mk_lt_mk]; omega
    have h2 : ∀ E, tripleSign (f E) i j k = if E (⟨a, ha⟩, ⟨b, hb⟩) then 1 else -1 := by
      intro E
      have h3 : gridCrossing m (100 * n + 100) (signOf E) i k -
          gridCrossing m (100 * n + 100) (signOf E) i j = signOf E a b := by
        have h4 : ¬2 * m + (a + 2 * b) < m := by omega
        have h5 : ¬m + b < m := by omega
        have h6 : m + b < 2 * m := by omega
        simp only [gridCrossing, i, j, k, ha, h4, h5, h6, ite_true, ite_false,
          Nat.add_sub_cancel_left, Nat.not_lt.2 (Nat.le_add_right _ _)]
        push_cast
        ring
      rw [tripleSign, hc E i k (hij.trans hjk), hc E i j hij, ← Int.cast_sub, h3, signOf,
        dite_eq_left ⟨ha, hb⟩]
      split_ifs <;> simp
    have h3 := h1 i j k hij hjk
    rw [h2 E, h2 E'] at h3
    revert h3
    cases E (⟨a, ha⟩, ⟨b, hb⟩) <;> cases E' (⟨a, ha⟩, ⟨b, hb⟩) <;> decide
  have h1 : range (fun E => crossingOrder (f E)) ⊆ simpleClasses n := by
    rintro _ ⟨E, rfl⟩
    exact ⟨f E, hf E, hs E, rfl⟩
  calc 2 ^ m ^ 2 = Nat.card (Fin m × Fin m → Bool) := by simp [sq]
    _ = (range fun E => crossingOrder (f E)).ncard := by
        rw [← Nat.card_range_of_injective hinj, Nat.card_coe_set_eq]
    _ ≤ (simpleClasses n).ncard := ncard_le_ncard h1 (toFinite _)

/-- **The number of simple arrangements**: for `n ≥ 5` there are at least `2 ^ (n ^ 2 / 81)`
isomorphism classes of simple arrangements of `n` pseudolines. -/
theorem two_rpow_le_ncard_simpleClasses (hn : 5 ≤ n) :
    (2 : ℝ) ^ ((n : ℝ) ^ 2 / 81) ≤ (simpleClasses n).ncard := by
  have h1 : n ≤ 9 * (n / 5) := by omega
  have h2 : ((n : ℝ)) ^ 2 / 81 ≤ ((n / 5 : ℕ) ^ 2 : ℕ) := by
    have h3 : (n : ℝ) ≤ 9 * (n / 5 : ℕ) := by exact_mod_cast h1
    rw [div_le_iff₀ (by norm_num)]
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  calc (2 : ℝ) ^ ((n : ℝ) ^ 2 / 81) ≤ (2 : ℝ) ^ (((n / 5 : ℕ) ^ 2 : ℕ) : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le one_le_two h2
    _ = ((2 ^ (n / 5) ^ 2 : ℕ) : ℝ) := by rw [Real.rpow_natCast]; push_cast; rfl
    _ ≤ (simpleClasses n).ncard := by
        exact_mod_cast two_pow_le_ncard_simpleClasses (Nat.mul_div_le n 5)

end TopComb.Pseudolines

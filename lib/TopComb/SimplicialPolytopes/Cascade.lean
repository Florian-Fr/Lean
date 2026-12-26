module

public import TopComb.AlgebraicShifting.KruskalKatona

/-!
# Pseudopowers

For `i ≥ 1` each `m ≥ 1` has a unique cascade representation
`m = C(a_i, i) + C(a_{i-1}, i - 1) + ⋯ + C(a_j, j)` with `a_i > a_{i-1} > ⋯ > a_j ≥ j ≥ 1`.

* `TopComb.SimplicialPolytopes.pseudopower i m`: the number
  `m^{<i>} = C(a_i + 1, i + 1) + C(a_{i-1} + 1, i) + ⋯ + C(a_j + 1, j + 1)` of Macaulay's theorem.
  The definition by the greedy algorithm can be evaluated.
* `TopComb.SimplicialPolytopes.divisorBound i m`: the number
  `C(a_i - 1, i - 1) + ⋯ + C(a_j - 1, j - 1)`. It is the least `n` with `m ≤ n^{<i-1>}` for `i ≥ 2`
  (`TopComb.SimplicialPolytopes.divisorBound_le_iff`).
* `TopComb.SimplicialPolytopes.pseudopower_eq_add`: the recursion
  `m^{<i>} = m + (m - divisorBound i m)^{<i>}`.
-/

@[expose] public section

open TopComb.AlgebraicShifting

namespace TopComb.SimplicialPolytopes

/-- **The pseudopower `m^{<i>}`** of Macaulay's theorem: if
`m = C(a_i, i) + C(a_{i-1}, i - 1) + ⋯ + C(a_j, j)` with `a_i > a_{i-1} > ⋯ > a_j ≥ j ≥ 1`, then
`m^{<i>} = C(a_i + 1, i + 1) + C(a_{i-1} + 1, i) + ⋯ + C(a_j + 1, j + 1)`. -/
def pseudopower : ℕ → ℕ → ℕ
  | 0, _ => 0
  | _ + 1, 0 => 0
  | r + 1, m + 1 => (cascadeTop r (m + 1) + 1).choose (r + 2) +
      pseudopower r (m + 1 - (cascadeTop r (m + 1)).choose (r + 1))

/-- If `m = C(a_i, i) + C(a_{i-1}, i - 1) + ⋯ + C(a_j, j)` with `a_i > a_{i-1} > ⋯ > a_j ≥ j ≥ 1`,
then `divisorBound i m = C(a_i - 1, i - 1) + C(a_{i-1} - 1, i - 2) + ⋯ + C(a_j - 1, j - 1)`. -/
def divisorBound : ℕ → ℕ → ℕ
  | 0, _ => 0
  | _ + 1, 0 => 0
  | r + 1, m + 1 => (cascadeTop r (m + 1) - 1).choose r +
      divisorBound r (m + 1 - (cascadeTop r (m + 1)).choose (r + 1))

theorem pseudopower_succ {r m : ℕ} (hm : m ≠ 0) : pseudopower (r + 1) m =
    (cascadeTop r m + 1).choose (r + 2) +
      pseudopower r (m - (cascadeTop r m).choose (r + 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
  rfl

theorem divisorBound_succ {r m : ℕ} (hm : m ≠ 0) : divisorBound (r + 1) m =
    (cascadeTop r m - 1).choose r + divisorBound r (m - (cascadeTop r m).choose (r + 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
  rfl

@[simp] theorem pseudopower_zero_right (r : ℕ) : pseudopower r 0 = 0 := by cases r <;> rfl

@[simp] theorem divisorBound_zero_right (r : ℕ) : divisorBound r 0 = 0 := by cases r <;> rfl

/-- The first step of the greedy algorithm. -/
theorem exists_cascade (r : ℕ) {m : ℕ} (hm : m ≠ 0) :
    ∃ t x, r < t ∧ x < t.choose r ∧ m = t.choose (r + 1) + x :=
  ⟨cascadeTop r m, m - (cascadeTop r m).choose (r + 1), lt_cascadeTop hm,
    sub_choose_cascadeTop_lt r m, by have := choose_cascadeTop_le r m; omega⟩

theorem cascadeTop_eq {r t x : ℕ} (hx : x < t.choose r) :
    cascadeTop r (t.choose (r + 1) + x) = t := by
  have h1 : (t + 1).choose (r + 1) = t.choose r + t.choose (r + 1) := Nat.choose_succ_succ' _ _
  have h2 := choose_cascadeTop_le r (t.choose (r + 1) + x)
  have h3 := lt_choose_cascadeTop_add_one r (t.choose (r + 1) + x)
  refine le_antisymm ?_ ?_
  · by_contra h
    have := Nat.choose_le_choose (r + 1) (show t + 1 ≤ _ from not_le.mp h)
    omega
  · by_contra h
    have := Nat.choose_le_choose (r + 1) (show cascadeTop r (t.choose (r + 1) + x) + 1 ≤ t by omega)
    omega

theorem pseudopower_add {r t x : ℕ} (hx : x < t.choose r) :
    pseudopower (r + 1) (t.choose (r + 1) + x) = (t + 1).choose (r + 2) + pseudopower r x := by
  rcases lt_trichotomy t r with h | rfl | h
  · rw [Nat.choose_eq_zero_of_lt h] at hx
    omega
  · rw [Nat.choose_self] at hx
    obtain rfl : x = 0 := by omega
    rw [Nat.choose_eq_zero_of_lt (Nat.lt_succ_self t), Nat.choose_eq_zero_of_lt (by omega)]
    simp
  · have h0 : 0 < t.choose (r + 1) := Nat.choose_pos h
    rw [pseudopower_succ (by omega), cascadeTop_eq hx, Nat.add_sub_cancel_left]

theorem divisorBound_add_of_lt {r t x : ℕ} (ht : t ≠ 0) (hx : x < t.choose r) :
    divisorBound (r + 1) (t.choose (r + 1) + x) = (t - 1).choose r + divisorBound r x := by
  rcases lt_trichotomy t r with h | rfl | h
  · rw [Nat.choose_eq_zero_of_lt h] at hx
    omega
  · rw [Nat.choose_self] at hx
    obtain rfl : x = 0 := by omega
    rw [Nat.choose_eq_zero_of_lt (Nat.lt_succ_self t), Nat.choose_eq_zero_of_lt (by omega)]
    simp
  · have h0 : 0 < t.choose (r + 1) := Nat.choose_pos h
    rw [divisorBound_succ (by omega), cascadeTop_eq hx, Nat.add_sub_cancel_left]

/-! ### Pseudopowers -/

theorem pseudopower_choose (r t : ℕ) :
    pseudopower (r + 1) (t.choose (r + 1)) = (t + 1).choose (r + 2) := by
  by_cases h : r ≤ t
  · simpa using pseudopower_add (r := r) (t := t) (x := 0) (Nat.choose_pos h)
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.choose_eq_zero_of_lt (by omega),
      pseudopower_zero_right]

theorem pseudopower_lt {r t x : ℕ} (hx : x < t.choose r) :
    pseudopower r x < (t + 1).choose (r + 1) := by
  induction r generalizing t x with
  | zero =>
    rw [pseudopower]
    exact Nat.choose_pos (by omega)
  | succ r ih =>
    have ht : r + 1 ≤ t := by
      by_contra h
      rw [Nat.choose_eq_zero_of_lt (by omega)] at hx
      omega
    rcases eq_or_ne x 0 with rfl | h0
    · rw [pseudopower_zero_right]
      exact Nat.choose_pos (by omega)
    obtain ⟨s, y, hs, hy, rfl⟩ := exists_cascade r h0
    have hst : s < t := by
      by_contra h
      have := Nat.choose_le_choose (r + 1) (not_lt.mp h)
      omega
    rw [pseudopower_add hy]
    have h1 := ih hy
    have h2 : (s + 2).choose (r + 2) = (s + 1).choose (r + 1) + (s + 1).choose (r + 2) :=
      Nat.choose_succ_succ' _ _
    have h3 := Nat.choose_le_choose (r + 2) (show s + 2 ≤ t + 1 by omega)
    change _ < (t + 1).choose (r + 2)
    omega

/-- The pseudopower is monotone. -/
theorem pseudopower_mono (r : ℕ) : Monotone (pseudopower r) := by
  induction r with
  | zero => exact fun _ _ _ => le_rfl
  | succ r ih =>
    intro m n hmn
    rcases eq_or_ne m 0 with rfl | hm
    · rw [pseudopower_zero_right]
      exact Nat.zero_le _
    obtain ⟨s, x, hs, hx, rfl⟩ := exists_cascade r hm
    obtain ⟨t, y, ht, hy, rfl⟩ := exists_cascade r (m := n) (by omega)
    rw [pseudopower_add hx, pseudopower_add hy]
    rcases lt_trichotomy s t with h | rfl | h
    · have h1 := pseudopower_lt hx
      have h2 : (s + 2).choose (r + 2) = (s + 1).choose (r + 1) + (s + 1).choose (r + 2) :=
        Nat.choose_succ_succ' _ _
      have h3 := Nat.choose_le_choose (r + 2) (show s + 2 ≤ t + 1 by omega)
      omega
    · exact Nat.add_le_add_left (ih (by omega)) _
    · have h1 : (t + 1).choose (r + 1) = t.choose r + t.choose (r + 1) := Nat.choose_succ_succ' _ _
      have h2 := Nat.choose_le_choose (r + 1) (show t + 1 ≤ s by omega)
      omega

/-! ### The bound for divisors -/

theorem divisorBound_le (r x : ℕ) : divisorBound r x ≤ x := by
  induction r generalizing x with
  | zero => exact Nat.zero_le _
  | succ r ih =>
    rcases eq_or_ne x 0 with rfl | h0
    · rw [divisorBound_zero_right]
    obtain ⟨s, y, hs, hy, rfl⟩ := exists_cascade r h0
    rw [divisorBound_add_of_lt (by omega) hy]
    obtain ⟨s, rfl⟩ : ∃ u, s = u + 1 := ⟨s - 1, by omega⟩
    have h1 : (s + 1).choose (r + 1) = s.choose r + s.choose (r + 1) := Nat.choose_succ_succ' _ _
    have h2 := ih y
    rw [Nat.add_sub_cancel]
    omega

theorem divisorBound_le_choose {r t x : ℕ} (hx : x < t.choose (r + 1)) :
    divisorBound (r + 1) x ≤ (t - 1).choose r := by
  induction r generalizing t x with
  | zero =>
    rcases eq_or_ne x 0 with rfl | h0
    · exact Nat.zero_le _
    obtain ⟨s, y, hs, hy, rfl⟩ := exists_cascade 0 h0
    rw [divisorBound_add_of_lt (by omega) hy]
    simp [divisorBound]
  | succ r ih =>
    rcases eq_or_ne x 0 with rfl | h0
    · exact Nat.zero_le _
    obtain ⟨s, y, hs, hy, rfl⟩ := exists_cascade (r + 1) h0
    have hst : s < t := by
      by_contra h
      have := Nat.choose_le_choose (r + 1 + 1) (not_lt.mp h)
      omega
    rw [divisorBound_add_of_lt (by omega) hy]
    have h1 := ih hy
    obtain ⟨s, rfl⟩ : ∃ u, s = u + 1 := ⟨s - 1, by omega⟩
    have h2 : (s + 1).choose (r + 1) = s.choose r + s.choose (r + 1) := Nat.choose_succ_succ' _ _
    have h3 := Nat.choose_le_choose (r + 1) (show s + 1 ≤ t - 1 by omega)
    rw [Nat.add_sub_cancel] at h1 ⊢
    omega

theorem divisorBound_choose {r t : ℕ} (ht : t ≠ 0) :
    divisorBound (r + 1) (t.choose (r + 1)) = (t - 1).choose r := by
  by_cases h : r ≤ t
  · simpa using divisorBound_add_of_lt (r := r) (t := t) (x := 0) ht (Nat.choose_pos h)
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.choose_eq_zero_of_lt (by omega),
      divisorBound_zero_right]

theorem divisorBound_add {r t x : ℕ} (ht : t ≠ 0) (hx : x ≤ t.choose r) :
    divisorBound (r + 1) (t.choose (r + 1) + x) = (t - 1).choose r + divisorBound r x := by
  rcases hx.lt_or_eq with h | rfl
  · exact divisorBound_add_of_lt ht h
  have h1 : (t + 1).choose (r + 1) = t.choose r + t.choose (r + 1) := Nat.choose_succ_succ' _ _
  rw [add_comm (t.choose (r + 1)), ← h1, divisorBound_choose (Nat.succ_ne_zero t),
    Nat.succ_eq_add_one, Nat.add_sub_cancel]
  cases r with
  | zero => simp [divisorBound]
  | succ r =>
    rw [divisorBound_choose ht]
    obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht
    exact (Nat.choose_succ_succ' _ _).trans (add_comm _ _)

/-- The number `divisorBound r m` is monotone in `m`. -/
theorem divisorBound_mono (r : ℕ) : Monotone (divisorBound r) := by
  induction r with
  | zero => exact fun _ _ _ => le_rfl
  | succ r ih =>
    intro m n hmn
    rcases eq_or_ne m 0 with rfl | hm
    · rw [divisorBound_zero_right]
      exact Nat.zero_le _
    obtain ⟨s, x, hs, hx, rfl⟩ := exists_cascade r hm
    obtain ⟨t, y, ht, hy, rfl⟩ := exists_cascade r (m := n) (by omega)
    rcases lt_trichotomy s t with h | rfl | h
    · have h1 := divisorBound_le_choose (r := r) (t := s + 1)
        (x := s.choose (r + 1) + x) (by
          have h1 : (s + 1).choose (r + 1) = s.choose r + s.choose (r + 1) :=
            Nat.choose_succ_succ' _ _
          omega)
      rw [divisorBound_add_of_lt (x := y) (by omega) hy]
      have h3 := Nat.choose_le_choose r (show s + 1 - 1 ≤ t - 1 by omega)
      omega
    · rw [divisorBound_add_of_lt (by omega) hx, divisorBound_add_of_lt (by omega) hy]
      exact Nat.add_le_add_left (ih (by omega)) _
    · have h1 : (t + 1).choose (r + 1) = t.choose r + t.choose (r + 1) := Nat.choose_succ_succ' _ _
      have h2 := Nat.choose_le_choose (r + 1) (show t + 1 ≤ s by omega)
      omega

theorem divisorBound_pseudopower (r m : ℕ) :
    divisorBound (r + 2) (pseudopower (r + 1) m) = m := by
  induction r generalizing m with
  | zero =>
    rcases eq_or_ne m 0 with rfl | hm
    · rfl
    obtain ⟨t, x, ht, hx, rfl⟩ := exists_cascade 0 hm
    rw [pseudopower_add hx, divisorBound_add_of_lt (Nat.succ_ne_zero t) (pseudopower_lt hx),
      Nat.succ_eq_add_one, Nat.add_sub_cancel]
    rw [Nat.choose_zero_right] at hx
    simp [pseudopower, show x = 0 by omega]
  | succ r ih =>
    rcases eq_or_ne m 0 with rfl | hm
    · rfl
    obtain ⟨t, x, ht, hx, rfl⟩ := exists_cascade (r + 1) hm
    rw [pseudopower_add hx, divisorBound_add_of_lt (Nat.succ_ne_zero t) (pseudopower_lt hx),
      Nat.succ_eq_add_one, Nat.add_sub_cancel, ih]

theorem divisorBound_le_of_le_pseudopower {r m n : ℕ} (h : n ≤ pseudopower (r + 1) m) :
    divisorBound (r + 2) n ≤ m :=
  (divisorBound_mono _ h).trans (divisorBound_pseudopower r m).le

theorem sub_divisorBound_lt {r t x : ℕ} (ht : r < t) (hx : x < t.choose r) :
    x - divisorBound r x < (t - 1).choose r := by
  induction r generalizing t x with
  | zero =>
    rw [Nat.choose_zero_right] at hx ⊢
    omega
  | succ r ih =>
    rcases eq_or_ne x 0 with rfl | h0
    · rw [Nat.zero_sub]
      exact Nat.choose_pos (by omega)
    obtain ⟨s, y, hs, hy, rfl⟩ := exists_cascade r h0
    have hst : s < t := by
      by_contra h
      have := Nat.choose_le_choose (r + 1) (not_lt.mp h)
      omega
    rw [divisorBound_add_of_lt (by omega) hy]
    have h1 := ih hs hy
    have h2 := Nat.choose_le_choose (r + 1) (show s ≤ t - 1 by omega)
    obtain ⟨s, rfl⟩ : ∃ u, s = u + 1 := ⟨s - 1, by omega⟩
    have h3 : (s + 1).choose (r + 1) = s.choose r + s.choose (r + 1) := Nat.choose_succ_succ' _ _
    rw [Nat.add_sub_cancel] at h1 ⊢
    omega

/-- **The recursion for pseudopowers.** -/
theorem pseudopower_eq_add (r m : ℕ) : pseudopower (r + 1) m =
    m + pseudopower (r + 1) (m - divisorBound (r + 1) m) := by
  have key : ∀ r m, (r = 0 → m = 0) → pseudopower r m =
      m + pseudopower r (m - divisorBound r m) := by
    intro r
    induction r with
    | zero => exact fun m h => by rw [h rfl]; rfl
    | succ r ih =>
      intro m _
      rcases eq_or_ne m 0 with rfl | hm
      · rfl
      obtain ⟨t, x, ht, hx, rfl⟩ := exists_cascade r hm
      have h1 := ih x fun h => by
        rw [h, Nat.choose_zero_right] at hx
        omega
      have h2 := sub_divisorBound_lt ht hx
      have h3 := divisorBound_le r x
      rw [pseudopower_add hx, divisorBound_add_of_lt (by omega) hx]
      obtain ⟨t, rfl⟩ : ∃ u, t = u + 1 := ⟨t - 1, by omega⟩
      have h4 : (t + 1).choose (r + 1) = t.choose r + t.choose (r + 1) := Nat.choose_succ_succ' _ _
      have h5 : (t + 2).choose (r + 2) = (t + 1).choose (r + 1) + (t + 1).choose (r + 2) :=
        Nat.choose_succ_succ' _ _
      rw [Nat.add_sub_cancel] at h2 ⊢
      rw [show (t + 1).choose (r + 1) + x - (t.choose r + divisorBound r x) =
        t.choose (r + 1) + (x - divisorBound r x) by omega, pseudopower_add h2]
      change (t + 2).choose (r + 2) + _ = _
      omega
  exact key _ _ fun h => absurd h (Nat.succ_ne_zero r)

theorem le_pseudopower_divisorBound (r n : ℕ) :
    n ≤ pseudopower (r + 1) (divisorBound (r + 2) n) := by
  have key : ∀ r n, (r = 0 → divisorBound (r + 1) n = 0) →
      n ≤ pseudopower r (divisorBound (r + 1) n) := by
    intro r
    induction r with
    | zero =>
      intro n h
      rcases eq_or_ne n 0 with rfl | hn
      · exact Nat.zero_le _
      · have := h rfl
        rw [divisorBound_succ hn, Nat.choose_zero_right] at this
        omega
    | succ r ih =>
      intro n _
      rcases eq_or_ne n 0 with rfl | hn
      · exact Nat.zero_le _
      obtain ⟨t, x, ht, hx, rfl⟩ := exists_cascade (r + 1) hn
      rw [divisorBound_add_of_lt (by omega) hx]
      have h1 := divisorBound_le_choose hx
      obtain ⟨t, rfl⟩ : ∃ u, t = u + 1 := ⟨t - 1, by omega⟩
      rw [Nat.add_sub_cancel] at h1 ⊢
      rcases h1.lt_or_eq with h2 | h2
      · rw [pseudopower_add h2]
        refine Nat.add_le_add_left (ih x fun h => ?_) _
        subst h
        rw [Nat.choose_zero_right] at h2
        omega
      · rw [h2, add_comm (t.choose (r + 1)), ← Nat.choose_succ_succ', pseudopower_choose]
        have h3 : (t + 2).choose (r + 2) = (t + 1).choose (r + 1) + (t + 1).choose (r + 2) :=
          Nat.choose_succ_succ' _ _
        change _ ≤ (t + 2).choose (r + 2)
        change (t + 1).choose (r + 2) + x ≤ _
        omega
  exact key _ _ fun h => absurd h (Nat.succ_ne_zero r)

/-- **The pseudopower and the bound for divisors are adjoint**: `divisorBound (i + 1) n` is the
least `m` with `n ≤ m^{<i>}`, for `i ≥ 1`. -/
theorem divisorBound_le_iff {r m n : ℕ} :
    divisorBound (r + 2) n ≤ m ↔ n ≤ pseudopower (r + 1) m :=
  ⟨fun h => (le_pseudopower_divisorBound r n).trans (pseudopower_mono _ h),
    divisorBound_le_of_le_pseudopower⟩

end TopComb.SimplicialPolytopes

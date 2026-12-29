module

public import TopComb.HyperplaneSections.CubeCounts
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination

/-!
# The large cut numbers of the cube

The vertices and edges of the cube are counted by their levels, that is, by the numbers of
coordinates that are equal to one. If `c_k` is the number of edges between the levels `k` and
`k + 1` that leave a set of vertices, which contains with a vertex all smaller ones, and `n_k` is
the number of vertices of the set on the level `k`, then
`c_k = (d - k) n_k - (k + 1) n_{k + 1}`. After division by `(k + 1) binom d (k + 1)` the sum over
`k` telescopes.

* `TopComb.HyperplaneSections.maxCubeCut d`: the number `⌈d / 2⌉ binom d ⌊d / 2⌋`.
* `TopComb.HyperplaneSections.levelEdgeCount_eq`: the formula for `c_k`.
* `TopComb.HyperplaneSections.cubeCut_le_maxCubeCut`: **a cut number of the cube is at most
  `⌈d / 2⌉ binom d ⌊d / 2⌋`** (O'Neil).
* `TopComb.HyperplaneSections.cubeCut_add_one_ne_maxCubeCut`: **for even `d ≥ 6` the number
  `(d / 2) binom d (d / 2) - 1` is not a cut number**.

## References

* J. A. De Loera, G. Lopez-Campos, A. J. Torres, *On the number of vertices in hyperplane
  cross-sections of convex polytopes*, arXiv:2412.12419v3, Theorem 1.5 and Section 5.
* P. E. O'Neil, *Hyperplane cuts of an n-cube*, Discrete Math. 1 (1971), 193–195.
-/

@[expose] public section

namespace TopComb.HyperplaneSections

open Finset

/-! ### Counting by levels -/

/-- The number of sublists of `L` with `k` elements whose sum satisfies `p`. -/
def levelCount : List ℝ → (ℝ → Bool) → ℕ → ℕ
  | [], p, 0 => (p 0).toNat
  | [], _, _ + 1 => 0
  | _ :: L, p, 0 => levelCount L p 0
  | a :: L, p, k + 1 => levelCount L p (k + 1) + levelCount L (fun s => p (s + a)) k

/-- The number of edges between the levels `k` and `k + 1` with a value at the lower end that
satisfies `p` and a value at the upper end that satisfies `q`. -/
def levelEdgeCount : List ℝ → (ℝ → Bool) → (ℝ → Bool) → ℕ → ℕ
  | [], _, _, _ => 0
  | a :: L, p, q, 0 => levelEdgeCount L p q 0 + levelCount L (fun s => p s && q (s + a)) 0
  | a :: L, p, q, k + 1 => levelEdgeCount L p q (k + 1) +
      levelEdgeCount L (fun s => p (s + a)) (fun s => q (s + a)) k +
        levelCount L (fun s => p s && q (s + a)) (k + 1)

variable {L : List ℝ} {t a : ℝ} {p q r : ℝ → Bool} {k : ℕ}

@[simp] theorem levelCount_zero (L : List ℝ) (p : ℝ → Bool) :
    levelCount L p 0 = (p 0).toNat := by
  induction L with
  | nil => rfl
  | cons a L ih => exact ih

theorem levelCount_eq_zero (h : L.length < k) (p : ℝ → Bool) : levelCount L p k = 0 := by
  induction L generalizing k p with
  | nil =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
    rfl
  | cons a L ih =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt h)
    rw [List.length_cons] at h
    rw [levelCount, ih (by omega), ih (by omega)]

theorem levelCount_length (L : List ℝ) (p : ℝ → Bool) :
    levelCount L p L.length = (p L.sum).toNat := by
  induction L generalizing p with
  | nil => rfl
  | cons a L ih =>
    rw [List.length_cons, levelCount, levelCount_eq_zero (Nat.lt_succ_self _), ih, zero_add,
      List.sum_cons, add_comm]

theorem sum_levelCount (L : List ℝ) (p : ℝ → Bool) :
    ∑ k ∈ range (L.length + 1), levelCount L p k = sumCount L p := by
  induction L generalizing p with
  | nil => simp [sumCount]
  | cons a L ih =>
    rw [sumCount, ← ih, ← ih, List.length_cons, sum_range_succ' _ (L.length + 1)]
    simp only [levelCount, sum_add_distrib]
    have h := sum_range_succ (levelCount L p) (L.length + 1)
    rw [levelCount_eq_zero (Nat.lt_succ_self _), add_zero, sum_range_succ'] at h
    omega

theorem levelEdgeCount_eq_zero (h : L.length ≤ k) (p q : ℝ → Bool) :
    levelEdgeCount L p q k = 0 := by
  induction L generalizing k p q with
  | nil => rfl
  | cons a L ih =>
    rw [List.length_cons] at h
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [levelEdgeCount, ih (by omega), ih (by omega), levelCount_eq_zero (by omega)]

theorem sum_levelEdgeCount (L : List ℝ) (p q : ℝ → Bool) :
    ∑ k ∈ range L.length, levelEdgeCount L p q k = edgeCount L p q := by
  induction L generalizing p q with
  | nil => simp [edgeCount]
  | cons a L ih =>
    have h1 := sum_levelCount L fun s => p s && q (s + a)
    have h2 := sum_range_succ (levelEdgeCount L p q) L.length
    rw [levelEdgeCount_eq_zero le_rfl, add_zero, sum_range_succ'] at h2
    rw [sum_range_succ'] at h1
    rw [edgeCount, ← ih, ← ih, List.length_cons, sum_range_succ' _ L.length]
    simp only [levelEdgeCount, sum_add_distrib]
    omega

theorem levelCount_add (h : ∀ s, r s = true → p s = true) (L : List ℝ) (k : ℕ) :
    levelCount L (fun s => p s && !r s) k + levelCount L r k = levelCount L p k := by
  induction L generalizing k p r with
  | nil =>
    cases k with
    | zero =>
      have := h 0
      simp only [levelCount]
      revert this
      cases p 0 <;> cases r 0 <;> simp
    | succ k => rfl
  | cons a L ih =>
    cases k with
    | zero => exact ih h 0
    | succ k =>
      have h1 := ih h (k + 1)
      have h2 := ih (fun s => h (s + a)) k
      simp only [levelCount]
      omega

theorem levelCount_mono (h : ∀ s, p s = true → q s = true) (L : List ℝ) (k : ℕ) :
    levelCount L p k ≤ levelCount L q k := by
  rw [← levelCount_add h L k]
  omega

theorem levelEdgeCount_mono {p' q' : ℝ → Bool} (h : ∀ s, p s = true → p' s = true)
    (h' : ∀ s, q s = true → q' s = true) (L : List ℝ) (k : ℕ) :
    levelEdgeCount L p q k ≤ levelEdgeCount L p' q' k := by
  induction L generalizing k p q p' q' with
  | nil => rfl
  | cons a L ih =>
    have h1 (k : ℕ) := levelCount_mono (L := L) (k := k) (p := fun s => p s && q (s + a))
      (q := fun s => p' s && q' (s + a)) fun s hs => by
        rw [Bool.and_eq_true] at hs ⊢
        exact ⟨h _ hs.1, h' _ hs.2⟩
    cases k with
    | zero => exact Nat.add_le_add (ih h h' 0) (h1 0)
    | succ k =>
      exact Nat.add_le_add (Nat.add_le_add (ih h h' _)
        (ih (fun s => h (s + a)) (fun s => h' (s + a)) k)) (h1 _)

/-- **The edges that leave a set of vertices**: if `p` holds for all smaller values, then the number
of edges between the levels `k` and `k + 1` from the vertices that satisfy `p` to the other vertices
is `(d - k) n_k - (k + 1) n_{k + 1}`, where `n_k` is the number of vertices on the level `k` that
satisfy `p`. -/
theorem levelEdgeCount_eq (hL : ∀ a ∈ L, 0 ≤ a) (h : ∀ s a, 0 ≤ a → p (s + a) = true → p s = true)
    (k : ℕ) : (levelEdgeCount L p (fun s => !p s) k : ℤ) =
      (L.length - k) * levelCount L p k - (k + 1) * levelCount L p (k + 1) := by
  induction L generalizing k p with
  | nil =>
    cases k with
    | zero => simp [levelEdgeCount, levelCount]
    | succ k => simp [levelEdgeCount, levelCount]
  | cons a L ih =>
    have ha := hL a (by simp)
    have hL' : ∀ a ∈ L, 0 ≤ a := fun b hb => hL b (by simp [hb])
    have h' : ∀ s b, 0 ≤ b → p (s + b + a) = true → p (s + a) = true := fun s b hb hs =>
      h (s + a) b hb (by rwa [add_right_comm] at hs)
    have h1 (k : ℕ) := levelCount_add (p := p) (r := fun s => p (s + a)) (fun s => h s a ha) L k
    cases k with
    | zero =>
      have h2 := ih hL' h 0
      have h3 := h1 0
      simp only [levelEdgeCount, levelCount, List.length_cons]
      zify at h3
      push_cast at h2 ⊢
      linear_combination h2 + h3
    | succ k =>
      have h2 := ih hL' h (k + 1)
      have h4 := ih (p := fun s => p (s + a)) hL' h' k
      have h3 := h1 (k + 1)
      simp only [levelEdgeCount, levelCount, List.length_cons]
      zify at h3
      push_cast at h2 h4 ⊢
      linear_combination h2 + h4 + h3

/-! ### The telescoping sum -/

/-- The number `⌈d / 2⌉ binom d ⌊d / 2⌋`, the maximal number of vertices of a hyperplane section of
the cube of dimension `d`. -/
def maxCubeCut (d : ℕ) : ℕ := (d + 1) / 2 * d.choose (d / 2)

theorem maxCubeCut_succ (n : ℕ) : maxCubeCut (n + 1) = (n + 1) * n.choose (n / 2) := by
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · rw [maxCubeCut, show (2 * m + 1 + 1) / 2 = m + 1 by omega, show (2 * m + 1) / 2 = m by omega,
      show 2 * m / 2 = m by omega, Nat.add_one_mul_choose_eq, ← Nat.choose_symm_half, mul_comm]
  · rw [maxCubeCut, show (2 * m + 1 + 1 + 1) / 2 = m + 1 by omega,
      show (2 * m + 1 + 1) / 2 = m + 1 by omega, show (2 * m + 1) / 2 = m by omega,
      Nat.add_one_mul_choose_eq, mul_comm]

private theorem succ_mul_choose_le (d k : ℕ) (hk : k < d) :
    (k + 1) * d.choose (k + 1) ≤ maxCubeCut d := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt hk)
  rw [Nat.succ_eq_add_one, maxCubeCut_succ, mul_comm, ← Nat.add_one_mul_choose_eq]
  exact Nat.mul_le_mul_left _ (Nat.choose_le_middle _ _)

private theorem choose_lt_middle {m k : ℕ} (hk : k < 2 * m) (h1 : k + 1 ≠ m) (h2 : k ≠ m) :
    (2 * m - 1).choose k < (2 * m - 1).choose ((2 * m - 1) / 2) := by
  have key {k : ℕ} (hk : k + 1 < m) :
      (2 * m - 1).choose k < (2 * m - 1).choose ((2 * m - 1) / 2) := by
    refine lt_of_lt_of_le ?_ (Nat.choose_le_middle (k + 1) _)
    have h3 := Nat.choose_succ_right_eq (2 * m - 1) k
    have h4 : 0 < (2 * m - 1).choose k := Nat.choose_pos (by omega)
    by_contra! h5
    have h6 := Nat.mul_le_mul_right (k + 1) h5
    rw [h3] at h6
    have h7 := Nat.le_of_mul_le_mul_left h6 h4
    omega
  rcases lt_or_ge (k + 1) m with h | h
  · exact key h
  · rw [← Nat.choose_symm (by omega : k ≤ 2 * m - 1)]
    exact key (by omega)

private theorem succ_mul_choose_lt {m k : ℕ} (hk : k < 2 * m) (h1 : k + 1 ≠ m) (h2 : k ≠ m) :
    (k + 1) * (2 * m).choose (k + 1) < maxCubeCut (2 * m) := by
  obtain ⟨n, hn⟩ : ∃ n, 2 * m = n + 1 := ⟨2 * m - 1, by omega⟩
  have h := choose_lt_middle hk h1 h2
  rw [hn, Nat.add_sub_cancel] at h
  rw [hn, maxCubeCut_succ, mul_comm, ← Nat.add_one_mul_choose_eq]
  exact Nat.mul_lt_mul_of_pos_left h (Nat.succ_pos n)

/-- Numbers `n_k` and `c_k = (d - k) n_k - (k + 1) n_{k + 1}` with `n_0 ≤ 1`: the sum of the `c_k`
is at most `⌈d / 2⌉ binom d ⌊d / 2⌋`. If it is equal to this number, then `c_k = 0` for all `k` for
which `(k + 1) binom d (k + 1)` is smaller. -/
private theorem telescope {d : ℕ} {n c : ℕ → ℕ} (h0 : n 0 ≤ 1)
    (hc : ∀ k < d, (c k : ℤ) = (d - k) * n k - (k + 1) * n (k + 1)) :
    ∑ k ∈ range d, c k ≤ maxCubeCut d ∧ (∑ k ∈ range d, c k = maxCubeCut d →
      ∀ k < d, (k + 1) * d.choose (k + 1) < maxCubeCut d → c k = 0) := by
  let x (k : ℕ) : ℝ := n k / d.choose k
  let w (k : ℕ) : ℝ := (k + 1) * d.choose (k + 1)
  have hw {k : ℕ} (hk : k < d) : 0 < w k := by
    have : 0 < d.choose (k + 1) := Nat.choose_pos hk
    positivity
  have hx {k : ℕ} (hk : k < d) : (c k : ℝ) = w k * (x k - x (k + 1)) := by
    have h1 : (0 : ℝ) < d.choose k := by exact_mod_cast Nat.choose_pos hk.le
    have h2 : (0 : ℝ) < d.choose (k + 1) := by exact_mod_cast Nat.choose_pos hk
    have h3 : (d.choose (k + 1) : ℝ) * (k + 1) = d.choose k * (d - k) := by
      have := Nat.choose_succ_right_eq d k
      rw [← Nat.cast_sub hk.le]
      exact_mod_cast this
    have h4 : (c k : ℝ) = (d - k) * n k - (k + 1) * n (k + 1) := by exact_mod_cast hc k hk
    rw [h4]
    simp only [w, x]
    rw [mul_sub, mul_comm ((k : ℝ) + 1) (d.choose (k + 1) : ℝ), h3]
    field_simp
    linear_combination -(n (k + 1) : ℝ) * h3
  have hxle {k : ℕ} (hk : k < d) : 0 ≤ x k - x (k + 1) := by
    have h1 : 0 ≤ w k * (x k - x (k + 1)) := hx hk ▸ Nat.cast_nonneg _
    exact nonneg_of_mul_nonneg_right h1 (hw hk)
  have hwM {k : ℕ} (hk : k < d) : w k ≤ maxCubeCut d := by
    simp only [w]
    exact_mod_cast succ_mul_choose_le d k hk
  -- the difference of the two sides as a sum of nonnegative terms
  have hsum : ∑ k ∈ range d, (maxCubeCut d - w k) * (x k - x (k + 1)) ≤
      maxCubeCut d - ∑ k ∈ range d, (c k : ℝ) := by
    have h1 : ∑ k ∈ range d, (x k - x (k + 1)) ≤ 1 := by
      rw [sum_range_sub']
      have h2 : x 0 ≤ 1 := by simpa [x] using h0
      have h3 : 0 ≤ x d := by positivity
      linarith
    have h4 : ∑ k ∈ range d, (c k : ℝ) = ∑ k ∈ range d, w k * (x k - x (k + 1)) :=
      sum_congr rfl fun k hk => hx (mem_range.1 hk)
    have h6 : ∑ k ∈ range d, (maxCubeCut d - w k) * (x k - x (k + 1)) =
        maxCubeCut d * ∑ k ∈ range d, (x k - x (k + 1)) - ∑ k ∈ range d, (c k : ℝ) := by
      rw [h4, mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun k _ => by ring
    rw [h6]
    have h5 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) (maxCubeCut d))
    linarith
  have hterm : ∀ k ∈ range d, 0 ≤ (maxCubeCut d - w k) * (x k - x (k + 1)) := fun k hk =>
    mul_nonneg (sub_nonneg.2 (hwM (mem_range.1 hk))) (hxle (mem_range.1 hk))
  refine ⟨?_, fun heq k hk hlt => ?_⟩
  · have h1 := (sum_nonneg hterm).trans hsum
    have h2 : ((∑ k ∈ range d, c k : ℕ) : ℝ) ≤ maxCubeCut d := by push_cast; linarith
    exact_mod_cast h2
  · have h1 : ∑ k ∈ range d, (c k : ℝ) = maxCubeCut d := by exact_mod_cast heq
    rw [h1, sub_self] at hsum
    have h2 := (sum_eq_zero_iff_of_nonneg hterm).1 (hsum.antisymm (sum_nonneg hterm)) k
      (mem_range.2 hk)
    have h3 : (0 : ℝ) < maxCubeCut d - w k := by
      simp only [w, sub_pos]
      exact_mod_cast hlt
    have h4 := (mul_eq_zero.1 h2).resolve_left h3.ne'
    have h5 := hx hk
    rw [h4, mul_zero] at h5
    exact_mod_cast h5

/-! ### The upper bound -/

theorem edgeCount_sub (L : List ℝ) (p q : ℝ → Bool) :
    edgeCount L (fun s => q (L.sum - s)) (fun s => p (L.sum - s)) = edgeCount L p q := by
  induction L generalizing p q with
  | nil => rfl
  | cons a L ih =>
    have e1 (p : ℝ → Bool) : (fun s => p (a + L.sum - s)) = fun s => p (L.sum - s + a) := by
      funext s
      rw [add_sub_assoc, add_comm]
    have e2 (p : ℝ → Bool) : (fun s => p (a + L.sum - (s + a))) = fun s => p (L.sum - s) := by
      funext s
      rw [add_comm s a, add_sub_add_left_eq_sub]
    have h1 := ih p q
    have h2 := ih (fun s => p (s + a)) fun s => q (s + a)
    have h3 := sumCount_sub L fun s => p s && q (s + a)
    have h4 : (fun s => q (a + L.sum - s) && p (a + L.sum - (s + a))) =
        fun s => p (L.sum - s) && q (L.sum - s + a) := by
      funext s
      rw [congrFun (e1 q) s, congrFun (e2 p) s, Bool.and_comm]
    simp only [edgeCount, List.sum_cons, h4]
    rw [e1, e1, e2, e2, h1, h2, h3]
    omega

/-- The level is moved below the vertices on it. -/
theorem cubeCut_le_edgeCount_below (hL : ∀ a ∈ L, 0 ≤ a) (ht : 0 < t) :
    cubeCut L t ≤ edgeCount L (fun s => decide (s < t)) fun s => !decide (s < t) := by
  induction L generalizing t with
  | nil => simp [cubeCut, sumCount, edgeCount, ht.ne]
  | cons a L ih =>
    have ha := hL a (by simp)
    have hL' : ∀ a ∈ L, 0 ≤ a := fun b hb => hL b (by simp [hb])
    have h1 := ih hL' ht
    rw [cubeCut_cons ha hL', edgeCount]
    simp only [← lt_sub_iff_add_lt]
    have h2 : (sumCount L fun s => decide (s < t) && decide (t < s + a)) ≤
        sumCount L fun s => decide (s < t) && !decide (s < t - a) :=
      sumCount_mono hL' fun s _ _ h => by
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
          decide_eq_false_iff_not, not_lt] at h ⊢
        exact ⟨h.1, by linarith [h.2]⟩
    rcases lt_trichotomy t a with h | rfl | h
    · rw [cubeCut_eq_zero hL' (sub_neg.2 h)]
      omega
    · -- the vertices on the level `0` of the opposite facet
      have h3 : sumCount L (fun s => decide (s < t) && !decide (s < t - t)) =
          sumCount L fun s => decide (s < t) := sumCount_congr hL' fun s h0 _ => by
        simp [h0]
      have h4 : (sumCount L fun s => decide (s = 0)) +
          (sumCount L fun s => decide (s < t) && decide (t < s + t)) ≤
            sumCount L fun s => decide (s < t) := by
        clear h1 h2 h3 ih ha hL
        have h5 : ∀ p q r : ℝ → Bool, (∀ s, (p s).toNat + (q s).toNat ≤ (r s).toNat) →
            sumCount L p + sumCount L q ≤ sumCount L r := by
          clear hL'
          induction L with
          | nil => exact fun p q r h => h 0
          | cons b L ih =>
            intro p q r h
            have h1 := ih p q r h
            have h2 := ih _ _ _ fun s => h (s + b)
            simp only [sumCount]
            omega
        refine h5 _ _ _ fun s => ?_
        by_cases h6 : s = 0
        · simp [h6, ht]
        · by_cases h7 : s < t <;> by_cases h8 : t < s + t <;> simp [h6, h7, h8]
      have h5 : cubeCut L (t - t) = sumCount L fun s => decide (s = 0) := by
        rw [sub_self, cubeCut_eq hL', edgeCount_eq_zero hL' fun s b h0 _ _ h => ?_, add_zero]
        simp only [decide_eq_true_eq] at h
        exact absurd h h0.not_gt
      rw [h5]
      omega
    · have h3 := ih hL' (sub_pos.2 h)
      omega

/-- The level is moved above the vertices on it. -/
theorem cubeCut_le_edgeCount_above (hL : ∀ a ∈ L, 0 ≤ a) (ht : t < L.sum) :
    cubeCut L t ≤ edgeCount L (fun s => decide (s ≤ t)) fun s => !decide (s ≤ t) := by
  have h := cubeCut_le_edgeCount_below hL (sub_pos.2 ht)
  rw [cubeCut_sum_sub hL, ← edgeCount_sub] at h
  convert h using 2 <;> funext s <;> rw [Bool.eq_iff_iff] <;> simp

private theorem below_down (t : ℝ) : ∀ s a, 0 ≤ a → decide (s + a < t) = true →
    decide (s < t) = true := fun s a ha h => by
  simp only [decide_eq_true_eq] at h ⊢
  linarith

private theorem below_down' (t : ℝ) : ∀ s a, 0 ≤ a → decide (s + a ≤ t) = true →
    decide (s ≤ t) = true := fun s a ha h => by
  simp only [decide_eq_true_eq] at h ⊢
  linarith

private theorem levelCount_zero_le (L : List ℝ) (p : ℝ → Bool) : levelCount L p 0 ≤ 1 := by
  rw [levelCount_zero]
  exact Bool.toNat_le _

/-- **The largest cut numbers of the cube** (O'Neil; see arXiv:2412.12419, Lemma 5.7): the cut
number is at most `⌈d / 2⌉ binom d ⌊d / 2⌋`. The coefficients are nonnegative and not all of them
are zero. -/
theorem cubeCut_le_maxCubeCut (hL : ∀ a ∈ L, 0 ≤ a) (hne : ∃ a ∈ L, a ≠ 0) (t : ℝ) :
    cubeCut L t ≤ maxCubeCut L.length := by
  rcases lt_trichotomy t 0 with h | rfl | h
  · rw [cubeCut_eq_zero hL h]
    exact Nat.zero_le _
  · obtain ⟨a, ha, ha0⟩ := hne
    have h1 : L.count 0 < L.length := by
      refine lt_of_le_of_ne List.count_le_length fun h => ?_
      exact ha0 (List.count_eq_length.1 h a ha).symm
    obtain ⟨n, hn⟩ : ∃ n, L.length = n + 1 := ⟨L.length - 1, by omega⟩
    rw [cubeCut_zero hL, hn, maxCubeCut_succ]
    refine (Nat.pow_le_pow_right (by omega) (by omega : L.count 0 ≤ n)).trans ?_
    rw [← Nat.sum_range_choose]
    refine (sum_le_card_nsmul _ _ (n.choose (n / 2)) fun k _ => Nat.choose_le_middle _ _).trans ?_
    simp
  · refine (cubeCut_le_edgeCount_below hL h).trans ?_
    rw [← sum_levelEdgeCount]
    exact (telescope (levelCount_zero_le _ _)
      fun k _ => levelEdgeCount_eq hL (below_down t) k).1

/-! ### The gap below the maximum -/

/-- For even `d` the number of edges that leave a set of vertices is even. -/
theorem even_edgeCount (hd : Even L.length) (hL : ∀ a ∈ L, 0 ≤ a)
    (h : ∀ s a, 0 ≤ a → p (s + a) = true → p s = true) : Even (edgeCount L p fun s => !p s) := by
  have h1 : ((edgeCount L p fun s => !p s : ℕ) : ℤ) =
      ∑ k ∈ range (L.length + 1), ((L.length : ℤ) - 2 * k) * levelCount L p k := by
    rw [← sum_levelEdgeCount]
    push_cast
    rw [sum_congr rfl fun k _ => levelEdgeCount_eq hL h k, sum_sub_distrib]
    have h2 := sum_range_succ (fun k : ℕ => ((L.length : ℤ) - k) * levelCount L p k) L.length
    have h3 := sum_range_succ' (fun k : ℕ => (k : ℤ) * levelCount L p k) L.length
    push_cast at h2 h3
    rw [sub_self, zero_mul, add_zero] at h2
    rw [zero_mul, add_zero] at h3
    rw [← h2, ← h3, ← sum_sub_distrib]
    exact sum_congr rfl fun k _ => by ring
  have h4 : Even ((edgeCount L p fun s => !p s : ℕ) : ℤ) := by
    rw [h1]
    refine even_iff_two_dvd.2 (dvd_sum fun k _ => even_iff_two_dvd.1 (Even.mul_right ?_ _))
    exact ((Int.even_natCast _).2 hd).sub (even_two_mul _)
  exact (Int.even_natCast _).1 h4

private theorem edgeCount_eq_of_sumCount_eq_zero (h : (sumCount L fun s => decide (s = t)) = 0) :
    (edgeCount L p fun s => decide (t < s)) = edgeCount L p fun s => !decide (s < t) := by
  -- the numbers of vertices do not change
  have key : ∀ (L : List ℝ) (t : ℝ) (p : ℝ → Bool), (sumCount L fun s => decide (s = t)) = 0 →
      (sumCount L fun s => p s && decide (t < s)) = sumCount L fun s => p s && !decide (s < t) := by
    intro L
    induction L with
    | nil =>
      intro t p h
      have h0 : (0 : ℝ) ≠ t := by simpa [sumCount] using h
      rcases h0.lt_or_gt with h1 | h1 <;> simp [sumCount, h1, h1.not_gt]
    | cons a L ih =>
      intro t p h
      rw [sumCount, Nat.add_eq_zero_iff] at h
      have h1 := ih t p h.1
      have h2 := ih (t - a) (fun s => p (s + a)) (by simpa only [eq_sub_iff_add_eq] using h.2)
      simp only [sumCount, sub_lt_iff_lt_add, lt_sub_iff_add_lt] at h1 h2 ⊢
      rw [h1, h2]
  induction L generalizing t p with
  | nil => rfl
  | cons a L ih =>
    rw [sumCount, Nat.add_eq_zero_iff] at h
    have h1 := ih (p := p) h.1
    have h' : (sumCount L fun s => decide (s = t - a)) = 0 := by
      simpa only [eq_sub_iff_add_eq] using h.2
    have h2 := ih (p := fun s => p (s + a)) h'
    have h3 := key L (t - a) p h'
    simp only [edgeCount, sub_lt_iff_lt_add, lt_sub_iff_add_lt] at h1 h2 h3 ⊢
    rw [h1, h2, h3]

/-- **The gap below the maximum** (arXiv:2412.12419, Theorem 1.5): for even `d = 2 m ≥ 6` the number
`(d / 2) binom d (d / 2) - 1` is not a cut number of the cube of dimension `d`. -/
theorem cubeCut_add_one_ne_maxCubeCut {m : ℕ} (hm : 3 ≤ m) (hd : L.length = 2 * m)
    (hL : ∀ a ∈ L, 0 ≤ a) (hne : ∃ a ∈ L, a ≠ 0) (t : ℝ) :
    cubeCut L t + 1 ≠ maxCubeCut L.length := by
  intro hcut
  have hsumpos : 0 < L.sum := by
    obtain ⟨a, ha, ha0⟩ := hne
    exact ((hL a ha).lt_of_ne' ha0).trans_le (List.single_le_sum hL a ha)
  -- the maximum is an even number and larger than the powers of two that occur
  have hMeven : Even (maxCubeCut L.length) := by
    obtain ⟨n, hn⟩ : ∃ n, L.length = n + 1 := ⟨L.length - 1, by omega⟩
    rw [hn, maxCubeCut_succ, ← hn, hd]
    exact (even_two_mul m).mul_right _
  have hMlarge : 2 < maxCubeCut L.length := by
    have h1 := succ_mul_choose_le L.length 0 (by omega)
    rw [zero_add, one_mul, Nat.choose_one_right] at h1
    omega
  have hzero {t : ℝ} (ht : cubeCut L t + 1 = maxCubeCut L.length) : t ≠ 0 := by
    rintro rfl
    rw [cubeCut_zero hL] at ht
    rcases Nat.eq_zero_or_pos (L.count 0) with h0 | h0
    · rw [h0] at ht
      omega
    · have h1 : Even (2 ^ L.count (0 : ℝ)) := (Nat.even_pow.2 ⟨even_two, h0.ne'⟩)
      have h2 := h1.add_one
      rw [ht] at h2
      exact (Nat.not_odd_iff_even.2 hMeven) h2
  have ht0 : 0 < t := by
    refine lt_of_le_of_ne ?_ (hzero hcut).symm
    by_contra! h
    rw [cubeCut_eq_zero hL h] at hcut
    omega
  have ht1 : t < L.sum := by
    have h1 : cubeCut L (L.sum - t) + 1 = maxCubeCut L.length := by rwa [cubeCut_sum_sub hL]
    have h2 := hzero h1
    refine lt_of_le_of_ne ?_ fun h => h2 (by rw [h, sub_self])
    by_contra! h
    rw [cubeCut_eq_zero hL (by linarith)] at h1
    omega
  -- the two numbers for a level below and above `t` are maximal
  let d := L.length
  let c (k : ℕ) := levelEdgeCount L (fun s => decide (s < t)) (fun s => !decide (s < t)) k
  let c' (k : ℕ) := levelEdgeCount L (fun s => decide (s ≤ t)) (fun s => !decide (s ≤ t)) k
  let S (k : ℕ) := levelCount L (fun s => decide (s = t)) k
  let D (k : ℕ) := levelEdgeCount L (fun s => decide (s < t)) (fun s => decide (t < s)) k
  have hc (k : ℕ) := levelEdgeCount_eq (p := fun s => decide (s < t)) hL (below_down t) k
  have hc' (k : ℕ) := levelEdgeCount_eq (p := fun s => decide (s ≤ t)) hL (below_down' t) k
  have hS (k : ℕ) : S k + levelCount L (fun s => decide (s < t)) k =
      levelCount L (fun s => decide (s ≤ t)) k := by
    have h := levelCount_add (p := fun s => decide (s ≤ t)) (r := fun s => decide (s < t))
      (fun s h => by simp only [decide_eq_true_eq] at h ⊢; exact h.le) L k
    have h' : (fun s => decide (s ≤ t) && !decide (s < t)) = fun s => decide (s = t) := by
      funext s
      rw [Bool.eq_iff_iff]
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not,
        not_lt]
      exact le_antisymm_iff.symm
    rwa [h'] at h
  have e1 : ∑ k ∈ range d, c k = maxCubeCut d := by
    have h1 := (telescope (levelCount_zero_le L _) fun k (_ : k < d) => hc k).1
    have h2 := cubeCut_le_edgeCount_below hL ht0
    have h3 := even_edgeCount (p := fun s => decide (s < t)) (hd ▸ even_two_mul m) hL
      (below_down t)
    rw [← sum_levelEdgeCount] at h2 h3
    refine le_antisymm h1 ?_
    by_contra! h4
    have h5 : ∑ k ∈ range d, c k + 1 = maxCubeCut d := by
      change cubeCut L t ≤ ∑ k ∈ range d, c k at h2
      change _ < maxCubeCut L.length at h4
      change _ = maxCubeCut L.length
      omega
    have h6 := h3.add_one
    rw [show _ + 1 = maxCubeCut d from h5] at h6
    exact (Nat.not_odd_iff_even.2 hMeven) h6
  have e2 : ∑ k ∈ range d, c' k = maxCubeCut d := by
    have h1 := (telescope (levelCount_zero_le L _) fun k (_ : k < d) => hc' k).1
    have h2 := cubeCut_le_edgeCount_above hL ht1
    have h3 := even_edgeCount (p := fun s => decide (s ≤ t)) (hd ▸ even_two_mul m) hL
      (below_down' t)
    rw [← sum_levelEdgeCount] at h2 h3
    refine le_antisymm h1 ?_
    by_contra! h4
    have h5 : ∑ k ∈ range d, c' k + 1 = maxCubeCut d := by
      change cubeCut L t ≤ ∑ k ∈ range d, c' k at h2
      change _ < maxCubeCut L.length at h4
      change _ = maxCubeCut L.length
      omega
    have h6 := h3.add_one
    rw [show _ + 1 = maxCubeCut d from h5] at h6
    exact (Nat.not_odd_iff_even.2 hMeven) h6
  -- hence all their edges lie on the two central levels
  have hlt {k : ℕ} (hk : k < 2 * m) (h1 : k + 1 ≠ m) (h2 : k ≠ m) :
      (k + 1) * d.choose (k + 1) < maxCubeCut d := by
    change _ * L.length.choose _ < maxCubeCut L.length
    rw [hd]
    exact succ_mul_choose_lt hk h1 h2
  have z1 {k : ℕ} (hk : k < 2 * m) (h1 : k + 1 ≠ m) (h2 : k ≠ m) : c k = 0 :=
    (telescope (levelCount_zero_le L _) fun k (_ : k < d) => hc k).2 e1 k (hk.trans_eq hd.symm)
      (hlt hk h1 h2)
  have z2 {k : ℕ} (hk : k < 2 * m) (h1 : k + 1 ≠ m) (h2 : k ≠ m) : c' k = 0 :=
    (telescope (levelCount_zero_le L _) fun k (_ : k < d) => hc' k).2 e2 k (hk.trans_eq hd.symm)
      (hlt hk h1 h2)
  have hdiff (k : ℕ) : (c' k : ℤ) - c k = (2 * m - k) * S k - (k + 1) * S (k + 1) := by
    have h1 := hS k
    have h2 := hS (k + 1)
    zify at h1 h2
    simp only [c, c', hc, hc', ← h1, ← h2, hd]
    push_cast
    ring
  -- all vertices with the value `t` lie on the central level
  have hlow : ∀ k < m, S k = 0 := by
    intro k
    induction k with
    | zero => exact fun _ => by simp [S, ht0.ne]
    | succ k ih =>
      intro hk
      have h1 := hdiff k
      rw [z1 (by omega) (by omega) (by omega), z2 (by omega) (by omega) (by omega),
        ih (by omega)] at h1
      push_cast at h1
      have h2 : ((k : ℤ) + 1) * S (k + 1) = 0 := by linarith
      have h3 := (mul_eq_zero.1 h2).resolve_left (by omega)
      exact_mod_cast h3
  have hhigh : ∀ j k, k + j = 2 * m → m < k → S k = 0 := by
    intro j
    induction j with
    | zero =>
      intro k hk _
      have h1 := levelCount_length L fun s => decide (s = t)
      rw [hd, ← hk, add_zero] at h1
      simpa [ht1.ne'] using h1
    | succ j ih =>
      intro k hk hmk
      have h1 := hdiff k
      rw [z1 (by omega) (by omega) (by omega), z2 (by omega) (by omega) (by omega),
        ih (k + 1) (by omega) (by omega)] at h1
      push_cast at h1
      have h2 : ((2 : ℤ) * m - k) * S k = 0 := by linarith
      have h3 := (mul_eq_zero.1 h2).resolve_left (by omega)
      exact_mod_cast h3
  have hSsum : (sumCount L fun s => decide (s = t)) = S m := by
    rw [← sum_levelCount, hd]
    refine sum_eq_single_of_mem m (mem_range.2 (by omega)) fun k hk hkm => ?_
    rw [mem_range] at hk
    rcases lt_or_gt_of_ne hkm with h | h
    · exact hlow k h
    · exact hhigh (2 * m - k) k (by omega) h
  have hcutD : cubeCut L t = S m + ∑ k ∈ range d, D k := by
    rw [cubeCut_eq hL, hSsum, sum_levelEdgeCount]
  have hDc (k : ℕ) : D k ≤ c k := levelEdgeCount_mono (fun _ h => h) (fun s h => by
    simp only [decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not, not_lt] at h ⊢
    exact h.le) L k
  have hDc' (k : ℕ) : D k ≤ c' k := levelEdgeCount_mono (fun s h => by
    simp only [decide_eq_true_eq] at h ⊢
    exact h.le) (fun s h => by
    simp only [decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not, not_le] at h ⊢
    exact h) L k
  -- the edges below the vertices with the value `t`
  have h1 : D (m - 1) + m * S m ≤ c (m - 1) := by
    have h2 := hdiff (m - 1)
    rw [hlow (m - 1) (by omega), show m - 1 + 1 = m by omega] at h2
    have h3 : ((m - 1 : ℕ) : ℤ) + 1 = m := by omega
    rw [h3] at h2
    have h4 := hDc' (m - 1)
    zify at h4 ⊢
    push_cast at h2
    linarith
  have h2 : ∑ k ∈ range d, D k + m * S m ≤ maxCubeCut d := by
    have hmem : m - 1 ∈ range d := mem_range.2 (by change _ < L.length; omega)
    rw [← e1, ← add_sum_erase _ _ hmem, ← add_sum_erase _ c hmem]
    have h3 : ∑ k ∈ (range d).erase (m - 1), D k ≤ ∑ k ∈ (range d).erase (m - 1), c k :=
      sum_le_sum fun k _ => hDc k
    omega
  have h3 : S m = 0 := by
    by_contra h4
    have h5 : 3 * S m ≤ m * S m := Nat.mul_le_mul_right _ hm
    change ∑ k ∈ range d, D k + m * S m ≤ maxCubeCut L.length at h2
    omega
  -- without vertices with the value `t` the cut number is even
  have h4 : cubeCut L t = ∑ k ∈ range d, c k := by
    rw [hcutD, h3, zero_add, sum_levelEdgeCount, sum_levelEdgeCount]
    exact edgeCount_eq_of_sumCount_eq_zero (hSsum.trans h3)
  rw [h4, e1] at hcut
  exact Nat.succ_ne_self _ hcut

end TopComb.HyperplaneSections

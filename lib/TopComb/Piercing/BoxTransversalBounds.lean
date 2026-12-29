module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import TopComb.Piercing.BoxTransversals

/-!
# Upper bounds for the piercing numbers of families of boxes

Let `f(n, d)` be the largest piercing number of a finite family of closed axis-parallel boxes in
`ℝ^d` with at most `n` pairwise disjoint members (`TopComb.Piercing.maxBoxPiercingNumber`), and let
`c = 9^(1/3)`.

* `TopComb.Piercing.piercingNumber_le_of_two_lines`: a family of boxes in the plane, each of which
  meets one of two parallel lines, has `τ ≤ ⌊3 ν / 2⌋`.
* `TopComb.Piercing.maxBoxPiercingNumber_two_le_add`: the recursion
  `f(n, 2) ≤ f(k, 2) + f(l, 2) + f(m, 2) + ⌊3 n / 2⌋` for `k + l + m = n - 2`.
* `TopComb.Piercing.maxBoxPiercingNumber_two_le_mul_logb_add`: `f(n, 2) ≤ n log_c n + n`.
* `TopComb.Piercing.maxBoxPiercingNumber_two_lt_mul_logb`: `f(n, 2) < n log_c n` for `n ≥ 5`.
* `TopComb.Piercing.maxBoxPiercingNumber_succ_le_add_logb_mul`:
  `f(n, d) ≤ n + log₂ n · f(n, d - 1)`.
* `TopComb.Piercing.maxBoxPiercingNumber_le_mul_logb_pow`:
  `f(n, d) ≤ (log_c 2 + (d - 1) / log₂ n) n (log₂ n)^(d - 1)` for `n, d ≥ 2`.
* `TopComb.Piercing.exists_tendsto_zero_maxBoxPiercingNumber_lt`:
  `f(n, d) < (log_c 2 + o(1)) n (log₂ n)^(d - 1)` for every fixed `d ≥ 2`.

The recursion in the plane uses two parallel cuts, which leave three families between them. The
boxes that meet one of the two lines are pierced by the bound `⌊3 ν / 2⌋`, which is proved by
induction with cuts perpendicular to the lines.

## References

* A. Akopyan, *On Point Coverings of Boxes in `ℝ^d`*, arXiv:0706.3405; Math. Notes 83 (2008).
-/

@[expose] public section

open Finset Filter Topology

namespace TopComb.Piercing

open Rectangles

variable {ι : Type*} {d k l m n : ℕ}

/-! ### Two parallel lines -/

theorem piercedOn_of_two_lines {F : ι → Set (Fin 2 → ℝ)} (hF : ∀ i, IsClosedBox (F i)) (j : Fin 2)
    (t₁ t₂ : ℝ) : ∀ (n : ℕ) (s : Finset ι), MatchingLEOn s F n →
      (∀ i ∈ s, ∃ x ∈ F i, x j = t₁ ∨ x j = t₂) → PiercedOn s F (3 * n / 2)
  | 0, s, h, _ => ⟨∅, by simp, by simp [h.eq_empty]⟩
  | 1, s, h, _ => (boxBound_one 2).piercedOn hF h
  | n + 2, s, h, hs => by
    classical
    obtain ⟨t, s₁, s₂, s₃, h₁, h₂, hs₂, hs₃, hcov, h₃⟩ := exists_hyperplane_cut (k := 1) (l := n) hF
      (by rwa [show 1 + n + 1 = n + 2 by ring]) j.rev
    have hj : j ≠ j.rev := (by decide : ∀ j : Fin 2, j ≠ j.rev) j
    have hj' : ∀ c, c ≠ j.rev → c = j := (by decide : ∀ j c : Fin 2, c ≠ j.rev → c = j) j
    have h := ((boxBound_one 2).piercedOn hF h₁).of_cover
      (piercedOn_of_two_lines hF j t₁ t₂ n s₂ h₂ fun i hi => hs i (hs₂ hi)) (m := 2) (s₃ := s₃)
      ⟨{Function.update (fun _ => t) j t₁, Function.update (fun _ => t) j t₂}, card_le_two,
        fun i hi => ?_⟩ hcov
    · rwa [show 3 * (n + 2) / 2 = 1 + 3 * n / 2 + 2 by lia]
    · obtain ⟨x, hx, hxj⟩ := hs i (hs₃ hi)
      refine ⟨Function.update (fun _ => t) j (x j), ?_, h₃ i hi _ ?_ fun c hc => ⟨x, hx, ?_⟩⟩
      · rcases hxj with h | h <;> simp [h]
      · exact Function.update_of_ne hj.symm _ _
      · obtain rfl := hj' c hc
        simp

/-- **Boxes that meet one of two parallel lines.** Let `F` be a finite family of closed
axis-parallel boxes in the plane, and suppose that every member meets the line `x j = t₁` or the
line `x j = t₂`, where `x j` is one of the two coordinates. Then `τ(F) ≤ ⌊3 ν(F) / 2⌋`. The second
lemma of arXiv:0706.3405. -/
theorem piercingNumber_le_of_two_lines [Fintype ι] {F : ι → Set (Fin 2 → ℝ)}
    (hF : ∀ i, IsClosedBox (F i)) (j : Fin 2) (t₁ t₂ : ℝ)
    (h : ∀ i, ∃ x ∈ F i, x j = t₁ ∨ x j = t₂) :
    piercingNumber F ≤ 3 * matchingNumber F / 2 := by
  obtain ⟨P, hP, hPF⟩ := piercedOn_of_two_lines hF j t₁ t₂ (matchingNumber F) univ
    (fun u _ => matchingLE_matchingNumber F u) fun i _ => h i
  exact (piercingNumber_le_card fun i => hPF i (mem_univ i)).trans hP

/-- **The recursion with three parts**: `f(n, 2) ≤ min {f(k, 2) + f(l, 2) + f(m, 2)} + ⌊3 n / 2⌋`,
where `k + l + m = n - 2`. The second proposition of arXiv:0706.3405, with `n = k + l + m + 2`. -/
theorem maxBoxPiercingNumber_two_le_add (k l m : ℕ) :
    maxBoxPiercingNumber (k + l + m + 2) 2 ≤ maxBoxPiercingNumber k 2 +
      maxBoxPiercingNumber l 2 + maxBoxPiercingNumber m 2 + 3 * (k + l + m + 2) / 2 := by
  classical
  refine maxBoxPiercingNumber_le_iff.2 (boxBound_of_piercedOn fun N F hF hν => ?_)
  obtain ⟨t, s₁, s, s₃, h₁, h, -, -, hcov, h₃⟩ := exists_hyperplane_cut (k := k) (l := l + m + 1) hF
    (by rwa [show k + (l + m + 1) + 1 = k + l + m + 2 by ring]) 0
  obtain ⟨t', s₁', s₂', s₃', h₁', h₂', -, -, hcov', h₃'⟩ := exists_hyperplane_cut hF h 0
  have hB := fun k => boxBound_maxBoxPiercingNumber k 2
  have hline : ∀ (t : ℝ) (i : Fin N), (∀ x : Fin 2 → ℝ, x 0 = t →
      (∀ c ≠ 0, ∃ y ∈ F i, y c = x c) → x ∈ F i) → ∃ x ∈ F i, x 0 = t := fun t i hi => by
    obtain ⟨y, hy⟩ := (hF i).nonempty
    exact ⟨Function.update y 0 t, hi _ (by simp) fun c hc => ⟨y, hy, by simp [hc]⟩, by simp⟩
  have h2 := piercedOn_of_two_lines hF 0 t t' _ (s₃ ∪ s₃') (hν.mono (subset_univ _)) fun i hi => by
    rcases mem_union.1 hi with hi | hi
    · obtain ⟨x, hx, hxt⟩ := hline t i (h₃ i hi)
      exact ⟨x, hx, .inl hxt⟩
    · obtain ⟨x, hx, hxt⟩ := hline t' i (h₃' i hi)
      exact ⟨x, hx, .inr hxt⟩
  have h3 := ((hB l).piercedOn hF h₁').of_cover ((hB m).piercedOn hF h₂') h2
    (s := s ∪ s₃) fun i hi => by
      rcases mem_union.1 hi with hi | hi
      · rcases hcov' i hi with h | h | h <;> simp [h]
      · simp [hi]
  have h4 := ((hB k).piercedOn hF h₁).of_cover h3 (s₃ := ∅) (m := 0) ⟨∅, by simp, by simp⟩
    (s := univ) fun i hi => by rcases hcov i hi with h | h | h <;> simp [h]
  rwa [add_zero, ← add_assoc, ← add_assoc] at h4

/-! ### The plane -/

/-- The base `c = 9^(1/3)`: `log_c x = (3 / 2) log₃ x`. -/
theorem logb_nine_rpow (x : ℝ) : Real.logb (9 ^ (1 / 3 : ℝ)) x = 3 / 2 * Real.logb 3 x := by
  have h : Real.log 9 = 2 * Real.log 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have h3 : Real.log 3 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [Real.logb, Real.logb, Real.log_rpow (by norm_num), h]
  field_simp

/-- Three equal parts: `f(n, 2) ≤ 3 f(⌊n / 3⌋, 2) + 3 n / 2`. -/
theorem maxBoxPiercingNumber_two_le_three_mul (hn : 2 ≤ n) :
    (maxBoxPiercingNumber n 2 : ℝ) ≤ 3 * maxBoxPiercingNumber (n / 3) 2 + 3 * n / 2 := by
  have h := maxBoxPiercingNumber_two_le_add (n / 3) ((n - 1) / 3) ((n - 2) / 3)
  rw [show n / 3 + (n - 1) / 3 + (n - 2) / 3 + 2 = n by lia] at h
  have h1 : maxBoxPiercingNumber ((n - 1) / 3) 2 ≤ maxBoxPiercingNumber (n / 3) 2 :=
    maxBoxPiercingNumber_mono (by lia)
  have h2 : maxBoxPiercingNumber ((n - 2) / 3) 2 ≤ maxBoxPiercingNumber (n / 3) 2 :=
    maxBoxPiercingNumber_mono (by lia)
  have h3 : 2 * maxBoxPiercingNumber n 2 ≤ 6 * maxBoxPiercingNumber (n / 3) 2 + 3 * n := by lia
  have h4 : (2 : ℝ) * maxBoxPiercingNumber n 2 ≤ 6 * maxBoxPiercingNumber (n / 3) 2 + 3 * n :=
    mod_cast h3
  linarith

private theorem three_mul_logb_div_three_le (hn : 3 ≤ n) :
    3 * ((n / 3 : ℕ) * Real.logb (9 ^ (1 / 3 : ℝ)) (n / 3 : ℕ)) + 3 * n / 2 ≤
      n * Real.logb (9 ^ (1 / 3 : ℝ)) n := by
  have hq : (1 : ℝ) ≤ (n / 3 : ℕ) := mod_cast (by lia : 1 ≤ n / 3)
  have hqn : ((n / 3 : ℕ) : ℝ) ≤ n / 3 := Nat.cast_div_le
  have hn0 : (0 : ℝ) < n := by linarith
  have h1 : Real.logb 3 (n / 3 : ℕ) ≤ Real.logb 3 n - 1 := by
    rw [← Real.logb_self_eq_one (b := 3) (by norm_num),
      ← Real.logb_div hn0.ne' (by norm_num)]
    exact Real.logb_le_logb_of_le (by norm_num) (by linarith) hqn
  have h2 := mul_le_mul hqn h1 (Real.logb_nonneg (by norm_num) hq) (by linarith)
  rw [logb_nine_rpow, logb_nine_rpow]
  linarith

private theorem lt_mul_logb_of_pow_lt {T : ℕ} (hn : 0 < n) (h : 3 ^ (2 * T) < n ^ (3 * n)) :
    (T : ℝ) < n * Real.logb (9 ^ (1 / 3 : ℝ)) n := by
  have h1 : ((2 * T : ℕ) : ℝ) < Real.logb 3 ((n : ℝ) ^ (3 * n)) := by
    rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by positivity), Real.rpow_natCast]
    exact_mod_cast h
  rw [Real.logb_pow] at h1
  rw [logb_nine_rpow]
  push_cast at h1
  linarith

/-- **An upper bound in the plane**: `f(n, 2) ≤ n log_c n + n` with `c = 9^(1/3)`, for all `n ≥ 0`.
The third proposition of arXiv:0706.3405. -/
theorem maxBoxPiercingNumber_two_le_mul_logb_add (n : ℕ) :
    (maxBoxPiercingNumber n 2 : ℝ) ≤ n * Real.logb (9 ^ (1 / 3 : ℝ)) n + n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    obtain rfl | rfl | rfl | hn : n = 0 ∨ n = 1 ∨ n = 2 ∨ 3 ≤ n := by lia
    · simp
    · simp
    · have h := maxBoxPiercingNumber_two_le_add 0 0 0
      have h1 := lt_mul_logb_of_pow_lt (n := 2) (T := 1) (by norm_num) (by norm_num)
      simp only [maxBoxPiercingNumber_zero] at h
      have h2 : (maxBoxPiercingNumber 2 2 : ℝ) ≤ 3 := mod_cast h
      push_cast at h1 ⊢
      linarith
    · have h1 := maxBoxPiercingNumber_two_le_three_mul (n := n) (by lia)
      have h2 := ih (n / 3) (by lia)
      have h3 := three_mul_logb_div_three_le hn
      have h4 : ((n / 3 : ℕ) : ℝ) ≤ n / 3 := Nat.cast_div_le
      linarith

/-- **An upper bound in the plane without the linear term**: `f(n, 2) < n log_c n` for `n ≥ 5`, with
`c = 9^(1/3)`. Stated in the introduction and in the last remark of arXiv:0706.3405. -/
theorem maxBoxPiercingNumber_two_lt_mul_logb (hn : 5 ≤ n) :
    (maxBoxPiercingNumber n 2 : ℝ) < n * Real.logb (9 ^ (1 / 3 : ℝ)) n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn' : 15 ≤ n
    · have h1 := maxBoxPiercingNumber_two_le_three_mul (n := n) (by lia)
      have h2 := ih (n / 3) (by lia) (by lia)
      have h3 := three_mul_logb_div_three_le (n := n) (by lia)
      linarith
    -- the values for `n < 15`
    have h0 : maxBoxPiercingNumber 0 2 = 0 := maxBoxPiercingNumber_zero 2
    have h1 : maxBoxPiercingNumber 1 2 = 1 := maxBoxPiercingNumber_one_left 2
    have h2 := maxBoxPiercingNumber_two_le_add 0 0 0
    have h3 := maxBoxPiercingNumber_succ_le 1 1 1
    have h4 := maxBoxPiercingNumber_two_le_add 1 1 0
    have h5 := maxBoxPiercingNumber_two_le_add 1 1 1
    have h6 := maxBoxPiercingNumber_two_le_add 2 1 1
    have h7 := maxBoxPiercingNumber_two_le_add 2 2 1
    have h8 := maxBoxPiercingNumber_two_le_add 2 2 2
    have h9 := maxBoxPiercingNumber_two_le_add 3 2 2
    have h10 := maxBoxPiercingNumber_two_le_add 3 3 2
    have h11 := maxBoxPiercingNumber_two_le_add 3 3 3
    have h12 := maxBoxPiercingNumber_two_le_add 4 3 3
    have h13 := maxBoxPiercingNumber_two_le_add 4 4 3
    have h14 := maxBoxPiercingNumber_two_le_add 4 4 4
    simp only [maxBoxPiercingNumber_one, Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv] at *
    have key : ∀ T, maxBoxPiercingNumber n 2 ≤ T → 3 ^ (2 * T) < n ^ (3 * n) →
        (maxBoxPiercingNumber n 2 : ℝ) < n * Real.logb (9 ^ (1 / 3 : ℝ)) n := fun T hT hp =>
      (Nat.cast_le.2 hT).trans_lt (lt_mul_logb_of_pow_lt (by lia) hp)
    clear ih
    interval_cases n
    · exact key 10 (by lia) (by norm_num)
    · exact key 14 (by lia) (by norm_num)
    · exact key 17 (by lia) (by norm_num)
    · exact key 21 (by lia) (by norm_num)
    · exact key 24 (by lia) (by norm_num)
    · exact key 28 (by lia) (by norm_num)
    · exact key 31 (by lia) (by norm_num)
    · exact key 36 (by lia) (by norm_num)
    · exact key 40 (by lia) (by norm_num)
    · exact key 45 (by lia) (by norm_num)

/-! ### Higher dimensions -/

/-- `f(n, d) ≤ n + log₂ n · f(n, d - 1)`. The first lemma of arXiv:0706.3405, with `d + 1` in place
of `d`. For `n = 0` both sides are `0`. -/
theorem maxBoxPiercingNumber_succ_le_add_logb_mul (n d : ℕ) :
    (maxBoxPiercingNumber n (d + 1) : ℝ) ≤ n + Real.logb 2 n * maxBoxPiercingNumber n d := by
  obtain _ | d := d
  · have h : 0 ≤ Real.logb 2 n :=
      div_nonneg (Real.log_natCast_nonneg n) (Real.log_nonneg one_le_two)
    rw [zero_add, maxBoxPiercingNumber_one]
    exact le_add_of_nonneg_right (mul_nonneg h (Nat.cast_nonneg _))
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    obtain rfl | rfl | hn : n = 0 ∨ n = 1 ∨ 2 ≤ n := by lia
    · simp
    · simp
    have h1 := maxBoxPiercingNumber_succ_le (n / 2) ((n - 1) / 2) (d + 1)
    rw [show n / 2 + (n - 1) / 2 + 1 = n by lia] at h1
    have h2 : maxBoxPiercingNumber ((n - 1) / 2) (d + 1 + 1) ≤
        maxBoxPiercingNumber (n / 2) (d + 1 + 1) := maxBoxPiercingNumber_mono (by lia)
    have h3 := add_maxBoxPiercingNumber_le (n / 2) (n / 2) d
    have h4 : maxBoxPiercingNumber (n / 2 + n / 2) (d + 1) ≤ maxBoxPiercingNumber n (d + 1) :=
      maxBoxPiercingNumber_mono (by lia)
    have h5 : (maxBoxPiercingNumber n (d + 1 + 1) : ℝ) ≤
        2 * maxBoxPiercingNumber (n / 2) (d + 1 + 1) + maxBoxPiercingNumber n (d + 1) := by
      exact_mod_cast (by lia : maxBoxPiercingNumber n (d + 1 + 1) ≤
        2 * maxBoxPiercingNumber (n / 2) (d + 1 + 1) + maxBoxPiercingNumber n (d + 1))
    have h6 : (2 : ℝ) * maxBoxPiercingNumber (n / 2) (d + 1) ≤ maxBoxPiercingNumber n (d + 1) := by
      exact_mod_cast (by lia : 2 * maxBoxPiercingNumber (n / 2) (d + 1) ≤
        maxBoxPiercingNumber n (d + 1))
    have hq : (1 : ℝ) ≤ (n / 2 : ℕ) := mod_cast (by lia : 1 ≤ n / 2)
    have hqn : ((n / 2 : ℕ) : ℝ) ≤ n / 2 := Nat.cast_div_le
    have h7 : Real.logb 2 (n / 2 : ℕ) ≤ Real.logb 2 n - 1 := by
      rw [← Real.logb_self_eq_one (b := 2) (by norm_num),
        ← Real.logb_div (by linarith) (by norm_num)]
      exact Real.logb_le_logb_of_le (by norm_num) (by linarith) hqn
    have h8 := mul_le_mul h7 h6 (by positivity)
      ((Real.logb_nonneg (by norm_num) hq).trans h7)
    have h9 := ih (n / 2) (by lia)
    linarith

/-- An explicit bound for `n ≥ 2`, with `d + 2` in place of `d`:
`f(n, d) ≤ (log_c 2 + (d - 1) / log₂ n) n (log₂ n)^(d - 1)`, where `c = 9^(1/3)`. -/
theorem maxBoxPiercingNumber_le_mul_logb_pow (hn : 2 ≤ n) (d : ℕ) :
    (maxBoxPiercingNumber n (d + 2) : ℝ) ≤
      (Real.logb (9 ^ (1 / 3 : ℝ)) 2 + (d + 1) / Real.logb 2 n) *
        (n * Real.logb 2 n ^ (d + 1)) := by
  have hL : 1 ≤ Real.logb 2 n := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity), Real.rpow_one]
    exact_mod_cast hn
  have hL0 : Real.logb 2 n ≠ 0 := by positivity
  induction d with
  | zero =>
    have h : Real.logb (9 ^ (1 / 3 : ℝ)) n = Real.logb (9 ^ (1 / 3 : ℝ)) 2 * Real.logb 2 n :=
      (Real.mul_logb (by norm_num) (by norm_num) (by norm_num)).symm
    refine (maxBoxPiercingNumber_two_le_mul_logb_add n).trans_eq ?_
    rw [h]
    field_simp
    push_cast
    ring
  | succ d ih =>
    refine (maxBoxPiercingNumber_succ_le_add_logb_mul n (d + 2)).trans ?_
    have h1 := mul_le_mul_of_nonneg_left ih (zero_le_one.trans hL)
    have h2 : (n : ℝ) ≤ n * Real.logb 2 n ^ (d + 1) :=
      le_mul_of_one_le_right (Nat.cast_nonneg n) (one_le_pow₀ hL)
    refine (add_le_add h2 h1).trans_eq ?_
    push_cast
    field_simp
    ring

/-- **The upper bound in dimension `d`**: for every fixed `d ≥ 2`,
`f(n, d) < (log_c 2 + o(1)) n (log₂ n)^(d - 1)`, where `c = 9^(1/3)`. The last proposition of
arXiv:0706.3405; the inequality holds for `n ≥ 2`, and for `n = 1` the right-hand side is `0`. -/
theorem exists_tendsto_zero_maxBoxPiercingNumber_lt (hd : 2 ≤ d) :
    ∃ u : ℕ → ℝ, Tendsto u atTop (𝓝 0) ∧ ∀ n, 2 ≤ n → (maxBoxPiercingNumber n d : ℝ) <
      (Real.logb (9 ^ (1 / 3 : ℝ)) 2 + u n) * (n * Real.logb 2 n ^ (d - 1)) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hd
  refine ⟨fun n => (d + 2) / Real.logb 2 n, tendsto_const_nhds.div_atTop
    ((Real.tendsto_logb_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop), fun n hn => ?_⟩
  refine (maxBoxPiercingNumber_le_mul_logb_pow hn d).trans_lt ?_
  have hL : 0 < Real.logb 2 n := Real.logb_pos (by norm_num) (by exact_mod_cast hn)
  have hn0 : (0 : ℝ) < n := by positivity
  simp only [Nat.add_succ_sub_one]
  gcongr
  norm_num

end TopComb.Piercing

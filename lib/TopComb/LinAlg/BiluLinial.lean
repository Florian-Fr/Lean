module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Int.Log
public import Mathlib.Analysis.Matrix.Spectrum

@[expose] public section

/-!
# Discrepancy bounds the spectral radius (Bilu–Linial, Lemma 3.3)

Let `A` be a real symmetric matrix indexed by a finite type `ι` such that

* the `ℓ₁`-norm of every row is at most `K`,
* every diagonal entry has absolute value at most `β`,
* for any two disjoint sets `U, V ⊆ ι`, `|∑_{k ∈ U, l ∈ V} A_{kl}| ≤ ε √(|U| |V|)`, that is
  `|uᵀ A v| ≤ ε ‖u‖ ‖v‖` for the indicator vectors `u, v` of `U, V`.

Then for every vector `x` and every natural number `t`,
`|xᵀ A x| ≤ (β + 32 ε (t + 1) + 2 K / 2ᵗ) ‖x‖²` (`TopComb.BiluLinial.abs_quadForm_le`). With
`t = ⌈log₂(K/ε)⌉` this is `|xᵀ A x| ≤ (β + ε (66 + 32 log₂(K/ε))) ‖x‖²` for `0 < ε ≤ K`
(`TopComb.BiluLinial.abs_quadForm_le_log`), and so every eigenvalue of `A` has absolute value at
most `β + ε (66 + 32 log₂(K/ε))` (`TopComb.BiluLinial.abs_eigenvalues_le`): the spectral radius
is `O(ε (log(K/ε) + 1))` when `β = O(ε (log(K/ε) + 1))`. This is Lemma 3.3 of Bilu and Linial,
with an explicit absolute constant.

## Proof

The coordinates of `x` are grouped into dyadic levels, `L_i = {k : 2^i ≤ |x_k| < 2^{i+1}}`.

* **Disjoint sets.** For disjoint `Q`, `R` and vectors bounded by `a` on `Q` and by `b` on `R`,
  `|∑_{k ∈ Q, l ∈ R} x_k A_{kl} y_l| ≤ 4 a b ε √(|Q| |R|)`: splitting `Q` and `R` by the signs of
  the partial sums reduces to four discrepancy bounds (`abs_bilin_le_of_disjoint`).
* **One set.** For a single set `L`, averaging over all `2^{|ι|}` partitions of `ι` into two parts
  `P ⊔ N` gives `∑_{k ≠ l ∈ L} x_k A_{kl} x_l = 4 · 2^{-|ι|} ∑_{P} ∑_{k ∈ L ∩ P, l ∈ L ∖ P} …`,
  so the off-diagonal part is at most `8 a² ε |L|` (`abs_offDiag_le`).
* **Near levels**, `|i − j| ≤ t`, are bounded by these two estimates, `≤ (β + 32 ε (t + 1)) ‖x‖²`.
* **Far levels**, `|i − j| > t`: the smaller coordinate is at most `2^{-t}` times the larger, so
  the row bound gives `≤ 2 K 2^{-t} ‖x‖²`.

## References

* Y. Bilu, N. Linial, *Lifts, discrepancy and nearly optimal spectral gap*, Combinatorica 26
  (2006), 495–519, Lemma 3.3.
-/

noncomputable section

open Finset

namespace TopComb.BiluLinial

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The bilinear form `∑_{k ∈ Q, l ∈ R} x_k A_{kl} y_l`. -/
def bilin (A : ι → ι → ℝ) (x y : ι → ℝ) (Q R : Finset ι) : ℝ :=
  ∑ k ∈ Q, ∑ l ∈ R, x k * A k l * y l

/-- The discrepancy hypothesis of Bilu–Linial: for disjoint `U`, `V`,
`|∑_{k ∈ U, l ∈ V} A_{kl}| ≤ ε √(|U| |V|)`. -/
def Disc (A : ι → ι → ℝ) (ε : ℝ) : Prop :=
  ∀ U V : Finset ι, Disjoint U V → |∑ k ∈ U, ∑ l ∈ V, A k l| ≤ ε * √(#U * #V)

/-! ### The sign-set trick -/

omit [Fintype ι] [DecidableEq ι] in
/-- `∑_{k ∈ S} |c_k|` is the sum over the nonnegative part minus the sum over the negative part. -/
theorem sum_abs_eq (S : Finset ι) (c : ι → ℝ) :
    ∑ k ∈ S, |c k| = ∑ k ∈ S with 0 ≤ c k, c k - ∑ k ∈ S with ¬ 0 ≤ c k, c k := by
  rw [← sum_filter_add_sum_filter_not S (fun k => 0 ≤ c k) (fun k => |c k|), sub_eq_add_neg,
    ← sum_neg_distrib]
  congr 1
  · exact sum_congr rfl fun k hk => abs_of_nonneg (mem_filter.1 hk).2
  · exact sum_congr rfl fun k hk => abs_of_neg (not_le.1 (mem_filter.1 hk).2)

omit [Fintype ι] [DecidableEq ι] in
/-- A weighted sum with weights bounded by `a` is bounded by `a` times the sum of the absolute
values, which is a difference of two partial sums over subsets. -/
theorem abs_sum_mul_le (S : Finset ι) (z c : ι → ℝ) {a : ℝ} (hz : ∀ k ∈ S, |z k| ≤ a) :
    |∑ k ∈ S, z k * c k| ≤ a * (|∑ k ∈ S with 0 ≤ c k, c k| + |∑ k ∈ S with ¬ 0 ≤ c k, c k|) := by
  have ha : 0 ≤ a ∨ S = ∅ := by
    rcases S.eq_empty_or_nonempty with h | ⟨k, hk⟩
    · exact Or.inr h
    · exact Or.inl ((abs_nonneg _).trans (hz k hk))
  calc |∑ k ∈ S, z k * c k| ≤ ∑ k ∈ S, |z k * c k| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ S, a * |c k| := sum_le_sum fun k hk => by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hz k hk) (abs_nonneg _)
    _ = a * (∑ k ∈ S with 0 ≤ c k, c k - ∑ k ∈ S with ¬ 0 ≤ c k, c k) := by
        rw [← mul_sum, sum_abs_eq]
    _ ≤ a * (|∑ k ∈ S with 0 ≤ c k, c k| + |∑ k ∈ S with ¬ 0 ≤ c k, c k|) := by
        rcases ha with ha | rfl
        · exact mul_le_mul_of_nonneg_left
            ((sub_le_sub (le_abs_self _) (neg_abs_le _)).trans_eq (by ring)) ha
        · simp

/-! ### Disjoint sets -/

omit [Fintype ι] [DecidableEq ι] in
theorem sqrt_card_mul_le {Q R Q' R' : Finset ι} (hQ : Q' ⊆ Q) (hR : R' ⊆ R) :
    √((#Q' : ℝ) * #R') ≤ √((#Q : ℝ) * #R) :=
  Real.sqrt_le_sqrt (mul_le_mul (by exact_mod_cast card_le_card hQ)
    (by exact_mod_cast card_le_card hR) (by positivity) (by positivity))

omit [Fintype ι] in
/-- **Disjoint sets.** If `Q` and `R` are disjoint, `|x_k| ≤ a` on `Q` and `|y_l| ≤ b` on `R`,
then `|∑_{k ∈ Q, l ∈ R} x_k A_{kl} y_l| ≤ 4 a b ε √(|Q| |R|)`. -/
theorem abs_bilin_le_of_disjoint {A : ι → ι → ℝ} {ε : ℝ} (hA : Disc A ε) {x y : ι → ℝ}
    {Q R : Finset ι} (hQR : Disjoint Q R) {a b : ℝ} (hx : ∀ k ∈ Q, |x k| ≤ a)
    (hy : ∀ l ∈ R, |y l| ≤ b) (hb : 0 ≤ b) :
    |bilin A x y Q R| ≤ 4 * a * b * ε * √(#Q * #R) := by
  have hε : 0 ≤ ε ∨ (Q = ∅ ∨ R = ∅) := by
    rcases Q.eq_empty_or_nonempty with h | hQ
    · exact Or.inr (Or.inl h)
    rcases R.eq_empty_or_nonempty with h | hR
    · exact Or.inr (Or.inr h)
    have := (abs_nonneg _).trans (hA Q R hQR)
    by_contra hneg
    push Not at hneg
    have hpos : 0 < √((#Q : ℝ) * #R) := Real.sqrt_pos.2 (by
      have := hQ.card_pos; have := hR.card_pos; positivity)
    nlinarith [hneg.1]
  -- the inner bound: for `Q' ⊆ Q`, `|∑_{l ∈ R} y_l ∑_{k ∈ Q'} A_{kl}| ≤ 2 b ε √(|Q| |R|)`
  have inner (Q' : Finset ι) (hQ' : Q' ⊆ Q) :
      |∑ l ∈ R, y l * ∑ k ∈ Q', A k l| ≤ b * (2 * (ε * √(#Q * #R))) := by
    refine (abs_sum_mul_le R y (fun l => ∑ k ∈ Q', A k l) hy).trans
      (mul_le_mul_of_nonneg_left ?_ hb)
    have h1 (R' : Finset ι) (hR' : R' ⊆ R) :
        |∑ l ∈ R', ∑ k ∈ Q', A k l| ≤ ε * √(#Q * #R) := by
      rw [sum_comm]
      refine (hA Q' R' (Finset.disjoint_of_subset_left hQ'
        (Finset.disjoint_of_subset_right hR' hQR))).trans ?_
      rcases hε with hε | hε
      · exact mul_le_mul_of_nonneg_left (sqrt_card_mul_le hQ' hR') hε
      · rcases hε with rfl | rfl
        · simp [Finset.subset_empty.1 hQ']
        · simp [Finset.subset_empty.1 hR']
    have := h1 _ (filter_subset (fun l => 0 ≤ ∑ k ∈ Q', A k l) R)
    have := h1 _ (filter_subset (fun l => ¬ 0 ≤ ∑ k ∈ Q', A k l) R)
    linarith
  have hsum : bilin A x y Q R = ∑ k ∈ Q, x k * ∑ l ∈ R, A k l * y l := by
    unfold bilin
    exact sum_congr rfl fun k _ => by rw [mul_sum]; exact sum_congr rfl fun l _ => by ring
  have hswap (Q' : Finset ι) :
      ∑ k ∈ Q', ∑ l ∈ R, A k l * y l = ∑ l ∈ R, y l * ∑ k ∈ Q', A k l := by
    rw [sum_comm]
    refine sum_congr rfl fun l _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun k _ => by ring
  rw [hsum]
  refine (abs_sum_mul_le Q x (fun k => ∑ l ∈ R, A k l * y l) hx).trans ?_
  have ha : 0 ≤ a ∨ Q = ∅ := by
    rcases Q.eq_empty_or_nonempty with h | ⟨k, hk⟩
    · exact Or.inr h
    · exact Or.inl ((abs_nonneg _).trans (hx k hk))
  rcases ha with ha | rfl
  · rw [hswap, hswap]
    have := inner _ (filter_subset (fun k => 0 ≤ ∑ l ∈ R, A k l * y l) Q)
    have := inner _ (filter_subset (fun k => ¬ 0 ≤ ∑ l ∈ R, A k l * y l) Q)
    nlinarith
  · simp

/-! ### One set: averaging over partitions -/

/-- The sign `±1` of a Boolean. -/
def sgn (b : Bool) : ℝ := if b then 1 else -1

theorem sum_sgn (k : ι) : ∑ σ : ι → Bool, sgn (σ k) = 0 := by
  refine sum_ninvolution (fun σ => Function.update σ k (!σ k)) (fun σ => ?_) (fun σ _ => ?_)
    (fun σ => mem_univ _) (fun σ => ?_)
  · cases h : σ k <;> simp [sgn]
  · intro h
    have := congrFun h k
    cases hk : σ k <;> simp [hk] at this
  · ext j
    by_cases hj : j = k
    · subst hj; simp
    · simp [Function.update_of_ne hj]

theorem sum_sgn_mul_sgn (k l : ι) :
    ∑ σ : ι → Bool, sgn (σ k) * sgn (σ l) = if k = l then (2 : ℝ) ^ Fintype.card ι else 0 := by
  split_ifs with hkl
  · subst hkl
    have (σ : ι → Bool) : sgn (σ k) * sgn (σ k) = 1 := by cases σ k <;> simp [sgn]
    simp only [this, sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, nsmul_eq_mul,
      mul_one]
    push_cast; ring
  · refine sum_ninvolution (fun σ => Function.update σ k (!σ k)) (fun σ => ?_) (fun σ _ => ?_)
      (fun σ => mem_univ _) (fun σ => ?_)
    · have hlk : l ≠ k := Ne.symm hkl
      simp only [Function.update_self, Function.update_of_ne hlk]
      cases h : σ k <;> cases h' : σ l <;> simp [sgn]
    · intro h
      have := congrFun h k
      cases hk : σ k <;> simp [hk] at this
    · ext j
      by_cases hj : j = k
      · subst hj; simp
      · simp [Function.update_of_ne hj]

/-- `[σ k] [¬ σ l]` in terms of the signs. -/
theorem indicator_eq (b c : Bool) :
    (if b = true ∧ c = false then (1 : ℝ) else 0) = (1 + sgn b) * (1 - sgn c) / 4 := by
  cases b <;> cases c <;> norm_num [sgn]

/-- **Averaging over partitions**: `4 ∑_{σ} ∑_{k ∈ L, σ k} ∑_{l ∈ L, ¬σ l} f k l` is
`2^{|ι|} ∑_{k ≠ l ∈ L} f k l`. -/
theorem four_mul_sum_partitions (L : Finset ι) (f : ι → ι → ℝ) :
    4 * ∑ σ : ι → Bool, ∑ k ∈ L with σ k = true, ∑ l ∈ L with σ l = false, f k l =
      (2 : ℝ) ^ Fintype.card ι * ∑ k ∈ L, ∑ l ∈ L with l ≠ k, f k l := by
  have h1 (σ : ι → Bool) : ∑ k ∈ L with σ k = true, ∑ l ∈ L with σ l = false, f k l =
      ∑ k ∈ L, ∑ l ∈ L, (1 + sgn (σ k)) * (1 - sgn (σ l)) / 4 * f k l := by
    rw [sum_filter]
    refine sum_congr rfl fun k _ => ?_
    rw [sum_filter]
    split_ifs with hk
    · refine sum_congr rfl fun l _ => ?_
      rw [← indicator_eq]
      by_cases hl : σ l = false <;> simp [hk, hl]
    · rw [sum_eq_zero]
      intro l _
      rw [← indicator_eq]
      simp [hk]
  simp_rw [h1]
  have hw (k l : ι) : 4 * ∑ σ : ι → Bool, (1 + sgn (σ k)) * (1 - sgn (σ l)) / 4 =
      if l = k then 0 else (2 : ℝ) ^ Fintype.card ι := by
    have : ∑ σ : ι → Bool, (1 + sgn (σ k)) * (1 - sgn (σ l)) / 4 =
        (∑ σ : ι → Bool, ((1 + sgn (σ k)) - sgn (σ l) - sgn (σ k) * sgn (σ l))) / 4 := by
      rw [sum_div]; exact sum_congr rfl fun σ _ => by ring
    rw [this, sum_sub_distrib, sum_sub_distrib, sum_add_distrib, sum_sgn, sum_sgn,
      sum_sgn_mul_sgn]
    simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, nsmul_eq_mul, mul_one]
    by_cases hlk : l = k
    · subst hlk; simp
    · simp only [hlk, Ne.symm hlk, ite_false]; push_cast; ring
  have hstep : 4 * ∑ σ : ι → Bool, ∑ k ∈ L, ∑ l ∈ L, (1 + sgn (σ k)) * (1 - sgn (σ l)) / 4 * f k l
      = ∑ k ∈ L, ∑ l ∈ L, (4 * ∑ σ : ι → Bool, (1 + sgn (σ k)) * (1 - sgn (σ l)) / 4) * f k l := by
    simp only [mul_sum, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun l _ => ?_
    exact sum_congr rfl fun σ _ => by ring
  rw [hstep, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_filter, mul_sum]
  refine sum_congr rfl fun l _ => ?_
  rw [hw]
  by_cases hlk : l = k
  · simp [hlk]
  · simp [hlk, mul_comm]

/-- **One set.** If `|x_k| ≤ a` on `L`, the off-diagonal part of the quadratic form on `L` is at
most `8 a² ε |L|`. -/
theorem abs_offDiag_le {A : ι → ι → ℝ} {ε : ℝ} (hA : Disc A ε) (hε : 0 ≤ ε) {x : ι → ℝ}
    {L : Finset ι} {a : ℝ} (ha : 0 ≤ a) (hx : ∀ k ∈ L, |x k| ≤ a) :
    |∑ k ∈ L, ∑ l ∈ L with l ≠ k, x k * A k l * x l| ≤ 8 * a ^ 2 * ε * #L := by
  have hN : (0 : ℝ) < 2 ^ Fintype.card ι := by positivity
  have key := four_mul_sum_partitions L (fun k l => x k * A k l * x l)
  have hσ (σ : ι → Bool) : |∑ k ∈ L with σ k = true, ∑ l ∈ L with σ l = false,
      x k * A k l * x l| ≤ 2 * a ^ 2 * ε * #L := by
    have hd : Disjoint (L.filter fun k => σ k = true) (L.filter fun l => σ l = false) :=
      disjoint_filter.2 fun k _ h1 h2 => by simp [h1] at h2
    have := abs_bilin_le_of_disjoint hA hd (a := a) (b := a)
      (fun k hk => hx k (mem_filter.1 hk).1) (fun k hk => hx k (mem_filter.1 hk).1) ha
    refine this.trans ?_
    have hc : (#(L.filter fun k => σ k = true) : ℝ) + #(L.filter fun l => σ l = false) = #L := by
      have := card_filter_add_card_filter_not (s := L) (fun k => σ k = true)
      simp only [Bool.not_eq_true] at this
      exact_mod_cast this
    have hs : √((#(L.filter fun k => σ k = true) : ℝ) * #(L.filter fun l => σ l = false)) ≤
        #L / 2 := by
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith [sq_nonneg ((#(L.filter fun k => σ k = true) : ℝ) -
        #(L.filter fun l => σ l = false))]
    calc 4 * a * a * ε * √((#(L.filter fun k => σ k = true) : ℝ) *
          #(L.filter fun l => σ l = false)) ≤ 4 * a * a * ε * (#L / 2) :=
        mul_le_mul_of_nonneg_left hs (by positivity)
      _ = 2 * a ^ 2 * ε * #L := by ring
  have hsum : |∑ σ : ι → Bool, ∑ k ∈ L with σ k = true, ∑ l ∈ L with σ l = false,
      x k * A k l * x l| ≤ 2 ^ Fintype.card ι * (2 * a ^ 2 * ε * #L) := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun σ _ => hσ σ).trans_eq ?_)
    simp
  have : 2 ^ Fintype.card ι * |∑ k ∈ L, ∑ l ∈ L with l ≠ k, x k * A k l * x l| ≤
      2 ^ Fintype.card ι * (8 * a ^ 2 * ε * #L) := by
    have h4 := congrArg abs key
    rw [abs_mul, abs_mul, abs_of_pos hN] at h4
    rw [← h4]
    norm_num
    linarith
  exact le_of_mul_le_mul_left this hN

/-! ### Dyadic levels -/

section Levels

variable (x : ι → ℝ)

/-- The dyadic level of a coordinate: `2^{lev k} ≤ |x_k| < 2^{lev k + 1}` when `x_k ≠ 0`. -/
def lev (k : ι) : ℤ := Int.log 2 |x k|

/-- The support of `x`. -/
def supp : Finset ι := univ.filter fun k => x k ≠ 0

/-- The coordinates of level `i`. -/
def levelSet (i : ℤ) : Finset ι := (supp x).filter fun k => lev x k = i

/-- The squared norm of `x` on the coordinates of level `i`. -/
def mass (i : ℤ) : ℝ := ∑ k ∈ levelSet x i, x k ^ 2

variable {x}

omit [Fintype ι] [DecidableEq ι] in
theorem two_zpow_lev_le {k : ι} (hk : x k ≠ 0) : (2 : ℝ) ^ lev x k ≤ |x k| := by
  have := Int.zpow_log_le_self (b := 2) (r := |x k|) (by norm_num) (abs_pos.2 hk)
  simpa [lev] using this

omit [Fintype ι] [DecidableEq ι] in
theorem abs_lt_two_zpow_lev (k : ι) : |x k| < (2 : ℝ) ^ (lev x k + 1) := by
  have := Int.lt_zpow_succ_log_self (b := 2) (by norm_num) |x k|
  simpa [lev] using this

omit [DecidableEq ι] in
theorem abs_le_of_mem_levelSet {i : ℤ} {k : ι} (hk : k ∈ levelSet x i) :
    |x k| ≤ (2 : ℝ) ^ (i + 1) := by
  have h := (mem_filter.1 hk).2
  rw [← h]; exact (abs_lt_two_zpow_lev k).le

omit [DecidableEq ι] in
theorem card_mul_le_mass (i : ℤ) : (#(levelSet x i) : ℝ) * ((2 : ℝ) ^ i) ^ 2 ≤ mass x i := by
  rw [mass, ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun k hk => ?_
  have hk' := mem_filter.1 hk
  have h1 : (2 : ℝ) ^ i ≤ |x k| := hk'.2 ▸ two_zpow_lev_le (mem_filter.1 hk'.1).2
  rw [← sq_abs (x k)]
  exact pow_le_pow_left₀ (by positivity) h1 2

omit [DecidableEq ι] in
theorem sum_mass (I : Finset ℤ) (hI : ∀ k ∈ supp x, lev x k ∈ I) :
    ∑ i ∈ I, mass x i = ∑ k, x k ^ 2 := by
  rw [show ∑ k, x k ^ 2 = ∑ k ∈ supp x, x k ^ 2 by
    rw [supp, sum_filter]; exact sum_congr rfl fun k _ => by split_ifs with h <;> simp_all]
  exact sum_fiberwise_of_maps_to hI _

end Levels

/-- `a b √(X Y) ≤ (a² X + b² Y) / 2` for nonnegative reals. -/
theorem mul_mul_sqrt_le {a b X Y : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    a * b * √(X * Y) ≤ (a ^ 2 * X + b ^ 2 * Y) / 2 := by
  rw [Real.sqrt_mul hX]
  have h1 := Real.sq_sqrt hX
  have h2 := Real.sq_sqrt hY
  have := Real.sqrt_nonneg X
  have := Real.sqrt_nonneg Y
  nlinarith [sq_nonneg (a * √X - b * √Y)]

/-! ### The main estimate -/

section Main

variable {A : ι → ι → ℝ} {K β ε : ℝ}

omit [DecidableEq ι] in
/-- **Far pairs.** If `|x_l| ≤ c |x_k|` whenever `P k l`, the part of the quadratic form on the
pairs with `P` is at most `K c ‖x‖²`. -/
theorem abs_far_le (hrow : ∀ k, ∑ l, |A k l| ≤ K) (x : ι → ℝ) (P : ι → ι → Prop)
    [DecidableRel P] {c : ℝ} (hc : 0 ≤ c) (hP : ∀ k l, P k l → |x l| ≤ c * |x k|) :
    |∑ k, ∑ l, if P k l then x k * A k l * x l else 0| ≤ K * c * ∑ k, x k ^ 2 := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun k _ => (abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ l, |if P k l then x k * A k l * x l else 0| ≤ ∑ l, |A k l| * (c * x k ^ 2) := by
        refine sum_le_sum fun l _ => ?_
        split_ifs with h
        · rw [abs_mul, abs_mul]
          have := hP k l h
          have h0 := abs_nonneg (x k)
          calc |x k| * |A k l| * |x l| ≤ |x k| * |A k l| * (c * |x k|) :=
                mul_le_mul_of_nonneg_left this (by positivity)
            _ = |A k l| * (c * x k ^ 2) := by rw [← sq_abs (x k)]; ring
        · simp only [abs_zero]; positivity
    _ = (∑ l, |A k l|) * (c * x k ^ 2) := by rw [sum_mul]
    _ ≤ K * (c * x k ^ 2) := mul_le_mul_of_nonneg_right (hrow k) (by positivity)
    _ = K * c * x k ^ 2 := by ring

/-- The bilinear form on one level with itself. -/
theorem abs_bilin_self_le (hdiag : ∀ k, |A k k| ≤ β) (hA : Disc A ε) (hε : 0 ≤ ε) (x : ι → ℝ)
    (i : ℤ) : |bilin A x x (levelSet x i) (levelSet x i)| ≤ (β + 32 * ε) * mass x i := by
  set L := levelSet x i
  have hsplit : bilin A x x L L = ∑ k ∈ L, A k k * x k ^ 2 +
      ∑ k ∈ L, ∑ l ∈ L with l ≠ k, x k * A k l * x l := by
    rw [bilin, ← sum_add_distrib]
    refine sum_congr rfl fun k hk => ?_
    rw [← sum_filter_add_sum_filter_not L (fun l => l = k)]
    congr 1
    rw [filter_eq' L k]; simp only [hk, ite_true, sum_singleton]; ring
  have hd : |∑ k ∈ L, A k k * x k ^ 2| ≤ β * mass x i := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [mass, mul_sum]
    refine sum_le_sum fun k _ => ?_
    rw [abs_mul, abs_of_nonneg (sq_nonneg (x k))]
    exact mul_le_mul_of_nonneg_right (hdiag k) (sq_nonneg _)
  have ho := abs_offDiag_le hA hε (L := L) (a := (2 : ℝ) ^ (i + 1)) (by positivity)
    (fun k hk => abs_le_of_mem_levelSet hk)
  have hm := card_mul_le_mass (x := x) i
  have h4 : ((2 : ℝ) ^ (i + 1)) ^ 2 = 4 * ((2 : ℝ) ^ i) ^ 2 := by
    rw [zpow_add_one₀ (by norm_num)]; ring
  rw [hsplit]
  refine (abs_add_le _ _).trans ?_
  rw [h4] at ho
  nlinarith

/-- The bilinear form on two different levels. -/
theorem abs_bilin_ne_le (hA : Disc A ε) (hε : 0 ≤ ε) (x : ι → ℝ) {i j : ℤ} (hij : i ≠ j) :
    |bilin A x x (levelSet x i) (levelSet x j)| ≤ 8 * ε * (mass x i + mass x j) := by
  have hd : Disjoint (levelSet x i) (levelSet x j) := by
    rw [disjoint_left]
    intro k hki hkj
    exact hij ((mem_filter.1 hki).2.symm.trans (mem_filter.1 hkj).2)
  have h := abs_bilin_le_of_disjoint hA hd (a := (2 : ℝ) ^ (i + 1)) (b := (2 : ℝ) ^ (j + 1))
    (fun k hk => abs_le_of_mem_levelSet hk) (fun k hk => abs_le_of_mem_levelSet hk)
    (by positivity)
  have hg := mul_mul_sqrt_le (a := (2 : ℝ) ^ (i + 1)) (b := (2 : ℝ) ^ (j + 1))
    (X := #(levelSet x i)) (Y := #(levelSet x j)) (by positivity) (by positivity)
  have hmi := card_mul_le_mass (x := x) i
  have hmj := card_mul_le_mass (x := x) j
  have h4i : ((2 : ℝ) ^ (i + 1)) ^ 2 = 4 * ((2 : ℝ) ^ i) ^ 2 := by
    rw [zpow_add_one₀ (by norm_num)]; ring
  have h4j : ((2 : ℝ) ^ (j + 1)) ^ 2 = 4 * ((2 : ℝ) ^ j) ^ 2 := by
    rw [zpow_add_one₀ (by norm_num)]; ring
  rw [h4i, h4j] at hg
  calc |bilin A x x (levelSet x i) (levelSet x j)|
      ≤ 4 * (2 : ℝ) ^ (i + 1) * (2 : ℝ) ^ (j + 1) * ε *
          √(#(levelSet x i) * #(levelSet x j)) := h
    _ = 4 * ε * ((2 : ℝ) ^ (i + 1) * (2 : ℝ) ^ (j + 1) *
          √(#(levelSet x i) * #(levelSet x j))) := by ring
    _ ≤ 4 * ε * ((4 * ((2 : ℝ) ^ i) ^ 2 * #(levelSet x i) +
          4 * ((2 : ℝ) ^ j) ^ 2 * #(levelSet x j)) / 2) :=
        mul_le_mul_of_nonneg_left hg (by positivity)
    _ ≤ 8 * ε * (mass x i + mass x j) := by nlinarith

omit [DecidableEq ι] in
theorem mass_nonneg (x : ι → ℝ) (i : ℤ) : 0 ≤ mass x i :=
  sum_nonneg fun _ _ => sq_nonneg _

/-- At most `2t` integers `j ≠ i` satisfy `|i − j| ≤ t`. -/
theorem card_near_le (I : Finset ℤ) (i : ℤ) (t : ℕ) :
    #(I.filter fun j => j ≠ i ∧ i - j ≤ t ∧ j - i ≤ t) ≤ 2 * t := by
  calc #(I.filter fun j => j ≠ i ∧ i - j ≤ t ∧ j - i ≤ t)
      ≤ #((Icc (i - t) (i + t)).erase i) := by
        refine card_le_card fun j hj => ?_
        obtain ⟨-, hji, h1, h2⟩ := mem_filter.1 hj
        exact mem_erase.2 ⟨hji, mem_Icc.2 ⟨by omega, by omega⟩⟩
    _ = 2 * t := by
        rw [card_erase_of_mem (mem_Icc.2 ⟨by omega, by omega⟩), Int.card_Icc]
        omega

/-- **Bilu–Linial, Lemma 3.3, with a free parameter `t`.** Let `A` be a real symmetric matrix
whose rows have `ℓ₁`-norm at most `K`, whose diagonal entries have absolute value at most `β`, and
with `|∑_{k ∈ U, l ∈ V} A_{kl}| ≤ ε √(|U| |V|)` for disjoint `U`, `V`. Then for every `x` and
every `t : ℕ`, `|xᵀ A x| ≤ (β + 32 ε (t + 1) + 2 K / 2ᵗ) ‖x‖²`. -/
theorem abs_quadForm_le (hsymm : ∀ k l, A k l = A l k) (hrow : ∀ k, ∑ l, |A k l| ≤ K)
    (hdiag : ∀ k, |A k k| ≤ β) (hA : Disc A ε) (hε : 0 ≤ ε) (x : ι → ℝ) (t : ℕ) :
    |∑ k, ∑ l, x k * A k l * x l| ≤ (β + 32 * ε * (t + 1) + 2 * K / 2 ^ t) * ∑ k, x k ^ 2 := by
  classical
  set S := supp x
  set I := S.image (lev x)
  have hI : ∀ k ∈ S, lev x k ∈ I := fun k hk => mem_image_of_mem _ hk
  set c : ℤ → ℤ → Prop := fun i j => i - j ≤ t ∧ j - i ≤ t with hc
  let near : ι → ι → Prop := fun k l => x k ≠ 0 ∧ x l ≠ 0 ∧ c (lev x k) (lev x l)
  let far₁ : ι → ι → Prop := fun k l => x k ≠ 0 ∧ x l ≠ 0 ∧ lev x l + t < lev x k
  let far₂ : ι → ι → Prop := fun k l => x k ≠ 0 ∧ x l ≠ 0 ∧ lev x k + t < lev x l
  set q : ι → ι → ℝ := fun k l => x k * A k l * x l with hq
  have hsplit : ∑ k, ∑ l, q k l = (∑ k, ∑ l, if near k l then q k l else 0) +
      (∑ k, ∑ l, if far₁ k l then q k l else 0) + (∑ k, ∑ l, if far₂ k l then q k l else 0) := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun l _ => ?_
    by_cases hk : x k = 0
    · simp [near, far₁, far₂, hk, hq]
    by_cases hl : x l = 0
    · simp [near, far₁, far₂, hl, hq]
    simp only [near, far₁, far₂, hc, ne_eq, hk, hl, not_false_eq_true, true_and]
    split_ifs <;> first | ring1 | (exfalso; omega)
  -- the far pairs
  have hcoef : (0 : ℝ) ≤ ((2 : ℝ) ^ t)⁻¹ := by positivity
  have hfar (k l : ι) (hk : x k ≠ 0) (hkl : lev x l + t < lev x k) :
      |x l| ≤ ((2 : ℝ) ^ t)⁻¹ * |x k| := by
    calc |x l| ≤ (2 : ℝ) ^ (lev x l + 1) := (abs_lt_two_zpow_lev l).le
      _ ≤ (2 : ℝ) ^ (lev x k - t) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      _ = ((2 : ℝ) ^ t)⁻¹ * (2 : ℝ) ^ lev x k := by
          rw [zpow_sub₀ (by norm_num), zpow_natCast, div_eq_mul_inv, mul_comm]
      _ ≤ ((2 : ℝ) ^ t)⁻¹ * |x k| := mul_le_mul_of_nonneg_left (two_zpow_lev_le hk) hcoef
  have hF₁ : |∑ k, ∑ l, if far₁ k l then q k l else 0| ≤ K * ((2 : ℝ) ^ t)⁻¹ * ∑ k, x k ^ 2 :=
    abs_far_le hrow x far₁ hcoef fun k l h => hfar k l h.1 h.2.2
  have hF₂' := abs_far_le hrow x (fun l k => far₂ k l) hcoef fun l k h => hfar l k h.2.1 h.2.2
  have hF₂eq : ∑ k, ∑ l, (if far₂ k l then q k l else 0) =
      ∑ l, ∑ k, if far₂ k l then x l * A l k * x k else 0 := by
    rw [sum_comm]
    refine sum_congr rfl fun l _ => sum_congr rfl fun k _ => ?_
    split_ifs
    · simp only [hq]; rw [hsymm k l]; ring
    · rfl
  -- the near pairs, grouped by levels
  have hN : (∑ k, ∑ l, if near k l then q k l else 0) =
      ∑ i ∈ I, ∑ j ∈ I, if c i j then bilin A x x (levelSet x i) (levelSet x j) else 0 := by
    have h1 : (∑ k, ∑ l, if near k l then q k l else 0) =
        ∑ k ∈ S, ∑ l ∈ S, if c (lev x k) (lev x l) then q k l else 0 := by
      simp only [S, supp, sum_filter]
      refine sum_congr rfl fun k _ => ?_
      by_cases hk : x k = 0
      · simp [near, hk]
      · simp only [hk, ne_eq, not_false_eq_true, ite_true]
        refine sum_congr rfl fun l _ => ?_
        by_cases hl : x l = 0
        · simp [near, hl]
        · simp [near, hk, hl]
    rw [h1, ← sum_fiberwise_of_maps_to hI]
    refine sum_congr rfl fun i _ => ?_
    have h2 : ∀ k ∈ S.filter (fun k => lev x k = i),
        (∑ l ∈ S, if c (lev x k) (lev x l) then q k l else 0) =
          ∑ j ∈ I, ∑ l ∈ S.filter (fun l => lev x l = j), if c i j then q k l else 0 := by
      intro k hk
      rw [← sum_fiberwise_of_maps_to hI]
      refine sum_congr rfl fun j _ => sum_congr rfl fun l hl => ?_
      rw [(mem_filter.1 hk).2, (mem_filter.1 hl).2]
    rw [sum_congr rfl h2, sum_comm]
    refine sum_congr rfl fun j _ => ?_
    by_cases hij : c i j
    · simp only [hij, ite_true, bilin, levelSet, S, hq]
    · simp [hij]
  -- bound on the near pairs
  have hNb : |∑ i ∈ I, ∑ j ∈ I, if c i j then bilin A x x (levelSet x i) (levelSet x j) else 0|
      ≤ (β + 32 * ε + 32 * ε * t) * ∑ i ∈ I, mass x i := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have hrow_i (i : ℤ) (hi : i ∈ I) :
        |∑ j ∈ I, if c i j then bilin A x x (levelSet x i) (levelSet x j) else 0| ≤
          (β + 32 * ε) * mass x i +
            ∑ j ∈ I.filter (fun j => j ≠ i ∧ c i j), 8 * ε * (mass x i + mass x j) := by
      rw [← add_sum_erase I _ hi]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · simp only [hc, sub_self, Nat.cast_nonneg, and_self, ite_true]
        exact abs_bilin_self_le hdiag hA hε x i
      · refine (abs_sum_le_sum_abs _ _).trans ?_
        rw [sum_filter]
        refine (sum_le_sum_of_subset_of_nonneg (erase_subset i I) fun j _ _ => ?_).trans' ?_
        · split_ifs
          · exact mul_nonneg (by positivity) (add_nonneg (mass_nonneg _ _) (mass_nonneg _ _))
          · exact le_rfl
        · refine sum_le_sum fun j hj => ?_
          have hji := ne_of_mem_erase hj
          by_cases hij : c i j
          · simp only [hij, ite_true, ne_eq, hji, not_false_eq_true, and_self]
            exact abs_bilin_ne_le hA hε x (Ne.symm hji)
          · simp [hij]
    refine (sum_le_sum hrow_i).trans ?_
    rw [sum_add_distrib, ← mul_sum]
    have hcomm : ∑ i ∈ I, ∑ j ∈ I.filter (fun j => j ≠ i ∧ c i j), mass x j =
        ∑ i ∈ I, ∑ j ∈ I.filter (fun j => j ≠ i ∧ c i j), mass x i := by
      simp only [sum_filter]
      rw [sum_comm]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      have hiff : (j ≠ i ∧ c j i) ↔ (i ≠ j ∧ c i j) :=
        ⟨fun h => ⟨Ne.symm h.1, h.2.2, h.2.1⟩, fun h => ⟨Ne.symm h.1, h.2.2, h.2.1⟩⟩
      split_ifs with h₁ h₂ h₂ <;> first | rfl | (exfalso; tauto)
    have hcount : ∑ i ∈ I, ∑ j ∈ I.filter (fun j => j ≠ i ∧ c i j), mass x i ≤
        ∑ i ∈ I, 2 * t * mass x i := by
      refine sum_le_sum fun i _ => ?_
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_near_le I i t) (mass_nonneg x i)
    have hexp : ∑ i ∈ I, ∑ j ∈ I.filter (fun j => j ≠ i ∧ c i j), 8 * ε * (mass x i + mass x j)
        = 8 * ε * (2 * ∑ i ∈ I, ∑ j ∈ I.filter (fun j => j ≠ i ∧ c i j), mass x i) := by
      simp only [← mul_sum, sum_add_distrib]
      rw [hcomm]; ring
    rw [hexp]
    have hm : 0 ≤ ∑ i ∈ I, mass x i := sum_nonneg fun i _ => mass_nonneg x i
    rw [← mul_sum] at hcount
    nlinarith
  -- assembly
  have hmass := sum_mass (x := x) I hI
  have hx2 : 0 ≤ ∑ k, x k ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  change |∑ k, ∑ l, q k l| ≤ _
  rw [hsplit, hN]
  rw [hF₂eq] at *
  rw [hmass] at hNb
  calc _ ≤ |∑ i ∈ I, ∑ j ∈ I, if c i j then bilin A x x (levelSet x i) (levelSet x j) else 0| +
        |∑ k, ∑ l, if far₁ k l then q k l else 0| +
        |∑ l, ∑ k, if far₂ k l then x l * A l k * x k else 0| :=
        (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
    _ ≤ (β + 32 * ε + 32 * ε * t) * ∑ k, x k ^ 2 + K * ((2 : ℝ) ^ t)⁻¹ * ∑ k, x k ^ 2 +
        K * ((2 : ℝ) ^ t)⁻¹ * ∑ k, x k ^ 2 := add_le_add (add_le_add hNb hF₁) hF₂'
    _ = _ := by rw [div_eq_mul_inv]; ring

/-- **Bilu–Linial, Lemma 3.3, with `t = ⌈log₂(K/ε)⌉`.** For `0 < ε ≤ K`,
`|xᵀ A x| ≤ (β + ε (66 + 32 log₂(K/ε))) ‖x‖²`. -/
theorem abs_quadForm_le_log (hsymm : ∀ k l, A k l = A l k) (hrow : ∀ k, ∑ l, |A k l| ≤ K)
    (hdiag : ∀ k, |A k k| ≤ β) (hA : Disc A ε) (hε : 0 < ε) (hεK : ε ≤ K) (x : ι → ℝ) :
    |∑ k, ∑ l, x k * A k l * x l| ≤
      (β + ε * (66 + 32 * Real.logb 2 (K / ε))) * ∑ k, x k ^ 2 := by
  set L := Real.logb 2 (K / ε)
  set t := ⌈L⌉₊
  have hK : 0 < K := hε.trans_le hεK
  have hL : 0 ≤ L := Real.logb_nonneg (by norm_num) ((one_le_div hε).2 hεK)
  have ht1 : (t : ℝ) < L + 1 := Nat.ceil_lt_add_one hL
  have ht2 : K / ε ≤ (2 : ℝ) ^ t := by
    calc K / ε = (2 : ℝ) ^ L := (Real.rpow_logb (by norm_num) (by norm_num) (by positivity)).symm
      _ ≤ (2 : ℝ) ^ (t : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil L)
      _ = (2 : ℝ) ^ t := Real.rpow_natCast 2 t
  have h2t : 2 * K / 2 ^ t ≤ 2 * ε := by
    rw [div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ hε] at ht2
    nlinarith
  have hx2 : 0 ≤ ∑ k, x k ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  refine (abs_quadForm_le hsymm hrow hdiag hA hε.le x t).trans
    (mul_le_mul_of_nonneg_right ?_ hx2)
  nlinarith

/-- A bound on the quadratic form of a symmetric matrix bounds its eigenvalues. -/
theorem abs_eigenvalues_le_of_quadForm {M : Matrix ι ι ℝ} (hM : M.IsHermitian) {C : ℝ}
    (h : ∀ x : ι → ℝ, |∑ k, ∑ l, x k * M k l * x l| ≤ C * ∑ k, x k ^ 2) (j : ι) :
    |hM.eigenvalues j| ≤ C := by
  set v : ι → ℝ := ⇑(hM.eigenvectorBasis j)
  have hv : Matrix.mulVec M v = hM.eigenvalues j • v := hM.mulVec_eigenvectorBasis j
  have hq : ∑ k, ∑ l, v k * M k l * v l = hM.eigenvalues j * ∑ k, v k ^ 2 := by
    rw [mul_sum]
    refine sum_congr rfl fun k _ => ?_
    have hk := congrFun hv k
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hk
    rw [show ∑ l, v k * M k l * v l = v k * ∑ l, M k l * v l by
      rw [mul_sum]; exact sum_congr rfl fun l _ => by ring, hk]
    ring
  have hone : ∑ k, v k ^ 2 = 1 := by
    have h1 : ‖hM.eigenvectorBasis j‖ = 1 := hM.eigenvectorBasis.orthonormal.1 j
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one] at h1
    rw [← h1]
    exact sum_congr rfl fun k _ => by rw [Real.norm_eq_abs, sq_abs]
  have := h v
  rwa [hq, hone, mul_one, mul_one] at this

/-- **Discrepancy bounds the spectral radius** (Bilu–Linial, Lemma 3.3), with an explicit
absolute constant. Let `M` be a real symmetric matrix whose rows have `ℓ₁`-norm at most `K`,
whose diagonal entries have absolute value at most `β`, and such that
`|uᵀ M v| ≤ ε ‖u‖ ‖v‖` for the indicator vectors `u`, `v` of any two disjoint sets, with
`0 < ε ≤ K`. Then every eigenvalue of `M` has absolute value at most
`β + ε (66 + 32 log₂(K/ε))`. -/
theorem abs_eigenvalues_le {M : Matrix ι ι ℝ} (hM : M.IsHermitian) {K β ε : ℝ}
    (hrow : ∀ k, ∑ l, |M k l| ≤ K) (hdiag : ∀ k, |M k k| ≤ β) (hdisc : Disc (fun k l => M k l) ε)
    (hε : 0 < ε) (hεK : ε ≤ K) (j : ι) :
    |hM.eigenvalues j| ≤ β + ε * (66 + 32 * Real.logb 2 (K / ε)) :=
  abs_eigenvalues_le_of_quadForm hM (abs_quadForm_le_log (A := fun k l => M k l)
    (fun k l => by simpa using hM.apply l k) hrow hdiag hdisc hε hεK) j

end Main

end TopComb.BiluLinial

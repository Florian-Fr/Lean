module

public import TopComb.Discrepancy.PartialColoring
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Partial colorings by chaining

`TopComb.Discrepancy.exists_partialColoring_of_packing`: let the rows `v i` on `m` points have
entries at most `2` in absolute value, and let every `τ`-separated set of rows, `τ ≥ b`, have at
most `A₀ (1 + (m / τ²) ^ k max(1, m ^ (1 - 1/k) / τ²) ^ E)` elements. Then there is a partial
coloring with at least `m / 8` nonzero values and all signed row sums
`O(ρ + b √(1 + log (1 + |L|)))`, where `ρ = m ^ (1/2 - 1/(2k))` and `L` is the set of rows.

The proof takes maximal separated sets at the scales `√m / 4 ^ j ≥ b` and writes every row as a
sum of differences of successive approximations. With `w = √(τ / ρ)`, a difference at the scale
`τ` gets the threshold `M / w ^ 3` for `w ≥ 1` and `M / w` for `w ≤ 1`. Then the costs and the
errors at the scale `τ` are at most constants times `min w w⁻¹`, relative to `m / M` and `M ρ`,
and these numbers have a bounded sum over the scales. This sum
replaces the entropy integral of Appendix C.

Source: M. Kim, A. Lopez, J. Seo, P. Soberón, *Topological Tverberg theorems with tolerance*,
arXiv:2612.30206, Appendix C.
-/

@[expose] public section

open Finset Real

namespace TopComb.Discrepancy

variable {S L : Type*}

/-! ### Inequalities for the thresholds -/

private theorem rowCost_le {l : ℝ} (hl : 0 < l) {n : ℕ} (hn : n ≠ 0) :
    rowCost l ≤ n.factorial / l ^ n := by
  unfold rowCost
  split_ifs with h
  · have h1 : exp (-l ^ 2) ≤ exp (-l) := exp_le_exp.2 (by nlinarith)
    have h2 := pow_div_factorial_le_exp l hl.le n
    refine h1.trans ?_
    rw [exp_neg, ← inv_div]
    exact inv_anti₀ (by positivity) h2
  · have h1 := log_le_sub_one_of_pos (one_div_pos.2 hl)
    have h2 : l ^ n ≤ l := pow_le_of_le_one hl.le (not_le.1 h).le hn
    have h3 : (1 : ℝ) ≤ n.factorial := by exact_mod_cast n.factorial_pos
    calc _ ≤ 1 / l := by linarith
      _ ≤ n.factorial / l ^ n := by gcongr

/-- The geometric sum over the scales, in both directions from `1`. -/
private theorem sum_min_le (J : ℕ) : ∀ {w : ℝ}, 0 < w →
    ∑ j ∈ range J, min (w / 2 ^ j) (w / 2 ^ j)⁻¹ ≤ if w ≤ 1 then 2 * w else 4 - 2 / w := by
  induction J with
  | zero =>
    intro w hw
    rw [sum_range_zero]
    split_ifs with h
    · positivity
    · have : 2 / w ≤ 2 := by rw [div_le_iff₀ hw]; linarith
      linarith
  | succ J ih =>
    intro w hw
    rw [sum_range_succ']
    have h1 : ∀ j, w / 2 ^ (j + 1) = w / 2 / 2 ^ j := fun j => by rw [pow_succ']; field_simp
    simp_rw [h1]
    have h2 := ih (half_pos hw)
    rw [pow_zero, div_one]
    refine (add_le_add_left h2 _).trans ?_
    by_cases h : w ≤ 1
    · rw [ite_eq_left h, ite_eq_left (by linarith)]
      have := min_le_left w w⁻¹
      linarith
    · rw [ite_eq_right h]
      have h0 := min_le_right w w⁻¹
      have h3 : w * w⁻¹ = 1 := mul_inv_cancel₀ hw.ne'
      have h5 : 0 < w⁻¹ := inv_pos.2 hw
      rw [div_eq_mul_inv 2 w]
      split_ifs with h4
      · have h6 : w + 3 * w⁻¹ ≤ 4 := by
          have : (w - 1) * (w - 3) ≤ 0 := by nlinarith
          have := mul_nonpos_of_nonneg_of_nonpos h5.le this
          nlinarith
        linarith
      · have h7 : 2 / (w / 2) = 4 * w⁻¹ := by field_simp; norm_num
        rw [h7]
        linarith

/-- The threshold at the scale `ρ * w ^ 2`. -/
private noncomputable def thr (M w : ℝ) : ℝ := if 1 ≤ w then M / w ^ 3 else M / w

private theorem thr_pos {M w : ℝ} (hM : 0 < M) (hw : 0 < w) : 0 < thr M w := by
  unfold thr; split_ifs <;> positivity

private theorem thr_mul_sq_le {M w : ℝ} (hM : 0 < M) (hw : 0 < w) :
    thr M w * w ^ 2 ≤ M * min w w⁻¹ := by
  unfold thr
  split_ifs with h
  · rw [min_eq_right ((inv_le_one_of_one_le₀ h).trans h)]
    exact le_of_eq (by field_simp)
  · have h1 := not_le.1 h
    rw [min_eq_left (h1.le.trans ((one_le_inv₀ hw).2 h1.le))]
    exact le_of_eq (by field_simp)

private theorem mul_rowCost_thr_le {k : ℕ} (hk : 1 ≤ k) (E : ℕ) {M w : ℝ} (hM : 1 ≤ M)
    (hw : 0 < w) : w⁻¹ ^ (4 * k) * max 1 (w⁻¹ ^ 4) ^ E * rowCost (thr M w) ≤
      (4 * (k + E) + 1).factorial / M * min w w⁻¹ := by
  have hM0 : 0 < M := by linarith
  set n := 4 * (k + E) + 1 with hn
  have hf : (1 : ℝ) ≤ n.factorial := by exact_mod_cast n.factorial_pos
  set z := w⁻¹ with hz
  have hz0 : 0 < z := inv_pos.2 hw
  have hwz : w = z⁻¹ := (inv_inv w).symm
  by_cases h : 1 ≤ w
  · have hz1 : z ≤ 1 := inv_le_one_of_one_le₀ h
    rw [max_eq_left (pow_le_one₀ hz0.le hz1), one_pow, mul_one, min_eq_right (hz1.trans h)]
    have h1 := rowCost_le (thr_pos hM0 hw) one_ne_zero
    have h2 : thr M w = M * z ^ 3 := by rw [thr, ite_eq_left h, hwz]; field_simp
    rw [h2] at h1 ⊢
    have h3 : z ^ (4 * k) ≤ z ^ 4 := pow_le_pow_of_le_one hz0.le hz1 (by omega)
    calc _ ≤ z ^ 4 * ((Nat.factorial 1 : ℕ) / (M * z ^ 3) ^ 1) :=
          mul_le_mul h3 h1 (rowCost_pos (by positivity)).le (by positivity)
      _ = 1 / M * z := by simp only [Nat.factorial_one, Nat.cast_one, pow_one]; field_simp
      _ ≤ _ := by gcongr
  · have h' := (not_le.1 h).le
    have hz1 : 1 ≤ z := (one_le_inv₀ hw).2 h'
    rw [max_eq_right (one_le_pow₀ hz1), min_eq_left (h'.trans hz1)]
    have h1 := rowCost_le (thr_pos hM0 hw) (n := n) (by omega)
    have h2 : thr M w = M * z := by rw [thr, ite_eq_right h, hwz]; field_simp
    rw [h2] at h1 ⊢
    have h4 : z ^ n = z ^ (4 * k) * (z ^ 4) ^ E * z := by rw [hn]; ring
    calc _ ≤ z ^ (4 * k) * (z ^ 4) ^ E * (n.factorial / (M * z) ^ n) := by gcongr
      _ = n.factorial / M ^ n * z⁻¹ := by rw [mul_pow, h4]; field_simp
      _ ≤ n.factorial / M * z⁻¹ := by
          gcongr
          exact le_self_pow₀ hM (by omega)
      _ = _ := by rw [← hwz]

/-! ### The scale `ρ` -/

private theorem scale_sq {k : ℕ} {m : ℝ} (hm : 0 < m) :
    (m ^ (1 / 2 - 1 / (2 * k) : ℝ)) ^ 2 = m ^ (1 - 1 / (k : ℝ)) := by
  rw [← rpow_natCast, ← rpow_mul hm.le]
  congr 1
  push_cast
  ring

private theorem div_sq_pow_eq {k : ℕ} (hk : 1 ≤ k) {m τ : ℝ} (hm : 0 < m) (hτ : 0 < τ) :
    (m / τ ^ 2) ^ k = m * (m ^ (1 / 2 - 1 / (2 * k) : ℝ) / τ) ^ (2 * k) := by
  have hk' : (k : ℝ) ≠ 0 := by positivity
  have h1 : (m ^ (1 / 2 - 1 / (2 * k) : ℝ)) ^ (2 * k) = m ^ k / m := by
    rw [pow_mul, scale_sq hm, ← rpow_natCast, ← rpow_mul hm.le, sub_mul, one_mul,
      one_div_mul_cancel hk', rpow_sub hm, rpow_natCast, rpow_one]
  rw [div_pow, div_pow, h1, ← pow_mul]
  field_simp

/-- The packing bound in terms of `w = √(τ / ρ)`. -/
private theorem packing_le {k : ℕ} (hk : 1 ≤ k) (E : ℕ) {A A' m ρ w : ℝ} (hA : A ≤ A')
    (hA' : 0 ≤ A') (hm : 0 < m) (hρ : ρ = m ^ (1 / 2 - 1 / (2 * k) : ℝ)) (hw : 0 < w)
    (hτ : (ρ * w ^ 2) ^ 2 ≤ m) :
    A * (1 + (m / (ρ * w ^ 2) ^ 2) ^ k *
        max 1 (m ^ (1 - 1 / (k : ℝ)) / (ρ * w ^ 2) ^ 2) ^ E) ≤
      2 * A' * m * (w⁻¹ ^ (4 * k) * max 1 (w⁻¹ ^ 4) ^ E) := by
  have hρ0 : 0 < ρ := by rw [hρ]; positivity
  have hτ0 : 0 < ρ * w ^ 2 := by positivity
  have h1 : m ^ (1 - 1 / (k : ℝ)) / (ρ * w ^ 2) ^ 2 = w⁻¹ ^ 4 := by
    rw [← scale_sq hm, ← hρ]; field_simp
  have h2 : (m / (ρ * w ^ 2) ^ 2) ^ k = m * w⁻¹ ^ (4 * k) := by
    rw [div_sq_pow_eq hk hm hτ0, ← hρ, show ρ / (ρ * w ^ 2) = w⁻¹ ^ 2 by field_simp, ← pow_mul]
    ring_nf
  have h3 : 1 ≤ m * w⁻¹ ^ (4 * k) := by
    rw [← h2]
    exact one_le_pow₀ ((one_le_div (by positivity)).2 hτ)
  rw [h1, h2]
  have h4 : (1 : ℝ) ≤ max 1 (w⁻¹ ^ 4) ^ E := one_le_pow₀ (le_max_left _ _)
  set y := m * w⁻¹ ^ (4 * k) with hy
  set t := max 1 (w⁻¹ ^ 4) ^ E with ht
  have h5 : 1 ≤ y * t := one_le_mul_of_one_le_of_one_le h3 h4
  calc A * (1 + y * t) ≤ A' * (1 + y * t) := by gcongr
    _ ≤ A' * (2 * (y * t)) := by gcongr; linarith
    _ = _ := by rw [hy]; ring

/-! ### Separated sets -/

private theorem exists_maximal_separated [Fintype S] [Fintype L] (v : L → S → ℝ) (τ : ℝ) :
    ∃ P : Finset L, (∀ i ∈ P, ∀ j ∈ P, i ≠ j → τ ^ 2 ≤ ∑ s, (v i s - v j s) ^ 2) ∧
      (0 < τ → ∀ i, ∃ p ∈ P, ∑ s, (v i s - v p s) ^ 2 ≤ τ ^ 2) := by
  classical
  let F : Finset (Finset L) :=
    {P | ∀ i ∈ P, ∀ j ∈ P, i ≠ j → τ ^ 2 ≤ ∑ s, (v i s - v j s) ^ 2}
  obtain ⟨P, hP, hmax⟩ := exists_max_image F card ⟨∅, by simp [F]⟩
  have hP' := (mem_filter.1 hP).2
  refine ⟨P, hP', fun hτ i => ?_⟩
  by_contra! hcon
  have hi : i ∉ P := fun hi => by
    have := hcon i hi
    simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      sum_const_zero] at this
    exact absurd this (not_lt.2 (sq_nonneg τ))
  have h1 : insert i P ∈ F := by
    refine mem_filter.2 ⟨mem_univ _, fun a ha a' ha' hne => ?_⟩
    rcases mem_insert.1 ha with rfl | h1 <;> rcases mem_insert.1 ha' with rfl | h2
    · exact absurd rfl hne
    · exact (hcon a' h2).le
    · have := (hcon a h1).le
      simp_rw [← neg_sub (v a' _) (v a _), neg_sq] at this ⊢
      simpa using this
    · exact hP' a h1 a' h2 hne
  have h2 := hmax _ h1
  rw [card_insert_of_notMem hi] at h2
  omega

/-! ### Chaining -/

/-- **Partial coloring by chaining.** Rows `v i` with entries at most `2` in absolute value, whose
`τ`-separated subsets satisfy a polynomial bound for `τ ≥ b`, have a partial coloring with at least
`m / 8` nonzero values and signed sums `O(m ^ (1/2 - 1/(2k)) + b √(1 + log (1 + |L|)))`. -/
theorem exists_partialColoring_of_packing (k E : ℕ) (hk : 1 ≤ k) (A₀ : ℝ) : ∃ C : ℝ, 0 < C ∧
    ∀ (S L : Type*) [Fintype S] [Fintype L] (v : L → S → ℝ) (b : ℝ),
      0 < b → 0 < Fintype.card S → (∀ i s, |v i s| ≤ 2) →
      (∀ (P : Finset L) (τ : ℝ), b ≤ τ →
        (∀ i ∈ P, ∀ j ∈ P, i ≠ j → τ ^ 2 ≤ ∑ s, (v i s - v j s) ^ 2) →
        (#P : ℝ) ≤ A₀ * (1 + (Fintype.card S / τ ^ 2) ^ k *
          max 1 ((Fintype.card S : ℝ) ^ (1 - 1 / (k : ℝ)) / τ ^ 2) ^ E)) →
      ∃ x : S → ℤ, (∀ s, x s = -1 ∨ x s = 0 ∨ x s = 1) ∧
        Fintype.card S ≤ 8 * #{s | x s ≠ 0} ∧
        ∀ i, |∑ s, x s * v i s| ≤ C * ((Fintype.card S : ℝ) ^ (1 / 2 - 1 / (2 * k) : ℝ) +
          b * √(1 + log (1 + Fintype.card L))) := by
  set A := max A₀ 0 with hA
  have hA0 : 0 ≤ A := le_max_right _ _
  set f : ℝ := ((Nat.factorial (4 * (k + E) + 1) : ℕ) : ℝ) with hf
  have hf0 : 0 < f := by positivity
  set M : ℝ := 1 + 1600 * A * f with hM
  have hM1 : 1 ≤ M := by have : 0 ≤ 1600 * A * f := by positivity
                         linarith
  have hM0 : 0 < M := by linarith
  set K : ℝ := √(1 + log 200) with hK
  have hlog : 0 ≤ log 200 := log_nonneg (by norm_num)
  have hK1 : 1 ≤ K := by rw [hK]; exact one_le_sqrt.2 (by linarith)
  have hK2 : K ^ 2 = 1 + log 200 := sq_sqrt (by linarith)
  refine ⟨64 + 32 * M + 8 * K, by positivity, fun S L _ _ v b hb hS hv hpack => ?_⟩
  classical
  set m : ℝ := (Fintype.card S : ℝ) with hm
  have hm1 : (1 : ℝ) ≤ m := by rw [hm]; exact_mod_cast hS
  have hm0 : 0 < m := by linarith
  have hkexp : (0 : ℝ) ≤ 1 / 2 - 1 / (2 * k) := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    rw [sub_nonneg]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  set ρ : ℝ := m ^ (1 / 2 - 1 / (2 * k) : ℝ) with hρ
  have hρ1 : 1 ≤ ρ := one_le_rpow hm1 hkexp
  have hρ0 : 0 < ρ := by linarith
  set Q : ℝ := √(1 + log (1 + Fintype.card L)) with hQ
  have hLlog : 0 ≤ log (1 + Fintype.card L) := log_nonneg (by simp)
  have hQ1 : 1 ≤ Q := by rw [hQ]; exact one_le_sqrt.2 (by linarith)
  have hQ2 : Q ^ 2 = 1 + log (1 + Fintype.card L) := sq_sqrt (by linarith)
  have hv2 : ∀ i, ∑ s, v i s ^ 2 ≤ 4 * m := by
    intro i
    calc ∑ s, v i s ^ 2 ≤ ∑ _s : S, (4 : ℝ) := sum_le_sum fun s _ => by
          rw [← sq_abs]
          nlinarith [hv i s, abs_nonneg (v i s)]
      _ = 4 * m := by rw [sum_const, card_univ, nsmul_eq_mul, mul_comm]
  -- few sites
  by_cases hS32 : Fintype.card S < 32
  · refine ⟨fun _ => 1, fun _ => Or.inr (Or.inr rfl), ?_, fun i => ?_⟩
    · simp only [ne_eq, one_ne_zero, not_false_eq_true, filter_true, card_univ]
      omega
    · have h1 : m ≤ 32 := by rw [hm]; exact_mod_cast hS32.le
      have h2 : |∑ s, ((1 : ℤ) : ℝ) * v i s| ≤ 2 * m := by
        refine (abs_sum_le_sum_abs _ _).trans ?_
        calc ∑ s, |((1 : ℤ) : ℝ) * v i s| ≤ ∑ _s : S, (2 : ℝ) :=
              sum_le_sum fun s _ => by simpa using hv i s
          _ = 2 * m := by rw [sum_const, card_univ, nsmul_eq_mul, mul_comm]
      refine h2.trans ?_
      have h3 : 64 * 1 ≤ (64 + 32 * M + 8 * K) * (ρ + b * Q) := by
        apply mul_le_mul
        · have : 0 ≤ 32 * M + 8 * K := by positivity
          linarith
        · have : 0 ≤ b * Q := by positivity
          linarith
        · norm_num
        · positivity
      linarith
  -- the scales
  set w₀ : ℝ := √(√m / ρ) with hw₀
  have hw₀0 : 0 < w₀ := by positivity
  let w : ℕ → ℝ := fun j => w₀ / 2 ^ j
  have hw0 : ∀ j, 0 < w j := fun j => by positivity
  let τ : ℕ → ℝ := fun j => ρ * w j ^ 2
  have hτ0 : ∀ j, 0 < τ j := fun j => by have := hw0 j; positivity
  have hτz : τ 0 = √m := by
    change ρ * (w₀ / 2 ^ 0) ^ 2 = √m
    rw [pow_zero, div_one, hw₀, sq_sqrt (by positivity)]
    field_simp
  have hτpow : ∀ j, τ j = √m * (1 / 4) ^ j := by
    intro j
    rw [← hτz]
    change ρ * (w₀ / 2 ^ j) ^ 2 = ρ * (w₀ / 2 ^ 0) ^ 2 * (1 / 4) ^ j
    rw [pow_zero, div_one, div_pow, ← pow_mul, mul_comm j 2, pow_mul, one_div, inv_pow]
    norm_num
    ring
  have hτs : ∀ j, τ j = 4 * τ (j + 1) := fun j => by rw [hτpow, hτpow, pow_succ]; ring
  have hτm : ∀ j, τ j ^ 2 ≤ m := by
    intro j
    rw [hτpow, mul_pow, sq_sqrt hm0.le]
    exact mul_le_of_le_one_right hm0.le (pow_le_one₀ (by positivity)
      (pow_le_one₀ (by norm_num) (by norm_num)))
  have hex : ∃ J, τ J < b := by
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hb (sqrt_pos.2 hm0))
      (by norm_num : (1 / 4 : ℝ) < 1)
    refine ⟨n, ?_⟩
    rw [lt_div_iff₀ (sqrt_pos.2 hm0)] at hn
    rw [hτpow]
    linarith
  obtain ⟨J, hJ, hJmin⟩ : ∃ J, τ J < b ∧ ∀ j < J, b ≤ τ j :=
    ⟨Nat.find hex, Nat.find_spec hex, fun j hj => not_lt.1 (Nat.find_min hex hj)⟩
  -- the nets
  choose N hNsep hNnet using fun j => exists_maximal_separated v (τ j)
  choose q hqN hq using fun j => hNnet j (hτ0 j)
  let y : ℕ → L → S → ℝ := fun j i => Nat.casesOn j 0 fun j => v (q j i)
  have hy : ∀ j i, √(∑ s, (v i s - y j i s) ^ 2) ≤ 4 * τ j := by
    intro j i
    refine sqrt_le_iff.2 ⟨by have := hτ0 j; positivity, ?_⟩
    cases j with
    | zero =>
      have h1 : ∑ s, (v i s - y 0 i s) ^ 2 = ∑ s, v i s ^ 2 :=
        sum_congr rfl fun s _ => by change (v i s - 0) ^ 2 = _; rw [sub_zero]
      rw [h1, hτz, mul_pow, sq_sqrt hm0.le]
      linarith [hv2 i]
    | succ j =>
      rw [← hτs]
      exact hq j i
  -- the rows for the partial coloring
  let u : (Σ j : Fin J, {p // p ∈ N j}) ⊕ L → S → ℝ :=
    Sum.elim (fun a s => v a.2.1 s - y a.1 a.2.1 s) fun i s => v i s - y J i s
  let l : (Σ j : Fin J, {p // p ∈ N j}) ⊕ L → ℝ :=
    Sum.elim (fun a => thr M (w a.1)) fun _ => K * Q
  have hKQ : 1 ≤ K * Q := one_le_mul_of_one_le_of_one_le hK1 hQ1
  have hl : ∀ a, 0 < l a := by
    rintro (a | i)
    · exact thr_pos hM0 (hw0 _)
    · exact zero_lt_one.trans_le hKQ
  have hsum : ∑ j ∈ range J, min (w j) (w j)⁻¹ ≤ 4 := by
    refine (sum_min_le J hw₀0).trans ?_
    split_ifs with h
    · linarith
    · have : 0 < 2 / w₀ := by positivity
      linarith
  have hscale : ∀ j < J, (#(N j) : ℝ) * rowCost (thr M (w j)) ≤
      2 * A * m * (f / M) * min (w j) (w j)⁻¹ := by
    intro j hj
    have h1 := (hpack (N j) (τ j) (hJmin j hj) (hNsep j)).trans
      (packing_le hk E (le_max_left _ _) hA0 hm0 hρ (hw0 j) (hτm j))
    have h2 := mul_rowCost_thr_le hk E hM1 (hw0 j)
    calc _ ≤ 2 * A * m * ((w j)⁻¹ ^ (4 * k) * max 1 ((w j)⁻¹ ^ 4) ^ E) *
          rowCost (thr M (w j)) :=
          mul_le_mul_of_nonneg_right h1 (rowCost_pos (thr_pos hM0 (hw0 j))).le
      _ = 2 * A * m * ((w j)⁻¹ ^ (4 * k) * max 1 ((w j)⁻¹ ^ 4) ^ E *
          rowCost (thr M (w j))) := by ring
      _ ≤ 2 * A * m * (f / M * min (w j) (w j)⁻¹) := by gcongr
      _ = _ := by ring
  have hlast : (Fintype.card L : ℝ) * rowCost (K * Q) ≤ 1 / 200 := by
    rw [rowCost, ite_eq_left hKQ, mul_pow, hK2, hQ2]
    have h1 : exp (-((1 + log 200) * (1 + log (1 + Fintype.card L)))) ≤
        exp (-log 200 - log (1 + Fintype.card L)) :=
      exp_le_exp.2 (by nlinarith [mul_nonneg hlog hLlog])
    have h0 : (0 : ℝ) < 1 + Fintype.card L := by positivity
    have h2 : exp (-log 200 - log (1 + Fintype.card L)) = 200⁻¹ / (1 + Fintype.card L) := by
      rw [exp_sub, exp_neg, exp_log (by norm_num), exp_log h0]
    rw [h2] at h1
    calc _ ≤ (Fintype.card L : ℝ) * (200⁻¹ / (1 + Fintype.card L)) := by gcongr
      _ ≤ 1 / 200 := by
        rw [mul_div_assoc', div_le_iff₀ h0]
        linarith
  have hcost : ∑ a, rowCost (l a) ≤ m / 100 := by
    rw [Fintype.sum_sum_type, Fintype.sum_sigma]
    have h1 : ∑ i : L, rowCost (l (Sum.inr i)) ≤ 1 / 200 := by
      change ∑ _i : L, rowCost (K * Q) ≤ _
      rw [sum_const, card_univ, nsmul_eq_mul]
      exact hlast
    have h2 : ∑ j : Fin J, ∑ p : {p // p ∈ N j}, rowCost (l (Sum.inl ⟨j, p⟩)) ≤ m / 200 := by
      calc _ = ∑ j : Fin J, (#(N j) : ℝ) * rowCost (thr M (w j)) := by
            refine sum_congr rfl fun j _ => ?_
            change ∑ _p : {p // p ∈ N j}, rowCost (thr M (w j)) = _
            rw [sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul]
        _ = ∑ j ∈ range J, (#(N j) : ℝ) * rowCost (thr M (w j)) :=
            Fin.sum_univ_eq_sum_range (fun j => (#(N j) : ℝ) * rowCost (thr M (w j))) J
        _ ≤ ∑ j ∈ range J, 2 * A * m * (f / M) * min (w j) (w j)⁻¹ :=
            sum_le_sum fun j hj => hscale j (mem_range.1 hj)
        _ ≤ 2 * A * m * (f / M) * 4 := by rw [← mul_sum]; gcongr
        _ = m * (8 * A * f / M) := by ring
        _ ≤ m * (1 / 200) := by
            refine mul_le_mul_of_nonneg_left ?_ hm0.le
            rw [div_le_iff₀ hM0, hM]
            linarith
        _ = _ := by ring
    linarith
  obtain ⟨x, hx1, hx2, hx3⟩ := exists_partialColoring_of_rowCost (not_lt.1 hS32) u l hl hcost
  refine ⟨x, hx1, hx2, fun i => ?_⟩
  have hadd : ∀ j i, ∑ s, (x s : ℝ) * v i s =
      ∑ s, (x s : ℝ) * (v i s - y j i s) + ∑ s, (x s : ℝ) * y j i s := by
    intro j i
    rw [← sum_add_distrib]
    exact sum_congr rfl fun s _ => by ring
  have hchain : ∀ t ≤ J, ∀ i, |∑ s, (x s : ℝ) * y t i s| ≤
      ∑ j ∈ range t, 8 * M * ρ * min (w j) (w j)⁻¹ := by
    intro t
    induction t with
    | zero =>
      intro _ i
      have : ∑ s, (x s : ℝ) * y 0 i s = 0 := sum_eq_zero fun s _ => mul_zero _
      rw [this, abs_zero, sum_range_zero]
    | succ t ih =>
      intro ht i
      have h1 := hx3 (Sum.inl ⟨⟨t, ht⟩, ⟨q t i, hqN t i⟩⟩)
      have h2 := ih (by omega) (q t i)
      have h3 : |∑ s, (x s : ℝ) * (v (q t i) s - y t (q t i) s)| ≤
          8 * M * ρ * min (w t) (w t)⁻¹ := by
        refine h1.trans ?_
        have h4 := hy t (q t i)
        have h5 := thr_pos hM0 (hw0 t)
        calc _ ≤ 2 * thr M (w t) * (4 * τ t) := by
              change 2 * thr M (w t) * _ ≤ _
              exact mul_le_mul_of_nonneg_left h4 (by positivity)
          _ = 8 * ρ * (thr M (w t) * w t ^ 2) := by
              change 2 * thr M (w t) * (4 * (ρ * w t ^ 2)) = _
              ring
          _ ≤ 8 * ρ * (M * min (w t) (w t)⁻¹) := by
              exact mul_le_mul_of_nonneg_left (thr_mul_sq_le hM0 (hw0 t)) (by positivity)
          _ = _ := by ring
      rw [sum_range_succ]
      change |∑ s, (x s : ℝ) * v (q t i) s| ≤ _
      rw [hadd t (q t i)]
      refine (abs_add_le _ _).trans ?_
      linarith
  have h1 : |∑ s, (x s : ℝ) * (v i s - y J i s)| ≤ 8 * K * (b * Q) := by
    refine (hx3 (Sum.inr i)).trans ?_
    change 2 * (K * Q) * √(∑ s, (v i s - y J i s) ^ 2) ≤ _
    calc _ ≤ 2 * (K * Q) * (4 * b) := by
          gcongr
          exact (hy J i).trans (by linarith)
      _ = _ := by ring
  have h2 : |∑ s, (x s : ℝ) * y J i s| ≤ 32 * M * ρ := by
    refine (hchain J le_rfl i).trans ?_
    rw [← mul_sum]
    calc _ ≤ 8 * M * ρ * 4 := by gcongr
      _ = _ := by ring
  rw [hadd J i]
  refine (abs_add_le _ _).trans ((add_le_add h1 h2).trans ?_)
  have h3 : 0 ≤ (64 + 8 * K) * ρ := by positivity
  have h4 : 0 ≤ (64 + 32 * M) * (b * Q) := by positivity
  linarith

end TopComb.Discrepancy

module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The number of reduced monomials of bounded degree

A monomial `x₁^{a₁} ⋯ xₙ^{aₙ}` is reduced, for a number `q`, if every exponent is at most `q - 1`.
The number `m_d(q, n)` of the reduced monomials of degree at most `d` is `monomialCount q n d`.

## Main results

* `TopComb.PolynomialMethod.exists_le_monomialCount`: for every `ε > 0` there is a `δ > 0` with
  `q^n - q^{εn} ≤ m_{(1 - δ)(q - 1)n}(q, n)` for all `n`;
* `TopComb.PolynomialMethod.exists_monomialCount_le`: for `0 < δ ≤ 1/2` there is an `ε > 0` with
  `m_{(1/2 - δ)(q - 1)n}(q, n) ≤ q^{(1 - ε)n}` for all `n`.

Both follow from the exponential moment bound `card_sum_le_le_pow`: for `s ≥ 0` the number of the
exponent vectors with `∑ aᵢ ≤ cn` is at most `(∑_{k < q} e^{s(c - k)})^n`. In the first case `s` is
large and `c` is small; in the second case the base has a negative derivative at `s = 0`, hence is
smaller than `q` for a small `s > 0`.

## References

* Z. Dvir, B. Edelman, *Matrix rigidity and the Croot-Lev-Pach lemma*, arXiv:1708.01646.
-/

@[expose] public section

open Finset Filter Topology

namespace TopComb.PolynomialMethod

/-- The number `m_d(q, n)` of the monomials `x₁^{a₁} ⋯ xₙ^{aₙ}` with `0 ≤ aᵢ ≤ q - 1` of total
degree at most `d`. -/
def monomialCount (q n d : ℕ) : ℕ := #{a : Fin n → Fin q | ∑ i, (a i : ℕ) ≤ d}

theorem monomialCount_mono (q n : ℕ) : Monotone (monomialCount q n) := fun _ _ h =>
  card_le_card fun _ ha => mem_filter.2 ⟨mem_univ _, (mem_filter.1 ha).2.trans h⟩

theorem monomialCount_le (q n d : ℕ) : monomialCount q n d ≤ q ^ n :=
  (card_le_univ _).trans_eq (by simp)

/-- The number of the exponent vectors with sum at most `d` for a real `d ≥ 0`. -/
theorem monomialCount_floor (q n : ℕ) {d : ℝ} (hd : 0 ≤ d) :
    monomialCount q n ⌊d⌋₊ = #{a : Fin n → Fin q | ∑ i, ((a i : ℕ) : ℝ) ≤ d} := by
  simp only [monomialCount, Nat.le_floor_iff hd, Nat.cast_sum]

/-- **Exponential moment bound** for the number of exponent vectors of small sum. -/
theorem card_sum_le_le_pow (q n : ℕ) (c : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    (#{a : Fin n → Fin q | ∑ i, ((a i : ℕ) : ℝ) ≤ c * n} : ℝ) ≤
      (∑ k : Fin q, Real.exp (s * (c - (k : ℕ)))) ^ n := by
  rw [Fintype.sum_pow, card_filter, Nat.cast_sum]
  refine sum_le_sum fun a _ => ?_
  rw [← Real.exp_sum]
  split_ifs with h
  · rw [Nat.cast_one, Real.one_le_exp_iff, ← mul_sum, sum_sub_distrib, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    exact mul_nonneg hs (by linarith)
  · rw [Nat.cast_zero]
    exact (Real.exp_pos _).le

/-- The monomials of large degree correspond to the monomials of small degree: the number of
the exponent vectors with sum greater than `(q - 1)n - d` is at most that of the vectors with sum at
most `d`. -/
theorem pow_sub_le_monomialCount (q n : ℕ) {d : ℝ} (hd : 0 ≤ d)
    (hd' : d ≤ (q - 1) * n) :
    (q : ℝ) ^ n - monomialCount q n ⌊d⌋₊ ≤ monomialCount q n ⌊((q : ℝ) - 1) * n - d⌋₊ := by
  have hrev : ∀ a : Fin n → Fin q, ∑ i, (((a i).rev : ℕ) : ℝ) =
      ((q : ℝ) - 1) * n - ∑ i, ((a i : ℕ) : ℝ) := fun a => by
    have h : ∀ k : Fin q, ((k.rev : ℕ) : ℝ) = ((q : ℝ) - 1) - (k : ℕ) := fun k => by
      rw [Fin.val_rev, Nat.cast_sub (by omega)]
      push_cast
      ring
    simp only [h, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [monomialCount_floor q n hd, monomialCount_floor q n (sub_nonneg.2 hd'), sub_le_iff_le_add']
  have h1 := card_filter_add_card_filter_not (s := (univ : Finset (Fin n → Fin q)))
    (fun a => ∑ i, ((a i : ℕ) : ℝ) ≤ d)
  rw [card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at h1
  have h2 : #{a : Fin n → Fin q | ¬∑ i, ((a i : ℕ) : ℝ) ≤ d} ≤
      #{a : Fin n → Fin q | ∑ i, ((a i : ℕ) : ℝ) ≤ ((q : ℝ) - 1) * n - d} := by
    refine card_le_card_of_injOn (fun a i => (a i).rev) (fun a ha => ?_) (fun a _ b _ h => ?_)
    · have ha := not_le.1 (mem_filter.1 ha).2
      refine mem_filter.2 ⟨mem_univ _, ?_⟩
      rw [hrev]
      linarith
    · exact funext fun i => Fin.rev_injective (congrFun h i)
  exact_mod_cast h1 ▸ Nat.add_le_add_left h2 _

/-- Claim 2.2 of arXiv:1708.01646: for `q ≥ 2` and `ε > 0` there is a `δ > 0` with
`m_{(1 - δ)(q - 1)n}(q, n) ≥ q^n - q^{εn}`. The estimate holds for all `n`. -/
theorem exists_le_monomialCount {q : ℕ} (hq : 2 ≤ q) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ n : ℕ,
      (q : ℝ) ^ n - (q : ℝ) ^ (ε * n) ≤ monomialCount q n ⌊(1 - δ) * (q - 1) * n⌋₊ := by
  have hq1 : (1 : ℝ) < q := by exact_mod_cast hq
  have hqε : (1 : ℝ) < (q : ℝ) ^ ε := Real.one_lt_rpow hq1 hε
  -- For `c = 0` the base of the moment bound tends to `1` as `s` tends to infinity.
  have hlim : Tendsto (fun s : ℝ => ∑ k : Fin q, Real.exp (s * (0 - (k : ℕ)))) atTop
      (𝓝 (∑ k : Fin q, if (k : ℕ) = 0 then 1 else 0)) := by
    refine tendsto_finsetSum _ fun k _ => ?_
    split_ifs with hk
    · simp [hk]
    · have hk' : (0 : ℝ) - (k : ℕ) < 0 := by
        have : (0 : ℝ) < (k : ℕ) := by exact_mod_cast Nat.pos_of_ne_zero hk
        linarith
      exact Real.tendsto_exp_atBot.comp (tendsto_id.atTop_mul_const_of_neg hk')
  have hone : (∑ k : Fin q, if (k : ℕ) = 0 then (1 : ℝ) else 0) = 1 := by
    obtain ⟨p, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by omega⟩
    simp
  rw [hone] at hlim
  obtain ⟨s, hs, hs0⟩ := ((hlim.eventually_lt_const hqε).and (eventually_ge_atTop 0)).exists
  have hcont : Continuous fun δ : ℝ => ∑ k : Fin q, Real.exp (s * (δ * (q - 1) - (k : ℕ))) := by
    fun_prop
  have hs' : ∑ k : Fin q, Real.exp (s * ((0 : ℝ) * (q - 1) - (k : ℕ))) < (q : ℝ) ^ ε := by
    simpa only [zero_mul] using hs
  obtain ⟨δ, hδ, hδ0, hδ1⟩ := (((hcont.continuousAt.eventually_lt_const hs').filter_mono
    nhdsWithin_le_nhds).and (Ioo_mem_nhdsGT (zero_lt_one' ℝ))).exists
  refine ⟨δ, hδ0, hδ1, fun n => ?_⟩
  have hqn : (0 : ℝ) ≤ (q - 1) * n := mul_nonneg (by linarith) n.cast_nonneg
  have h1 := pow_sub_le_monomialCount q n (d := δ * (q - 1) * n)
    (by rw [mul_assoc]; positivity) (by rw [mul_assoc]; exact mul_le_of_le_one_left hqn hδ1.le)
  have h2 : (monomialCount q n ⌊δ * (q - 1) * n⌋₊ : ℝ) ≤ (q : ℝ) ^ (ε * n) := by
    rw [monomialCount_floor q n (by rw [mul_assoc]; positivity), Real.rpow_mul (by positivity),
      Real.rpow_natCast]
    exact (card_sum_le_le_pow q n _ hs0).trans
      (pow_le_pow_left₀ (sum_nonneg fun _ _ => (Real.exp_pos _).le) hδ.le n)
  rw [show (1 - δ) * (q - 1) * n = ((q : ℝ) - 1) * n - δ * (q - 1) * n by ring]
  linarith

/-- The Chernoff–Hoeffding bound in the proof of Theorem 1.3 of arXiv:1708.01646: the number of
the reduced monomials of degree at most `(1/2 - δ)(q - 1)n` is at most `q^{(1 - ε)n}` with an
`ε > 0` that depends only on `q` and `δ`. -/
theorem exists_monomialCount_le {q : ℕ} (hq : 2 ≤ q) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ n : ℕ,
      (monomialCount q n ⌊(1 / 2 - δ) * (q - 1) * n⌋₊ : ℝ) ≤ (q : ℝ) ^ ((1 - ε) * n) := by
  have hq1 : (1 : ℝ) < q := by exact_mod_cast hq
  set c : ℝ := (1 / 2 - δ) * (q - 1) with hc
  have hc0 : 0 ≤ c := mul_nonneg (by linarith) (by linarith)
  let h : ℝ → ℝ := fun s => ∑ k : Fin q, Real.exp (s * (c - (k : ℕ)))
  have hh0 : h 0 = q := by simp [h]
  have hderiv : HasDerivAt h (∑ k : Fin q, (c - (k : ℕ))) 0 := by
    refine HasDerivAt.fun_sum fun k _ => ?_
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (c - (k : ℕ))).exp
  have hsum : ∑ k : Fin q, (c - (k : ℕ)) = -(δ * (q - 1) * q) := by
    have h1 : (∑ k : Fin q, ((k : ℕ) : ℝ)) * 2 = q * (q - 1) := by
      rw [Fin.sum_univ_eq_sum_range (fun k => (k : ℝ)) q]
      have h2 := Finset.sum_range_id_mul_two q
      have h3 : ((∑ i ∈ range q, i : ℕ) : ℝ) * 2 = q * ((q - 1 : ℕ) : ℝ) := by exact_mod_cast h2
      rwa [Nat.cast_sum, Nat.cast_sub (by omega), Nat.cast_one] at h3
    rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    linear_combination (-1 / 2 : ℝ) * h1
  have hneg : ∑ k : Fin q, (c - (k : ℕ)) < 0 := by
    rw [hsum, neg_lt_zero]
    exact mul_pos (mul_pos hδ (by linarith)) (by linarith)
  have hslope : ∀ᶠ s in 𝓝[>] (0 : ℝ), slope h 0 s < 0 :=
    ((hasDerivAt_iff_tendsto_slope.1 hderiv).eventually_lt_const hneg).filter_mono
      (nhdsWithin_mono _ fun s hs => ne_of_gt hs)
  obtain ⟨s, hs, hs0⟩ := (hslope.and self_mem_nhdsWithin).exists
  have hs0 : 0 < s := hs0
  have hlt : h s < q := by
    rw [slope_def_field, sub_zero, div_neg_iff] at hs
    rcases hs with hs | hs
    · linarith [hs.2]
    · linarith [hs.1]
  have hpos : 0 < h s := by
    have : Nonempty (Fin q) := ⟨⟨0, by omega⟩⟩
    exact sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty
  refine ⟨1 - Real.logb q (h s), sub_pos.2 ?_, fun n => ?_⟩
  · rw [Real.logb_lt_iff_lt_rpow hq1 hpos, Real.rpow_one]
    exact hlt
  · rw [sub_sub_cancel, monomialCount_floor q n (by positivity), Real.rpow_mul (by positivity),
      Real.rpow_logb (by positivity) hq1.ne' hpos, Real.rpow_natCast]
    exact card_sum_le_le_pow q n c hs0.le

end TopComb.PolynomialMethod

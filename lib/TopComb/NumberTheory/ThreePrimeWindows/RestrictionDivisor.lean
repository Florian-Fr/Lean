module

public import TopComb.NumberTheory.ThreePrimeWindows.DivisorBound
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.Data.Nat.Factorization.Basic

/-!
# Moments of the restricted divisor function

For `d_K(n) = #{q ≤ K : q ∣ n}`, `sum_card_filter_dvd_pow_le` proves the moment bound
`Σ_{n ≤ M} d_K(n)^m ≤ C_{m,ε} M K^ε` used in the restriction estimate of Green–Tao
(arXiv:math/0405581, Section 4, the bound for `E_{n ≤ N} d_K(n)^m`). The proof writes `d_K(n)^m`
as the number of `m`-tuples of divisors `≤ K` of `n`, counts the `n ≤ M` divisible by their least
common multiple `l ≤ K^m`, and bounds the number of tuples with a given `l` by `τ(l)^m`; the divisor
bound `card_divisors_le_rpow` (`DivisorBound.lean`) finishes the argument. Two elementary helpers
for the same estimate: `sum_sum_ne_le` (sums over pairs `u ≠ u'` of a function of `|u' - u|`) and
`mul_le_of_pow` (the splitting `d Z ≤ σ⁵ Z + s d²¹`).

## References

* B. Green, T. Tao, *Restriction theory of the Selberg sieve, with applications*,
  arXiv:math/0405581, Section 4.
-/

@[expose] public section

open Finset Real

namespace TopComb.NumberTheory.ThreePrimeWindows.Restriction

/-- `Σ_{1 ≤ l ≤ X} 1/l ≤ 1 + log X`. -/
theorem sum_Icc_inv_le (X : ℕ) : ∑ l ∈ Icc 1 X, (1 : ℝ) / l ≤ 1 + Real.log X := by
  have := harmonic_le_one_add_log X
  simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at this
  simpa [one_div] using this


/-- `#{q ≤ K : q ∣ n}^m` counts `m`-tuples of divisors `≤ K` of `n`. -/
theorem card_filter_dvd_pow (m K n : ℕ) :
    ((Icc 1 K).filter (· ∣ n)).card ^ m =
      ((Fintype.piFinset fun _ : Fin m => Icc 1 K).filter fun q => ∀ i, q i ∣ n).card := by
  rw [← Fintype.card_piFinset_const]
  congr 1
  ext q
  simp only [Fintype.mem_piFinset, mem_filter]
  exact ⟨fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩, fun h i => ⟨h.1 i, h.2 i⟩⟩

/-- `Σ_{q ∈ [1,K]^m} 1/lcm(q) ≤ Σ_{l ≤ K^m} τ(l)^m / l`. -/
theorem sum_inv_lcm_le (m K : ℕ) :
    ∑ q ∈ Fintype.piFinset (fun _ : Fin m => Icc 1 K), (1 : ℝ) / (univ.lcm q : ℕ) ≤
      ∑ l ∈ Icc 1 (K ^ m), ((l.divisors.card : ℝ) ^ m) / l := by
  set pf := Fintype.piFinset (fun _ : Fin m => Icc 1 K)
  have hmem : ∀ q ∈ pf, univ.lcm q ∈ Icc 1 (K ^ m) ∧ ∀ i, q i ∣ univ.lcm q := by
    intro q hq
    rw [Fintype.mem_piFinset] at hq
    have hdvd : univ.lcm q ∣ ∏ i, q i :=
      Finset.lcm_dvd_iff.2 fun i _ => dvd_prod_of_mem _ (mem_univ i)
    have hprod : ∏ i, q i ≠ 0 :=
      prod_ne_zero_iff.2 fun i _ => by have := (mem_Icc.1 (hq i)).1; omega
    have hle : ∏ i, q i ≤ K ^ m := by
      have := Finset.prod_le_pow_card (univ : Finset (Fin m)) q K fun i _ => (mem_Icc.1 (hq i)).2
      simpa using this
    have hne : univ.lcm q ≠ 0 := by
      intro h; rw [h] at hdvd; exact hprod (zero_dvd_iff.1 hdvd)
    exact ⟨mem_Icc.2 ⟨Nat.pos_of_ne_zero hne,
      (Nat.le_of_dvd (Nat.pos_of_ne_zero hprod) hdvd).trans hle⟩,
      fun i => Finset.dvd_lcm (mem_univ i)⟩
  rw [Finset.sum_comp (fun l : ℕ => (1 : ℝ) / l) (fun q : Fin m → ℕ => univ.lcm q)]
  have himg : pf.image (fun q : Fin m → ℕ => univ.lcm q) ⊆ Icc 1 (K ^ m) := by
    intro l hl
    obtain ⟨q, hq, rfl⟩ := mem_image.1 hl
    exact (hmem q hq).1
  refine le_trans (sum_le_sum fun l hl => ?_) (sum_le_sum_of_subset_of_nonneg himg
    fun l _ _ => by positivity)
  rw [nsmul_eq_mul, mul_one_div]
  have hl1 : 1 ≤ l := (mem_Icc.1 (himg hl)).1
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hsub : pf.filter (fun q => univ.lcm q = l) ⊆
      Fintype.piFinset (fun _ : Fin m => l.divisors) := by
    intro q hq
    rw [mem_filter] at hq
    rw [Fintype.mem_piFinset]
    intro i
    rw [Nat.mem_divisors]
    exact ⟨hq.2 ▸ (hmem q hq.1).2 i, by omega⟩
  have := card_le_card hsub
  rw [Fintype.card_piFinset_const] at this
  exact_mod_cast this

/-- Moments of the restricted divisor function `d_K(n) = #{q ≤ K : q ∣ n}`:
`Σ_{n ≤ M} d_K(n)^m ≤ C M K^ε`. -/
theorem sum_card_filter_dvd_pow_le (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ M K : ℕ, 1 ≤ K →
      ∑ n ∈ Ioc 0 M, (((Icc 1 K).filter (· ∣ n)).card : ℝ) ^ m ≤ C * M * (K : ℝ) ^ ε := by
  set δ : ℝ := ε / (2 * (m ^ 2 + 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  obtain ⟨Cd, hCd, hτ⟩ := card_divisors_le_rpow hδ0
  refine ⟨Cd ^ m * (1 + 2 * m / ε), by positivity, fun M K hK => ?_⟩
  set pf := Fintype.piFinset (fun _ : Fin m => Icc 1 K)
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  -- Step 1: count tuples.
  have h1 : ∑ n ∈ Ioc 0 M, (((Icc 1 K).filter (· ∣ n)).card : ℝ) ^ m =
      ∑ q ∈ pf, (((Ioc 0 M).filter fun n => univ.lcm q ∣ n).card : ℝ) := by
    simp_rw [← Nat.cast_pow, card_filter_dvd_pow, card_filter]
    push_cast
    rw [sum_comm]
    refine sum_congr rfl fun q _ => sum_congr rfl fun n _ => ?_
    simp only [Finset.lcm_dvd_iff, mem_univ, true_implies]
  rw [h1]
  have h2 : ∀ q ∈ pf, (((Ioc 0 M).filter fun n => univ.lcm q ∣ n).card : ℝ) ≤
      M * ((1 : ℝ) / (univ.lcm q : ℕ)) := by
    intro q _
    rw [Nat.Ioc_filter_dvd_card_eq_div, mul_one_div]
    exact Nat.cast_div_le
  refine le_trans (sum_le_sum h2) ?_
  rw [← mul_sum]
  have h3 := sum_inv_lcm_le m K
  -- Step 2: the divisor bound and the harmonic sum.
  have hX : (1 : ℝ) ≤ ((K ^ m : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow _ _ hK
  have h4 : ∀ l ∈ Icc 1 (K ^ m), ((l.divisors.card : ℝ) ^ m) / l ≤
      Cd ^ m * (K : ℝ) ^ (ε / 2) * (1 / l) := by
    intro l hl
    have hl := mem_Icc.1 hl
    have hl0 : (0 : ℝ) < l := by exact_mod_cast hl.1
    rw [div_eq_mul_one_div]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have ht : (l.divisors.card : ℝ) ≤ Cd * ((K : ℝ) ^ m) ^ δ := by
      refine (hτ l hl.1).trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
      apply Real.rpow_le_rpow (by positivity) _ hδ0.le
      exact_mod_cast hl.2
    calc (l.divisors.card : ℝ) ^ m ≤ (Cd * ((K : ℝ) ^ m) ^ δ) ^ m :=
          pow_le_pow_left₀ (by positivity) ht m
      _ = Cd ^ m * (K : ℝ) ^ ((m : ℝ) * δ * m) := by
          rw [mul_pow, ← Real.rpow_natCast_mul (by positivity), ← Real.rpow_mul_natCast
            (by positivity)]
      _ ≤ Cd ^ m * (K : ℝ) ^ (ε / 2) := by
          refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hK1 ?_)
            (by positivity)
          rw [hδ]
          have hm : (0 : ℝ) ≤ m := by positivity
          rw [show (m : ℝ) * (ε / (2 * (m ^ 2 + 1))) * m = ε / 2 * (m ^ 2 / (m ^ 2 + 1)) by
            field_simp]
          have : (m : ℝ) ^ 2 / (m ^ 2 + 1) ≤ 1 := by
            rw [div_le_one (by positivity)]; linarith
          nlinarith
  have h5 : ∑ l ∈ Icc 1 (K ^ m), (1 : ℝ) / l ≤ (1 + 2 * m / ε) * (K : ℝ) ^ (ε / 2) := by
    refine (sum_Icc_inv_le _).trans ?_
    have hlog : Real.log ((K ^ m : ℕ) : ℝ) ≤ m * ((K : ℝ) ^ (ε / 2) / (ε / 2)) := by
      push_cast
      rw [Real.log_pow]
      exact mul_le_mul_of_nonneg_left (Real.log_le_rpow_div (by positivity) (by positivity))
        (by positivity)
    have hKe : (1 : ℝ) ≤ (K : ℝ) ^ (ε / 2) := Real.one_le_rpow hK1 (by positivity)
    have : m * ((K : ℝ) ^ (ε / 2) / (ε / 2)) = 2 * m / ε * (K : ℝ) ^ (ε / 2) := by
      field_simp
    rw [this] at hlog
    nlinarith
  calc (M : ℝ) * ∑ q ∈ pf, (1 : ℝ) / (univ.lcm q : ℕ)
      ≤ M * ∑ l ∈ Icc 1 (K ^ m), Cd ^ m * (K : ℝ) ^ (ε / 2) * (1 / l) :=
        mul_le_mul_of_nonneg_left (h3.trans (sum_le_sum h4)) (by positivity)
    _ = M * (Cd ^ m * (K : ℝ) ^ (ε / 2) * ∑ l ∈ Icc 1 (K ^ m), (1 : ℝ) / l) := by
        simp only [mul_sum]
    _ ≤ M * (Cd ^ m * (K : ℝ) ^ (ε / 2) * ((1 + 2 * m / ε) * (K : ℝ) ^ (ε / 2))) := by
        gcongr
    _ = Cd ^ m * (1 + 2 * m / ε) * M * (K : ℝ) ^ ε := by
        rw [show (K : ℝ) ^ ε = (K : ℝ) ^ (ε / 2) * (K : ℝ) ^ (ε / 2) by
          rw [← Real.rpow_add (by positivity)]; ring_nf]
        ring

/-- A sum over pairs `u ≠ u'` in `[0, M)` of a function of `|u' - u|`. -/
theorem sum_sum_ne_le (M : ℕ) (g : ℕ → ℝ) (hg : ∀ n, 0 ≤ g n) :
    ∑ u ∈ range M, ∑ u' ∈ range M, (if u ≠ u' then g ((u' : ℤ) - u).natAbs else 0) ≤
      2 * M * ∑ n ∈ Ioc 0 M, g n := by
  have hu : ∀ u ∈ range M, ∑ u' ∈ range M, (if u ≠ u' then g ((u' : ℤ) - u).natAbs else 0) ≤
      2 * ∑ n ∈ Ioc 0 M, g n := by
    intro u hu
    rw [← sum_filter]
    have hsplit : (range M).filter (fun u' => u ≠ u') =
        (range M).filter (fun u' => u' < u) ∪ (range M).filter (fun u' => u < u') := by
      ext u'; simp only [mem_filter, mem_union, mem_range]; omega
    rw [hsplit, sum_union (disjoint_filter.2 fun _ _ h1 h2 => by omega), two_mul]
    gcongr
    · rw [← sum_image (s := (range M).filter (fun u' => u' < u))
        (g := fun u' => ((u' : ℤ) - u).natAbs) (f := g)]
      · refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => hg _
        intro n hn
        obtain ⟨u', hu', rfl⟩ := mem_image.1 hn
        simp only [mem_filter, mem_range] at hu'
        simp only [mem_Ioc, mem_range] at hu ⊢; omega
      · intro a ha b hb hab
        simp only [coe_filter, Set.mem_ofPred_eq, mem_range] at ha hb
        simp only at hab; omega
    · rw [← sum_image (s := (range M).filter (fun u' => u < u'))
        (g := fun u' => ((u' : ℤ) - u).natAbs) (f := g)]
      · refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => hg _
        intro n hn
        obtain ⟨u', hu', rfl⟩ := mem_image.1 hn
        simp only [mem_filter, mem_range] at hu'
        simp only [mem_Ioc]; omega
      · intro a ha b hb hab
        simp only [coe_filter, Set.mem_ofPred_eq, mem_range] at ha hb
        simp only at hab; omega
  calc _ ≤ ∑ u ∈ range M, 2 * ∑ n ∈ Ioc 0 M, g n := sum_le_sum hu
    _ = 2 * M * ∑ n ∈ Ioc 0 M, g n := by rw [sum_const, card_range, nsmul_eq_mul]; ring

/-- `d Z ≤ σ⁵ Z + s d²¹` when `0 ≤ Z ≤ s²`, `σ¹⁰⁰ = s`. -/
theorem mul_le_of_pow {d Z s σ : ℝ} (hd : 0 ≤ d) (hZ : 0 ≤ Z) (hZs : Z ≤ s ^ 2) (hσ : 0 ≤ σ)
    (hσs : σ ^ 100 = s) : d * Z ≤ σ ^ 5 * Z + s * d ^ 21 := by
  rcases le_or_gt d (σ ^ 5) with h | h
  · nlinarith [pow_nonneg hd 21, pow_nonneg hσ 100]
  · have h20 : s ≤ d ^ 20 := by
      rw [← hσs, show σ ^ 100 = (σ ^ 5) ^ 20 by ring]
      exact pow_le_pow_left₀ (by positivity) h.le 20
    have hs : 0 ≤ s := by rw [← hσs]; positivity
    have : d * Z ≤ d * s ^ 2 := mul_le_mul_of_nonneg_left hZs hd
    have : d * s ^ 2 ≤ s * d ^ 21 := by
      have : d * s ^ 2 = s * (d * s) := by ring
      rw [this, show d ^ 21 = d * d ^ 20 by ring]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h20 hd) hs
    nlinarith [pow_nonneg hσ 5]

end TopComb.NumberTheory.ThreePrimeWindows.Restriction

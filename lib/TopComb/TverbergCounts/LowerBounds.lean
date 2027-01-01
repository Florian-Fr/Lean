module

public import TopComb.TverbergCounts.AveragedCounts
public import TopComb.TverbergCounts.DifferencePartitions
public import TopComb.TverbergCounts.GeneralPosition
public import TopComb.TverbergCounts.LargestPrimePower

/-!
# Lower bounds for the number of Tverberg partitions

M. Blagojević and P. V. M. Blagojević, *The number of Tverberg partitions beyond prime powers*,
arXiv:2610.32086. Let `r = k q + s`, where `q = p ^ α` is a prime power, `k ≥ 1` and `s ≥ 0`, and
let `a : Δ_N → ℝ^d` be an affine map, `N = (d + 1) (r - 1)`, `d ≥ 1`. The number of unordered
Tverberg partitions of `a` is `Tv(a)`, and `Tv_r(d)` is its minimum over all affine maps.

* `TopComb.TverbergCounts.averaged_le_tverbergCount`: Theorem 1.9, the bound given by the average
  over the matchings;
* `TopComb.TverbergCounts.le_tverbergCount`: Theorem 1.4;
* `TopComb.TverbergCounts.largestPrimePower_le_tverbergCount`: Corollary 1.5;
* `TopComb.TverbergCounts.mul_blockRate_pow_le_tverbergCount`,
  `TopComb.TverbergCounts.blockRate_le_liminf_limsup_le`: Corollary 1.6;
* `TopComb.TverbergCounts.max_blockRate_averagedRate_le_liminf`: Corollary 1.10.

Theorem 1.4 follows from Theorem 1.9, because the bound of Theorem 1.9 is at least that of Theorem
1.4. Theorems 1.4 and 1.9 hold for all `r` that have a decomposition `r = k q + s`, that is, for `r
≥ 2`.
-/

@[expose] public section

noncomputable section

open Filter Finset Topology
open scoped Pointwise

namespace TopComb.TverbergCounts

variable {N r d p α k s : ℕ}

/-- The differences of a translate of `{0, e_1, …, e_α}` generate `𝔽_p^α`. -/
theorem closure_simplexDifferences (t : Fin α → ZMod p) :
    AddSubgroup.closure ((t +ᵥ (simplexDifferences p α : Set (Fin α → ZMod p))) -
      (t +ᵥ (simplexDifferences p α : Set (Fin α → ZMod p)))) = ⊤ := by
  rw [eq_top_iff]
  intro g _
  rw [← Finset.univ_sum_single g]
  refine sum_mem fun i _ => ?_
  have h1 : (Pi.single i 1 : Fin α → ZMod p) ∈ AddSubgroup.closure
      ((t +ᵥ (simplexDifferences p α : Set (Fin α → ZMod p))) -
        (t +ᵥ (simplexDifferences p α : Set (Fin α → ZMod p)))) := by
    refine AddSubgroup.subset_closure ⟨_, ⟨Pi.single i 1, ?_, rfl⟩, _, ⟨0, ?_, rfl⟩, by simp⟩ <;>
      simp [simplexDifferences]
  obtain ⟨z, hz⟩ := ZMod.intCast_surjective (g i)
  have h2 := zsmul_mem h1 z
  rwa [← Pi.single_smul, zsmul_one, hz] at h2

theorem averagedBound_le_tverbergCount (h : IsDecomposition r p α k s) (hd : 1 ≤ d)
    (hN : N = (d + 1) * (r - 1)) (a : (Fin (N + 1) → ℝ) →ᵃ[ℝ] (Fin d → ℝ)) :
    averagedBound r d p α k s ≤ tverbergCount r a := by
  have : Fact p.Prime := ⟨h.prime⟩
  have hr : 2 ≤ r := by have := h.add_two_le; omega
  refine le_tverbergCount_of_isInGeneralPosition (fun b hb => averagedBound_le_ncard h hN b
    (fun J hJ l => card_filter_le_of_isGood hb (by omega) hN (card_label.trans h.eq.symm) hJ _)
    fun M hM _ t => ?_) a
  exact exists_isGood_fits hr hd h.one_le_exponent h.one_le_blocks h.eq hN.ge b hM
    fun e => closure_simplexDifferences (t e)

/-- **Theorem 1.9 of arXiv:2610.32086.** Let `r = k q + s` with a prime power `q = p ^ α`, `k ≥ 1`
and `s ≥ 0`, let `d ≥ 1` and `N = (d + 1) (r - 1)`. For every affine map `a : Δ_N → ℝ^d` the number
of unordered Tverberg partitions is at least `(q k! s! / r!) binom(N + 1, s (d + 1))` divided by the
coefficient of `u ^ (N + 1 - s (d + 1))` in the polynomial `(1 + u) ^ (N + 1 - 2 ⌊(N + 1) / 2⌋) (1 +
2 u + ((α + 1) / q) u ^ 2) ^ ⌊(N + 1) / 2⌋`. The coefficient is positive by
`IsDecomposition.coeff_pos`. -/
theorem averaged_le_tverbergCount (hp : p.Prime) (hα : 1 ≤ α) (hk : 1 ≤ k)
    (hr : r = k * p ^ α + s) (hd : 1 ≤ d) (hN : N = (d + 1) * (r - 1))
    (a : (Fin (N + 1) → ℝ) →ᵃ[ℝ] (Fin d → ℝ)) :
    (p : ℝ) ^ α * k.factorial * s.factorial / r.factorial * (N + 1).choose (s * (d + 1)) *
      (((1 + Polynomial.X) ^ (N + 1 - 2 * ((N + 1) / 2)) *
        (1 + 2 * Polynomial.X + Polynomial.C ((α + 1) / (p : ℝ) ^ α) * Polynomial.X ^ 2) ^
          ((N + 1) / 2)).coeff (N + 1 - s * (d + 1)))⁻¹ ≤ (tverbergCount r a : ℝ) := by
  subst hN
  exact averagedBound_le_tverbergCount ⟨hp, hα, hk, hr⟩ hd rfl a

/-- **Theorem 1.4 of arXiv:2610.32086.** Let `r = k q + s` with a prime power `q = p ^ α`, `k ≥ 1`
and `s ≥ 0`, let `d ≥ 1` and `N = (d + 1) (r - 1)`. Every affine map `a : Δ_N → ℝ^d` has at least
`(q / r!) (q / (α + 1)) ^ ⌈(r - 1 - 2 s) (d + 1) / 2⌉` unordered Tverberg partitions. The exponent
is an integer that can be negative. -/
theorem le_tverbergCount (hp : p.Prime) (hα : 1 ≤ α) (hk : 1 ≤ k) (hr : r = k * p ^ α + s)
    (hd : 1 ≤ d) (hN : N = (d + 1) * (r - 1)) (a : (Fin (N + 1) → ℝ) →ᵃ[ℝ] (Fin d → ℝ)) :
    (p : ℝ) ^ α / r.factorial *
        ((p : ℝ) ^ α / (α + 1)) ^ ⌈((r : ℝ) - 1 - 2 * s) * (d + 1) / 2⌉ ≤ tverbergCount r a :=
  (blockBound_le_averagedBound ⟨hp, hα, hk, hr⟩).trans
    (averagedBound_le_tverbergCount ⟨hp, hα, hk, hr⟩ hd hN a)

/-- **Corollary 1.5 of arXiv:2610.32086.** Let `r ≥ 2`, `d ≥ 1` and `N = (d + 1) (r - 1)`, and let
`b(r) = p ^ α` be the largest prime power that divides `r`. Every affine map `a : Δ_N → ℝ^d` has at
least `(b(r) / r!) (b(r) / (α + 1)) ^ ⌈N / 2⌉` unordered Tverberg partitions. -/
theorem largestPrimePower_le_tverbergCount (hr : 2 ≤ r) (hp : p.Prime)
    (hb : largestPrimePower r = p ^ α) (hd : 1 ≤ d) (hN : N = (d + 1) * (r - 1))
    (a : (Fin (N + 1) → ℝ) →ᵃ[ℝ] (Fin d → ℝ)) :
    (largestPrimePower r : ℝ) / r.factorial *
        ((largestPrimePower r : ℝ) / (α + 1)) ^ ⌈(N : ℝ) / 2⌉₊ ≤ tverbergCount r a := by
  obtain ⟨h1, k, hk⟩ := largestPrimePower_spec hr
  rw [hb] at h1 hk ⊢
  have hα : 1 ≤ α := by
    rcases α.eq_zero_or_pos with rfl | h
    · exact absurd h1 (by simp [not_isPrimePow_one])
    · exact h
  have hk1 : 1 ≤ k := by
    rcases k.eq_zero_or_pos with rfl | h
    · simp only [mul_zero] at hk
      omega
    · exact h
  have h2 := le_tverbergCount (s := 0) hp hα hk1 (by rw [hk, mul_comm, add_zero]) hd hN a
  have h3 : ((r : ℝ) - 1 - 2 * (0 : ℕ)) * (d + 1) / 2 = (N : ℝ) / 2 := by
    rw [hN, Nat.cast_mul, Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [h3, ← Int.natCast_ceil_eq_ceil (by positivity), zpow_natCast] at h2
  exact_mod_cast h2

/-- **Corollary 1.6 of arXiv:2610.32086, first part.** Let `r = k q + s` be a decomposition at which
the maximum `β_r` is attained. Every affine map `a : Δ_N → ℝ^d`, `N = (d + 1) (r - 1)`, has at least
`(q / r!) β_r ^ (d + 1)` unordered Tverberg partitions. Such a decomposition exists by
`isGreatest_blockRate`. -/
theorem mul_blockRate_pow_le_tverbergCount (h : IsDecomposition r p α k s)
    (hβ : blockRate r = ((p : ℝ) ^ α / (α + 1)) ^ (((r : ℝ) - 1 - 2 * s) / 2)) (hd : 1 ≤ d)
    (hN : N = (d + 1) * (r - 1)) (a : (Fin (N + 1) → ℝ) →ᵃ[ℝ] (Fin d → ℝ)) :
    (p : ℝ) ^ α / r.factorial * blockRate r ^ (d + 1) ≤ tverbergCount r a := by
  rw [hβ]
  exact (mul_blockRate_pow_le_averagedBound h).trans (averagedBound_le_tverbergCount h hd hN a)

theorem averagedBound_le_minTverbergCount (h : IsDecomposition r p α k s) (hd : 1 ≤ d) :
    averagedBound r d p α k s ≤ minTverbergCount r d := by
  obtain ⟨a, ha⟩ := ciInf_mem fun a : (Fin ((d + 1) * (r - 1) + 1) → ℝ) →ᵃ[ℝ] (Fin d → ℝ) =>
    tverbergCount r a
  rw [minTverbergCount, ← ha]
  exact averagedBound_le_tverbergCount h hd rfl a

/-- **Corollary 1.10 of arXiv:2610.32086.** For `r ≥ 3` the lower limit of `Tv_r(d) ^ (1 / d)` is at
least `max {β_r, β'_r}`. -/
theorem max_blockRate_averagedRate_le_liminf (hr : 3 ≤ r) :
    max (blockRate r) (averagedRate r) ≤
      liminf (fun d : ℕ => (minTverbergCount r d : ℝ) ^ (1 / (d : ℝ))) atTop :=
  max_rate_le_liminf hr (fun _ _ _ _ h _ hd => averagedBound_le_minTverbergCount h hd)
    (isBoundedUnder_minTverbergCount r)

/-- **Corollary 1.6 of arXiv:2610.32086, second part.** For `r ≥ 3`,
`1 < β_r ≤ liminf Tv_r(d) ^ (1 / d) ≤ limsup Tv_r(d) ^ (1 / d) ≤ (r - 1)!`. -/
theorem blockRate_le_liminf_limsup_le (hr : 3 ≤ r) :
    1 < blockRate r ∧
      blockRate r ≤ liminf (fun d : ℕ => (minTverbergCount r d : ℝ) ^ (1 / (d : ℝ))) atTop ∧
      liminf (fun d : ℕ => (minTverbergCount r d : ℝ) ^ (1 / (d : ℝ))) atTop ≤
        limsup (fun d : ℕ => (minTverbergCount r d : ℝ) ^ (1 / (d : ℝ))) atTop ∧
      limsup (fun d : ℕ => (minTverbergCount r d : ℝ) ^ (1 / (d : ℝ))) atTop ≤
        ((r - 1).factorial : ℝ) := by
  have h1 : IsBoundedUnder (· ≥ ·) atTop
      fun d : ℕ => (minTverbergCount r d : ℝ) ^ (1 / (d : ℝ)) :=
    isBoundedUnder_of ⟨0, fun d => by positivity⟩
  refine ⟨one_lt_blockRate hr, (le_max_left _ _).trans (max_blockRate_averagedRate_le_liminf hr),
    liminf_le_limsup (isBoundedUnder_minTverbergCount r) h1,
    limsup_le_of_le h1.isCoboundedUnder_le ?_⟩
  filter_upwards [eventually_ge_atTop 1] with d hd
  have h2 : (minTverbergCount r d : ℝ) ≤ ((r - 1).factorial : ℝ) ^ d := by
    exact_mod_cast minTverbergCount_le (by omega) d
  refine (Real.rpow_le_rpow (by positivity) h2 (by positivity)).trans_eq ?_
  rw [one_div, Real.pow_rpow_inv_natCast (by positivity) (by omega)]

end TopComb.TverbergCounts

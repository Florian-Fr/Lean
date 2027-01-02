module

public import SteinEquidissection.Flows

/-!
# Flows with rational values

This file contains Remark 4 of arXiv:2611.20240. For `K = ℚ` Theorem 3 is equivalent to the theorem
of Rudenko that the number of the vertices of minimal weight is even: for finitely many rational
numbers with the same valuation `m`, the valuation of the sum is larger than `m` if and only if
their number is even. The reason is that `1` is the only nonzero element of the residue field.

## Main results

* `SteinEquidissection.valuation_sum_lt_iff_even`: sums of rational numbers with the same value.
* `SteinEquidissection.remark_4`, `SteinEquidissection.remark_4_iff`: Remark 4.

## References

* D. Krachun, *A proof of Stein's equidissection conjecture*, arXiv:2611.20240.
* D. Rudenko, *A property of trivalent graphs related to equidissections*, arXiv:1411.0285.
-/

@[expose] public section

open TopComb IsDedekindDomain NumberField

namespace SteinEquidissection

variable {ι V E Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] {ν : Valuation ℚ Γ₀}

theorem valuation_intCast_lt_one_iff (h2 : ν 2 < 1) (n : ℤ) : ν n < 1 ↔ Even n := by
  have hle (n : ℤ) : ν n ≤ 1 :=
    (ν.mem_valuationSubring_iff _).1 (intCast_mem ν.valuationSubring n)
  have hk (k : ℤ) : ν (2 * k) < 1 := by
    rw [map_mul]
    exact mul_lt_one_of_lt_of_le h2 (hle k)
  constructor
  · intro h
    by_contra hn
    obtain ⟨k, rfl⟩ := Int.not_even_iff_odd.1 hn
    have h1 : ν (((2 * k + 1 : ℤ) : ℚ) - 2 * k) < 1 :=
      (ν.map_sub _ _).trans_lt (max_lt h (hk k))
    push_cast at h1
    rw [add_sub_cancel_left, map_one] at h1
    exact lt_irrefl _ h1
  · rintro ⟨k, rfl⟩
    rw [Int.cast_add, ← two_mul]
    exact hk k

/-- A rational number with the value `1` is congruent to `1`. -/
theorem valuation_sub_one_lt_one (h2 : ν 2 < 1) {a : ℚ} (ha : ν a = 1) : ν (a - 1) < 1 := by
  have hle (n : ℤ) : ν n ≤ 1 :=
    (ν.mem_valuationSubring_iff _).1 (intCast_mem ν.valuationSubring n)
  have hd : (a.den : ℚ) ≠ 0 := Nat.cast_ne_zero.2 a.den_nz
  have h1 : a * (a.den : ℤ) = a.num := by rw [Int.cast_natCast, Rat.mul_den_eq_num]
  have h3 : ν (a.num : ℚ) = ν ((a.den : ℤ) : ℚ) := by rw [← h1, map_mul, ha, one_mul]
  have h4 : ¬ Even (a.den : ℤ) := fun h => by
    have h5 := (valuation_intCast_lt_one_iff h2 _).1 (h3 ▸ (valuation_intCast_lt_one_iff h2 _).2 h)
    have h6 := Nat.dvd_gcd (Int.natAbs_even.2 h5).two_dvd ((Int.even_natCast _).1 h).two_dvd
    rw [a.reduced] at h6
    omega
  have h5 : ν ((a.den : ℤ) : ℚ) = 1 :=
    le_antisymm (hle _) (not_lt.1 fun h => h4 ((valuation_intCast_lt_one_iff h2 _).1 h))
  have h6 : ¬ Even a.num := fun h => by
    have h7 := (valuation_intCast_lt_one_iff h2 _).2 h
    rw [h3, h5] at h7
    exact lt_irrefl _ h7
  have h7 : a - 1 = ((a.num - (a.den : ℤ) : ℤ) : ℚ) / ((a.den : ℤ) : ℚ) := by
    rw [eq_div_iff (by exact_mod_cast hd), sub_mul, h1, one_mul, Int.cast_sub]
  rw [h7, map_div₀, h5, div_one, valuation_intCast_lt_one_iff h2]
  exact (Int.not_even_iff_odd.1 h6).sub_odd (Int.not_even_iff_odd.1 h4)

/-- **Sums of rational numbers with the same value** `M ≠ 0` under a valuation with `ν 2 < 1`: the
sum has a smaller value if and only if the number of summands is even. -/
theorem valuation_sum_lt_iff_even (h2 : ν 2 < 1) {s : Finset ι} {A : ι → ℚ} {M : Γ₀} (hM : M ≠ 0)
    (hA : ∀ v ∈ s, ν (A v) = M) : ν (∑ v ∈ s, A v) < M ↔ Even s.card := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨v₀, hv₀⟩
  · simpa using zero_lt_iff.2 hM
  have h0 : A v₀ ≠ 0 := fun h => hM (by rw [← hA v₀ hv₀, h, map_zero])
  have h1 : ν (∑ v ∈ s, (A v / A v₀ - 1)) < 1 := ν.map_sum_lt one_ne_zero fun v hv =>
    valuation_sub_one_lt_one h2 (by rw [map_div₀, hA v hv, hA v₀ hv₀, div_self hM])
  rw [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_const, nsmul_one] at h1
  have h3 : ν (∑ v ∈ s, A v) < M ↔ ν ((∑ v ∈ s, A v) / A v₀) < 1 := by
    rw [map_div₀, hA v₀ hv₀, div_lt_one₀ (zero_lt_iff.2 hM)]
  rw [h3, ← Int.even_natCast, ← valuation_intCast_lt_one_iff h2, Int.cast_natCast]
  constructor <;> intro h
  · simpa using (ν.map_sub _ _).trans_lt (max_lt h h1)
  · simpa using (ν.map_add _ _).trans_lt (max_lt h1 h)

variable {𝔭 : HeightOneSpectrum (𝓞 ℚ)}

/-- **Remark 4 of arXiv:2611.20240, the equivalence.** For finitely many rational numbers with the
same valuation `m < ∞` at the prime ideal over `2`, the valuation of the sum is larger than `m` if
and only if the number of summands is even. -/
theorem remark_4_iff (h2 : (2 : 𝓞 ℚ) ∈ 𝔭.asIdeal) {s : Finset ι} {A : ι → ℚ} {m : WithTop ℤ}
    (hm : m < ⊤) (hA : ∀ v ∈ s, order 𝔭 (A v) = m) :
    m < order 𝔭 (∑ v ∈ s, A v) ↔ Even s.card := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨v₀, hv₀⟩
  · simpa [order_zero] using hm
  have h3 : 𝔭.valuation ℚ (2 : ℚ) < 1 := by
    have h4 := (𝔭.valuation_lt_one_iff_mem (K := ℚ) 2).2 h2
    have h5 : algebraMap (𝓞 ℚ) ℚ 2 = 2 := map_ofNat _ 2
    exact h5 ▸ h4
  have h0 : A v₀ ≠ 0 := fun h => by
    rw [← hA v₀ hv₀, h, order_zero] at hm
    exact lt_irrefl _ hm
  rw [← valuation_sum_lt_iff_even h3 (A := A) ((map_ne_zero (𝔭.valuation ℚ)).2 h0) fun v hv => ?_,
    ← order_lt_order_iff, hA v₀ hv₀]
  have h4 := (hA v hv).trans (hA v₀ hv₀).symm
  exact le_antisymm (order_le_order_iff.1 h4.ge) (order_le_order_iff.1 h4.le)

open scoped Classical in
/-- **Remark 4 of arXiv:2611.20240** (D. Rudenko): for a flow with values in `ℚ²` on a trivalent
graph, the number of the vertices with the smallest `2`-adic valuation `m < ∞` of `A v` is even. -/
theorem remark_4 (h2 : (2 : 𝓞 ℚ) ∈ 𝔭.asIdeal) [Fintype V] [Fintype E] {Γ : Multigraph V E}
    (hΓ : ∀ v, Γ.degree v = 3) {f : E × Bool → ℚ × ℚ} (hf : IsFlow Γ f) {A : V → ℚ}
    (hA : IsVertexDet Γ f A) {m : WithTop ℤ} (hm : m = Finset.univ.inf fun v => order 𝔭 (A v))
    (hm0 : m < ⊤) : Even (Finset.univ.filter fun v => order 𝔭 (A v) = m).card :=
  (remark_4_iff h2 hm0 fun _ hv => (Finset.mem_filter.1 hv).2).1
    (theorem_3 𝔭 h2 hΓ hf hA hm hm0)

end SteinEquidissection

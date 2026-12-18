module

public import TopComb.Cohomology.Grassmann.ModTwoRaise
public import TopComb.Cohomology.Grassmann.ModTwoThree
public import TopComb.Cohomology.Grassmann.ModTwoThreeLower

public section

/-!
# Exact height of the sum of the roots in the alternant quotient

For ranks between two and half the ambient dimension, combine the two- and three-root
calculations with the two rank-raising operations. For a dyadic interval starting at
`2^(t+1)`, first use rank three in ambient dimension `2^t + 2`. Raise the rank to
`min (k - 1) (2^t)`, add the leading binary digit and then raise to the desired rank.
-/

noncomputable section

namespace TopComb.Geometry.ModTwoAlternant

open MvPolynomial Finset

/-- The height for `2 ≤ k ≤ n - k` and `2^s < n ≤ 2^(s+1)`. -/
@[expose] def interiorHeight (k n s : ℕ) : ℕ :=
  if k = 2 ∨ (k = 3 ∧ n = 2 ^ s + 1) then 2 ^ (s + 1) - 2 else 2 ^ (s + 1) - 1

private theorem raise_to {r d k n m : ℕ}
    (h : (∑ i, (X i : Roots r)) ^ m ∉ annihilator r d) (hr : r ≤ k) (hn : d + (k - r) ≤ n) :
    (∑ i, (X i : Roots k)) ^ m ∉ annihilator k n := by
  have he := sum_X_pow_notMem_annihilator_raise h (k - r)
  rw [Nat.add_sub_of_le hr] at he
  intro hm
  apply he
  rw [mem_annihilator, mem_truncation] at hm ⊢
  intro e he
  obtain ⟨i, hi⟩ := hm e he
  exact ⟨i, hn.trans hi⟩

private theorem two_le_of_six_le {n s : ℕ} (hn : 6 ≤ n) (hhi : n ≤ 2 ^ (s + 1)) : 2 ≤ s := by
  by_contra! h
  have hv : (2 : ℕ) ^ (s + 1) ≤ 2 ^ 2 := Nat.pow_le_pow_right (by decide) (by omega)
  norm_num at hv
  omega

/-- From rank four onwards, the power immediately below the general vanishing bound
survives throughout the range `k + k ≤ n`. -/
theorem sum_X_pow_notMem_annihilator_large {k n s : ℕ} (hk : 4 ≤ k) (hd : k + k ≤ n)
    (hlo : 2 ^ s < n) (hhi : n ≤ 2 ^ (s + 1)) :
    (∑ i, (X i : Roots k)) ^ (2 ^ (s + 1) - 1) ∉ annihilator k n := by
  have hs := two_le_of_six_le (by omega) hhi
  by_cases hs2 : s = 2
  · subst s
    exact raise_to (sum_X_pow_notMem_annihilator_three_regular 6 2 le_rfl le_rfl)
      (by omega) (by omega)
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
  have ht : 2 ≤ t := by omega
  have hpow : 4 ≤ 2 ^ t := Nat.pow_le_pow_right (by decide : 0 < 2) ht
  have hstep : 2 ^ (t + 1) = 2 ^ t * 2 := pow_succ _ _
  let r := min (k - 1) (2 ^ t)
  have hbase : (∑ i, (X i : Roots r)) ^ (2 ^ (t + 1) - 1) ∉ annihilator r (2 ^ (t + 1) - 1) :=
    raise_to (sum_X_pow_notMem_annihilator_three_regular _ t ht le_rfl)
      (by unfold r; omega) (by unfold r; omega)
  exact raise_to (sum_X_pow_notMem_annihilator_top_bit hbase)
    (by unfold r; omega) (by unfold r; omega)

theorem sum_X_pow_mem_annihilator_interior {k n s : ℕ} (hhi : n ≤ 2 ^ (s + 1)) :
    (∑ i, (X i : Roots k)) ^ (interiorHeight k n s + 1) ∈ annihilator k n := by
  unfold interiorHeight
  split
  next he =>
    rw [show 2 ^ (s + 1) - 2 + 1 = 2 ^ (s + 1) - 1 by
      have hp : 1 ≤ 2 ^ s := Nat.one_le_two_pow
      rw [pow_succ]
      omega]
    rcases he with rfl | ⟨rfl, rfl⟩
    · exact sum_X_pow_mem_annihilator_two n s hhi
    · exact sum_X_pow_mem_annihilator_three s
  next =>
    rw [Nat.sub_add_cancel Nat.one_le_two_pow]
    exact sum_X_pow_mem_annihilator k n (s + 1) hhi

theorem sum_X_pow_notMem_annihilator_interior {k n s : ℕ} (hk : 2 ≤ k) (hd : k + k ≤ n)
    (hlo : 2 ^ s < n) (hhi : n ≤ 2 ^ (s + 1)) :
    (∑ i, (X i : Roots k)) ^ interiorHeight k n s ∉ annihilator k n := by
  unfold interiorHeight
  split
  next he =>
    rcases he with rfl | ⟨rfl, rfl⟩
    · exact sum_X_pow_notMem_annihilator_two n s hlo
    · exact sum_X_pow_notMem_annihilator_three s (two_le_of_six_le hd hhi)
  next he =>
    by_cases hk3 : k = 3
    · subst k
      exact sum_X_pow_notMem_annihilator_three_regular n s (two_le_of_six_le hd hhi) (by omega)
    · exact sum_X_pow_notMem_annihilator_large (by omega) hd hlo hhi

/-- Exact power criterion in the mod-two alternant quotient for all interior ranks
up to half the ambient dimension. -/
theorem sum_X_pow_ne_zero_iff_interior {k n s : ℕ} (hk : 2 ≤ k) (hd : k + k ≤ n)
    (hlo : 2 ^ s < n) (hhi : n ≤ 2 ^ (s + 1)) (m : ℕ) :
    (Ideal.Quotient.mk (annihilator k n) (∑ i, (X i : Roots k))) ^ m ≠ 0 ↔
      m ≤ interiorHeight k n s := by
  rw [← map_pow, ne_eq, Ideal.Quotient.eq_zero_iff_mem]
  constructor
  · intro h
    by_contra! hm
    apply h
    have hle : interiorHeight k n s + 1 ≤ m := hm
    rw [← Nat.sub_add_cancel hle, pow_add]
    exact Ideal.mul_mem_left _ _ (sum_X_pow_mem_annihilator_interior hhi)
  · intro hm h
    apply sum_X_pow_notMem_annihilator_interior hk hd hlo hhi
    rw [← Nat.sub_add_cancel hm, pow_add]
    exact Ideal.mul_mem_left _ _ h

end TopComb.Geometry.ModTwoAlternant

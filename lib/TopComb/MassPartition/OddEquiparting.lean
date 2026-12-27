module

public import TopComb.MassPartition.MomentCurve.ReferenceK
public import TopComb.Index.Hyperoctahedral.ExistsZero
public import TopComb.Combinatorics.GrayCodeValues
public import TopComb.MassPartition.Reductions

/-!
# The bound of Avis and Ramos from an odd number of equiparting matrices

If `(k + 1) d = (2^{k+1} − 1) j + ℓ` with `ℓ < d` and the number `numEquiparting j (k + 1) d ℓ`
of `ℓ`-equiparting matrices is odd, then any `j` masses on `ℝ^d` have a common equipartition by
`k + 1` affine hyperplanes (`massEquipartPropK_of_odd`): the test map of the masses is a
shielded `W_{k+1}`-map (`isShieldedK_testMap`), and the reference map on the cell `θ_{k,ℓ}`
(`exists_isReferenceK`) forces it to have a zero (`exists_zero_of_isReferenceK`).

* `massDelta_eq_ramosBound_of_odd`: arXiv:1509.02959, Theorem 1.4 (for every `k ≥ 1`): if the
  number of `ℓ`-equiparting matrices for `d = ⌈(2^k − 1) j/k⌉` and `ℓ = d k − (2^k − 1) j` is odd,
  then `Δ(j, k) = ⌈(2^k − 1) j/k⌉`.
* `massDelta_two_three`, `massDelta_four_three`: arXiv:1509.02959, Theorem 1.6,
  `Δ(2, 3) = 5` and `Δ(4, 3) = 10`, from the counts `13` and `2015` (Proposition 4.8 and
  Enumeration 4.9).
* `four_le_massDelta_one_four`, `massDelta_one_four_le`, `eight_le_massDelta_two_four`,
  `massDelta_two_four_le`: arXiv:1509.02959, Corollary 1.7, `4 ≤ Δ(1, 4) ≤ 5` and
  `8 ≤ Δ(2, 4) ≤ 10` (`Δ(1, 4) = 5` is proved in
  `FourHyperplanes/Main.lean`).
-/

@[expose] public section

noncomputable section

open MeasureTheory TopComb.Products TopComb.GrayCode TopComb.Hyperoctahedral

namespace TopComb.MassPartition

variable {d j k : ℕ}

/-- Test maps of masses are shielded. -/
theorem isShieldedK_testMap {μ : Fin j → Measure (E d)} (hμ : ∀ l, IsMass (μ l)) :
    IsShieldedK (testMap (k := k) μ) := fun x r s hrs e l => by
  rw [walsh_testMap_of_eq hμ hrs e l]
  exact measureReal_nonneg

/-- **Equipartitions from an odd number of equiparting matrices**: if
`(k + 1) d = (2^{k+1} − 1) j + ℓ` with `ℓ < d` and the number of `ℓ`-equiparting matrices is odd,
then any `j` masses on `ℝ^d` have a common equipartition by `k + 1` affine hyperplanes. -/
theorem massEquipartPropK_of_odd {ℓ : Fin d} (hd : (k + 1) * d = (2 ^ (k + 1) - 1) * j + ℓ)
    (hodd : Odd (numEquiparting j (k + 1) d ℓ)) : MassEquipartPropK j (k + 1) d := by
  intro μ hμ
  obtain ⟨a, b, href⟩ := exists_isReferenceK hd hodd
  obtain ⟨x, hx⟩ := exists_zero_of_isReferenceK (one_le_j_of_dim hd) hd href
    (isWkMapOn_testMap hμ) (isShieldedK_testMap hμ)
  exact exists_isEquipartitionK_of_testMap_eq_zero (by have := ℓ.isLt; omega) hμ hx

/-- `k (k − 1) ≤ 2^k − 1`. -/
theorem mul_pred_le_two_pow_sub_one (k : ℕ) : k * (k - 1) ≤ 2 ^ k - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h2 : 2 * k ≤ 2 ^ k := by
      clear ih
      induction k with
      | zero => simp
      | succ k ih' =>
        rcases Nat.eq_zero_or_pos k with rfl | hk
        · simp
        · have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
          rw [pow_succ]
          omega
    have hp : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    rw [pow_succ, Nat.add_sub_cancel]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · have e : (k + 1) * k = k * (k - 1) + 2 * k := by
        rcases k with _ | k
        · omega
        · simp only [Nat.add_sub_cancel]
          ring
      omega

/-- For `k ≥ 1` and `j ≥ 1`, the number `ℓ = d k − (2^k − 1) j` with `d = ⌈(2^k − 1) j/k⌉` is
less than `d`. -/
theorem ramosBound_mul_sub_lt {j k : ℕ} (hk : 1 ≤ k) (hj : 1 ≤ j) :
    ramosBound j k * k - (2 ^ k - 1) * j < ramosBound j k := by
  set D := ramosBound j k with hD
  set N := 2 ^ k - 1 with hN
  have hD1 : 1 ≤ D := hk.trans (le_ramosBound hj)
  have h1 : N * j ≤ k * D := (ramosBound_le_iff hk).mp le_rfl
  have h2 : k * D < N * j + k := by
    by_contra h
    push Not at h
    have : N * j ≤ k * (D - 1) := by
      rw [Nat.mul_sub_one]
      omega
    have := (ramosBound_le_iff (j := j) (d := D - 1) hk).mpr this
    omega
  have hkk := mul_pred_le_two_pow_sub_one k
  rw [← hN] at hkk
  rw [Nat.mul_comm D k]
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hkk
  by_contra hcon
  push Not at hcon
  have hc : N * j ≤ m * D := by
    have : (m + 1) * D = m * D + D := by ring
    omega
  have hNj : N ≤ N * j := Nat.le_mul_of_pos_right N hj
  have e1 : m * ((m + 1) * D) < m * (N * j + (m + 1)) ∨ m = 0 := by
    rcases Nat.eq_zero_or_pos m with h | h
    · exact Or.inr h
    · exact Or.inl (Nat.mul_lt_mul_of_pos_left h2 h)
  rcases e1 with e1 | rfl
  · have e2 : (m + 1) * (N * j) ≤ (m + 1) * (m * D) := Nat.mul_le_mul_left _ hc
    nlinarith
  · simp at hc
    have : 1 ≤ N * j := by
      have : 1 ≤ N := by rw [hN]; simp
      exact this.trans hNj
    omega

/-- **arXiv:1509.02959, Theorem 1.4**: for `k ≥ 1` and `j ≥ 1`, let `d = ⌈(2^k − 1) j/k⌉` and
`ℓ = d k − (2^k − 1) j`. If the number of `ℓ`-equiparting matrices is odd, then
`Δ(j, k) = ⌈(2^k − 1) j/k⌉`. -/
theorem massDelta_eq_ramosBound_of_odd {j k : ℕ} (hk : 1 ≤ k) (hj : 1 ≤ j)
    (hodd : Odd (numEquiparting j k (ramosBound j k) (ramosBound j k * k - (2 ^ k - 1) * j))) :
    massDelta j k = ramosBound j k := by
  set D := ramosBound j k with hD
  have hlt := ramosBound_mul_sub_lt hk hj
  rw [← hD] at hlt
  have h1 : (2 ^ k - 1) * j ≤ k * D := (ramosBound_le_iff hk).mp le_rfl
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  let ℓ : Fin D := ⟨D * (k + 1) - (2 ^ (k + 1) - 1) * j, hlt⟩
  have hdim : (k + 1) * D = (2 ^ (k + 1) - 1) * j + (ℓ : ℕ) := by
    simp only [ℓ, Nat.mul_comm D (k + 1)]
    omega
  exact massDelta_eq_of_le_ramosBound hk (massEquipartPropK_of_odd hdim hodd) le_rfl

/-- `⌈(2^k − 1) j/k⌉ = v` from `(2^k − 1) j ≤ k v < (2^k − 1) j + k`. -/
theorem ramosBound_eq_of_le_of_lt {j k v : ℕ} (hk : 1 ≤ k) (h1 : (2 ^ k - 1) * j ≤ k * v)
    (h2 : k * v < (2 ^ k - 1) * j + k) : ramosBound j k = v := by
  refine le_antisymm ((ramosBound_le_iff hk).mpr h1) ?_
  by_contra hlt
  push Not at hlt
  have h := (ramosBound_le_iff (j := j) (d := v - 1) hk).mp (by omega)
  have hkv : k ≤ k * v := Nat.le_mul_of_pos_right k (by omega)
  rw [Nat.mul_sub_one] at h
  omega

theorem ramosBound_two_three : ramosBound 2 3 = 5 :=
  ramosBound_eq_of_le_of_lt (by norm_num) (by norm_num) (by norm_num)

theorem ramosBound_four_three : ramosBound 4 3 = 10 :=
  ramosBound_eq_of_le_of_lt (by norm_num) (by norm_num) (by norm_num)

theorem ramosBound_one_four : ramosBound 1 4 = 4 :=
  ramosBound_eq_of_le_of_lt (by norm_num) (by norm_num) (by norm_num)

theorem ramosBound_two_four : ramosBound 2 4 = 8 :=
  ramosBound_eq_of_le_of_lt (by norm_num) (by norm_num) (by norm_num)

/-- **arXiv:1509.02959, Theorem 1.6**: `Δ(2, 3) = 5`. -/
theorem massDelta_two_three : massDelta 2 3 = 5 := by
  rw [massDelta_eq_ramosBound_of_odd (by norm_num) (by norm_num), ramosBound_two_three]
  rw [ramosBound_two_three, show 5 * 3 - (2 ^ 3 - 1) * 2 = 1 by norm_num,
    numEquiparting_two_three]
  decide

/-- **arXiv:1509.02959, Theorem 1.6**: `Δ(4, 3) = 10`. -/
theorem massDelta_four_three : massDelta 4 3 = 10 := by
  rw [massDelta_eq_ramosBound_of_odd (by norm_num) (by norm_num), ramosBound_four_three]
  rw [ramosBound_four_three, show 10 * 3 - (2 ^ 3 - 1) * 4 = 2 by norm_num,
    numEquiparting_four_three]
  decide

/-- **arXiv:1509.02959, Corollary 1.7**: `4 ≤ Δ(1, 4)`. -/
theorem four_le_massDelta_one_four : 4 ≤ massDelta 1 4 := by
  have := ramosBound_le_massDelta 1 (k := 4) (by norm_num)
  rwa [ramosBound_one_four] at this

/-- **arXiv:1509.02959, Corollary 1.7**: `Δ(1, 4) ≤ 5`. -/
theorem massDelta_one_four_le : massDelta 1 4 ≤ 5 := by
  have := massDelta_succ_le_two_mul 1 (k := 3) (by norm_num)
  rwa [show 2 * 1 = 2 by norm_num, massDelta_two_three] at this

/-- **arXiv:1509.02959, Corollary 1.7**: `8 ≤ Δ(2, 4)`. -/
theorem eight_le_massDelta_two_four : 8 ≤ massDelta 2 4 := by
  have := ramosBound_le_massDelta 2 (k := 4) (by norm_num)
  rwa [ramosBound_two_four] at this

/-- **arXiv:1509.02959, Corollary 1.7**: `Δ(2, 4) ≤ 10`. -/
theorem massDelta_two_four_le : massDelta 2 4 ≤ 10 := by
  have := massDelta_succ_le_two_mul 2 (k := 3) (by norm_num)
  rwa [show 2 * 2 = 4 by norm_num, massDelta_four_three] at this

end TopComb.MassPartition

module

public import TopComb.ConfigurationBundle.DualClasses
public import TopComb.RegularMaps.BinaryDigits

/-!
# Notation

The numbers and characteristic classes that occur in P. V. M. Blagojević, F. R. Cohen,
M. C. Crabb, W. Lück and G. M. Ziegler, *Equivariant cohomology of configuration spaces mod 2: the
state of the art*, Lecture Notes in Mathematics 2282, Springer, 2021. All numbers of sections,
theorems and formulas in this package are those of the second version of arXiv:2004.12350.

* `α k` is the number of ones in the binary expansion of `k`, `ε k` the remainder of `k` modulo two,
  and `γ d = ⌊log₂ d⌋ + 1`, so that `2^{γ(d)-1} ≤ d < 2^{γ(d)}`;
* `TopComb.configurationBundle d k` is the vector bundle `ξ_{ℝ^d,k}` over the space `F(ℝ^d,k)/𝔖_k`
  of unordered configurations; its total space is homeomorphic to `F(ℝ^d,k) ×_{𝔖_k} ℝ^k`
  (`TopComb.Configuration.homeomorphTotalSpace`);
* `dualXi d k i`, `dualXiMultiple d l i` and `dualXiProduct d k l i` are the dual Stiefel–Whitney
  classes of degree `i` of the bundles `ξ_{ℝ^d,k}`, `ξ_{ℝ^d,l}^{⊕(d+1)}` and
  `ξ_{ℝ^d,k} × ξ_{ℝ^d,l}^{⊕(d+1)}`.
-/

@[expose] public section

noncomputable section

namespace ConfigurationSpacesModTwo

open TopComb TopComb.Configuration

/-- The number `α(k)` of ones in the binary expansion of `k`. -/
abbrev α (k : ℕ) : ℕ := (Nat.digits 2 k).sum

/-- The remainder `ε(k)` of `k` modulo two. -/
abbrev ε (k : ℕ) : ℕ := k % 2

/-- The number `γ(d) = ⌊log₂ d⌋ + 1`. -/
abbrev γ (d : ℕ) : ℕ := Nat.log 2 d + 1

theorem α_le (k : ℕ) : α k ≤ k := Nat.digit_sum_le 2 k

theorem one_le_α {k : ℕ} (hk : 1 ≤ k) : 1 ≤ α k := by
  rw [α, RegularMaps.sum_digits_two]
  refine List.length_pos_iff.2 fun h ↦ ?_
  have h1 := Nat.sum_map_two_pow_bitIndices k
  rw [h] at h1
  exact absurd h1 (Nat.ne_of_lt hk)

theorem lt_two_pow_γ (d : ℕ) : d < 2 ^ γ d := Nat.lt_pow_succ_log_self one_lt_two d

theorem two_pow_γ_le {d : ℕ} (hd : 1 ≤ d) : 2 ^ γ d ≤ 2 * d := by
  rw [pow_succ']
  exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega))

theorem ε_le_α (k : ℕ) : ε k ≤ α k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact Nat.zero_le _
  · rw [α, Nat.digits_def' one_lt_two hk, List.sum_cons]
    exact Nat.le_add_right _ _

/-- The number `c (k - ε(k)) / 2`, as a product. -/
theorem mul_sub_ε_div_two (c k : ℕ) : c * (k - ε k) / 2 = c * (k / 2) := by
  rw [show k - k % 2 = 2 * (k / 2) by omega, mul_left_comm]
  exact Nat.mul_div_cancel_left _ two_pos

/-- The number `c (k - ε(k)) / 2`, computed with integers. -/
theorem mul_sub_ε_div_two_int (c : ℤ) (k : ℕ) :
    c * ((k : ℤ) - (ε k : ℕ)) / 2 = c * ((k / 2 : ℕ) : ℤ) := by
  rw [show (k : ℤ) - (k % 2 : ℕ) = 2 * ((k / 2 : ℕ) : ℤ) by omega, mul_left_comm]
  exact Int.mul_ediv_cancel_left _ two_ne_zero

/-- The difference `k - α(k)`, computed with integers. -/
theorem cast_sub_α (k : ℕ) : ((k - α k : ℕ) : ℤ) = k - α k := Nat.cast_sub (α_le k)

/-- The difference `2^{γ(d)} - d - 1`, computed with integers. -/
theorem cast_two_pow_γ_sub (d : ℕ) : ((2 ^ γ d - d - 1 : ℕ) : ℤ) = 2 ^ γ d - d - 1 := by
  have h := lt_two_pow_γ d
  rw [Nat.sub_sub, Nat.cast_sub h]
  push_cast
  ring

/-- The dual Stiefel–Whitney class `w̄_i(ξ_{ℝ^d,k})`. -/
abbrev dualXi (d k i : ℕ) := (hasRank_configurationBundle d k).dualSW i

/-- The dual Stiefel–Whitney class `w̄_i(ξ_{ℝ^d,l}^{⊕(d+1)})`. -/
abbrev dualXiMultiple (d l i : ℕ) := ((hasRank_configurationBundle d l).copies (d + 1)).dualSW i

/-- The dual Stiefel–Whitney class `w̄_i(ξ_{ℝ^d,k} × ξ_{ℝ^d,l}^{⊕(d+1)})`. -/
abbrev dualXiProduct (d k l i : ℕ) := (hasRank_regularSkewConfigurationBundle d k l).dualSW i

end ConfigurationSpacesModTwo

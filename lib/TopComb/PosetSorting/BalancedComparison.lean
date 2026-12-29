module

public import TopComb.PosetSorting.ComparisonTrees
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic
import TopComb.Convex.MiddleHyperplanes
import TopComb.PosetSorting.OrderPolytopeVolume

/-!
# The efficient comparison theorem with the constant `1 / (2e)`

Let `r` be a partial ordering of a set with `n` elements, and let `e(r)` be the number of its linear
extensions. If `r` is not linear, then there are elements `a` and `b` such that both orderings
`r + (a, b)` and `r + (b, a)` have at least the part `(1 - 1 / n)ⁿ⁻¹ / 2 ≥ 1 / (2e)` of the linear
extensions of `r`. The number `1 / (2e) ≈ 0.184` is larger than the constant `e⁻² ≈ 0.135` of
`TopComb.PosetSorting.exists_exp_le_card_addPair_div_card`.

* `TopComb.PosetSorting.half_mul_pow_mul_card_le_card_addPair`: this holds for any two different
  elements whose heights differ by less than `1`.
* `TopComb.PosetSorting.exists_card_addPair_div_card_mem_Icc_exp_one`: the efficient comparison
  theorem of J. Kahn and N. Linial.
* `TopComb.PosetSorting.exists_sorts_depth_le_exp_one`,
  `TopComb.PosetSorting.exists_sorts_depth_le_ceil_logb_two`: sorting with at most
  `⌈log_{1/(1-δ)} e(r)⌉` comparisons for `δ = 1 / (2e)`, and with at most `⌈(7/2) log₂ e(r)⌉`
  comparisons.

The linear form `x b - x a` maps the order polytope of `r` onto `[-1, 1]`, and its value at the
centre of gravity is `(h(b) - h(a)) / (n + 1) > -1 / (n + 1)`. So the result follows from the bound
for hyperplanes near the centre of gravity of a convex body.

## References

* J. Kahn, N. Linial, *Balancing extensions via Brunn–Minkowski*, Combinatorica 11 (1991), 363–368.
* J. Matoušek, *Lectures on Discrete Geometry*, Theorem 12.3.1.
-/

@[expose] public section

open Finset MeasureTheory

namespace TopComb.PosetSorting

variable {X : Type*} [Fintype X] {r : X → X → Prop} {a b : X}

omit [Fintype X] in
/-- For incomparable elements `a` and `b` the difference `x b - x a` takes all values in `[-1, 1]`
on the order polytope. -/
private theorem image_sub_orderPolytope [IsPartialOrder X r] (h1 : ¬ r a b) (h2 : ¬ r b a) :
    ((LinearMap.proj b : (X → ℝ) →ₗ[ℝ] ℝ) - (LinearMap.proj a : (X → ℝ) →ₗ[ℝ] ℝ)) ''
      orderPolytope r = Set.Icc (-1) 1 := by
  set φ : (X → ℝ) →ₗ[ℝ] ℝ :=
    (LinearMap.proj b : (X → ℝ) →ₗ[ℝ] ℝ) - (LinearMap.proj a : (X → ℝ) →ₗ[ℝ] ℝ)
  have hφ (x : X → ℝ) : φ x = x b - x a := rfl
  have hup (c : X) : ({x | r c x} : Set X).indicator (1 : X → ℝ) ∈ orderPolytope r :=
    indicator_mem_orderPolytope.2 fun x y hx hxy => trans_of r (show r c x from hx) hxy
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨h3, h4⟩ := hx.1 a
    obtain ⟨h5, h6⟩ := hx.1 b
    rw [hφ]
    constructor <;> linarith
  · refine ((convex_orderPolytope r).linear_image φ).ordConnected.out ⟨_, hup a, ?_⟩ ⟨_, hup b, ?_⟩
    · simp [hφ, h1, refl_of r a]
    · simp [hφ, h2, refl_of r b]

/-- Let `a` and `b` be different elements of a partially ordered set with `n` elements whose heights
differ by less than `1`. At least the part `(1 - 1 / n)ⁿ⁻¹ / 2` of the linear extensions puts `a`
before `b`. -/
theorem half_mul_pow_mul_card_le_card_addPair [IsPartialOrder X r] (hab : a ≠ b)
    (h : |height r a - height r b| < 1) :
    1 / 2 * (1 - 1 / (Fintype.card X : ℝ)) ^ (Fintype.card X - 1) * #(linearExtensions r) ≤
      #(linearExtensions (addPair r a b)) := by
  obtain ⟨hr1, hr2⟩ := not_rel_of_abs_height_sub_lt_one hab h
  have hpo := isPartialOrder_addPair (r := r) hr2
  let φ : (X → ℝ) →ₗ[ℝ] ℝ :=
    (LinearMap.proj b : (X → ℝ) →ₗ[ℝ] ℝ) - (LinearMap.proj a : (X → ℝ) →ₗ[ℝ] ℝ)
  have hφ (x : X → ℝ) : φ x = x b - x a := rfl
  have hset : {x ∈ orderPolytope r | 0 ≤ φ x} = orderPolytope (addPair r a b) := by
    rw [orderPolytope_addPair]
    ext x
    simp [hφ]
  have hc : -1 / ((Fintype.card X : ℝ) + 1) ≤ φ (⨍ x in orderPolytope r, x) := by
    rw [average_orderPolytope, hφ, ← sub_div]
    gcongr
    linarith [(abs_lt.1 h).2]
  have hvol := half_mul_pow_mul_volume_pi_le (convex_orderPolytope r) (isCompact_orderPolytope r)
    φ (image_sub_orderPolytope hr1 hr2) hc
  rw [hset, volume_orderPolytope, volume_orderPolytope, ← mul_div_assoc] at hvol
  exact (div_le_div_iff_of_pos_right (by positivity)).1 hvol

/-- `(1 - 1 / n)ⁿ⁻¹ ≥ 1 / e` for `n ≥ 1`. -/
theorem one_div_exp_one_le_pow {n : ℕ} (hn : 1 ≤ n) :
    1 / Real.exp 1 ≤ (1 - 1 / (n : ℝ)) ^ (n - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [pow_zero, div_le_one (Real.exp_pos 1)]
    exact Real.one_le_exp zero_le_one
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have h1 : 1 - 1 / ((m + 1 : ℕ) : ℝ) = (1 + 1 / (m : ℝ))⁻¹ := by
    push_cast
    field_simp
    ring
  have h2 : (1 + 1 / (m : ℝ)) ^ m ≤ Real.exp 1 := by
    refine (pow_le_pow_left₀ (by positivity) ((add_comm _ _).trans_le
      (Real.add_one_le_exp (1 / m : ℝ))) _).trans_eq ?_
    rw [← Real.exp_nat_mul, mul_one_div_cancel hm'.ne']
  rw [h1, inv_pow, one_div]
  exact inv_anti₀ (by positivity) h2

/-- **Efficient comparisons.** Let `a` and `b` be different elements of a finite partially ordered
set whose heights differ by less than `1`. The part of the linear extensions that puts `a` before
`b` is at least `1 / (2e)` and at most `1 - 1 / (2e)`. -/
theorem card_addPair_div_card_mem_Icc_exp_one [IsPartialOrder X r] (hab : a ≠ b)
    (h : |height r a - height r b| < 1) :
    (#(linearExtensions (addPair r a b)) : ℝ) / #(linearExtensions r) ∈
      Set.Icc (1 / (2 * Real.exp 1)) (1 - 1 / (2 * Real.exp 1)) := by
  have h0 : (0 : ℝ) < #(linearExtensions r) := by exact_mod_cast card_linearExtensions_pos r
  have h1 := half_mul_pow_mul_card_le_card_addPair hab h
  have h2 := half_mul_pow_mul_card_le_card_addPair hab.symm (abs_sub_comm (height r a) _ ▸ h)
  have h3 : (#(linearExtensions (addPair r a b)) : ℝ) + #(linearExtensions (addPair r b a)) =
      #(linearExtensions r) := by exact_mod_cast card_linearExtensions_addPair_add hab
  have h4 : 1 / (2 * Real.exp 1) ≤
      1 / 2 * (1 - 1 / (Fintype.card X : ℝ)) ^ (Fintype.card X - 1) := by
    rw [← one_div_mul_one_div]
    exact mul_le_mul_of_nonneg_left (one_div_exp_one_le_pow (Fintype.card_pos_iff.2 ⟨a⟩))
      (by norm_num)
  have h5 := mul_le_mul_of_nonneg_right h4 h0.le
  rw [Set.mem_Icc, le_div_iff₀ h0, div_le_iff₀ h0]
  constructor <;> linarith

/-- **The efficient comparison theorem** of J. Kahn and N. Linial. If a partial ordering `r` of a
finite set is not linear, then there are incomparable elements `a` and `b` such that the part of the
linear extensions of `r` that puts `a` before `b` is at least `1 / (2e)` and at most `1 - 1 / (2e)`.
J. Matoušek, *Lectures on Discrete Geometry*, Theorem 12.3.1. -/
theorem exists_card_addPair_div_card_mem_Icc_exp_one [IsPartialOrder X r]
    (hr : ¬ IsLinearOrder X r) :
    ∃ a b, ¬ r a b ∧ ¬ r b a ∧
      (#(linearExtensions (addPair r a b)) : ℝ) / #(linearExtensions r) ∈
        Set.Icc (1 / (2 * Real.exp 1)) (1 - 1 / (2 * Real.exp 1)) := by
  obtain ⟨a, b, hab, h⟩ := exists_abs_height_sub_lt_one hr
  obtain ⟨h1, h2⟩ := not_rel_of_abs_height_sub_lt_one hab h
  exact ⟨a, b, h1, h2, card_addPair_div_card_mem_Icc_exp_one hab h⟩

/-! ### Sorting -/

private theorem one_div_two_mul_exp_one_mem :
    1 / (2 * Real.exp 1) ∈ Set.Icc (0.18 : ℝ) 0.5 := by
  have h1 := Real.exp_one_lt_d9
  have h2 := Real.one_le_exp (zero_le_one (α := ℝ))
  constructor
  · rw [le_div_iff₀ (by positivity)]
    linarith
  · rw [div_le_iff₀ (by positivity)]
    linarith

/-- **Sorting by efficient comparisons.** Every partial ordering `r` of a finite set can be sorted
with at most `⌈log_{1/(1-δ)} e(r)⌉` comparisons, where `δ = 1 / (2e)`. -/
theorem exists_sorts_depth_le_exp_one (r : X → X → Prop) [IsPartialOrder X r] :
    ∃ t : ComparisonTree X, t.Sorts r ∧
      t.depth ≤ ⌈Real.logb (1 / (1 - 1 / (2 * Real.exp 1))) #(linearExtensions r)⌉₊ := by
  obtain ⟨h1, h2⟩ := one_div_two_mul_exp_one_mem
  refine exists_sorts_depth_le (by linarith) (by linarith) (fun q _ hq => ?_) r
  obtain ⟨a, b, -, -, h⟩ := exists_card_addPair_div_card_mem_Icc_exp_one hq
  exact ⟨a, b, h⟩

/-- Every partial ordering `r` of a finite set can be sorted with at most `⌈(7/2) log₂ e(r)⌉`
comparisons, where `e(r)` is the number of its linear extensions. -/
theorem exists_sorts_depth_le_ceil_logb_two (r : X → X → Prop) [IsPartialOrder X r] :
    ∃ t : ComparisonTree X, t.Sorts r ∧
      t.depth ≤ ⌈7 / 2 * Real.logb 2 #(linearExtensions r)⌉₊ := by
  obtain ⟨t, ht, hd⟩ := exists_sorts_depth_le_exp_one r
  refine ⟨t, ht, hd.trans (Nat.ceil_mono ?_)⟩
  obtain ⟨h1, h2⟩ := one_div_two_mul_exp_one_mem
  set c := 1 / (1 - 1 / (2 * Real.exp 1)) with hc
  have hc1 : 1.2195 ≤ c := by
    rw [hc, le_div_iff₀ (by linarith)]
    linarith
  have hc2 : (2 : ℝ) ^ (2 : ℝ) ≤ c ^ (7 : ℝ) := by
    norm_cast
    exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hc1 7)
  have hc3 : Real.logb c 2 ≤ 7 / 2 := by
    have h3 := Real.logb_le_logb_of_le (by linarith : 1 < c) (by positivity) hc2
    rw [Real.logb_rpow (by linarith) (by linarith), Real.logb_rpow_eq_mul_logb_of_pos two_pos] at h3
    linarith
  rw [← Real.mul_logb two_ne_zero (by norm_num) (by norm_num) (a := c)]
  refine mul_le_mul_of_nonneg_right hc3 (Real.logb_nonneg one_lt_two ?_)
  exact_mod_cast card_linearExtensions_pos r

end TopComb.PosetSorting

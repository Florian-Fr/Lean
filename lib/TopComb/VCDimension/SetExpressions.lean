module

public import TopComb.Piercing.ManyNets
public import TopComb.VCDimension.Basic
public import TopComb.VCDimension.Inequalities

/-!
# The dimension of families of Boolean combinations

Let `Φ` be a Boolean function of `k` arguments, and let `𝓕 i`, `i = 1, …, k`, be families of subsets
of `X` of Vapnik–Chervonenkis dimension at most `d`. The sets `{x | Φ (x ∈ S 1, …, x ∈ S k)}` with
`S i ∈ 𝓕 i` are the values of a set-theoretic expression in `k` variables. They form a family of
dimension at most `8 k d ln k` for `k ≥ 2`.

* `TopComb.VCDimension.setExpressions`: the family.
* `TopComb.VCDimension.two_pow_card_le_of_isShattered`: a shattered set of `m` points satisfies
  `2 ^ m ≤ (C(m, 0) + ⋯ + C(m, d)) ^ k`.
* `TopComb.VCDimension.vcDimLE_setExpressions`: the bound for the dimension.
* `TopComb.VCDimension.vcDimLE_booleanCombinations_eval`: the sets in `ℝ^d` that are defined by a
  fixed Boolean combination of `k` polynomial inequalities of degree at most `D`.

## The proof

The trace of `{x | Φ (x ∈ S 1, …, x ∈ S k)}` on a set `A` is determined by the traces of the sets
`S i`. If `A` is shattered and has `m` elements, then `2 ^ m ≤ (e m / d) ^ (d k)`, that is,
`2 ^ u ≤ e k u` for `u = m / (d k)`. This does not hold for `u > 8 ln k`.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Proposition 10.3.3.
-/

@[expose] public section

open Finset TopComb.AbstractConvexity

namespace TopComb.VCDimension

variable {X ι : Type*} {𝓕 : ι → Set (Set X)} {A : Finset X} {d : ℕ}

/-- The sets `{x | Φ (x ∈ S i)_i}` with `S i ∈ 𝓕 i`, for a fixed Boolean function `Φ`. If `Φ` is
composed of conjunctions, disjunctions and negations, these are the values of the corresponding
expression with intersections, unions and complements. -/
def setExpressions (Φ : (ι → Prop) → Prop) (𝓕 : ι → Set (Set X)) : Set (Set X) :=
  {T | ∃ S : ι → Set X, (∀ i, S i ∈ 𝓕 i) ∧ T = {x | Φ fun i => x ∈ S i}}

/-- If a set of `m` points is shattered by the values of an expression in `k` variables from
families of dimension at most `d`, then `2 ^ m ≤ (C(m, 0) + ⋯ + C(m, d)) ^ k`. -/
theorem two_pow_card_le_of_isShattered [Fintype ι] (Φ : (ι → Prop) → Prop)
    (h : ∀ i, VCDimLE (𝓕 i) d) (hA : IsShattered (setExpressions Φ 𝓕) A) :
    2 ^ #A ≤ (∑ j ∈ range (d + 1), (#A).choose j) ^ Fintype.card ι := by
  classical
  let z : A → X := (↑)
  have h1 : #(indexTraces (setExpressions Φ 𝓕) z) = 2 ^ #A := by
    rw [← ncard_inter_eq, isShattered_iff_ncard_inter.1 hA]
  have h2 : indexTraces (setExpressions Φ 𝓕) z ⊆
      (Fintype.piFinset fun i => indexTraces (𝓕 i) z).image
        fun t => ({a | Φ fun i => a ∈ t i} : Finset A) := by
    intro B hB
    obtain ⟨_, ⟨S, hS, rfl⟩, hSB⟩ := mem_indexTraces.1 hB
    refine mem_image.2 ⟨fun i => {a | z a ∈ S i}, Fintype.mem_piFinset.2 fun i =>
      mem_indexTraces.2 ⟨S i, hS i, by simp⟩, ?_⟩
    ext a
    simpa using hSB a
  rw [← h1]
  refine (card_le_card h2).trans (card_image_le.trans ?_)
  rw [Fintype.card_piFinset]
  refine (prod_le_prod fun i _ => card_indexTraces_le (h i) z).trans_eq ?_
  rw [prod_const, card_univ, Fintype.card_coe]

/-- For `k ≥ 2` and `u > 8 ln k` the inequality `2 ^ u ≤ e k u` does not hold. -/
theorem exp_one_mul_lt_two_rpow {k : ℕ} (hk : 2 ≤ k) {u : ℝ} (hu : 8 * Real.log k < u) :
    Real.exp 1 * k * u < 2 ^ u := by
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hl2 : (0.69 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlk : Real.log 2 ≤ Real.log k := Real.log_le_log two_pos hk2
  set v := 8 * Real.log k with hv
  have hv0 : 5.5 < v := by linarith
  -- the inequality at `v = 8 ln k`
  have h1 : Real.exp 1 * Real.log k ≤ k := by
    have h2 := Real.add_one_le_exp (Real.log k - 1)
    rw [sub_add_cancel, Real.exp_sub, Real.exp_log hk0, le_div_iff₀ (Real.exp_pos 1)] at h2
    linarith
  have h2 : Real.exp 1 * k * v ≤ (k : ℝ) ^ 5 := by
    calc Real.exp 1 * k * v = 8 * (k * (Real.exp 1 * Real.log k)) := by rw [hv]; ring
      _ ≤ 2 ^ 3 * (k * k) := by
          have := mul_le_mul_of_nonneg_left h1 hk0.le
          linarith
      _ ≤ k ^ 3 * (k * k) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ zero_le_two hk2 3) (by positivity)
      _ = _ := by ring
  have h3 : (k : ℝ) ^ 5 ≤ 2 ^ v := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos hk0, Real.rpow_def_of_pos two_pos]
    refine Real.exp_le_exp.2 ?_
    push_cast
    nlinarith
  -- the growth from `v` to `u`
  have h4 : u ≤ v * 2 ^ (u - v) := by
    have h5 := Real.add_one_le_exp (Real.log 2 * (u - v))
    rw [← Real.rpow_def_of_pos two_pos] at h5
    have h6 : u - v ≤ v * (Real.log 2 * (u - v)) := by
      have h7 : 1 ≤ v * Real.log 2 := by nlinarith
      nlinarith
    nlinarith
  have h7 : u < v * 2 ^ (u - v) := by
    rcases h4.lt_or_eq with h5 | h5
    · exact h5
    · have h6 := Real.add_one_lt_exp (x := Real.log 2 * (u - v)) (by nlinarith)
      rw [← Real.rpow_def_of_pos two_pos] at h6
      have h7 : 1 ≤ v * Real.log 2 := by nlinarith
      nlinarith
  calc Real.exp 1 * k * u < Real.exp 1 * k * (v * 2 ^ (u - v)) :=
        mul_lt_mul_of_pos_left h7 (by positivity)
    _ = Real.exp 1 * k * v * 2 ^ (u - v) := by ring
    _ ≤ 2 ^ v * 2 ^ (u - v) :=
        mul_le_mul_of_nonneg_right (h2.trans h3) (Real.rpow_nonneg zero_le_two _)
    _ = 2 ^ u := by rw [← Real.rpow_add two_pos, add_sub_cancel]

/-- If `2 ^ m ≤ (C(m, 0) + ⋯ + C(m, d)) ^ k` and `k ≥ 2`, then `m ≤ 8 k d ln k`. -/
theorem le_mul_log_of_two_pow_le {m k : ℕ} (hk : 2 ≤ k)
    (h : 2 ^ m ≤ (∑ j ∈ range (d + 1), m.choose j) ^ k) : (m : ℝ) ≤ 8 * k * d * Real.log k := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have : m = 0 := by
      by_contra hm
      have h1 := Nat.one_lt_two_pow hm
      simp at h
      omega
    simp [this]
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hdk : (0 : ℝ) < d * k := by positivity
  by_contra! hlt
  have hu : 8 * Real.log k < m / (d * k) := by
    rw [lt_div_iff₀ hdk]
    linarith
  have hdm : d ≤ m := by
    have h1 : (0.69 : ℝ) < Real.log k := by
      linarith [Real.log_two_gt_d9, Real.log_le_log two_pos hk2]
    have h2 : (d : ℝ) * 1 ≤ d * (8 * k * Real.log k) :=
      mul_le_mul_of_nonneg_left (by nlinarith) hd0.le
    have h3 : (d : ℝ) ≤ m := by linarith
    exact_mod_cast h3
  have h1 : (2 : ℝ) ^ m ≤ ((Real.exp 1 * m / d) ^ d) ^ k := by
    refine le_trans (by exact_mod_cast h) (pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ k)
    rw [Nat.range_succ_eq_Iic]
    exact Piercing.sum_choose_le_exp_mul_div_pow hd hdm
  have h2 := exp_one_mul_lt_two_rpow hk hu
  have h3 : Real.exp 1 * k * (m / (d * k)) = Real.exp 1 * m / d := by field_simp
  rw [h3] at h2
  have h4 : ((2 : ℝ) ^ ((m : ℝ) / (d * k))) ^ (d * k) = 2 ^ m := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, ← Real.rpow_natCast]
    congr 1
    push_cast
    field_simp
  rw [← pow_mul, ← h4] at h1
  exact absurd h1 (not_le.2 (pow_lt_pow_left₀ h2 (by positivity)
    (Nat.mul_ne_zero hd.ne' (by omega))))

/-- **Set-theoretic expressions** (J. Matoušek, *Lectures on Discrete Geometry*,
Proposition 10.3.3). The values of an expression in `k ≥ 2` variables from families of dimension at
most `d` form a family of dimension at most `8 k d ln k`. -/
theorem vcDimLE_setExpressions [Fintype ι] (Φ : (ι → Prop) → Prop) (hι : 2 ≤ Fintype.card ι)
    (h : ∀ i, VCDimLE (𝓕 i) d) :
    VCDimLE (setExpressions Φ 𝓕) ⌊8 * Fintype.card ι * d * Real.log (Fintype.card ι)⌋₊ :=
  vcDimLE_iff.2 fun _ hA =>
    Nat.le_floor (le_mul_log_of_two_pow_le hι (two_pow_card_le_of_isShattered Φ h hA))

open MvPolynomial in
/-- **Sets of bounded description complexity.** For a fixed Boolean function `Φ` of `k ≥ 2`
arguments, the sets `{x | Φ (0 ≤ p 1 x, …, 0 ≤ p k x)}` for real polynomials `p i` in `d` variables
of degree at most `D` form a family of dimension at most `8 k C(d + D, d) ln k`. -/
theorem vcDimLE_booleanCombinations_eval (σ : Type*) [Fintype σ] [Fintype ι] (D : ℕ)
    (Φ : (ι → Prop) → Prop) (hι : 2 ≤ Fintype.card ι) :
    VCDimLE {S : Set (σ → ℝ) | ∃ p : ι → MvPolynomial σ ℝ, (∀ i, (p i).totalDegree ≤ D) ∧
      S = {x | Φ fun i => 0 ≤ eval x (p i)}}
      ⌊8 * Fintype.card ι * ((Fintype.card σ + D).choose (Fintype.card σ) : ℕ) *
        Real.log (Fintype.card ι)⌋₊ := by
  refine (vcDimLE_setExpressions Φ hι fun _ => vcDimLE_setOf_eval_nonneg σ D).anti ?_
  rintro _ ⟨p, hp, rfl⟩
  exact ⟨fun i => {x | 0 ≤ eval x (p i)}, fun i => ⟨p i, hp i, rfl⟩, rfl⟩

end TopComb.VCDimension

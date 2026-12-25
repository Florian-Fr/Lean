module

public import TopComb.TransformationGroups.BrieskornPages.JoinModel

/-!
# Coordinates of `ℂⁿ` adapted to the sign of `Im ∑ uⱼ^{aⱼ}`

For the exponents `a = 2, 3, 5` there are homeomorphisms `ψ = (p, q) : ℂ → ℝ × ℝ`, `ψ(0) = 0`, with

* `p(u) = 0`, `u ≠ 0` implies `Im u^a < 0`;
* `q(u) = 0`, `u ≠ 0` implies `Im u^a > 0`

(`TopComb.HasSignShear`, `TopComb.hasSignShear_two`, `TopComb.hasSignShear_three`,
`TopComb.hasSignShear_five`). They are compositions of two shears,
`x + iy ↦ (x', y - μ(x'))`, `x' = x - l(y)`. The product over the coordinates is a homeomorphism
`φ = (φ₁, φ₂) : ℂⁿ → ℝⁿ × ℝⁿ` with `φ₁ ≠ 0` at the points `u ≠ 0` with `Im ∑ uⱼ^{aⱼ} ≥ 0`, and
`φ₂ ≠ 0` at those with `Im ∑ uⱼ^{aⱼ} ≤ 0` (`TopComb.exists_adapted_homeomorph`).
-/

@[expose] public section

noncomputable section

open Set Topology

namespace TopComb

/-- **The shear homeomorphism** `x + iy ↦ (x', y - μ(x'))`, `x' = x - l(y)`. -/
def shear (l μ : C(ℝ, ℝ)) : ℂ ≃ₜ ℝ × ℝ where
  toFun z := (z.re - l z.im, z.im - μ (z.re - l z.im))
  invFun p := ⟨p.1 + l (p.2 + μ p.1), p.2 + μ p.1⟩
  left_inv z := by
    refine Complex.ext ?_ ?_
    · change z.re - l z.im + l (z.im - μ (z.re - l z.im) + μ (z.re - l z.im)) = z.re
      rw [sub_add_cancel, sub_add_cancel]
    · exact sub_add_cancel _ _
  right_inv p := by
    refine Prod.ext ?_ ?_
    · exact add_sub_cancel_right _ _
    · change p.2 + μ p.1 - μ (p.1 + l (p.2 + μ p.1) - l (p.2 + μ p.1)) = p.2
      rw [add_sub_cancel_right, add_sub_cancel_right]
  continuous_toFun := by fun_prop
  continuous_invFun := by
    have h : Continuous fun p : ℝ × ℝ =>
        Complex.equivRealProdCLM.symm (p.1 + l (p.2 + μ p.1), p.2 + μ p.1) := by fun_prop
    exact h

/-- **Homeomorphisms `ψ = (p, q) : ℂ → ℝ²`** with `ψ(0) = 0` such that `Im u^a < 0` where `p = 0`,
and `Im u^a > 0` where `q = 0`, for `u ≠ 0`. -/
def HasSignShear (a : ℕ) : Prop :=
  ∃ ψ : ℂ ≃ₜ ℝ × ℝ, ψ 0 = 0 ∧ (∀ u, u ≠ 0 → (ψ u).1 = 0 → (u ^ a).im < 0) ∧
    ∀ u, u ≠ 0 → (ψ u).2 = 0 → 0 < (u ^ a).im

theorem ne_zero_im {x y : ℝ} (h : (⟨x, y⟩ : ℂ) ≠ 0) (hx : y = 0 → x = 0) : y ≠ 0 :=
  fun hy => h (Complex.ext (hx hy) hy)

/-- **The exponent `2`**: `l(y) = -y`, `μ(x) = x/2`. -/
theorem hasSignShear_two : HasSignShear 2 := by
  refine ⟨shear ⟨fun y => -y, by fun_prop⟩ ⟨fun x => x / 2, by fun_prop⟩, ?_, ?_, ?_⟩
  · exact Prod.ext (by simp [shear]) (by simp [shear])
  · rintro ⟨x, y⟩ h0 h
    change x - -y = 0 at h
    have hy := ne_zero_im h0 fun hy => by linarith
    have : ((⟨x, y⟩ : ℂ) ^ 2).im = 2 * x * y := by simp [sq]; ring
    rw [this]
    obtain rfl : x = -y := by linarith
    nlinarith [sq_pos_of_ne_zero hy]
  · rintro ⟨x, y⟩ h0 h
    change y - (x - -y) / 2 = 0 at h
    have hy := ne_zero_im h0 fun hy => by linarith
    have : ((⟨x, y⟩ : ℂ) ^ 2).im = 2 * x * y := by simp [sq]; ring
    rw [this]
    obtain rfl : x = y := by linarith
    nlinarith [sq_pos_of_ne_zero hy]

/-- **The exponent `3`**: `l(y) = 2 min(y, 0)`, `μ(x) = |x|`. -/
theorem hasSignShear_three : HasSignShear 3 := by
  have him : ∀ x y : ℝ, ((⟨x, y⟩ : ℂ) ^ 3).im = 3 * x ^ 2 * y - y ^ 3 := fun x y => by
    simp [pow_succ]
    ring
  refine ⟨shear ⟨fun y => 2 * min y 0, by fun_prop⟩ ⟨fun x => |x|, by fun_prop⟩, ?_, ?_, ?_⟩
  · exact Prod.ext (by simp [shear]) (by simp [shear])
  · rintro ⟨x, y⟩ h0 h
    change x - 2 * min y 0 = 0 at h
    rw [him]
    rcases le_total 0 y with hy | hy
    · rw [min_eq_right hy] at h
      obtain rfl : x = 0 := by linarith
      have := hy.lt_of_ne' (ne_zero_im h0 fun _ => rfl)
      have := pow_pos this 3
      linarith
    · rw [min_eq_left hy] at h
      have := hy.lt_of_ne (ne_zero_im h0 fun hy => by rw [hy] at h; linarith)
      obtain rfl : x = 2 * y := by linarith
      have := pow_pos (neg_pos.2 this) 3
      nlinarith
  · rintro ⟨x, y⟩ h0 h
    change y - |x - 2 * min y 0| = 0 at h
    rw [him]
    have hy : 0 ≤ y := by linarith [abs_nonneg (x - 2 * min y 0)]
    rw [min_eq_right hy, mul_zero, sub_zero] at h
    have hx : x ^ 2 = y ^ 2 := by rw [← sq_abs x, show |x| = y by linarith]
    have := hy.lt_of_ne' (ne_zero_im h0 fun hy => abs_eq_zero.1 (by linarith))
    have := pow_pos this 3
    rw [hx]
    nlinarith

/-- **The exponent `5`**: `l(y) = max(y, 0)`, `μ(x) = |x|/3`. -/
theorem hasSignShear_five : HasSignShear 5 := by
  have him : ∀ x y : ℝ, ((⟨x, y⟩ : ℂ) ^ 5).im = 5 * x ^ 4 * y - 10 * x ^ 2 * y ^ 3 + y ^ 5 :=
    fun x y => by
      simp [pow_succ]
      ring
  refine ⟨shear ⟨fun y => max y 0, by fun_prop⟩ ⟨fun x => |x| / 3, by fun_prop⟩, ?_, ?_, ?_⟩
  · exact Prod.ext (by simp [shear]) (by simp [shear])
  · rintro ⟨x, y⟩ h0 h
    change x - max y 0 = 0 at h
    rw [him]
    rcases le_total 0 y with hy | hy
    · rw [max_eq_left hy] at h
      have := hy.lt_of_ne' (ne_zero_im h0 fun hy => by linarith)
      obtain rfl : x = y := by linarith
      have := pow_pos this 5
      nlinarith
    · rw [max_eq_right hy] at h
      obtain rfl : x = 0 := by linarith
      have := hy.lt_of_ne (ne_zero_im h0 fun _ => rfl)
      have := pow_pos (neg_pos.2 this) 5
      nlinarith
  · rintro ⟨x, y⟩ h0 h
    change y - |x - max y 0| / 3 = 0 at h
    rw [him]
    have hy : 0 ≤ y := by linarith [abs_nonneg (x - max y 0)]
    rw [max_eq_left hy] at h
    have hy0 := hy.lt_of_ne' (ne_zero_im h0 fun hy => by
      rw [hy, sub_zero] at h
      exact abs_eq_zero.1 (by linarith))
    have h5 := pow_pos hy0 5
    rcases abs_cases (x - y) with ⟨h₁, -⟩ | ⟨h₁, -⟩
    · obtain rfl : x = 4 * y := by linarith
      nlinarith
    · obtain rfl : x = -2 * y := by linarith
      nlinarith

/-- **Adapted coordinates of `ℂ^κ`**: a homeomorphism `φ = (φ₁, φ₂) : ℂ^κ → ℝⁿ × ℝⁿ`, `n = |κ|`,
`φ(0) = 0`, with `φ₁ ≠ 0` at the points `u ≠ 0` with `Im ∑ uⱼ^{aⱼ} ≥ 0` and `φ₂ ≠ 0` at those with
`Im ∑ uⱼ^{aⱼ} ≤ 0`. -/
theorem exists_adapted_homeomorph {κ : Type} [Fintype κ] {a : κ → ℕ}
    (h : ∀ j, HasSignShear (a j)) {m : ℕ} (hm : Fintype.card κ = m + 1) :
    ∃ φ : EuclideanSpace ℂ κ ≃ₜ JoinModel.V m × JoinModel.V m, φ 0 = 0 ∧
      (∀ u, u ≠ 0 → 0 ≤ (∑ j, u j ^ a j).im → (φ u).1 ≠ 0) ∧
        ∀ u, u ≠ 0 → (∑ j, u j ^ a j).im ≤ 0 → (φ u).2 ≠ 0 := by
  choose ψ h0 h₁ h₂ using h
  let e : κ ≃ Fin (m + 1) := Fintype.equivFinOfCardEq hm
  let φ : EuclideanSpace ℂ κ ≃ₜ JoinModel.V m × JoinModel.V m :=
    { toFun := fun u => (WithLp.toLp 2 fun i => (ψ (e.symm i) (u (e.symm i))).1,
        WithLp.toLp 2 fun i => (ψ (e.symm i) (u (e.symm i))).2)
      invFun := fun p => WithLp.toLp 2 fun j => (ψ j).symm (p.1 (e j), p.2 (e j))
      left_inv := fun u => PiLp.ext fun j => by simp
      right_inv := fun p => Prod.ext (PiLp.ext fun i => by simp) (PiLp.ext fun i => by simp)
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  -- the coordinates of a point with `φ₁ = 0` or `φ₂ = 0`
  have hne : ∀ u : EuclideanSpace ℂ κ, u ≠ 0 → ∃ j, u j ≠ 0 := fun u hu => by
    by_contra! hc
    exact hu (PiLp.ext hc)
  have hz : ∀ (u : EuclideanSpace ℂ κ) j, u j = 0 → (u j ^ a j).im = 0 := fun u j hj => by
    have ha : a j ≠ 0 := fun ha => by
      -- for the exponent `0` the imaginary part of `u^0 = 1` is zero
      obtain ⟨t, ht⟩ := (ψ j).surjective (0, 1)
      have ht0 : t ≠ 0 := fun h => by rw [h, h0] at ht; exact zero_ne_one (congrArg Prod.snd ht)
      have := h₁ j t ht0 (by rw [ht])
      rw [ha, pow_zero, Complex.one_im] at this
      exact lt_irrefl _ this
    rw [hj, zero_pow ha, Complex.zero_im]
  refine ⟨φ, Prod.ext (PiLp.ext fun i => ?_) (PiLp.ext fun i => ?_), fun u hu h h' => ?_,
    fun u hu h h' => ?_⟩
  · exact congrArg Prod.fst (h0 (e.symm i))
  · exact congrArg Prod.snd (h0 (e.symm i))
  · have hc : ∀ j, (ψ j (u j)).1 = 0 := fun j => by
      have := congrArg (fun v : JoinModel.V m => v (e j)) h'
      change (ψ (e.symm (e j)) (u (e.symm (e j)))).1 = 0 at this
      rwa [e.symm_apply_apply] at this
    obtain ⟨j₀, hj₀⟩ := hne u hu
    rw [Complex.im_sum] at h
    refine absurd h (not_le.2 (Finset.sum_neg' (fun j _ => ?_) ⟨j₀, Finset.mem_univ _,
      h₁ j₀ _ hj₀ (hc j₀)⟩))
    by_cases hj : u j = 0
    · exact (hz u j hj).le
    · exact (h₁ j _ hj (hc j)).le
  · have hc : ∀ j, (ψ j (u j)).2 = 0 := fun j => by
      have := congrArg (fun v : JoinModel.V m => v (e j)) h'
      change (ψ (e.symm (e j)) (u (e.symm (e j)))).2 = 0 at this
      rwa [e.symm_apply_apply] at this
    obtain ⟨j₀, hj₀⟩ := hne u hu
    rw [Complex.im_sum] at h
    refine absurd h (not_le.2 (Finset.sum_pos' (fun j _ => ?_) ⟨j₀, Finset.mem_univ _,
      h₂ j₀ _ hj₀ (hc j₀)⟩))
    by_cases hj : u j = 0
    · exact (hz u j hj).ge
    · exact (h₂ j _ hj (hc j)).le

end TopComb

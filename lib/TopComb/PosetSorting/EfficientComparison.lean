module

public import Mathlib.Analysis.Complex.Exponential
public import TopComb.PosetSorting.Heights
import Mathlib.Tactic
import TopComb.Convex.CentroidHalfspaces
import TopComb.PosetSorting.OrderPolytopeVolume

/-!
# A comparison that splits the linear extensions evenly

Let `r` be a partial ordering of a set with `n` elements, and let `e(r)` be the number of its linear
extensions. If `r` is not linear, then there are elements `a` and `b` such that both orderings
`r + (a, b)` and `r + (b, a)` have at least the part `(n / (n + 2))ⁿ > e⁻²` of the linear extensions
of `r`.

* `TopComb.PosetSorting.pow_mul_card_le_card_addPair`: this holds for any two different elements
  whose heights differ by less than `1`.
* `TopComb.PosetSorting.exists_exp_le_card_addPair_div_card`: the efficient comparison theorem, with
  the constant `e⁻² ≈ 0.135`.

The numbers of linear extensions are proportional to the volumes of the order polytopes. In the
direction `x b - x a` the centre of gravity of the order polytope `P` of `r` has the coordinate
`(h(b) - h(a)) / (n + 1) > -1 / (n + 1)`, and `P` has a point with `x b - x a = 1`. By Grünbaum's
theorem the half-space with this direction and the centre of gravity on its boundary contains at
least the part `(n / (n + 1))ⁿ` of `P`. A homothety with ratio at least `(n + 1) / (n + 2)` moves
this part into the half-space `x a ≤ x b`.

## References

* J. Kahn, N. Linial, *Balancing extensions via Brunn–Minkowski*, Combinatorica 11 (1991), 363–368.
* J. Matoušek, *Lectures on Discrete Geometry*, Theorem 12.3.1.
-/

@[expose] public section

open Finset MeasureTheory

namespace TopComb.PosetSorting

variable {X : Type*} [Fintype X] {r : X → X → Prop} {a b : X}

/-- Let `a` and `b` be different elements of a partially ordered set with `n` elements whose heights
differ by less than `1`. At least the part `(n / (n + 2))ⁿ` of the linear extensions puts `a`
before `b`. -/
theorem pow_mul_card_le_card_addPair [IsPartialOrder X r] (hab : a ≠ b)
    (h : |height r a - height r b| < 1) :
    ((Fintype.card X : ℝ) / (Fintype.card X + 2)) ^ Fintype.card X * #(linearExtensions r) ≤
      #(linearExtensions (addPair r a b)) := by
  classical
  obtain ⟨hr1, hr2⟩ := not_rel_of_abs_height_sub_lt_one hab h
  have hpo := isPartialOrder_addPair (r := r) hr2
  set n := Fintype.card X
  have hn : (0 : ℝ) < n := by exact_mod_cast Fintype.card_pos_iff.2 ⟨a⟩
  let φ : (X → ℝ) →ₗ[ℝ] ℝ :=
    (LinearMap.proj b : (X → ℝ) →ₗ[ℝ] ℝ) - (LinearMap.proj a : (X → ℝ) →ₗ[ℝ] ℝ)
  have hφ (x : X → ℝ) : φ x = x b - x a := rfl
  have hset : {x ∈ orderPolytope r | 0 ≤ φ x} = orderPolytope (addPair r a b) := by
    rw [orderPolytope_addPair]
    ext x
    simp [hφ]
  have hc : φ (⨍ x in orderPolytope r, x) = (height r b - height r a) / (n + 1) := by
    rw [average_orderPolytope, hφ, ← sub_div]
  -- it suffices to compare volumes
  suffices hvol : ((n : ℝ) / (n + 2)) ^ n * volume.real (orderPolytope r) ≤
      volume.real {x ∈ orderPolytope r | 0 ≤ φ x} by
    rw [hset, volume_orderPolytope, volume_orderPolytope, ← mul_div_assoc] at hvol
    exact (div_le_div_iff_of_pos_right (by positivity)).1 hvol
  have hK := convex_orderPolytope r
  have hKc := isCompact_orderPolytope r
  rcases le_or_gt 0 (φ (⨍ x in orderPolytope r, x)) with h0 | h0
  · calc ((n : ℝ) / (n + 2)) ^ n * volume.real (orderPolytope r)
        ≤ ((n : ℝ) / (n + 1)) ^ n * volume.real (orderPolytope r) := by
          gcongr
          linarith
      _ ≤ volume.real {x ∈ orderPolytope r | φ (⨍ y in orderPolytope r, y) ≤ φ x} :=
          pow_mul_volume_pi_le_of_centroid hK hKc φ
      _ ≤ volume.real {x ∈ orderPolytope r | 0 ≤ φ x} :=
          measureReal_mono (fun x hx => ⟨hx.1, h0.trans hx.2⟩)
          (ne_top_of_le_ne_top hKc.measure_lt_top.ne (measure_mono fun x hx => hx.1))
  · -- the characteristic vector of the elements above `b`
    let p : X → ℝ := {x | r b x}.indicator 1
    have hp : p ∈ orderPolytope r :=
      indicator_mem_orderPolytope.2 fun x y hx hxy => trans_of r (show r b x from hx) hxy
    have hp1 : φ p = 1 := by
      simp [hφ, p, refl_of r b, hr2]
    refine le_trans ?_ (pow_mul_volume_pi_le_of_centroid_lt hK hKc φ hp h0 (by rw [hp1]; simp))
    rw [hp1, hc]
    have h1 : 0 < 1 - (height r b - height r a) / (n + 1) := by
      rw [hc] at h0
      linarith
    have h2 : 1 - (height r b - height r a) / (n + 1) ≤ (n + 2) / (n + 1) := by
      rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ (by positivity)]
      linarith [(abs_lt.1 h).2]
    have h3 : (n : ℝ) / (n + 2) = (n + 1) / (n + 2) * (n / (n + 1)) := by
      field_simp
    have h4 : ((n : ℝ) + 1) / (n + 2) ≤ 1 / (1 - (height r b - height r a) / (n + 1)) := by
      rw [div_le_div_iff₀ (by positivity) h1, one_mul]
      rw [le_div_iff₀ (by positivity)] at h2
      linarith
    rw [h3, sub_zero]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_right h4 (by positivity)) n) measureReal_nonneg

/-- `(n / (n + 2))ⁿ ≥ e⁻²`. -/
theorem exp_neg_two_le_pow (n : ℕ) : Real.exp (-2) ≤ ((n : ℝ) / (n + 2)) ^ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : ((n : ℝ) + 2) / n ≤ Real.exp (2 / n) := by
    have := Real.add_one_le_exp (2 / n : ℝ)
    rwa [div_add_one hn'.ne', add_comm] at this
  have h2 : (((n : ℝ) + 2) / n) ^ n ≤ Real.exp 2 := by
    refine (pow_le_pow_left₀ (by positivity) h1 _).trans_eq ?_
    rw [← Real.exp_nat_mul, mul_div_cancel₀ _ hn'.ne']
  rw [Real.exp_neg, ← inv_div, inv_pow]
  exact inv_anti₀ (by positivity) h2

/-- **Efficient comparisons.** Let `a` and `b` be different elements of a finite partially ordered
set whose heights differ by less than `1`. The part of the linear extensions that puts `a` before
`b` is at least `e⁻²` and at most `1 - e⁻²`. -/
theorem card_addPair_div_card_mem_Icc [IsPartialOrder X r] (hab : a ≠ b)
    (h : |height r a - height r b| < 1) :
    (#(linearExtensions (addPair r a b)) : ℝ) / #(linearExtensions r) ∈
      Set.Icc (Real.exp (-2)) (1 - Real.exp (-2)) := by
  have h0 : (0 : ℝ) < #(linearExtensions r) := by exact_mod_cast card_linearExtensions_pos r
  have h1 := pow_mul_card_le_card_addPair hab h
  have h2 := pow_mul_card_le_card_addPair hab.symm (abs_sub_comm (height r a) _ ▸ h)
  have h3 : (#(linearExtensions (addPair r a b)) : ℝ) + #(linearExtensions (addPair r b a)) =
      #(linearExtensions r) := by exact_mod_cast card_linearExtensions_addPair_add hab
  have h4 := mul_le_mul_of_nonneg_right (exp_neg_two_le_pow (Fintype.card X)) h0.le
  rw [Set.mem_Icc, le_div_iff₀ h0, div_le_iff₀ h0]
  constructor <;> linarith

/-- **The efficient comparison theorem.** If a partial ordering `r` of a finite set is not linear,
then there are incomparable elements `a` and `b` such that the part of the linear extensions of `r`
that puts `a` before `b` is at least `e⁻²` and at most `1 - e⁻²`. J. Matoušek, *Lectures on Discrete
Geometry*, Theorem 12.3.1. -/
theorem exists_exp_le_card_addPair_div_card [IsPartialOrder X r] (hr : ¬ IsLinearOrder X r) :
    ∃ a b, ¬ r a b ∧ ¬ r b a ∧
      (#(linearExtensions (addPair r a b)) : ℝ) / #(linearExtensions r) ∈
        Set.Icc (Real.exp (-2)) (1 - Real.exp (-2)) := by
  obtain ⟨a, b, hab, h⟩ := exists_abs_height_sub_lt_one hr
  obtain ⟨h1, h2⟩ := not_rel_of_abs_height_sub_lt_one hab h
  exact ⟨a, b, h1, h2, card_addPair_div_card_mem_Icc hab h⟩

end TopComb.PosetSorting

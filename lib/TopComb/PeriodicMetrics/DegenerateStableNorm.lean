module

public import TopComb.PeriodicMetrics.AsymptoticCone
public import TopComb.PeriodicMetrics.IntegerLattice
public import Mathlib.Analysis.Real.Sqrt

/-!
# Invariant metrics whose stable norm is not a norm

Let `p` be an invariant metric on a lattice `L` in `V`, written as a seminorm `p g = d (0, g)`, and
let `N` be its stable norm. In general `|p g - N g| ≤ ε * ‖g‖` for all `g` outside a finite set
(`exists_abs_sub_stableNorm_le`), and for small `c > 0` the map `g ↦ c • g` changes the distances in
the balls of radius `R / c` of the norm of `V` by a small amount
(`eventually_abs_mul_sub_stableNorm_le`).

If `N` is a norm, then `p g / N g → 1` and `(V, N)` is the asymptotic cone of `(L, p)`. If `N` is
only a seminorm, then neither statement holds in general. For the invariant metric
`sqrtSeminorm g = |g 0| + √|g 1|` on `ℤ²` in `ℝ²`:

* the stable norm is `|x 0|` (`stableNorm_sqrtSeminorm`);
* there are `g ∈ ℤ²` with arbitrarily large `N g` and `p g = 2 * N g`
  (`exists_sqrtSeminorm_eq_two_mul`);
* for no `k ≥ 1` is there a map from the ball of radius `1` of the metric `p / k` to `ℝ²` with the
  seminorm `N`, or to its quotient, which is a line, that changes the distances by at most `1 / 10`
  (`not_exists_approx_isometry`). Hence this line is not the asymptotic cone of `(ℤ², p)`.

The second property and the third property have the same reason: the points `(0, k ^ 2)` have the
distance `k` from the origin, although their stable norm is `0`.

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Remark 8.5.6
-/

@[expose] public section

open Filter Module Set Topology

namespace TopComb.PeriodicMetrics

/-! ### An example in `ℤ²` -/

/-- The point `(m, n)` of the lattice `ℤ²`. -/
noncomputable def latticePoint (m n : ℤ) : integerLattice 2 :=
  ⟨![m, n], mem_integerLattice_iff.2 fun i ↦ by
    fin_cases i
    exacts [⟨m, by simp⟩, ⟨n, by simp⟩]⟩

/-- The invariant metric `|x - x'| + √|y - y'|` on `ℤ²`. -/
noncomputable def sqrtSeminorm : AddGroupSeminorm (integerLattice 2) where
  toFun g := |(g : Fin 2 → ℝ) 0| + √|(g : Fin 2 → ℝ) 1|
  map_zero' := by simp
  neg' g := by simp
  add_le' g h := by
    have h1 := abs_add_le ((g : Fin 2 → ℝ) 0) ((h : Fin 2 → ℝ) 0)
    have h2 : √|(g : Fin 2 → ℝ) 1 + (h : Fin 2 → ℝ) 1| ≤
        √|(g : Fin 2 → ℝ) 1| + √|(h : Fin 2 → ℝ) 1| := by
      have h3 := Real.sqrt_nonneg |(g : Fin 2 → ℝ) 1|
      have h4 := Real.sqrt_nonneg |(h : Fin 2 → ℝ) 1|
      rw [Real.sqrt_le_left (add_nonneg h3 h4), add_sq, Real.sq_sqrt (abs_nonneg _),
        Real.sq_sqrt (abs_nonneg _)]
      linarith [mul_nonneg h3 h4, abs_add_le ((g : Fin 2 → ℝ) 1) ((h : Fin 2 → ℝ) 1)]
    change |(g : Fin 2 → ℝ) 0 + (h : Fin 2 → ℝ) 0| + √|(g : Fin 2 → ℝ) 1 + (h : Fin 2 → ℝ) 1| ≤ _
    linarith

theorem sqrtSeminorm_apply (g : integerLattice 2) :
    sqrtSeminorm g = |(g : Fin 2 → ℝ) 0| + √|(g : Fin 2 → ℝ) 1| := rfl

/-- The stable norm of `|x| + √|y|` is `|x|`. -/
theorem stableNorm_sqrtSeminorm (x : Fin 2 → ℝ) : stableNorm sqrtSeminorm x = |x 0| := by
  let N : Seminorm ℝ (Fin 2 → ℝ) :=
    (normSeminorm ℝ ℝ).comp (LinearMap.proj 0 : (Fin 2 → ℝ) →ₗ[ℝ] ℝ)
  have h : N = stableNorm sqrtSeminorm := by
    refine eq_stableNorm _ fun g ↦ ?_
    set a := (g : Fin 2 → ℝ) 0 with ha
    set b := (g : Fin 2 → ℝ) 1 with hb
    have hN : N g = |a| := rfl
    have h1 : Tendsto (fun n : ℕ ↦ |a| + √|b| * √(1 / (n : ℝ))) atTop (𝓝 (|a| + √|b| * √0)) :=
      tendsto_const_nhds.add (((Real.continuous_sqrt.tendsto 0).comp
        tendsto_one_div_atTop_nhds_zero_nat).const_mul _)
    rw [Real.sqrt_zero, mul_zero, add_zero] at h1
    rw [hN]
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have h2 : sqrtSeminorm (n • g) = n * |a| + √(n * |b|) := by
      rw [sqrtSeminorm_apply]
      change |(n • (g : Fin 2 → ℝ)) 0| + √|(n • (g : Fin 2 → ℝ)) 1| = _
      simp only [Pi.smul_apply, nsmul_eq_mul, abs_mul, Nat.abs_cast]
      rfl
    rw [h2, add_div, mul_div_cancel_left₀ _ hn'.ne', Real.sqrt_mul' _ (abs_nonneg _), one_div,
      Real.sqrt_inv, mul_comm √(n : ℝ), mul_div_assoc, Real.sqrt_div_self]
  rw [← h]
  rfl

theorem sqrtSeminorm_latticePoint (m n : ℤ) :
    sqrtSeminorm (latticePoint m n) = |(m : ℝ)| + √|(n : ℝ)| :=
  rfl

/-- There are points with arbitrarily large stable norm whose distance from the origin is twice the
stable norm. Hence `p g / N g` does not tend to `1` for `N g → ∞`. -/
theorem exists_sqrtSeminorm_eq_two_mul (k : ℕ) : ∃ g : integerLattice 2,
    stableNorm sqrtSeminorm g = k ∧ sqrtSeminorm g = 2 * stableNorm sqrtSeminorm g := by
  have h : stableNorm sqrtSeminorm (latticePoint k (k ^ 2) : Fin 2 → ℝ) = k := by
    rw [stableNorm_sqrtSeminorm]
    simp [latticePoint]
  refine ⟨latticePoint k (k ^ 2), h, ?_⟩
  rw [h, sqrtSeminorm_latticePoint]
  push_cast
  rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) ^ 2), Real.sqrt_sq k.cast_nonneg,
    Nat.abs_cast]
  ring

/-- **The space `ℝ²` with the stable norm is not the asymptotic cone in general**, also not after
passing to the quotient by the vectors of norm `0`: for no `k ≥ 1` does a map from the ball of
radius `1` of `(ℤ², p / k)` to `(ℝ², N)` change all distances by at most `1 / 10`. -/
theorem not_exists_approx_isometry {k : ℕ} (hk : 0 < k) :
    ¬ ∃ f : integerLattice 2 → Fin 2 → ℝ, ∀ g h : integerLattice 2,
      sqrtSeminorm g / k ≤ 1 → sqrtSeminorm h / k ≤ 1 →
        |stableNorm sqrtSeminorm (f g - f h) - sqrtSeminorm (g - h) / k| ≤ 1 / 10 := by
  rintro ⟨f, hf⟩
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hsub (m n m' n' : ℤ) :
      latticePoint m n - latticePoint m' n' = latticePoint (m - m') (n - n') := by
    ext i
    fin_cases i <;> simp [latticePoint]
  -- the points `(0, 0)`, `(0, k ^ 2)`, `(0, -k ^ 2)` have the distances `1`, `1`, `√2`
  have h0 : sqrtSeminorm (latticePoint 0 0) / k = 0 := by simp [sqrtSeminorm_latticePoint]
  have h1 : sqrtSeminorm (latticePoint 0 (k ^ 2)) / k = 1 := by
    rw [sqrtSeminorm_latticePoint]
    push_cast
    rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) ^ 2), Real.sqrt_sq hk'.le, abs_zero,
      zero_add, div_self hk'.ne']
  have h2 : sqrtSeminorm (latticePoint 0 (-k ^ 2)) / k = 1 := by
    rw [sqrtSeminorm_latticePoint]
    push_cast
    rw [abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) ^ 2), Real.sqrt_sq hk'.le,
      abs_zero, zero_add, div_self hk'.ne']
  have h3 : sqrtSeminorm (latticePoint 0 (k ^ 2) - latticePoint 0 (-k ^ 2)) / k = √2 := by
    rw [hsub, sqrtSeminorm_latticePoint]
    push_cast
    rw [show ((k : ℝ) ^ 2 - -(k : ℝ) ^ 2) = 2 * (k : ℝ) ^ 2 by ring,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * (k : ℝ) ^ 2), Real.sqrt_mul zero_le_two,
      Real.sqrt_sq hk'.le, abs_zero, zero_add, mul_div_cancel_right₀ _ hk'.ne']
  have hz : latticePoint 0 0 = 0 := by ext i; fin_cases i <;> simp [latticePoint]
  have e1 := hf (latticePoint 0 (k ^ 2)) (latticePoint 0 0) h1.le (by rw [h0]; exact zero_le_one)
  have e2 := hf (latticePoint 0 (-k ^ 2)) (latticePoint 0 0) h2.le (by rw [h0]; exact zero_le_one)
  have e3 := hf (latticePoint 0 (k ^ 2)) (latticePoint 0 (-k ^ 2)) h1.le h2.le
  rw [h3, stableNorm_sqrtSeminorm] at e3
  rw [hz, sub_zero, h1, stableNorm_sqrtSeminorm] at e1
  rw [hz, sub_zero, h2, stableNorm_sqrtSeminorm] at e2
  simp only [Pi.sub_apply] at e1 e2 e3
  have s1 : (1.41 : ℝ) < √2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have s2 : √2 < (1.42 : ℝ) := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  rw [abs_le] at e1 e2 e3
  obtain ⟨e1, e1'⟩ := e1
  obtain ⟨e2, e2'⟩ := e2
  obtain ⟨e3, e3'⟩ := e3
  rcases abs_cases (f (latticePoint 0 (k ^ 2)) 0 - f 0 0) with ⟨a1, _⟩ | ⟨a1, _⟩ <;>
  rcases abs_cases (f (latticePoint 0 (-k ^ 2)) 0 - f 0 0) with ⟨a2, _⟩ | ⟨a2, _⟩ <;>
  rcases abs_cases (f (latticePoint 0 (k ^ 2)) 0 - f (latticePoint 0 (-k ^ 2)) 0) with
    ⟨a3, _⟩ | ⟨a3, _⟩ <;>
  rw [a1] at e1 e1' <;> rw [a2] at e2 e2' <;> rw [a3] at e3 e3' <;> linarith

end TopComb.PeriodicMetrics

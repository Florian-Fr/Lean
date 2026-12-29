module

public import LecturesOnDiscreteGeometry.Chapter14.Medians
public import TopComb.AlmostSphericalSections.LipschitzSections
public import TopComb.MeasureConcentration.SphereIsoperimetry
public import TopComb.MeasureConcentration.SphericalCapEstimates
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Chapter 14: The isoperimetric inequality on the sphere

J. Matoušek, *Lectures on Discrete Geometry*, Sections 14.1–14.3, pp. 331, 333–334 and 338–340: the
isoperimetric inequality for spherical caps, the measure of a cap, and the bounds of 14.1.1, 14.3.2
and 14.3.4 with the constants of the text.
-/

public section

open MeasureTheory Metric Module ProbabilityTheory TauCeti.Probability TopComb

open scoped RealInnerProductSpace

namespace LecturesOnDiscreteGeometry

variable {n : ℕ}

private theorem finrank_n : finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := by simp

private theorem coord (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    ⟪EuclideanSpace.single i (1 : ℝ), x⟫ = x i := by simp

/-! ### The isoperimetric inequality -/

/-- **The isoperimetric inequality on the sphere** (pp. 333–334). Let `C` be a spherical cap, the
intersection of `S^(n-1)` with the half-space `⟪v, x⟫ ≥ c`, where `‖v‖ = 1`, and let `A ⊆ S^(n-1)`
be a nonempty set with `P[C] ≤ P[A]`. Then `P[C_t] ≤ P[A_t]` for all `t ≥ 0`, where the
`t`-neighbourhood of a set consists of the points at distance at most `t`. In dimension `n ≥ 2` and
for `0 < p < 1` there is a cap of measure `p` with a given `v`.

The set `A` need not be measurable. If `A` is empty, then `C` can be the cap `{v}`, which has the
measure `0` for `n ≥ 2`. -/
theorem page_334_sphere_isoperimetry {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ = 1) :
    (∀ (c : ℝ) (A : Set (sphere (0 : EuclideanSpace ℝ (Fin n)) 1)), A.Nonempty →
      (uniformSphereMeasure (EuclideanSpace ℝ (Fin n))).real {x | c ≤ ⟪v, x⟫} ≤
        (uniformSphereMeasure (EuclideanSpace ℝ (Fin n))).real A →
      ∀ t : ℝ, 0 ≤ t →
        (uniformSphereMeasure (EuclideanSpace ℝ (Fin n))).real (cthickening t {x | c ≤ ⟪v, x⟫}) ≤
          (uniformSphereMeasure (EuclideanSpace ℝ (Fin n))).real (cthickening t A)) ∧
    (2 ≤ n → ∀ p ∈ Set.Ioo (0 : ℝ) 1, ∃ c : ℝ,
      (uniformSphereMeasure (EuclideanSpace ℝ (Fin n))).real {x | c ≤ ⟪v, x⟫} = p) :=
  ⟨fun _ _ hA' hA _ ht => uniformSphereMeasure_cthickening_cap_le hv hA' hA ht,
    fun hn _ hp => exists_uniformSphereMeasure_cap_eq (by rwa [finrank_n]) hv hp⟩

/-- **Balls and caps** (p. 333). The `r`-ball around a point `v` of the sphere `S^(n-1)` is the cap
`⟪v, x⟫ ≥ 1 - r² / 2`. So if `A` is a nonempty subset of the sphere and `B` is an `r`-ball with
`P[B] ≤ P[A]`, then `P[B_t] ≤ P[A_t]` for all `t ≥ 0`. -/
theorem page_333_balls (v : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) {r : ℝ} (hr : 0 ≤ r) :
    closedBall v r = {x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 |
      1 - r ^ 2 / 2 ≤ ⟪(v : EuclideanSpace ℝ (Fin n)), (x : EuclideanSpace ℝ (Fin n))⟫} ∧
    ∀ A : Set (sphere (0 : EuclideanSpace ℝ (Fin n)) 1), A.Nonempty →
      (uniformSphereMeasure (EuclideanSpace ℝ (Fin n))).real (closedBall v r) ≤
        (uniformSphereMeasure (EuclideanSpace ℝ (Fin n))).real A →
      ∀ t : ℝ, 0 ≤ t →
        (uniformSphereMeasure (EuclideanSpace ℝ (Fin n))).real (cthickening t (closedBall v r)) ≤
          (uniformSphereMeasure (EuclideanSpace ℝ (Fin n))).real (cthickening t A) := by
  refine ⟨closedBall_sphere_eq v hr, fun A hA' hA t ht => ?_⟩
  rw [closedBall_sphere_eq v hr] at hA ⊢
  exact uniformSphereMeasure_cthickening_cap_le (mem_sphere_zero_iff_norm.1 v.2) hA' hA ht

/-! ### The measure of a cap -/

/-- **The measure of a cap** (p. 334, footnote), with `1 / 13` in place of `1 / 12`. Let `n ≥ 3` and
let `C(τ)` be the cap `x_i ≥ τ` of the sphere `S^(n-1)`. If `0 ≤ τ ≤ √(2 / n)`, then
`1 / 13 ≤ P[C(τ)] ≤ 1 / 2`. If `√(2 / n) ≤ τ < 1`, then `P[C(τ)]` lies strictly between
`(1 - τ²)^((n - 1) / 2) / (6 τ √n)` and `(1 - τ²)^((n - 1) / 2) / (2 τ √n)`. -/
theorem page_334_cap_estimates (hn : 3 ≤ n) (i : Fin n) (τ : ℝ) :
    (0 ≤ τ → τ ≤ √(2 / n) → (uniformSphereMeasure (EuclideanSpace ℝ (Fin n))).real
      {x | τ ≤ (x : EuclideanSpace ℝ (Fin n)) i} ∈ Set.Icc (1 / 13 : ℝ) (1 / 2)) ∧
    (√(2 / n) ≤ τ → τ < 1 → (uniformSphereMeasure (EuclideanSpace ℝ (Fin n))).real
      {x | τ ≤ (x : EuclideanSpace ℝ (Fin n)) i} ∈
        Set.Ioo (1 / (6 * τ * √n) * (1 - τ ^ 2) ^ (((n : ℝ) - 1) / 2))
          (1 / (2 * τ * √n) * (1 - τ ^ 2) ^ (((n : ℝ) - 1) / 2))) := by
  have hn' : 3 ≤ finrank ℝ (EuclideanSpace ℝ (Fin n)) := by rwa [finrank_n]
  have hv : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by simp
  constructor
  · intro h0 h1
    have h := uniformSphereMeasure_le_inner_mem_Icc hn' hv h0 (by rwa [finrank_n])
    simpa only [coord] using h
  · intro h0 h1
    have h := uniformSphereMeasure_le_inner_mem_Ioo hn' hv (by rwa [finrank_n]) h1
    have h2 : √(1 - τ ^ 2) ^ (n - 1) = (1 - τ ^ 2) ^ (((n : ℝ) - 1) / 2) := by
      have h3 : 0 ≤ 1 - τ ^ 2 := by nlinarith [(Real.sqrt_nonneg _).trans h0]
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul h3, Nat.cast_sub (by omega)]
      congr 1
      push_cast
      ring
    rw [finrank_n, h2] at h
    simpa only [coord] using h

/-- **The constant `1 / 12`** (p. 334, footnote). For `n = 13` the cap `x_i ≥ √(2 / n)` has measure
less than `1 / 12`. -/
theorem page_334_cap_constant (i : Fin 13) :
    (uniformSphereMeasure (EuclideanSpace ℝ (Fin 13))).real
      {x | √(2 / 13) ≤ (x : EuclideanSpace ℝ (Fin 13)) i} < 1 / 12 := by
  have h := uniformSphereMeasure_le_inner_lt_one_div_twelve (finrank_n (n := 13))
    (show ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 by simp)
  simpa only [coord] using h

/-! ### Measure concentration with the exponent of the text -/

private theorem sq_mul_le {t : ℝ} (hn : n < 2) (ht : 0 ≤ t) (h1 : t ≤ 1) : t ^ 2 * n ≤ 1 := by
  have h2 : (n : ℝ) ≤ 1 := by exact_mod_cast (by omega : n ≤ 1)
  have h3 : t ^ 2 ≤ 1 := pow_le_one₀ ht h1
  nlinarith [sq_nonneg t]

/-- **Theorem 14.1.1, measure concentration on the sphere** (p. 331), with the exponent of the text.
Let `A ⊆ S^(n-1)` satisfy `P[A] ≥ 1/2`, and let `A_t` be the set of the points of the sphere at
distance at most `t` from `A`. If `n ≥ 2` or `t ≤ 1`, then `1 - P[A_t] ≤ 2 e^(-t² n / 2)` for
`t ≥ 0`. For `n = 1` and `t = 19/10` the bound does not hold, see `theorem_14_1_1_dimension_one`. -/
theorem theorem_14_1_1_printed {A : Set (sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    (hA : 1 / 2 ≤ (uniformSphereMeasure (EuclideanSpace ℝ (Fin n))).real A) {t : ℝ} (ht : 0 ≤ t)
    (h : 2 ≤ n ∨ t ≤ 1) :
    1 - (uniformSphereMeasure (EuclideanSpace ℝ (Fin n))).real (cthickening t A) ≤
      2 * Real.exp (-t ^ 2 * n / 2) := by
  rcases le_or_gt 2 n with hn | hn
  · have hn' : 2 ≤ finrank ℝ (EuclideanSpace ℝ (Fin n)) := by rwa [finrank_n]
    have hv : ‖EuclideanSpace.single (⟨0, by omega⟩ : Fin n) (1 : ℝ)‖ = 1 := by simp
    have h1 := (one_sub_uniformSphereMeasure_cthickening_le hn' hA ht).trans
      (uniformSphereMeasure_compl_cthickening_hemisphere_le hn' hv ht).2
    rwa [finrank_n] at h1
  · have h1 : t ^ 2 * n ≤ 1 := sq_mul_le hn ht (h.resolve_left (by omega))
    have h2 := hA.trans (measureReal_mono (μ := uniformSphereMeasure (EuclideanSpace ℝ (Fin n)))
      (self_subset_cthickening (δ := t) A))
    have h3 := Real.add_one_le_exp (-t ^ 2 * n / 2)
    linarith

/-! ### Lipschitz functions -/

/-- The two inequalities of Lemma 14.3.1 in the form in which they are used. -/
private theorem half_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {f : Ω → ℝ} (hf : Measurable f) :
    1 / 2 ≤ P.real {x | f x ≤ med P f} ∧ 1 / 2 ≤ P.real {x | med P f ≤ f x} := by
  obtain ⟨h1, h2⟩ := lemma_14_3_1 P hf
  have h3 := measureReal_compl (μ := P) (measurableSet_lt hf (measurable_const (a := med P f)))
  have h4 := measureReal_compl (μ := P) (measurableSet_lt (measurable_const (a := med P f)) hf)
  rw [probReal_univ] at h3 h4
  have h5 : {x | f x < med P f}ᶜ = {x | med P f ≤ f x} := by ext x; simp
  have h6 : {x | med P f < f x}ᶜ = {x | f x ≤ med P f} := by ext x; simp
  rw [h5] at h3
  rw [h6] at h4
  exact ⟨by linarith, by linarith⟩

/-- **Theorem 14.3.2, Lévy's lemma** (p. 338), with the exponent of the text. Let `f` be a function
on `S^(n-1)`, `n ≥ 1`, with the Lipschitz constant `1`. Then `P[f > med(f) + t] ≤ 2 e^(-t² n / 2)`
and `P[f < med(f) - t] ≤ 2 e^(-t² n / 2)` for all `t ∈ [0, 1]`, and for all `t ≥ 0` if `n ≥ 2`. -/
theorem theorem_14_3_2_printed (hn : 1 ≤ n) {f : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hf : LipschitzWith 1 f) {t : ℝ} (ht : 0 ≤ t) (h : 2 ≤ n ∨ t ≤ 1) :
    (uniformSphereMeasure (EuclideanSpace ℝ (Fin n))).real
        {x | med (uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) f + t < f x} ≤
          2 * Real.exp (-t ^ 2 * n / 2) ∧
      (uniformSphereMeasure (EuclideanSpace ℝ (Fin n))).real
        {x | f x < med (uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) f - t} ≤
          2 * Real.exp (-t ^ 2 * n / 2) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rcases le_or_gt 2 n with hn2 | hn2
  · have hn' : 2 ≤ finrank ℝ (EuclideanSpace ℝ (Fin n)) := by rwa [finrank_n]
    obtain ⟨h1, h2⟩ := half_le (uniformSphereMeasure (EuclideanSpace ℝ (Fin n)))
      hf.continuous.measurable
    have h3 := uniformSphereMeasure_add_le_exp hn' hf one_pos h1 ht
    have h4 := uniformSphereMeasure_le_sub_exp hn' hf one_pos h2 ht
    rw [finrank_n, NNReal.coe_one, one_pow, mul_one] at h3 h4
    exact ⟨(measureReal_mono fun x hx => le_of_lt (show _ < f x from hx)).trans h3,
      (measureReal_mono fun x hx => le_of_lt (show f x < _ from hx)).trans h4⟩
  · have h1 : t ^ 2 * n ≤ 1 := sq_mul_le hn2 ht (h.resolve_left (by omega))
    have h2 := Real.add_one_le_exp (-t ^ 2 * n / 2)
    have h3 : 1 ≤ 2 * Real.exp (-t ^ 2 * n / 2) := by linarith
    exact ⟨measureReal_le_one.trans h3, measureReal_le_one.trans h3⟩

/-- **The example after Lévy's lemma** (p. 338), with the constant of the text. On `99` percent of
the sphere `S^(n-1)`, `n ≥ 1`, a function with the Lipschitz constant `1` differs from its median by
at most `7 / (2 √n)`. -/
theorem page_338_percent_printed (hn : 1 ≤ n) {f : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hf : LipschitzWith 1 f) :
    99 / 100 ≤ (uniformSphereMeasure (EuclideanSpace ℝ (Fin n))).real
      {x | |f x - med (uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) f| ≤ 7 / 2 / √n} := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set P := uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) with hP
  have hm := hf.continuous.measurable
  obtain ⟨h1, h2⟩ := half_le P hm
  rcases le_or_gt 2 n with hn2 | hn2
  · have h3 := uniformSphereMeasure_le_abs_sub_exp (by rwa [finrank_n]) hf one_pos h1 h2
      (t := 7 / 2 / √n) (by positivity)
    rw [finrank_n, NNReal.coe_one, one_pow, mul_one, div_pow, Real.sq_sqrt hn0.le,
      show -((7 / 2) ^ 2 / (n : ℝ)) * n / 2 = -(49 / 8) by field_simp; norm_num, Real.exp_neg] at h3
    have h5 : (400 : ℝ) < Real.exp (49 / 8) := by
      refine lt_of_pow_lt_pow_left₀ 8 (Real.exp_pos _).le ?_
      rw [← Real.exp_nat_mul, show ((8 : ℕ) : ℝ) * (49 / 8) = (49 : ℕ) * 1 by norm_num,
        Real.exp_nat_mul]
      exact lt_of_lt_of_le (by norm_num)
        (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.7182818283) Real.exp_one_gt_d9.le 49)
    have h6 := inv_anti₀ (by norm_num) h5.le
    have h7 := measureReal_compl (μ := P) (s := {x | |f x - med P f| ≤ 7 / 2 / √n})
      (measurableSet_le (continuous_abs.measurable.comp (hm.sub_const (med P f)))
        (measurable_const (a := 7 / 2 / √n)))
    rw [probReal_univ] at h7
    have h8 : P.real {x | |f x - med P f| ≤ 7 / 2 / √n}ᶜ ≤
        P.real {x | 7 / 2 / √n ≤ |f x - med P f|} :=
      measureReal_mono fun x hx => (not_le.1 (show ¬|f x - med P f| ≤ 7 / 2 / √n from hx)).le
    norm_num at h6 h7 h8 h3 ⊢
    linarith
  · obtain rfl : n = 1 := by omega
    have hne : ∀ s : Set (sphere (0 : EuclideanSpace ℝ (Fin 1)) 1), 1 / 2 ≤ P.real s →
        s.Nonempty := fun s hs => by
      by_contra! h0
      norm_num [h0] at hs
    obtain ⟨a, ha⟩ := hne _ h1
    obtain ⟨b, hb⟩ := hne _ h2
    have h3 : ∀ x y, f x - f y ≤ 2 := fun x y => by
      have h4 := hf.dist_le_mul x y
      rw [NNReal.coe_one, one_mul, Real.dist_eq, Subtype.dist_eq, dist_eq_norm] at h4
      have h5 := norm_sub_le (x : EuclideanSpace ℝ (Fin 1)) y
      rw [mem_sphere_zero_iff_norm.1 x.2, mem_sphere_zero_iff_norm.1 y.2] at h5
      linarith [le_abs_self (f x - f y)]
    have h4 : {x | |f x - med P f| ≤ 7 / 2 / √((1 : ℕ) : ℝ)} = Set.univ := by
      refine Set.eq_univ_of_forall fun x => ?_
      have ha' : f a ≤ med P f := ha
      have hb' : med P f ≤ f b := hb
      rw [Set.mem_ofPred_eq, Nat.cast_one, Real.sqrt_one, div_one, abs_le]
      constructor <;> linarith [h3 x a, h3 b x]
    rw [h4, probReal_univ]
    norm_num

/-- **Proposition 14.3.4** (p. 339), with the constants of the text. Let `f` be a function on
`S^(n-1)`, `n ≥ 1`, with the Lipschitz constant `1`, and let `0 < δ ≤ 1`. There is a linear subspace
`L` of dimension at least `δ² n / (8 log (8 / δ)) - 1` such that `|f - med(f)| ≤ δ` on
`S^(n-1) ∩ L`. -/
theorem proposition_14_3_4_printed (hn : 1 ≤ n)
    {f : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ} (hf : LipschitzWith 1 f) {δ : ℝ} (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) :
    ∃ L : Submodule ℝ (EuclideanSpace ℝ (Fin n)),
      δ ^ 2 / (8 * Real.log (8 / δ)) * n - 1 ≤ finrank ℝ L ∧
        ∀ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, (u : EuclideanSpace ℝ (Fin n)) ∈ L →
          |f u - med (uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) f| ≤ δ := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨h1, h2⟩ := half_le (uniformSphereMeasure (EuclideanSpace ℝ (Fin n)))
    hf.continuous.measurable
  have h3 := exists_submodule_abs_sub_le_exp hf h1 h2 hδ hδ1
  rwa [finrank_n, mul_div_right_comm] at h3

end LecturesOnDiscreteGeometry

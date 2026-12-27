module

public import TopComb.PolynomialPlanks.ComplexMaxPrinciple
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.Topology.Algebra.MvPolynomial
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

@[expose] public section

/-!
# Complex homogeneous polynomials on the unit sphere and their zeros

Let `P k`, `k ∈ κ`, be nonzero homogeneous polynomials of degrees `n k` on `ℂ^ι`, and let
`w k ≥ 0` be weights. At a point `p` of the unit sphere where `∏ k, |P k| ^ w k` is maximal, the
distance to the zeros of each `P k` is bounded from below.

* `TopComb.PolynomialPlanks.weight_le_of_forall_prod_le`: if `q` is a zero of `P k` on the unit
  sphere, then `w k ≤ (∑ j, w j * n j) * (1 - |⟪p, q⟫| ^ 2)`.
* `TopComb.PolynomialPlanks.arcsin_le_angle_of_forall_prod_le`: if `w k = δ k ^ 2` and
  `∑ k, δ k ^ 2 * n k ≤ 1`, then the angular distance from `p` to the zeros of `P k` is at least
  `arcsin (δ k)` (Theorem 1.10 of arXiv:2112.05382).
* `TopComb.PolynomialPlanks.arcsin_one_div_sqrt_le_angle_of_forall_norm_eval_le`: one polynomial of
  degree `n`, with the bound `arcsin (1 / √n)` (Theorem 1.2 of arXiv:2112.05382), and
  `TopComb.PolynomialPlanks.arcsin_one_div_sqrt_le_angle_of_two_variables`: the case of two
  variables (Lemma 3.1 there).
* `TopComb.PolynomialPlanks.le_dist_of_forall_prod_le`: the form with the Euclidean distance to the
  whole zero set in `ℂ^ι`.
* `TopComb.PolynomialPlanks.exists_norm_eq_one_forall_le_dist`: existence of a point of the unit
  sphere with distance at least `δ k` from all zeros of `P k`, for every `k`.
* `TopComb.PolynomialPlanks.exists_forall_le_norm_inner`: K. Ball's complex plank theorem, the case
  of linear polynomials.

The angular distance of unit vectors `p`, `q` is written `arccos (re ⟪p, q⟫)`; this is the angle in
the underlying real inner product space
(`TopComb.PolynomialPlanks.angle_rclikeToReal_eq_arccos_re_inner`).

The sources are A. Glazyrin, R. Karasev and A. Polyanskii, *Covering by planks and avoiding zeros
of polynomials*, Int. Math. Res. Not. IMRN 2023, no. 13, 11684–11700, arXiv:2112.05382, and
O. Ortega-Moreno, *The complex plank problem, revisited* (2021), whose method is used there.

The proof restricts the polynomials to the complex line
`x z = ⟪q, p⟫ • q + z • (p - ⟪q, p⟫ • q)`. Then `x 1 = p`, the point `x 0` is a zero of `P k`, and
`‖x z‖ ^ 2 = 1 + (|z| ^ 2 - 1) * (1 - |⟪p, q⟫| ^ 2)`. The function `z ↦ P k (x z)` is divided by
`z`, and the maximum principle for products of real powers
(`TopComb.PolynomialPlanks.prod_rpow_norm_le_of_forall_mem_frontier`) is applied on the discs
`|z| ≤ t`, `t > 1`, at the point `1`. For `t → 1` this is the inequality on `w k`.
-/

open Metric Set Filter Topology MvPolynomial

namespace TopComb.PolynomialPlanks

variable {ι κ : Type*} [Fintype κ]

/-- If `t ^ a ≤ √(1 + (t ^ 2 - 1) * b) ^ D` for all `t > 1`, then `a ≤ D * b`. -/
theorem le_mul_of_forall_rpow_le {a b D : ℝ} (hb : 0 ≤ b) (hD : 0 ≤ D)
    (h : ∀ t : ℝ, 1 < t → t ^ a ≤ √(1 + (t ^ 2 - 1) * b) ^ D) : a ≤ D * b := by
  rcases le_or_gt a 0 with ha | ha
  · exact ha.trans (mul_nonneg hD hb)
  have key : ∀ t : ℝ, 1 < t → a ≤ t * (D * ((t + 1) / 2 * b)) := by
    intro t ht
    have ht0 : 0 < t := one_pos.trans ht
    have hs : 0 ≤ (t ^ 2 - 1) * b := mul_nonneg (by nlinarith) hb
    have h1 := Real.log_le_log (Real.rpow_pos_of_pos ht0 a) (h t ht)
    rw [Real.log_rpow ht0, Real.log_rpow (Real.sqrt_pos.2 (by linarith)),
      Real.log_sqrt (by linarith)] at h1
    have h2 := Real.log_le_sub_one_of_pos (show 0 < 1 + (t ^ 2 - 1) * b by linarith)
    have h3 := Real.one_sub_inv_le_log_of_pos ht0
    have h4 : a * (1 - t⁻¹) ≤ D * ((t ^ 2 - 1) * b / 2) :=
      (mul_le_mul_of_nonneg_left h3 ha.le).trans
        (h1.trans (mul_le_mul_of_nonneg_left (by linarith) hD))
    have h5 : a * (1 - t⁻¹) = a * (t - 1) / t := by field_simp
    rw [h5, div_le_iff₀ ht0] at h4
    refine le_of_mul_le_mul_right (h4.trans_eq ?_) (sub_pos.2 ht)
    ring
  have hcont : Tendsto (fun t : ℝ => t * (D * ((t + 1) / 2 * b))) (𝓝[>] 1) (𝓝 (D * b)) := by
    have : ContinuousAt (fun t : ℝ => t * (D * ((t + 1) / 2 * b))) 1 := by fun_prop
    have h1 := this.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 1))
    convert h1 using 2
    ring
  exact ge_of_tendsto hcont (eventually_mem_nhdsWithin.mono key)

/-- A finite product of nonzero complex polynomials in at least one variable does not vanish at
some nonzero point. -/
theorem exists_ne_zero_forall_eval_ne_zero [Nonempty ι] {P : κ → MvPolynomial ι ℂ}
    (h0 : ∀ k, P k ≠ 0) :
    ∃ x : EuclideanSpace ℂ ι, x ≠ 0 ∧ ∀ k, eval (fun i => x i) (P k) ≠ 0 := by
  classical
  obtain ⟨i⟩ := ‹Nonempty ι›
  have h : X i * ∏ k, P k ≠ 0 :=
    mul_ne_zero (X_ne_zero i) (Finset.prod_ne_zero_iff.2 fun k _ => h0 k)
  obtain ⟨x, hx⟩ : ∃ x : ι → ℂ, eval x (X i * ∏ k, P k) ≠ 0 := by
    by_contra! hx
    exact h (MvPolynomial.funext fun x => by rw [hx x, map_zero])
  rw [map_mul, eval_X, map_prod, mul_ne_zero_iff, Finset.prod_ne_zero_iff] at hx
  refine ⟨WithLp.toLp 2 x, fun hx0 => hx.1 ?_, fun k => hx.2 k (Finset.mem_univ k)⟩
  simpa using congrArg (fun y : EuclideanSpace ℂ ι => y i) hx0

/-- The value of a homogeneous polynomial at a multiple of a point, in absolute value. -/
theorem norm_eval_smul {P : MvPolynomial ι ℂ} {n : ℕ} (hP : P.IsHomogeneous n) (c : ℂ)
    (x : EuclideanSpace ℂ ι) :
    ‖eval (fun i => (c • x) i) P‖ = ‖c‖ ^ n * ‖eval (fun i => x i) P‖ := by
  rw [← norm_pow, ← norm_mul, ← hP.eval_smul]
  rfl

section Weights

variable {P : κ → MvPolynomial ι ℂ} {n : κ → ℕ} {w : κ → ℝ} {p : EuclideanSpace ℂ ι}

/-- The weighted product of absolute values of homogeneous polynomials is homogeneous of degree
`∑ k, w k * n k`. -/
theorem prod_rpow_norm_eval_smul (hP : ∀ k, (P k).IsHomogeneous (n k)) {c : ℂ} (hc : c ≠ 0)
    (x : EuclideanSpace ℂ ι) :
    ∏ k, ‖eval (fun i => (c • x) i) (P k)‖ ^ w k =
      ‖c‖ ^ (∑ k, w k * n k) * ∏ k, ‖eval (fun i => x i) (P k)‖ ^ w k := by
  have hc' := norm_pos_iff.2 hc
  rw [Real.rpow_sum_of_pos hc', ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [norm_eval_smul (hP k), Real.mul_rpow (by positivity) (norm_nonneg _), ← Real.rpow_natCast,
    ← Real.rpow_mul hc'.le, mul_comm (w k)]

variable [Fintype ι]

/-- A maximum on the unit sphere bounds the weighted product at every nonzero point. -/
theorem prod_rpow_norm_eval_le (hP : ∀ k, (P k).IsHomogeneous (n k))
    (hmax : ∀ x : EuclideanSpace ℂ ι, ‖x‖ = 1 →
      ∏ k, ‖eval (fun i => x i) (P k)‖ ^ w k ≤ ∏ k, ‖eval (fun i => p i) (P k)‖ ^ w k)
    {x : EuclideanSpace ℂ ι} (hx : x ≠ 0) :
    ∏ k, ‖eval (fun i => x i) (P k)‖ ^ w k ≤
      ‖x‖ ^ (∑ k, w k * n k) * ∏ k, ‖eval (fun i => p i) (P k)‖ ^ w k := by
  have hx' := norm_pos_iff.2 hx
  have hc : ((‖x‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hx'.ne'
  have h1 : ‖((‖x‖ : ℝ) : ℂ)⁻¹ • x‖ = 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, norm_norm, inv_mul_cancel₀ hx'.ne']
  have h2 := prod_rpow_norm_eval_smul (w := w) hP hc (((‖x‖ : ℝ) : ℂ)⁻¹ • x)
  rw [smul_inv_smul₀ hc, Complex.norm_real, norm_norm] at h2
  rw [h2]
  exact mul_le_mul_of_nonneg_left (hmax _ h1) (Real.rpow_nonneg hx'.le _)

/-- At a maximum on the unit sphere the weighted product of nonzero polynomials is positive. -/
theorem prod_rpow_norm_eval_pos (hP : ∀ k, (P k).IsHomogeneous (n k)) (h0 : ∀ k, P k ≠ 0)
    (hp : ‖p‖ = 1)
    (hmax : ∀ x : EuclideanSpace ℂ ι, ‖x‖ = 1 →
      ∏ k, ‖eval (fun i => x i) (P k)‖ ^ w k ≤ ∏ k, ‖eval (fun i => p i) (P k)‖ ^ w k) :
    0 < ∏ k, ‖eval (fun i => p i) (P k)‖ ^ w k := by
  have : Nonempty ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    rw [Subsingleton.elim p 0, norm_zero] at hp
    exact zero_ne_one hp
  obtain ⟨x, hx, hxP⟩ := exists_ne_zero_forall_eval_ne_zero h0
  have h1 : 0 < ∏ k, ‖eval (fun i => x i) (P k)‖ ^ w k :=
    Finset.prod_pos fun k _ => Real.rpow_pos_of_pos (norm_pos_iff.2 (hxP k)) _
  exact pos_of_mul_pos_right (h1.trans_le (prod_rpow_norm_eval_le hP hmax hx))
    (Real.rpow_nonneg (norm_nonneg _) _)

/-- Let `P k` be nonzero homogeneous polynomials of degrees `n k` on `ℂ^ι` and `w k ≥ 0`, and let
`∏ k, |P k| ^ w k` attain its maximum on the unit sphere at `p`. If `q` is a unit vector with
`P k q = 0`, then `w k ≤ (∑ j, w j * n j) * (1 - |⟪p, q⟫| ^ 2)`. The second factor is the square of
the sine of the angle between the complex lines through `p` and `q`. -/
theorem weight_le_of_forall_prod_le (hP : ∀ k, (P k).IsHomogeneous (n k)) (h0 : ∀ k, P k ≠ 0)
    (hw : ∀ k, 0 ≤ w k) (hp : ‖p‖ = 1)
    (hmax : ∀ x : EuclideanSpace ℂ ι, ‖x‖ = 1 →
      ∏ k, ‖eval (fun i => x i) (P k)‖ ^ w k ≤ ∏ k, ‖eval (fun i => p i) (P k)‖ ^ w k)
    (k : κ) {q : EuclideanSpace ℂ ι} (hq : ‖q‖ = 1) (hz : eval (fun i => q i) (P k) = 0) :
    w k ≤ (∑ j, w j * n j) * (1 - ‖inner ℂ p q‖ ^ 2) := by
  classical
  have hpos := prod_rpow_norm_eval_pos hP h0 hp hmax
  set c : ℂ := inner ℂ q p with hc
  set r : EuclideanSpace ℂ ι := p - c • q with hr
  have hqr : inner ℂ q r = 0 := by
    rw [hr, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hq, ← hc]
    simp
  have hnorm : ∀ z : ℂ, ‖c • q + z • r‖ ^ 2 = ‖c‖ ^ 2 + ‖z‖ ^ 2 * ‖r‖ ^ 2 := by
    intro z
    rw [@norm_add_sq ℂ, inner_smul_left, inner_smul_right, hqr, norm_smul, norm_smul, hq]
    simp [mul_pow]
  have hrn : ‖r‖ ^ 2 = 1 - ‖c‖ ^ 2 := by
    have h := hnorm 1
    rw [one_smul, hr, add_sub_cancel, hp, ← hr] at h
    simp only [norm_one, one_pow, one_mul] at h
    linarith
  have hcn : ‖inner ℂ p q‖ = ‖c‖ := norm_inner_symm _ _
  rw [hcn, ← hrn]
  refine le_mul_of_forall_rpow_le (sq_nonneg _)
    (Finset.sum_nonneg fun j _ => mul_nonneg (hw j) (Nat.cast_nonneg _)) fun t ht => ?_
  have ht0 : 0 < t := one_pos.trans ht
  -- the restrictions to the line, and the quotient of the `k`-th one by `z`
  set f : κ → ℂ → ℂ := fun j z => eval (fun i => (c • q + z • r) i) (P j) with hf
  have hfd : ∀ j, Differentiable ℂ (f j) := by
    intro j
    have h1 : ∀ i, Differentiable ℂ fun z : ℂ => (c • q + z • r) i := by
      intro i
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      fun_prop
    simp only [hf, eval_eq]
    fun_prop
  have hfk : f k 0 = 0 := by
    have h1 : f k 0 = eval (fun i => (c • q) i) (P k) := by simp [hf]
    rw [h1, ← norm_eq_zero, norm_eval_smul (hP k), hz, norm_zero, mul_zero]
  set g : κ → ℂ → ℂ := Function.update f k (dslope (f k) 0) with hg
  have hgd : ∀ j, Differentiable ℂ (g j) := by
    intro j
    rcases eq_or_ne j k with rfl | hj
    · rw [hg, Function.update_self, ← differentiableOn_univ,
        Complex.differentiableOn_dslope univ_mem]
      exact (hfd j).differentiableOn
    · rw [hg, Function.update_of_ne hj]
      exact hfd j
  have hfg : ∀ z, ∏ j, ‖f j z‖ ^ w j = ‖z‖ ^ w k * ∏ j, ‖g j z‖ ^ w j := by
    intro z
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k),
      ← Finset.mul_prod_erase _ (fun j => ‖g j z‖ ^ w j) (Finset.mem_univ k), ← mul_assoc]
    congr 1
    · have h1 := sub_smul_dslope (f k) 0 z
      rw [hfk, sub_zero, sub_zero, smul_eq_mul] at h1
      rw [hg, Function.update_self, ← h1, norm_mul,
        Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
    · refine Finset.prod_congr rfl fun j hj => ?_
      rw [hg, Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  set M := ∏ j, ‖eval (fun i => p i) (P j)‖ ^ w j with hM
  have hf1 : ∏ j, ‖f j 1‖ ^ w j = M := by
    have h1 : c • q + (1 : ℂ) • r = p := by rw [one_smul, hr, add_sub_cancel]
    simp only [hf, h1, hM]
  have hsq : ∀ z : ℂ, ‖z‖ = t → ‖c • q + z • r‖ ^ 2 = 1 + (t ^ 2 - 1) * ‖r‖ ^ 2 := by
    intro z hzt
    rw [hnorm, hzt, hrn]
    ring
  have hfr : ∀ z ∈ frontier (ball (0 : ℂ) t), ∏ j, ‖g j z‖ ^ w j ≤
      √(1 + (t ^ 2 - 1) * ‖r‖ ^ 2) ^ (∑ j, w j * n j) * M / t ^ w k := by
    intro z hz'
    rw [frontier_ball _ ht0.ne', mem_sphere_zero_iff_norm] at hz'
    have hx : c • q + z • r ≠ 0 := by
      intro h1
      have h2 := hsq z hz'
      rw [h1, norm_zero] at h2
      nlinarith [mul_nonneg (show 0 ≤ t ^ 2 - 1 by nlinarith) (sq_nonneg ‖r‖)]
    have h1 := prod_rpow_norm_eval_le hP hmax hx
    rw [le_div_iff₀ (Real.rpow_pos_of_pos ht0 _), ← hsq z hz', Real.sqrt_sq (norm_nonneg _),
      mul_comm, ← hz', ← hfg z]
    exact h1
  have hmain := prod_rpow_norm_le_of_forall_mem_frontier isBounded_ball hw
    (fun j => (hgd j).diffContOnCl) hfr (z := 1) (by
      rw [closure_ball _ ht0.ne', mem_closedBall_zero_iff, norm_one]
      exact ht.le)
  have h2 := hfg 1
  rw [norm_one, Real.one_rpow, one_mul, hf1] at h2
  rw [← h2, le_div_iff₀ (Real.rpow_pos_of_pos ht0 _), mul_comm] at hmain
  exact le_of_mul_le_mul_right hmain hpos

end Weights

/-- If `a ^ 2 ≤ 1 - |z| ^ 2`, then `arcsin a ≤ arccos (re z)`. -/
theorem arcsin_le_arccos_re {a : ℝ} {z : ℂ} (h : a ^ 2 ≤ 1 - ‖z‖ ^ 2) :
    Real.arcsin a ≤ Real.arccos z.re := by
  rcases le_or_gt a 0 with ha | ha
  · exact (Real.arcsin_nonpos.2 ha).trans (Real.arccos_nonneg _)
  rw [Real.arcsin_eq_arccos ha.le]
  refine Real.arccos_le_arccos ((Complex.re_le_norm z).trans ?_)
  exact Real.le_sqrt_of_sq_le (by linarith)

variable [Fintype ι]

section Sphere

variable {P : κ → MvPolynomial ι ℂ} {n : κ → ℕ} {δ : κ → ℝ} {p : EuclideanSpace ℂ ι}

/-- For `∑ k, δ k ^ 2 * n k ≤ 1`, the complex line through a maximum `p` of
`∏ k, |P k| ^ (δ k ^ 2)` on the unit sphere makes an angle of sine at least `δ k` with the complex
line through every zero `q` of `P k`. -/
theorem sq_le_one_sub_norm_inner_sq (hP : ∀ k, (P k).IsHomogeneous (n k)) (h0 : ∀ k, P k ≠ 0)
    (hsum : ∑ k, δ k ^ 2 * n k ≤ 1) (hp : ‖p‖ = 1)
    (hmax : ∀ x : EuclideanSpace ℂ ι, ‖x‖ = 1 → ∏ k, ‖eval (fun i => x i) (P k)‖ ^ (δ k ^ 2) ≤
      ∏ k, ‖eval (fun i => p i) (P k)‖ ^ (δ k ^ 2))
    (k : κ) {q : EuclideanSpace ℂ ι} (hq : ‖q‖ = 1) (hz : eval (fun i => q i) (P k) = 0) :
    δ k ^ 2 ≤ 1 - ‖inner ℂ p q‖ ^ 2 := by
  have h1 := weight_le_of_forall_prod_le hP h0 (fun k => sq_nonneg (δ k)) hp hmax k hq hz
  have h2 : ‖inner ℂ p q‖ ≤ 1 := by simpa [hp, hq] using norm_inner_le_norm (𝕜 := ℂ) p q
  have h3 : 0 ≤ 1 - ‖inner ℂ p q‖ ^ 2 := by nlinarith [norm_nonneg (inner ℂ p q)]
  exact h1.trans (mul_le_of_le_one_left h3 hsum)

/-- **Weighted theorem on zeros of complex homogeneous polynomials**, Theorem 1.10 of
A. Glazyrin, R. Karasev and A. Polyanskii, *Covering by planks and avoiding zeros of polynomials*,
Int. Math. Res. Not. IMRN 2023, no. 13, 11684–11700, arXiv:2112.05382; the method is that of
O. Ortega-Moreno, *The complex plank problem, revisited* (2021). Let `P k` be nonzero homogeneous
polynomials of degrees `n k`, and let `δ k` be real numbers with `∑ k, δ k ^ 2 * n k ≤ 1`. If `p` is
a maximum of `∏ k, |P k| ^ (δ k ^ 2)` on the unit sphere of `ℂ^ι`, then the angular distance from
`p` to each zero of `P k` on the sphere is at least `arcsin (δ k)`. The angle between unit vectors
is `arccos (re ⟪p, q⟫)`. The hypothesis `0 < δ k` of the printed statement is not needed. -/
theorem arcsin_le_angle_of_forall_prod_le (hP : ∀ k, (P k).IsHomogeneous (n k))
    (h0 : ∀ k, P k ≠ 0) (hsum : ∑ k, δ k ^ 2 * n k ≤ 1) (hp : ‖p‖ = 1)
    (hmax : ∀ x : EuclideanSpace ℂ ι, ‖x‖ = 1 → ∏ k, ‖eval (fun i => x i) (P k)‖ ^ (δ k ^ 2) ≤
      ∏ k, ‖eval (fun i => p i) (P k)‖ ^ (δ k ^ 2))
    (k : κ) {q : EuclideanSpace ℂ ι} (hq : ‖q‖ = 1) (hz : eval (fun i => q i) (P k) = 0) :
    Real.arcsin (δ k) ≤ Real.arccos (Complex.re (inner ℂ p q)) :=
  arcsin_le_arccos_re (sq_le_one_sub_norm_inner_sq hP h0 hsum hp hmax k hq hz)

/-- The form with Euclidean distances of Theorem 1.10 of arXiv:2112.05382, stated in the remark
after it: a maximum `p` of `∏ k, |P k| ^ (δ k ^ 2)` on the unit sphere has distance at least `δ k`
from the set of all zeros of `P k` in `ℂ^ι`. -/
theorem le_dist_of_forall_prod_le (hP : ∀ k, (P k).IsHomogeneous (n k)) (h0 : ∀ k, P k ≠ 0)
    (hsum : ∑ k, δ k ^ 2 * n k ≤ 1) (hp : ‖p‖ = 1)
    (hmax : ∀ x : EuclideanSpace ℂ ι, ‖x‖ = 1 → ∏ k, ‖eval (fun i => x i) (P k)‖ ^ (δ k ^ 2) ≤
      ∏ k, ‖eval (fun i => p i) (P k)‖ ^ (δ k ^ 2))
    (k : κ) {q : EuclideanSpace ℂ ι} (hz : eval (fun i => q i) (P k) = 0) :
    δ k ≤ dist p q := by
  refine (le_abs_self _).trans (abs_le_of_sq_le_sq ?_ dist_nonneg)
  rw [dist_eq_norm, @norm_sub_sq ℂ, hp]
  rcases eq_or_ne q 0 with rfl | hq
  · have hn : n k ≠ 0 := by
      intro hn
      have h1 : (P k).totalDegree = 0 :=
        (totalDegree_zero_iff_isHomogeneous ι).2 (hn ▸ hP k)
      rw [totalDegree_eq_zero_iff_eq_C] at h1
      rw [h1, eval_C] at hz
      rw [hz, map_zero] at h1
      exact h0 k h1
    have h2 : δ k ^ 2 * 1 ≤ δ k ^ 2 * n k :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn) (sq_nonneg _)
    have h3 : δ k ^ 2 * n k ≤ ∑ j, δ j ^ 2 * n j :=
      Finset.single_le_sum (f := fun j => δ j ^ 2 * (n j : ℝ)) (fun j _ => by positivity)
        (Finset.mem_univ k)
    simp only [inner_zero_right, map_zero, norm_zero]
    linarith
  · have hN := norm_pos_iff.2 hq
    have hN' : ((‖q‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
    have h1 : ‖((‖q‖ : ℝ) : ℂ)⁻¹ • q‖ = 1 := by
      rw [norm_smul, norm_inv, Complex.norm_real, norm_norm, inv_mul_cancel₀ hN.ne']
    have h2 := sq_le_one_sub_norm_inner_sq hP h0 hsum hp hmax k h1 (by
      rw [← norm_eq_zero, norm_eval_smul (hP k), hz, norm_zero, mul_zero])
    rw [inner_smul_right, norm_mul, norm_inv, Complex.norm_real, norm_norm] at h2
    have h3 : RCLike.re (inner ℂ p q) ≤ ‖inner ℂ p q‖ := Complex.re_le_norm _
    have h4 : ‖q‖⁻¹ * ‖inner ℂ p q‖ * ‖q‖ = ‖inner ℂ p q‖ := by field_simp
    nlinarith [sq_nonneg (‖q‖⁻¹ * ‖inner ℂ p q‖ - ‖q‖)]

/-- The weighted product of absolute values attains its maximum on the unit sphere. -/
theorem exists_forall_prod_rpow_norm_eval_le [Nonempty ι] (P : κ → MvPolynomial ι ℂ) {w : κ → ℝ}
    (hw : ∀ k, 0 ≤ w k) :
    ∃ p : EuclideanSpace ℂ ι, ‖p‖ = 1 ∧ ∀ x : EuclideanSpace ℂ ι, ‖x‖ = 1 →
      ∏ k, ‖eval (fun i => x i) (P k)‖ ^ w k ≤ ∏ k, ‖eval (fun i => p i) (P k)‖ ^ w k := by
  have hcont : Continuous fun x : EuclideanSpace ℂ ι =>
      ∏ k, ‖eval (fun i => x i) (P k)‖ ^ w k := by
    refine continuous_finsetProd _ fun k _ => Continuous.rpow_const ?_ fun _ => Or.inr (hw k)
    exact ((MvPolynomial.continuous_eval (P k)).comp (by fun_prop)).norm
  obtain ⟨p, hp, hmax⟩ := (isCompact_sphere (0 : EuclideanSpace ℂ ι) 1).exists_isMaxOn
    (nonempty_coe_sort.1 (NormedSpace.sphere_nonempty_rclike ℂ zero_le_one)) hcont.continuousOn
  exact ⟨p, mem_sphere_zero_iff_norm.1 hp, fun x hx => hmax (mem_sphere_zero_iff_norm.2 hx)⟩

/-- For nonzero homogeneous polynomials `P k` of degrees `n k` on `ℂ^ι`, `ι ≠ ∅`, with
`∑ k, δ k ^ 2 * n k ≤ 1` there is a point of the unit sphere that has distance at least `δ k` from
all zeros of `P k`, for every `k`. -/
theorem exists_norm_eq_one_forall_le_dist [Nonempty ι] (hP : ∀ k, (P k).IsHomogeneous (n k))
    (h0 : ∀ k, P k ≠ 0) (hsum : ∑ k, δ k ^ 2 * n k ≤ 1) :
    ∃ p : EuclideanSpace ℂ ι, ‖p‖ = 1 ∧ ∀ (k : κ) (q : EuclideanSpace ℂ ι),
      eval (fun i => q i) (P k) = 0 → δ k ≤ dist p q := by
  obtain ⟨p, hp, hmax⟩ := exists_forall_prod_rpow_norm_eval_le P fun k => sq_nonneg (δ k)
  exact ⟨p, hp, fun k q hq => le_dist_of_forall_prod_le hP h0 hsum hp hmax k hq⟩

/-- **Complex plank theorem** of K. Ball, *The complex plank problem*, Bull. London Math. Soc. 33
(2001), no. 4, 433–442, for finitely many planks: for unit vectors `v k` in `ℂ^ι`, `ι ≠ ∅`, and
real numbers with `∑ k, δ k ^ 2 ≤ 1` there is a unit vector `p` with `δ k ≤ |⟪v k, p⟫|` for
every `k`. It is the case of linear polynomials in `exists_norm_eq_one_forall_le_dist`. -/
theorem exists_forall_le_norm_inner [Nonempty ι] {v : κ → EuclideanSpace ℂ ι}
    (hv : ∀ k, ‖v k‖ = 1) (hsum : ∑ k, δ k ^ 2 ≤ 1) :
    ∃ p : EuclideanSpace ℂ ι, ‖p‖ = 1 ∧ ∀ k, δ k ≤ ‖inner ℂ (v k) p‖ := by
  set P : κ → MvPolynomial ι ℂ := fun k => ∑ i, C (star (v k i)) * X i with hP
  have hev : ∀ k (x : EuclideanSpace ℂ ι), eval (fun i => x i) (P k) = inner ℂ (v k) x := by
    intro k x
    simp only [hP, map_sum, map_mul, eval_C, eval_X, PiLp.inner_apply]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hself : ∀ k, inner ℂ (v k) (v k) = (1 : ℂ) := by
    intro k
    rw [inner_self_eq_norm_sq_to_K, hv k]
    simp
  have hhom : ∀ k, (P k).IsHomogeneous 1 := fun k =>
    IsHomogeneous.sum _ _ _ fun i _ => by
      simpa using (isHomogeneous_C ι (star (v k i))).mul (isHomogeneous_X ℂ i)
  have h0 : ∀ k, P k ≠ 0 := by
    intro k h
    have h1 := hev k (v k)
    rw [h, map_zero, hself k] at h1
    exact zero_ne_one h1
  obtain ⟨p, hp, h⟩ := exists_norm_eq_one_forall_le_dist (δ := δ) hhom h0 (by simpa using hsum)
  refine ⟨p, hp, fun k => (h k (p - inner ℂ (v k) p • v k) ?_).trans_eq ?_⟩
  · rw [hev, inner_sub_right, inner_smul_right, hself k, mul_one, sub_self]
  · rw [dist_eq_norm, sub_sub_cancel, norm_smul, hv k, mul_one]

end Sphere

section Single

/-- **Zeros of a complex homogeneous polynomial**, Theorem 1.2 of A. Glazyrin, R. Karasev and
A. Polyanskii, *Covering by planks and avoiding zeros of polynomials*, Int. Math. Res. Not. IMRN
2023, no. 13, 11684–11700, arXiv:2112.05382; the method is that of O. Ortega-Moreno, *The complex
plank problem, revisited* (2021). If a nonzero homogeneous polynomial `P` of degree `n` on `ℂ^ι`
attains the maximum of its absolute value on the unit sphere at `p`, then the angular distance from
`p` to each zero of `P` on the sphere is at least `arcsin (1 / √n)`. (For `n = 0` there is no
zero.) -/
theorem arcsin_one_div_sqrt_le_angle_of_forall_norm_eval_le {P : MvPolynomial ι ℂ} {n : ℕ}
    (hP : P.IsHomogeneous n) (h0 : P ≠ 0) {p : EuclideanSpace ℂ ι} (hp : ‖p‖ = 1)
    (hmax : ∀ x : EuclideanSpace ℂ ι, ‖x‖ = 1 →
      ‖eval (fun i => x i) P‖ ≤ ‖eval (fun i => p i) P‖)
    {q : EuclideanSpace ℂ ι} (hq : ‖q‖ = 1) (hz : eval (fun i => q i) P = 0) :
    Real.arcsin (1 / √n) ≤ Real.arccos (Complex.re (inner ℂ p q)) := by
  refine arcsin_le_angle_of_forall_prod_le (κ := Unit) (P := fun _ => P) (n := fun _ => n)
    (δ := fun _ => 1 / √n) (fun _ => hP) (fun _ => h0) ?_ hp (fun x hx => ?_) () hq hz
  · rw [Fintype.sum_unique, div_pow, Real.sq_sqrt (Nat.cast_nonneg n), one_pow]
    rcases eq_or_ne (n : ℝ) 0 with hn | hn <;> simp [hn]
  · rw [Fintype.prod_unique, Fintype.prod_unique]
    exact Real.rpow_le_rpow (norm_nonneg _) (hmax x hx) (sq_nonneg _)

/-- The case of two variables, Lemma 3.1 of arXiv:2112.05382, due to O. Ortega-Moreno, *The complex
plank problem, revisited* (2021): a maximum of the absolute value of a nonzero homogeneous
polynomial of degree `n` on the unit sphere of `ℂ^2` has angular distance at least `arcsin (1 / √n)`
from the zeros on the sphere. -/
theorem arcsin_one_div_sqrt_le_angle_of_two_variables {P : MvPolynomial (Fin 2) ℂ} {n : ℕ}
    (hP : P.IsHomogeneous n) (h0 : P ≠ 0) {p : EuclideanSpace ℂ (Fin 2)} (hp : ‖p‖ = 1)
    (hmax : ∀ x : EuclideanSpace ℂ (Fin 2), ‖x‖ = 1 →
      ‖eval (fun i => x i) P‖ ≤ ‖eval (fun i => p i) P‖)
    {q : EuclideanSpace ℂ (Fin 2)} (hq : ‖q‖ = 1) (hz : eval (fun i => q i) P = 0) :
    Real.arcsin (1 / √n) ≤ Real.arccos (Complex.re (inner ℂ p q)) :=
  arcsin_one_div_sqrt_le_angle_of_forall_norm_eval_le hP h0 hp hmax hq hz

end Single

/-- For unit vectors `p`, `q` of a complex inner product space the angle in the underlying real
inner product space is `arccos (re ⟪p, q⟫)`. -/
theorem angle_rclikeToReal_eq_arccos_re_inner {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {p q : E} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) :
    letI := InnerProductSpace.rclikeToReal ℂ E
    InnerProductGeometry.angle p q = Real.arccos (Complex.re (inner ℂ p q)) := by
  let := InnerProductSpace.rclikeToReal ℂ E
  rw [InnerProductGeometry.angle, hp, hq, one_mul, div_one]
  rfl

end TopComb.PolynomialPlanks

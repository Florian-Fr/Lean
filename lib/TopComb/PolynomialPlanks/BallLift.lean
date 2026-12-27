module

public import TopComb.PolynomialPlanks.Sphere
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

@[expose] public section

/-!
# Maxima of polynomials on a ball, lifted to a sphere

A polynomial in the variables `ι` is also a function on the sphere in `ℝ^(Option ι)` that does not
depend on the additional coordinate. The sphere of radius `r` in `ℝ^(Option ι)` projects onto the
ball of radius `r` in `ℝ^ι`, so a maximum of the absolute value of the polynomial `Q` on the ball is
the image of a maximum on the sphere, and the bound for the angle between a maximum and a zero of
`Q` on the sphere gives a bound on the ball.

* `inner_add_sqrt_mul_sqrt_le`: if `|Q|` is maximal at `p` on the ball of radius `r`, and `y` is a
  zero of `Q` in this ball, then the angle between the lifts of `p` and `y` is at least `π / (2N)`,
  where `deg Q ≤ N`.
* `norm_le_mul_cos_of_eval_eq_zero`: if `Q` vanishes on `m` concentric spheres, whose lifts have
  equal distances smaller than `π / N`, then a maximum `p` lies inside the smallest of them.

The lift of the ball to a sphere is the method of Section 4 of A. Glazyrin, R. Karasev and
A. Polyanskii, *Covering by planks and avoiding zeros of polynomials*, Int. Math. Res. Not. IMRN
2023, no. 13, 11684–11700, arXiv:2112.05382.
-/

noncomputable section

open MvPolynomial Real

namespace TopComb.PolynomialPlanks

variable {ι : Type*} [Fintype ι]

/-- Substitution of linear forms does not increase the total degree. -/
private lemma totalDegree_aeval_le_of_homogeneous {σ τ : Type*}
    (g : σ → MvPolynomial τ ℝ) (hg : ∀ i, (g i).IsHomogeneous 1) (p : MvPolynomial σ ℝ) :
    (aeval g p).totalDegree ≤ p.totalDegree := by
  conv_lhs => rw [p.as_sum, map_sum]
  refine totalDegree_finsetSum_le fun α hα ↦ ?_
  have himg : (aeval g (monomial α (p.coeff α))).IsHomogeneous (Finsupp.degree α) := by
    simpa [one_mul] using (isHomogeneous_monomial (p.coeff α) rfl).aeval g hg
  exact himg.totalDegree_le.trans (le_totalDegree hα)

/-- The point `(x, h)` of `ℝ^(Option ι)`, divided by `r`. -/
def liftPoint (r : ℝ) (x : EuclideanSpace ℝ ι) (h : ℝ) : EuclideanSpace ℝ (Option ι) :=
  WithLp.toLp 2 fun o => r⁻¹ * o.elim h (fun i => x i)

lemma inner_liftPoint (r : ℝ) (x y : EuclideanSpace ℝ ι) (h k : ℝ) :
    inner ℝ (liftPoint r x h) (liftPoint r y k) = r⁻¹ ^ 2 * (inner ℝ x y + h * k) := by
  simp only [liftPoint, PiLp.inner_apply, Fintype.sum_option, Option.elim, RCLike.inner_apply,
    conj_trivial, mul_add, Finset.mul_sum]
  rw [add_comm]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => by ring
  · ring

lemma norm_liftPoint {r : ℝ} (hr : 0 < r) {x : EuclideanSpace ℝ ι} (hx : ‖x‖ ≤ r) :
    ‖liftPoint r x (√(r ^ 2 - ‖x‖ ^ 2))‖ = 1 := by
  have h : (0 : ℝ) ≤ r ^ 2 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  have h2 : ‖liftPoint r x (√(r ^ 2 - ‖x‖ ^ 2))‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_liftPoint, real_inner_self_eq_norm_sq,
      mul_self_sqrt h]
    field_simp
    ring
  nlinarith [norm_nonneg (liftPoint r x (√(r ^ 2 - ‖x‖ ^ 2)))]

/-- **The angle between the lifts of a maximum and a zero**: let `Q` be a real polynomial of degree
at most `N`, let `|Q|` be maximal at `p` on the ball of radius `r`, and let `y` be a zero of `Q` in
this ball. The lifts `(p, √(r² - |p|²))` and `(y, √(r² - |y|²))` lie on the sphere of radius `r`,
and their angle is at least `π / (2N)`. -/
theorem inner_add_sqrt_mul_sqrt_le {Q : MvPolynomial ι ℝ} {N : ℕ} (hN : 1 ≤ N)
    (hQ : Q.totalDegree ≤ N) {r : ℝ} (hr : 0 < r) {p y : EuclideanSpace ℝ ι} (hp : ‖p‖ ≤ r)
    (hy : ‖y‖ ≤ r)
    (hmax : ∀ x : EuclideanSpace ℝ ι, ‖x‖ ≤ r → |eval (fun i => x i) Q| ≤ |eval (fun i => p i) Q|)
    (hne : eval (fun i => p i) Q ≠ 0) (h0 : eval (fun i => y i) Q = 0) :
    inner ℝ p y + √(r ^ 2 - ‖p‖ ^ 2) * √(r ^ 2 - ‖y‖ ^ 2) ≤ r ^ 2 * cos (π / (2 * N)) := by
  set R : MvPolynomial (Option ι) ℝ := aeval (fun i => C r * X (some i)) Q with hR
  have hRdeg : R.totalDegree ≤ N := (totalDegree_aeval_le_of_homogeneous _
    (fun i => by simpa using (isHomogeneous_C (Option ι) r).mul (isHomogeneous_X ℝ (some i)))
    Q).trans hQ
  have hev (z : EuclideanSpace ℝ (Option ι)) :
      eval (fun o => z o) R = eval (fun i => r * z (some i)) Q := by
    rw [hR, ← aeval_eq_eval, ← aeval_eq_eval, ← AlgHom.comp_apply, comp_aeval]
    simp
  have hev' (x : EuclideanSpace ℝ ι) (h : ℝ) :
      eval (fun o => liftPoint r x h o) R = eval (fun i => x i) Q := by
    rw [hev]
    simp [liftPoint, hr.ne']
  have key := pi_div_le_angle_of_forall_abs_eval_le hN hRdeg (norm_liftPoint hr hp)
    (norm_liftPoint hr hy) (fun z hz => ?_) (by rwa [hev']) (by rwa [hev'])
  · have hc := cos_le_cos_of_nonneg_of_le_pi (by positivity)
      (InnerProductGeometry.angle_le_pi _ _) key
    rw [InnerProductGeometry.cos_angle, norm_liftPoint hr hp, norm_liftPoint hr hy, mul_one,
      div_one, inner_liftPoint, inv_pow, inv_mul_le_iff₀ (by positivity)] at hc
    exact hc
  · rw [hev', hev]
    refine hmax (WithLp.toLp 2 fun i => r * z (some i)) ?_
    have h1 : ‖(WithLp.toLp 2 fun i => r * z (some i) : EuclideanSpace ℝ ι)‖ ^ 2 ≤ r ^ 2 := by
      have hz2 : ∑ o, z o ^ 2 = 1 := by
        rw [← EuclideanSpace.real_norm_sq_eq, hz, one_pow]
      rw [Fintype.sum_option] at hz2
      rw [EuclideanSpace.real_norm_sq_eq]
      simp only [mul_pow, ← Finset.mul_sum]
      nlinarith [sq_nonneg (z none), sq_nonneg r]
    exact abs_le_of_sq_le_sq' h1 hr.le |>.2

/-- **Position of a maximum between concentric spheres**: let `Q` be a real polynomial of degree at
most `N` that vanishes on the spheres of the radii `r * cos ((2j + 1)α/2)`, `j < m`, where
`α < π / N` and `m α ≤ π / 2`. If `|Q|` is maximal at `p` on the ball of radius `r`, then
`|p| ≤ r * cos (m α)`. On the sphere in `ℝ^(Option ι)` this says that the lift of `p` does not lie
between two of the parallel spheres on which the lift of `Q` vanishes. -/
theorem norm_le_mul_cos_of_eval_eq_zero {Q : MvPolynomial ι ℝ} {N m : ℕ} (hN : 1 ≤ N)
    (hQ : Q.totalDegree ≤ N) {r α : ℝ} (hr : 0 < r) (hα : 0 < α) (hαN : α < π / N)
    (hmα : m * α ≤ π / 2) {p : EuclideanSpace ℝ ι} (hp : ‖p‖ ≤ r)
    (hmax : ∀ x : EuclideanSpace ℝ ι, ‖x‖ ≤ r → |eval (fun i => x i) Q| ≤ |eval (fun i => p i) Q|)
    (hne : eval (fun i => p i) Q ≠ 0)
    (h0 : ∀ j < m, ∀ y : EuclideanSpace ℝ ι, ‖y‖ = r * cos ((2 * j + 1) * α / 2) →
      eval (fun i => y i) Q = 0) :
    ‖p‖ ≤ r * cos (m * α) := by
  classical
  rcases isEmpty_or_nonempty ι with hι | hι
  · rw [Subsingleton.elim p 0, norm_zero]
    exact mul_nonneg hr.le (cos_nonneg_of_mem_Icc
      ⟨by linarith [mul_nonneg m.cast_nonneg hα.le, pi_pos], hmα⟩)
  obtain ⟨e, he, hpe⟩ : ∃ e : EuclideanSpace ℝ ι, ‖e‖ = 1 ∧ p = ‖p‖ • e := by
    by_cases hp0 : p = 0
    · obtain ⟨i⟩ := hι
      exact ⟨EuclideanSpace.single i 1, by simp, by simp [hp0]⟩
    · exact ⟨‖p‖⁻¹ • p, norm_smul_inv_norm hp0, by
        rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hp0), one_smul]⟩
  set ψ := arccos (‖p‖ / r) with hψ
  have hpr : ‖p‖ / r ≤ 1 := (div_le_one hr).2 hp
  have hpr0 : 0 ≤ ‖p‖ / r := by positivity
  have hψ0 : 0 ≤ ψ := arccos_nonneg _
  have hψ2 : ψ ≤ π / 2 := arccos_le_pi_div_two.2 hpr0
  have hnp : ‖p‖ = r * cos ψ := by
    rw [hψ, cos_arccos (by linarith) hpr]
    field_simp
  have hstep : ∀ j ≤ m, j * α ≤ ψ := by
    intro j
    induction j with
    | zero => intro _; simpa using hψ0
    | succ j ih =>
      intro hj
      have hj' := ih (by omega)
      set β := (2 * j + 1) * α / 2 with hβ
      have hβ0 : 0 ≤ β := by positivity
      have hβ2 : β ≤ π / 2 := by
        have : ((j : ℝ) + 1) * α ≤ m * α :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hα.le
        linarith
      have hcβ : 0 ≤ cos β := cos_nonneg_of_mem_Icc ⟨by linarith, hβ2⟩
      have hcψ : 0 ≤ cos ψ := cos_nonneg_of_mem_Icc ⟨by linarith, hψ2⟩
      have hsβ : 0 ≤ sin β := sin_nonneg_of_nonneg_of_le_pi hβ0 (by linarith)
      have hsψ : 0 ≤ sin ψ := sin_nonneg_of_nonneg_of_le_pi hψ0 (by linarith)
      have hny : ‖(r * cos β) • e‖ = r * cos β := by
        rw [norm_smul, he, mul_one, Real.norm_of_nonneg (by positivity)]
      have h1 := inner_add_sqrt_mul_sqrt_le hN hQ hr hp (y := (r * cos β) • e)
        (hny.trans_le (mul_le_of_le_one_right hr.le (cos_le_one _))) hmax hne
        (h0 j (by omega) _ hny)
      have h2 (t : ℝ) (ht : 0 ≤ sin t) : √(r ^ 2 - (r * cos t) ^ 2) = r * sin t := by
        rw [← sqrt_sq (by positivity : 0 ≤ r * sin t)]
        congr 1
        nlinarith [sin_sq_add_cos_sq t]
      have h3 : inner ℝ p ((r * cos β) • e) = r ^ 2 * (cos ψ * cos β) := by
        rw [inner_smul_right, hpe, inner_smul_left, real_inner_self_eq_norm_sq, he, hnp]
        simp
        ring
      rw [h3, hny, hnp, h2 _ hsψ, h2 _ hsβ] at h1
      have h4 : cos |ψ - β| ≤ cos (π / (2 * N)) := by
        rw [cos_abs, cos_sub]
        have : 0 < r ^ 2 := by positivity
        nlinarith
      have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
      have h5 : π / (2 * N) ≤ |ψ - β| := by
        by_contra! h
        refine absurd h4 (not_le.2 (cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) ?_ h))
        rw [div_le_iff₀ (by positivity)]
        have : (1 : ℝ) ≤ N := by exact_mod_cast hN
        nlinarith [pi_pos]
      have h6 : α / 2 < π / (2 * N) := by
        have : π / (2 * N) = π / N / 2 := by field_simp
        linarith
      have h7 : β = j * α + α / 2 := by rw [hβ]; ring
      rw [Nat.cast_succ, add_mul, one_mul]
      rcases le_abs'.1 h5 with h | h <;> linarith
  have hm := hstep m le_rfl
  rw [hnp]
  exact mul_le_mul_of_nonneg_left
    (cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith) hm) hr.le

end TopComb.PolynomialPlanks

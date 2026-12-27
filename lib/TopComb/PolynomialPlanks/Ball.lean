module

public import TopComb.PolynomialPlanks.BallLift
public import TopComb.PolynomialPlanks.BallMultiplier
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Topology.Algebra.MvPolynomial
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

/-!
# A point of the ball far from the zeros of a polynomial

Let `P` be a nonzero real polynomial in `d` variables of degree at most `n`, where `n ≥ 1`.

* `exists_isMax_mul_ballMultiplier`: some maximum of `|P(x) G_n(|x|)|` on the unit ball has
  distance at least `1 / n` from every zero of `P` in `ℝ^d`. Here `G_n` is the function
  `ballMultiplier n`, which depends neither on `P` nor on `d`.
* `exists_even_analytic_multiplier`: the same statement for a sequence `G` of even analytic
  functions.
* `exists_forall_one_div_le_dist`: some point of the unit ball has distance at least `1 / n` from
  every zero of `P`. For a product of `n` affine functions this is Bang's plank theorem for the ball
  and planks of equal width.

These are Theorem 1.5 and Corollary 1.7 of A. Glazyrin, R. Karasev and A. Polyanskii, *Covering by
planks and avoiding zeros of polynomials*, Int. Math. Res. Not. IMRN 2023, no. 13, 11684–11700,
arXiv:2112.05382.

## The proof

As in the paper, the ball of radius `r = 2N / (n π)` with `N = n + 2m` is lifted to a sphere, `P`
is multiplied by a polynomial of degree `2m` in `|x|²` that vanishes on `m` concentric spheres, and
`m` tends to infinity. The angles between the lifts of these spheres are slightly smaller than
`π / N`, namely `π / N - 1 / N³`. Therefore the lower bound `π / (2N)` for the angle between a
maximum and a zero suffices to show that a maximum lies inside the smallest sphere, and the case of
equality in this bound is not needed.
-/

noncomputable section

open MvPolynomial Real Filter Topology

namespace TopComb.PolynomialPlanks

variable {ι : Type*} [Fintype ι]

/-- A nonzero real polynomial does not vanish on a ball of positive radius. -/
lemma exists_norm_le_eval_ne_zero {P : MvPolynomial ι ℝ} (h0 : P ≠ 0) {r : ℝ} (hr : 0 < r) :
    ∃ x : EuclideanSpace ℝ ι, ‖x‖ ≤ r ∧ eval (fun i => x i) P ≠ 0 := by
  by_contra! h
  set M : ℝ := Fintype.card ι + 1 with hM
  have hM1 : 1 ≤ M := by simp [hM]
  have hM0 : 0 < M := by linarith
  refine h0 (funext_set (fun _ => Set.Icc 0 (r / M))
    (fun _ => Set.Icc_infinite (by positivity)) fun x hx => ?_)
  rw [map_zero]
  refine h (WithLp.toLp 2 x) (abs_le_of_sq_le_sq' ?_ hr.le).2
  rw [EuclideanSpace.real_norm_sq_eq]
  have h1 : ∀ i ∈ Finset.univ, x i ^ 2 ≤ (r / M) ^ 2 := fun i _ =>
    pow_le_pow_left₀ (hx i trivial).1 (hx i trivial).2 2
  refine (Finset.sum_le_card_nsmul _ _ _ h1).trans ?_
  rw [nsmul_eq_mul, Finset.card_univ, div_pow, mul_div_assoc', div_le_iff₀ (by positivity)]
  have h2 : (Fintype.card ι : ℝ) ≤ M ^ 2 := by nlinarith
  nlinarith [sq_nonneg r]

/-- The polynomial `P(x) ∏_{i < m} (1 - (|x| / ρ_i)²)`. -/
def radialProduct (P : MvPolynomial ι ℝ) (m : ℕ) (ρ : ℕ → ℝ) : MvPolynomial ι ℝ :=
  P * ∏ i ∈ Finset.range m, (1 - C ((ρ i)⁻¹ ^ 2) * ∑ k, X k ^ 2)

lemma eval_radialProduct (P : MvPolynomial ι ℝ) (m : ℕ) (ρ : ℕ → ℝ) (x : EuclideanSpace ℝ ι) :
    eval (fun i => x i) (radialProduct P m ρ) =
      eval (fun i => x i) P * ∏ i ∈ Finset.range m, (1 - (‖x‖ / ρ i) ^ 2) := by
  simp only [radialProduct, map_mul, map_prod, map_sub, map_one, eval_C, map_sum, map_pow, eval_X]
  rw [← EuclideanSpace.real_norm_sq_eq]
  simp only [div_eq_inv_mul, mul_pow]

lemma radialProduct_ne_zero {P : MvPolynomial ι ℝ} (h0 : P ≠ 0) (m : ℕ) (ρ : ℕ → ℝ) :
    radialProduct P m ρ ≠ 0 := by
  refine mul_ne_zero h0 (Finset.prod_ne_zero_iff.2 fun i _ h => ?_)
  simpa using congrArg (eval fun _ => (0 : ℝ)) h

lemma totalDegree_radialProduct_le (P : MvPolynomial ι ℝ) (m : ℕ) (ρ : ℕ → ℝ) :
    (radialProduct P m ρ).totalDegree ≤ P.totalDegree + 2 * m := by
  refine (totalDegree_mul _ _).trans (Nat.add_le_add_left ?_ _)
  refine (totalDegree_finsetProd _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ 2 fun i _ => ?_).trans (by simp [mul_comm])
  refine (totalDegree_sub _ _).trans (max_le (by simp) ((totalDegree_mul _ _).trans ?_))
  rw [totalDegree_C, zero_add]
  exact totalDegree_finsetSum_le fun k _ => (totalDegree_pow _ _).trans (by simp)

/-- The approximation step: a maximum of the absolute value of `P(x) ∏_{i < m} (1 - (|x| / ρ_i)²)`
on the ball of radius `r`, where the `ρ_i` are the radii of `m` spheres whose lifts to the sphere
of radius `r` have the distance `α < π / (n + 2m)`. The index `i` counts from the
smallest sphere. -/
private lemma exists_approx {P : MvPolynomial ι ℝ} {n : ℕ} (hn : 1 ≤ n) (hP : P.totalDegree ≤ n)
    (h0 : P ≠ 0) (m : ℕ) {r α : ℝ} (hr : 0 < r) (hα : 0 < α) (hαN : α < π / (n + 2 * m : ℕ))
    (hmα : m * α ≤ π / 2) :
    ∃ p : EuclideanSpace ℝ ι, ‖p‖ ≤ r ∧ ‖p‖ ≤ r * cos (m * α) ∧
      (∀ x : EuclideanSpace ℝ ι, ‖x‖ ≤ r →
        |eval (fun i => x i) P * ∏ i ∈ Finset.range m,
            (1 - (‖x‖ / (r * cos ((2 * (m - 1 - i : ℕ) + 1) * α / 2))) ^ 2)| ≤
          |eval (fun i => p i) P * ∏ i ∈ Finset.range m,
            (1 - (‖p‖ / (r * cos ((2 * (m - 1 - i : ℕ) + 1) * α / 2))) ^ 2)|) ∧
      ∀ y : EuclideanSpace ℝ ι, ‖y‖ ≤ r → eval (fun i => y i) P = 0 →
        inner ℝ p y + √(r ^ 2 - ‖p‖ ^ 2) * √(r ^ 2 - ‖y‖ ^ 2) ≤
          r ^ 2 * cos (π / (2 * (n + 2 * m : ℕ))) := by
  set ρ : ℕ → ℝ := fun i => r * cos ((2 * (m - 1 - i : ℕ) + 1) * α / 2) with hρ
  set Q := radialProduct P m ρ with hQ
  have hcont : Continuous fun x : EuclideanSpace ℝ ι => |eval (fun i => x i) Q| :=
    ((MvPolynomial.continuous_eval Q).comp (by fun_prop)).abs
  obtain ⟨p, hp, hpmax⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ ι) r).exists_isMaxOn
    ⟨0, by simp [hr.le]⟩ hcont.continuousOn
  have hp' : ‖p‖ ≤ r := by simpa using hp
  have hmax (x : EuclideanSpace ℝ ι) (hx : ‖x‖ ≤ r) :
      |eval (fun i => x i) Q| ≤ |eval (fun i => p i) Q| := hpmax (by simpa using hx)
  have hne : eval (fun i => p i) Q ≠ 0 := by
    obtain ⟨x, hx, hxne⟩ := exists_norm_le_eval_ne_zero (radialProduct_ne_zero h0 m ρ) hr
    exact abs_pos.1 ((abs_pos.2 hxne).trans_le (hmax x hx))
  have hdeg : Q.totalDegree ≤ n + 2 * m :=
    (totalDegree_radialProduct_le P m ρ).trans (by omega)
  refine ⟨p, hp', norm_le_mul_cos_of_eval_eq_zero (by omega) hdeg hr hα hαN hmα hp' hmax hne ?_,
    fun x hx => by simpa only [hQ, eval_radialProduct] using hmax x hx, fun y hy hy0 =>
      inner_add_sqrt_mul_sqrt_le (by omega) hdeg hr hp' hy hmax hne
        (by rw [hQ, eval_radialProduct, hy0, zero_mul])⟩
  intro j hj y hy
  have hβ : 0 < cos ((2 * j + 1) * α / 2) := by
    refine cos_pos_of_mem_Ioo ⟨by linarith [pi_pos, (by positivity : 0 < (2 * j + 1) * α / 2)], ?_⟩
    have : ((j : ℝ) + 1) * α ≤ m * α := mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hα.le
    linarith
  rw [hQ, eval_radialProduct, Finset.prod_eq_zero (i := m - 1 - j)
    (Finset.mem_range.2 (by omega)), mul_zero]
  have h1 : m - 1 - (m - 1 - j) = j := by omega
  rw [hρ]
  simp only [h1, hy]
  rw [div_self (by positivity)]
  norm_num

private lemma mul_sinc (x : ℝ) : x * sinc x = sin x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [sinc_of_ne_zero hx, mul_div_cancel₀ _ hx]

/-! ### The choice of the radius and of the spheres -/

/-- The degree `N = n + 2m`. -/
private def deg (n m : ℕ) : ℕ := n + 2 * m

/-- The radius `r = 2N / (n π)` of the sphere. -/
private def rad (n m : ℕ) : ℝ := 2 * deg n m / (n * π)

/-- The angle `α = π / N - 1 / N³` between consecutive spheres. -/
private def ang (n m : ℕ) : ℝ := π / deg n m - 1 / (deg n m : ℝ) ^ 3

private lemma one_le_deg {n : ℕ} (hn : 1 ≤ n) (m : ℕ) : (1 : ℝ) ≤ deg n m := by
  exact_mod_cast hn.trans (Nat.le_add_right _ _)

private lemma cast_deg (n m : ℕ) : (deg n m : ℝ) = n + 2 * m := by simp [deg]

private lemma rad_pos {n : ℕ} (hn : 1 ≤ n) (m : ℕ) : 0 < rad n m := by
  have := one_le_deg hn m
  have : (0 : ℝ) < n := by exact_mod_cast hn
  unfold rad
  positivity

private lemma ang_pos {n : ℕ} (hn : 1 ≤ n) (m : ℕ) : 0 < ang n m := by
  have h := one_le_deg hn m
  have h1 : 1 / (deg n m : ℝ) ^ 3 ≤ 1 / deg n m :=
    one_div_le_one_div_of_le (by positivity) (le_self_pow₀ h (by norm_num))
  have h2 : 1 / (deg n m : ℝ) < π / deg n m :=
    div_lt_div_of_pos_right (by linarith [pi_gt_three]) (by positivity)
  unfold ang
  linarith

private lemma ang_lt {n : ℕ} (hn : 1 ≤ n) (m : ℕ) : ang n m < π / deg n m := by
  have h := one_le_deg hn m
  have : 0 < 1 / (deg n m : ℝ) ^ 3 := by positivity
  unfold ang
  linarith

private lemma mul_ang_le {n : ℕ} (hn : 1 ≤ n) (m : ℕ) : m * ang n m ≤ π / 2 := by
  have h := one_le_deg hn m
  have h1 : m * ang n m ≤ m * (π / deg n m) :=
    mul_le_mul_of_nonneg_left (ang_lt hn m).le m.cast_nonneg
  refine h1.trans ?_
  rw [mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos, cast_deg]
  nlinarith [pi_pos, (n.cast_nonneg : (0 : ℝ) ≤ n)]

private lemma tendsto_deg (n : ℕ) : Tendsto (fun m => (deg n m : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono
    (fun m => show m ≤ deg n m by unfold deg; omega) tendsto_id)

private lemma tendsto_rad {n : ℕ} (hn : 1 ≤ n) : Tendsto (rad n) atTop atTop := by
  have h : (0 : ℝ) < n := by exact_mod_cast hn
  have : rad n = fun m => 2 / (n * π) * (deg n m : ℝ) := by
    funext m
    unfold rad
    ring
  rw [this]
  exact (tendsto_deg n).const_mul_atTop (by positivity)

private lemma tendsto_one_div_deg (n : ℕ) :
    Tendsto (fun m => 1 / (deg n m : ℝ)) atTop (𝓝 0) := by
  simpa using (tendsto_deg n).const_div_atTop 1

/-- The maximum lies in a ball of radius close to `1`. -/
private lemma rad_mul_cos_le {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    rad n m * cos (m * ang n m) ≤ 1 + 1 / deg n m := by
  have h := one_le_deg hn m
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hr := rad_pos hn m
  have h1 : cos (m * ang n m) ≤ π / 2 - m * ang n m := by
    rw [← sin_pi_div_two_sub]
    exact sin_le (by linarith [mul_ang_le hn m])
  refine (mul_le_mul_of_nonneg_left h1 hr.le).trans ?_
  have h2 : rad n m * (π / 2 - m * ang n m) = 1 + 1 / deg n m * (2 * m / (n * π * deg n m)) := by
    unfold rad ang
    have h3 := cast_deg n m
    have : (0 : ℝ) < n := by linarith
    have : (0 : ℝ) < deg n m := by linarith
    field_simp
    rw [h3]
    ring
  rw [h2]
  have h4 : 2 * m / (n * π * deg n m) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have h5 : 1 ≤ n * π := by nlinarith [pi_gt_three]
    have h6 : 2 * (m : ℝ) ≤ deg n m := by rw [cast_deg]; linarith
    nlinarith
  have h7 : 0 ≤ 1 / (deg n m : ℝ) := by positivity
  nlinarith

/-- The colatitude of the `i`-th sphere. -/
private def colat (n m i : ℕ) : ℝ := π / 2 - (2 * (m - 1 - i : ℕ) + 1) * ang n m / 2

private lemma cast_index {m i : ℕ} (hi : i < m) : ((m - 1 - i : ℕ) : ℝ) = m - 1 - i := by
  rw [Nat.sub_sub, Nat.cast_sub (by omega)]
  push_cast
  ring

private lemma colat_eq {n : ℕ} (hn : 1 ≤ n) {m i : ℕ} (hi : i < m) :
    colat n m i = ((n : ℝ) + 1 + 2 * i) * π / (2 * deg n m) +
      (2 * (m - 1 - i) + 1) / (2 * (deg n m : ℝ) ^ 3) := by
  have h := one_le_deg hn m
  have : (0 : ℝ) < deg n m := by linarith
  unfold colat ang
  rw [cast_index hi]
  have h3 := cast_deg n m
  field_simp
  rw [h3]
  ring

private lemma index_bounds {n m i : ℕ} (hi : i < m) :
    (0 : ℝ) ≤ 2 * (m - 1 - i) + 1 ∧ 2 * ((m : ℝ) - 1 - i) + 1 ≤ deg n m := by
  have h1 : (i : ℝ) + 1 ≤ m := by exact_mod_cast hi
  rw [cast_deg]
  constructor <;> linarith [(n.cast_nonneg : (0 : ℝ) ≤ n), (i.cast_nonneg : (0 : ℝ) ≤ i)]

private lemma radius_lower {n : ℕ} (hn : 1 ≤ n) {m i : ℕ} (hi : i < m) :
    2 / (n * π) * ((n : ℝ) + 1 + 2 * i) ≤
      rad n m * cos ((2 * (m - 1 - i : ℕ) + 1) * ang n m / 2) := by
  have h := one_le_deg hn m
  have hN : (0 : ℝ) < deg n m := by linarith
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hα := ang_pos hn m
  have h1 : ((n : ℝ) + 1 + 2 * i) * π / (2 * deg n m) ≤ colat n m i := by
    rw [colat_eq hn hi]
    have := (index_bounds (n := n) hi).1
    have : 0 ≤ (2 * ((m : ℝ) - 1 - i) + 1) / (2 * (deg n m : ℝ) ^ 3) := by positivity
    linarith
  have h2 : colat n m i ≤ π / 2 := by
    unfold colat
    have : 0 ≤ (2 * ((m - 1 - i : ℕ) : ℝ) + 1) * ang n m / 2 := by positivity
    linarith
  have h3 := mul_le_sin (le_trans (by positivity) h1) h2
  rw [colat, sin_pi_div_two_sub] at h3
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h3 (rad_pos hn m).le)
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 / π)) (rad_pos hn m).le)
  unfold rad
  field_simp

private lemma tendsto_radius {n : ℕ} (hn : 1 ≤ n) (i : ℕ) :
    Tendsto (fun m => rad n m * cos ((2 * (m - 1 - i : ℕ) + 1) * ang n m / 2)) atTop
      (𝓝 (((n : ℝ) + 1 + 2 * i) / n)) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : Tendsto (fun m => rad n m * colat n m i) atTop (𝓝 (((n : ℝ) + 1 + 2 * i) / n)) := by
    have h2 : Tendsto (fun m => ((n : ℝ) + 1 + 2 * i) / n + 1 / deg n m) atTop
        (𝓝 (((n : ℝ) + 1 + 2 * i) / n + 0)) := (tendsto_one_div_deg n).const_add _
    rw [add_zero] at h2
    have h3 (m : ℕ) (hi : i < m) : rad n m * colat n m i = ((n : ℝ) + 1 + 2 * i) / n +
        1 / deg n m * ((2 * (m - 1 - i) + 1) / (n * π * deg n m)) := by
      have h := one_le_deg hn m
      have : (0 : ℝ) < deg n m := by linarith
      rw [colat_eq hn hi]
      unfold rad
      field_simp
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2 ?_ ?_
    · filter_upwards [eventually_gt_atTop i] with m hi
      have h := one_le_deg hn m
      have := (index_bounds (n := n) hi).1
      rw [h3 m hi]
      have : 0 ≤ 1 / (deg n m : ℝ) * ((2 * ((m : ℝ) - 1 - i) + 1) / (n * π * deg n m)) := by
        positivity
      linarith
    · filter_upwards [eventually_gt_atTop i] with m hi
      have h := one_le_deg hn m
      rw [h3 m hi]
      have h4 : (2 * ((m : ℝ) - 1 - i) + 1) / (n * π * deg n m) ≤ 1 := by
        rw [div_le_one (by positivity)]
        have h5 : 1 ≤ n * π := by nlinarith [pi_gt_three]
        nlinarith [(index_bounds (n := n) hi).2]
      have h7 : 0 ≤ 1 / (deg n m : ℝ) := by positivity
      nlinarith
  have h2 : Tendsto (fun m => colat n m i) atTop (𝓝 0) := by
    have := h1.mul (tendsto_rad hn).inv_tendsto_atTop
    rw [mul_zero] at this
    refine this.congr fun m => ?_
    have := rad_pos hn m
    simp only [Pi.inv_apply]
    field_simp
  have h3 := h1.mul ((continuous_sinc.tendsto 0).comp h2)
  rw [sinc_zero, mul_one] at h3
  refine h3.congr fun m => ?_
  rw [Function.comp_apply, mul_assoc, mul_sinc, colat, sin_pi_div_two_sub]

/-- The bound for the angle on spheres of growing radius gives the bound `1 / n` for the distance
in the limit. -/
private lemma one_div_le_dist_of_tendsto {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} (hn : 1 ≤ n) {l : Filter ℕ} [l.NeBot] (hl : l ≤ atTop) {p : ℕ → E} {a y : E}
    (hp : Tendsto p l (𝓝 a)) (hpr : ∀ m, ‖p m‖ ≤ rad n m)
    (h : ∀ᶠ m in l, ‖y‖ ≤ rad n m ∧ inner ℝ (p m) y + √(rad n m ^ 2 - ‖p m‖ ^ 2) *
      √(rad n m ^ 2 - ‖y‖ ^ 2) ≤ rad n m ^ 2 * cos (π / (2 * deg n m))) :
    1 / (n : ℝ) ≤ dist a y := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hrad : Tendsto (rad n) l atTop := (tendsto_rad hn).mono_left hl
  have hheight {q : ℕ → E} {b : E} (hq : Tendsto q l (𝓝 b)) (hqr : ∀ᶠ m in l, ‖q m‖ ≤ rad n m) :
      Tendsto (fun m => rad n m - √(rad n m ^ 2 - ‖q m‖ ^ 2)) l (𝓝 0) := by
    have h1 : Tendsto (fun m => ‖q m‖ ^ 2 * (rad n m)⁻¹) l (𝓝 0) := by
      simpa using (hq.norm.pow 2).mul hrad.inv_tendsto_atTop
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 ?_ ?_
    · refine Eventually.of_forall fun m => sub_nonneg.2 ?_
      rw [sqrt_le_left (rad_pos hn m).le]
      linarith [sq_nonneg ‖q m‖]
    · filter_upwards [hqr] with m hm
      have hr := rad_pos hn m
      rw [sub_le_comm]
      refine le_sqrt_of_sq_le ?_
      have h2 : ‖q m‖ ^ 2 * (rad n m)⁻¹ * rad n m = ‖q m‖ ^ 2 := by field_simp
      have h3 : ‖q m‖ ^ 2 * (rad n m)⁻¹ ≤ rad n m := by
        rw [← div_eq_mul_inv, div_le_iff₀ hr]
        nlinarith [norm_nonneg (q m)]
      have h4 : 0 ≤ ‖q m‖ ^ 2 * (rad n m)⁻¹ := by positivity
      nlinarith
  have h1 := hheight hp (Eventually.of_forall hpr)
  have h2 := hheight (tendsto_const_nhds (x := y)) (h.mono fun _ => And.left)
  have h3 : Tendsto (fun m => ‖p m - y‖ ^ 2 + (√(rad n m ^ 2 - ‖p m‖ ^ 2) -
      √(rad n m ^ 2 - ‖y‖ ^ 2)) ^ 2) l (𝓝 (‖a - y‖ ^ 2)) := by
    have h4 := ((hp.sub_const y).norm.pow 2).add ((h2.sub h1).pow 2)
    simp only [sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at h4
    refine h4.congr fun m => ?_
    ring
  have h4 : Tendsto (fun m => (1 / (n : ℝ) * sinc (π / (4 * deg n m))) ^ 2) l
      (𝓝 ((1 / (n : ℝ)) ^ 2)) := by
    have h5 : Tendsto (fun m => π / (4 * (deg n m : ℝ))) l (𝓝 0) := by
      have := ((tendsto_one_div_deg n).mono_left hl).const_mul (π / 4)
      rw [mul_zero] at this
      exact this.congr fun m => by ring
    have h6 := (((continuous_sinc.tendsto 0).comp h5).const_mul (1 / (n : ℝ))).pow 2
    simpa only [sinc_zero, mul_one, Function.comp_apply] using h6
  have h5 : (1 / (n : ℝ)) ^ 2 ≤ ‖a - y‖ ^ 2 := by
    refine le_of_tendsto_of_tendsto h4 h3 ?_
    filter_upwards [h] with m hm
    obtain ⟨hy, hin⟩ := hm
    have hN : (0 : ℝ) < deg n m := by linarith [one_le_deg hn m]
    have hr := rad_pos hn m
    have hs1 : √(rad n m ^ 2 - ‖p m‖ ^ 2) ^ 2 = rad n m ^ 2 - ‖p m‖ ^ 2 :=
      sq_sqrt (sub_nonneg.2 (pow_le_pow_left₀ (norm_nonneg _) (hpr m) 2))
    have hs2 : √(rad n m ^ 2 - ‖y‖ ^ 2) ^ 2 = rad n m ^ 2 - ‖y‖ ^ 2 :=
      sq_sqrt (sub_nonneg.2 (pow_le_pow_left₀ (norm_nonneg _) hy 2))
    have h6 : 1 / (n : ℝ) * sinc (π / (4 * deg n m)) = 2 * rad n m * sin (π / (4 * deg n m)) := by
      rw [← mul_sinc, ← mul_assoc]
      congr 1
      unfold rad
      field_simp
      norm_num
    have h7 : cos (π / (2 * deg n m)) = 1 - 2 * sin (π / (4 * deg n m)) ^ 2 := by
      have h8 : π / (2 * deg n m) = 2 * (π / (4 * deg n m)) := by field_simp; norm_num
      rw [h8, cos_two_mul, cos_sq']
      ring
    rw [h7] at hin
    rw [h6, norm_sub_sq_real]
    nlinarith
  rw [dist_eq_norm]
  exact abs_le_of_sq_le_sq' h5 (norm_nonneg _) |>.2

/-- **A maximum on the ball far from the zeros** (Theorem 1.5 of A. Glazyrin, R. Karasev and
A. Polyanskii, *Covering by planks and avoiding zeros of polynomials*, Int. Math. Res. Not. IMRN
2023, no. 13, 11684–11700, arXiv:2112.05382): let `P` be a nonzero real polynomial of degree at
most `n`, `n ≥ 1`, and let `G_n(t) = ∏_{i ≥ 0} (1 - (n t / (n + 1 + 2i))²)`. The absolute value of
`P(x) G_n(|x|)` has a maximum `p` on the unit ball with distance at least `1 / n` from every zero of
`P`, inside or outside the ball. -/
theorem exists_isMax_mul_ballMultiplier {n : ℕ} (hn : 1 ≤ n) {P : MvPolynomial ι ℝ}
    (hP : P.totalDegree ≤ n) (h0 : P ≠ 0) :
    ∃ p : EuclideanSpace ℝ ι, ‖p‖ ≤ 1 ∧
      (∀ x : EuclideanSpace ℝ ι, ‖x‖ ≤ 1 →
        |eval (fun i => x i) P * ballMultiplier n ‖x‖| ≤
          |eval (fun i => p i) P * ballMultiplier n ‖p‖|) ∧
      ∀ q : EuclideanSpace ℝ ι, eval (fun i => q i) P = 0 → 1 / (n : ℝ) ≤ dist p q := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  choose p hpr hpc hmax hzero using fun m : ℕ => exists_approx hn hP h0 m (rad_pos hn m)
    (ang_pos hn m) (ang_lt hn m) (mul_ang_le hn m)
  have hp1 (m : ℕ) : ‖p m‖ ≤ 1 + 1 / deg n m := (hpc m).trans (rad_mul_cos_le hn m)
  have hp2 (m : ℕ) : p m ∈ Metric.closedBall (0 : EuclideanSpace ℝ ι) 2 := by
    have : 1 / (deg n m : ℝ) ≤ 1 := by
      rw [div_le_one (by linarith [one_le_deg hn m])]
      exact one_le_deg hn m
    simpa using (hp1 m).trans (by linarith)
  obtain ⟨a, -, φ, hφ, ha⟩ := (isCompact_closedBall _ _).tendsto_subseq hp2
  set l : Filter ℕ := map φ atTop
  have hl : l ≤ atTop := hφ.tendsto_atTop
  have hpl : Tendsto p l (𝓝 a) := tendsto_map'_iff.2 ha
  have hrad : Tendsto (rad n) l atTop := (tendsto_rad hn).mono_left hl
  have hlim {q : ℕ → EuclideanSpace ℝ ι} {b : EuclideanSpace ℝ ι} (hq : Tendsto q l (𝓝 b)) :
      Tendsto (fun m => |eval (fun i => q m i) P * ∏ i ∈ Finset.range m,
        (1 - (‖q m‖ / (rad n m * cos ((2 * (m - 1 - i : ℕ) + 1) * ang n m / 2))) ^ 2)|) l
        (𝓝 |eval (fun i => b i) P * ballMultiplier n ‖b‖|) := by
    have hc : Continuous fun x : EuclideanSpace ℝ ι => eval (fun i => x i) P :=
      (MvPolynomial.continuous_eval P).comp (by fun_prop)
    refine (((hc.tendsto b).comp hq).mul (tendsto_prod_ballMultiplier hn (m := fun m => m)
      (by positivity : 0 < 2 / (n * π)) hl hq.norm
      (fun i => (tendsto_radius hn i).mono_left hl)
      (Eventually.of_forall fun m i hi => radius_lower hn hi))).abs
  refine ⟨a, ?_, fun x hx => ?_, fun q hq => ?_⟩
  · refine le_of_tendsto_of_tendsto' hpl.norm ?_ hp1
    simpa using ((tendsto_one_div_deg n).mono_left hl).const_add 1
  · refine le_of_tendsto_of_tendsto (hlim tendsto_const_nhds) (hlim hpl) ?_
    filter_upwards [hrad.eventually_ge_atTop 1] with m hm
    exact hmax m x (hx.trans hm)
  · refine one_div_le_dist_of_tendsto hn hl hpl hpr ?_
    filter_upwards [hrad.eventually_ge_atTop ‖q‖] with m hm
    exact ⟨hm, hzero m q hm hq⟩

/-- **Theorem 1.5** of A. Glazyrin, R. Karasev and A. Polyanskii, *Covering by planks and avoiding
zeros of polynomials*, Int. Math. Res. Not. IMRN 2023, no. 13, 11684–11700, arXiv:2112.05382: there
are even real analytic functions `G 1, G 2, …` of one variable such that for every dimension `d` and
every nonzero real polynomial `P` in `d` variables of degree at most `n`, `n ≥ 1`, some maximum of
`|P(x) G_n(|x|)|` on the unit ball has distance at least `1 / n` from the zero set of `P`. -/
theorem exists_even_analytic_multiplier :
    ∃ G : ℕ → ℝ → ℝ, (∀ n, (G n).Even) ∧ (∀ n t, AnalyticAt ℝ (G n) t) ∧
      ∀ (d n : ℕ), 1 ≤ n → ∀ P : MvPolynomial (Fin d) ℝ, P.totalDegree ≤ n → P ≠ 0 →
        ∃ p : EuclideanSpace ℝ (Fin d), ‖p‖ ≤ 1 ∧
          (∀ x : EuclideanSpace ℝ (Fin d), ‖x‖ ≤ 1 →
            |eval (fun i => x i) P * G n ‖x‖| ≤ |eval (fun i => p i) P * G n ‖p‖|) ∧
          ∀ q : EuclideanSpace ℝ (Fin d), eval (fun i => q i) P = 0 → 1 / (n : ℝ) ≤ dist p q :=
  ⟨ballMultiplier, ballMultiplier_neg, analyticAt_ballMultiplier,
    fun _ _ hn _ hP h0 => exists_isMax_mul_ballMultiplier hn hP h0⟩

/-- **A point of the ball far from the zeros of a polynomial** (Corollary 1.7 of A. Glazyrin,
R. Karasev and A. Polyanskii, *Covering by planks and avoiding zeros of polynomials*, Int. Math.
Res. Not. IMRN 2023, no. 13, 11684–11700, arXiv:2112.05382): for every nonzero real polynomial `P`
of degree at most `n`, `n ≥ 1`, there is a point of the unit ball with distance at least `1 / n`
from every zero of `P`. -/
theorem exists_forall_one_div_le_dist {n : ℕ} (hn : 1 ≤ n) {P : MvPolynomial ι ℝ}
    (hP : P.totalDegree ≤ n) (h0 : P ≠ 0) :
    ∃ p : EuclideanSpace ℝ ι, ‖p‖ ≤ 1 ∧
      ∀ q : EuclideanSpace ℝ ι, eval (fun i => q i) P = 0 → 1 / (n : ℝ) ≤ dist p q := by
  obtain ⟨p, hp, -, h⟩ := exists_isMax_mul_ballMultiplier hn hP h0
  exact ⟨p, hp, h⟩

end TopComb.PolynomialPlanks

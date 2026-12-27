module

public import TopComb.PolynomialPlanks.TrigZeros
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.Topology.Algebra.MvPolynomial

@[expose] public section

/-!
# Maxima of real polynomials on the sphere are far from the zeros

Let `P` be a real polynomial of degree at most `n ≥ 1` that is not zero on the unit sphere, and let
`p` be a point of the sphere where `|P|` is maximal.

* `TopComb.PolynomialPlanks.pi_div_le_angle_of_forall_abs_eval_le`: every zero of `P` on the sphere
  has angle at least `π / (2n)` with `p`.
* `TopComb.PolynomialPlanks.exists_forall_pi_div_le_angle`: some point of the sphere has angle at
  least `π / (2n)` with all zeros of `P` on the sphere.
* `TopComb.PolynomialPlanks.exists_circle_through_of_angle_eq`,
  `TopComb.PolynomialPlanks.exists_circle_of_angle_eq`: if the angle is `π / (2n)` for some zero,
  then `P` is `P(p) cos (n t)` on a great circle through `p`, where `t` is the angle from `p`.

These are Theorems 1.1 and 1.3 of A. Glazyrin, R. Karasev and A. Polyanskii, *Covering by planks and
avoiding zeros of polynomials*, Int. Math. Res. Not. IMRN 2023, no. 13, 11684–11700,
arXiv:2112.05382, whose proofs are attributed there to Y. Zhao, *Exploring a planet, revisited*,
Amer. Math. Monthly 129 (2022), 678–680, arXiv:2110.04376. Zhao's article gives the case of a
product of linear forms, for the zone conjecture of L. Fejes Tóth with equal widths, a theorem of
Z. Jiang and A. Polyanskii, *Proof of László Fejes Tóth's zone conjecture*, Geom. Funct. Anal. 27
(2017), 1367–1377. The restriction of `P` to the great circle through `p` and a zero is a
trigonometric polynomial of degree at most `n`, to which the comparison theorems of
`TopComb.PolynomialPlanks.TrigZeros` apply.
-/

open Real MvPolynomial InnerProductGeometry

open scoped RealInnerProductSpace

namespace TopComb.PolynomialPlanks

section GreatCircle

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem inner_cos_smul_add_sin_smul {p u : E} (hp : ‖p‖ = 1) (hu : ‖u‖ = 1) (hpu : ⟪p, u⟫ = 0)
    (s t : ℝ) : ⟪cos s • p + sin s • u, cos t • p + sin t • u⟫ = cos (s - t) := by
  have hup : ⟪u, p⟫ = 0 := by rw [real_inner_comm, hpu]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, hpu, hup,
    real_inner_self_eq_norm_sq, hp, hu, cos_sub]
  ring

theorem norm_cos_smul_add_sin_smul {p u : E} (hp : ‖p‖ = 1) (hu : ‖u‖ = 1) (hpu : ⟪p, u⟫ = 0)
    (t : ℝ) : ‖cos t • p + sin t • u‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← real_inner_self_eq_norm_sq,
    inner_cos_smul_add_sin_smul hp hu hpu, sub_self, cos_zero, one_pow]

/-- Two unit vectors `p`, `q` that are not parallel lie on a great circle `cos t • p + sin t • u`,
with `q` at the angle between `p` and `q`. -/
theorem exists_eq_cos_smul_add_sin_smul {p q : E} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1)
    (h0 : 0 < angle p q) (hπ : angle p q < π) :
    ∃ u : E, ‖u‖ = 1 ∧ ⟪p, u⟫ = 0 ∧ q = cos (angle p q) • p + sin (angle p q) • u := by
  set θ := angle p q with hθ
  have hin : ⟪p, q⟫ = cos θ := by
    have := cos_angle_mul_norm_mul_norm p q
    rwa [hp, hq, mul_one, mul_one, eq_comm] at this
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi h0 hπ
  refine ⟨(sin θ)⁻¹ • (q - cos θ • p), ?_, ?_, ?_⟩
  · have h1 : ‖q - cos θ • p‖ ^ 2 = sin θ ^ 2 := by
      rw [norm_sub_sq_real, norm_smul, real_inner_smul_right, real_inner_comm, hin, hp, hq, mul_one,
        norm_eq_abs, sq_abs]
      linear_combination -sin_sq_add_cos_sq θ
    have h2 : ‖q - cos θ • p‖ = sin θ := (sq_eq_sq₀ (norm_nonneg _) hs.le).1 h1
    rw [norm_smul, h2, norm_inv, norm_of_nonneg hs.le, inv_mul_cancel₀ hs.ne']
  · rw [real_inner_smul_right, inner_sub_right, real_inner_smul_right, hin,
      real_inner_self_eq_norm_sq, hp]
    ring
  · rw [smul_inv_smul₀ hs.ne']
    abel

end GreatCircle

variable {ι : Type*} [Fintype ι]

omit [Fintype ι] in
/-- The restriction of a polynomial of total degree at most `n` to a great circle is a trigonometric
polynomial of degree at most `n`. -/
theorem eval_circle_mem_trigPolySpace {P : MvPolynomial ι ℝ} {n : ℕ} (hP : P.totalDegree ≤ n)
    (p u : EuclideanSpace ℝ ι) :
    (fun t => eval (fun i => (cos t • p + sin t • u) i) P) ∈ trigPolySpace n := by
  refine eval_mem_trigPolySpace (x := fun i t => (cos t • p + sin t • u) i) hP fun i => ?_
  have h := cos_mul_add_mem_trigPolySpace 1 (p i) (u i)
  convert h using 1
  funext t
  simp [mul_comm]

private theorem eval_circle_div {P : MvPolynomial ι ℝ} {n : ℕ} (hP : P.totalDegree ≤ n)
    {p u : EuclideanSpace ℝ ι} (hp : ‖p‖ = 1) (hu : ‖u‖ = 1) (hpu : ⟪p, u⟫ = 0)
    (hmax : ∀ x : EuclideanSpace ℝ ι, ‖x‖ = 1 → |eval (fun i => x i) P| ≤ |eval (fun i => p i) P|)
    (hne : eval (fun i => p i) P ≠ 0) :
    let f := fun t =>
      (eval (fun i => p i) P)⁻¹ * eval (fun i => (cos t • p + sin t • u) i) P
    f ∈ trigPolySpace n ∧ (∀ t, |f t| ≤ 1) ∧ f 0 = 1 := by
  refine ⟨Submodule.smul_mem _ (eval (fun i => p i) P)⁻¹ (eval_circle_mem_trigPolySpace hP p u),
    fun t => ?_, ?_⟩
  · rw [abs_mul, abs_inv, inv_mul_le_one₀ (abs_pos.2 hne)]
    exact hmax _ (norm_cos_smul_add_sin_smul hp hu hpu t)
  · simp [hne]

/-- **Maxima of real polynomials on the sphere are far from the zeros.** Let `P` be a real
polynomial of degree at most `n ≥ 1`, and let `p` be a point of the unit sphere where `|P|` is
maximal, with `P(p) ≠ 0`. Then every zero `q` of `P` on the sphere has angle at least `π / (2n)`
with `p`.

Theorem 1.1 of A. Glazyrin, R. Karasev and A. Polyanskii, *Covering by planks and avoiding zeros of
polynomials*, Int. Math. Res. Not. IMRN 2023, no. 13, 11684–11700, arXiv:2112.05382 (after Y. Zhao,
*Exploring a planet, revisited*, arXiv:2110.04376). -/
theorem pi_div_le_angle_of_forall_abs_eval_le {P : MvPolynomial ι ℝ} {n : ℕ}
    (hn : 1 ≤ n) (hP : P.totalDegree ≤ n) {p q : EuclideanSpace ℝ ι} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1)
    (hmax : ∀ x : EuclideanSpace ℝ ι, ‖x‖ = 1 → |eval (fun i => x i) P| ≤ |eval (fun i => p i) P|)
    (hne : eval (fun i => p i) P ≠ 0) (h0 : eval (fun i => q i) P = 0) :
    π / (2 * n) ≤ angle p q := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  by_contra! hlt
  have hle : π / (2 * n) ≤ π / n := by gcongr; linarith
  have hlπ : angle p q < π := hlt.trans_le (hle.trans (div_le_self pi_pos.le hn'))
  rcases (angle_nonneg p q).eq_or_lt with h | h
  · refine hne ?_
    have hpq : p = q := by
      have := (inner_eq_one_iff_of_norm_eq_one (𝕜 := ℝ) hp hq).1 (by
        have := cos_angle_mul_norm_mul_norm p q
        rwa [← h, hp, hq, mul_one, mul_one, cos_zero, eq_comm] at this)
      exact this
    rw [hpq, h0]
  · obtain ⟨u, hu, hpu, e⟩ := exists_eq_cos_smul_add_sin_smul hp hq h hlπ
    obtain ⟨hf, h1, hf0⟩ := eval_circle_div hP hp hu hpu hmax hne
    have hcos := cos_le_of_abs_le_one hn hf h1 hf0 (t := angle p q)
      (by rw [abs_of_pos h]; exact hlt.le.trans hle)
    beta_reduce at hcos
    rw [← e, h0, mul_zero] at hcos
    refine absurd hcos (not_le.2 (cos_pos_of_mem_Ioo ⟨?_, ?_⟩))
    · have : 0 < n * angle p q := by positivity
      linarith [pi_pos]
    · have := mul_lt_mul_of_pos_left hlt hn0
      rwa [show (n : ℝ) * (π / (2 * n)) = π / 2 by field_simp] at this

/-- **Avoiding the zeros of a real polynomial on the sphere.** If a real polynomial `P` of degree at
most `n ≥ 1` is not zero on the unit sphere, then some point of the sphere has angle at least
`π / (2n)` with all zeros of `P` on the sphere; it can be chosen so that `|P|` is maximal there.

This follows from Theorem 1.1 of A. Glazyrin, R. Karasev and A. Polyanskii, *Covering by planks and
avoiding zeros of polynomials*, arXiv:2112.05382. -/
theorem exists_forall_pi_div_le_angle {P : MvPolynomial ι ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hP : P.totalDegree ≤ n) {x₀ : EuclideanSpace ℝ ι} (hx₀ : ‖x₀‖ = 1)
    (hne : eval (fun i => x₀ i) P ≠ 0) :
    ∃ p : EuclideanSpace ℝ ι, ‖p‖ = 1 ∧ eval (fun i => p i) P ≠ 0 ∧
      (∀ x : EuclideanSpace ℝ ι, ‖x‖ = 1 → |eval (fun i => x i) P| ≤ |eval (fun i => p i) P|) ∧
      ∀ q : EuclideanSpace ℝ ι, ‖q‖ = 1 → eval (fun i => q i) P = 0 → π / (2 * n) ≤ angle p q := by
  have hcont : Continuous fun x : EuclideanSpace ℝ ι => |eval (fun i => x i) P| :=
    (P.continuous_eval.comp (by fun_prop)).abs
  obtain ⟨p, hp, hmax⟩ := (isCompact_sphere (0 : EuclideanSpace ℝ ι) 1).exists_isMaxOn
    ⟨x₀, by simpa using hx₀⟩ hcont.continuousOn
  have hp1 : ‖p‖ = 1 := by simpa using hp
  have hmax' : ∀ x : EuclideanSpace ℝ ι, ‖x‖ = 1 →
      |eval (fun i => x i) P| ≤ |eval (fun i => p i) P| := fun x hx => hmax (by simpa using hx)
  have hpne : eval (fun i => p i) P ≠ 0 := abs_pos.1 ((abs_pos.2 hne).trans_le (hmax' x₀ hx₀))
  exact ⟨p, hp1, hpne, hmax', fun q hq h0 =>
    pi_div_le_angle_of_forall_abs_eval_le hn hP hp1 hq hmax' hpne h0⟩

/-- **The equality case.** Let `P` be a real polynomial of degree at most `n ≥ 1`, and let `p` be a
point of the unit sphere where `|P|` is maximal, with `P(p) ≠ 0`. If some zero `q` of `P` on the
sphere has angle `π / (2n)` with `p`, then on a great circle through `p`, parametrized by the angle
`t` from `p`, the polynomial `P` is `P(p) cos (n t)`; the circle passes through `q`.

This is the main step for Theorem 1.3 of A. Glazyrin, R. Karasev and A. Polyanskii, *Covering by
planks and avoiding zeros of polynomials*, Int. Math. Res. Not. IMRN 2023, no. 13, 11684–11700,
arXiv:2112.05382. -/
theorem exists_circle_through_of_angle_eq {P : MvPolynomial ι ℝ} {n : ℕ}
    (hn : 1 ≤ n) (hP : P.totalDegree ≤ n) {p q : EuclideanSpace ℝ ι} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1)
    (hmax : ∀ x : EuclideanSpace ℝ ι, ‖x‖ = 1 → |eval (fun i => x i) P| ≤ |eval (fun i => p i) P|)
    (hne : eval (fun i => p i) P ≠ 0) (h0 : eval (fun i => q i) P = 0)
    (h : angle p q = π / (2 * n)) :
    ∃ u : EuclideanSpace ℝ ι, ‖u‖ = 1 ∧ ⟪p, u⟫ = 0 ∧
      q = cos (π / (2 * n)) • p + sin (π / (2 * n)) • u ∧ ∀ t : ℝ,
      eval (fun i => (cos t • p + sin t • u) i) P = eval (fun i => p i) P * cos (n * t) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hpos : 0 < π / (2 * n) := by positivity
  have hlt : π / (2 * n) < π / n := by
    have : 0 < π / n := by positivity
    rw [show π / (2 * n) = π / n / 2 by ring]
    linarith
  obtain ⟨u, hu, hpu, e⟩ := exists_eq_cos_smul_add_sin_smul hp hq (h ▸ hpos)
    (h ▸ hlt.trans_le (div_le_self pi_pos.le hn'))
  rw [h] at e
  refine ⟨u, hu, hpu, e, fun t => ?_⟩
  obtain ⟨hf, h1, hf0⟩ := eval_circle_div hP hp hu hpu hmax hne
  have hfe := eq_cos_of_abs_le_one hn hf h1 hf0 hpos.ne' (by rwa [abs_of_pos hpos]) (by
    beta_reduce
    rw [← e, h0, mul_zero, show (n : ℝ) * (π / (2 * n)) = π / 2 by field_simp, cos_pi_div_two])
  have ht := congrFun hfe t
  beta_reduce at ht
  rw [← ht, mul_inv_cancel_left₀ hne]

/-- **The equality case**, without the position of the zero `q`: on some great circle through `p`,
parametrized by the angle `t` from `p`, the polynomial `P` is `P(p) cos (n t)`. See
`exists_circle_through_of_angle_eq`. -/
theorem exists_circle_of_angle_eq {P : MvPolynomial ι ℝ} {n : ℕ}
    (hn : 1 ≤ n) (hP : P.totalDegree ≤ n) {p q : EuclideanSpace ℝ ι} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1)
    (hmax : ∀ x : EuclideanSpace ℝ ι, ‖x‖ = 1 → |eval (fun i => x i) P| ≤ |eval (fun i => p i) P|)
    (hne : eval (fun i => p i) P ≠ 0) (h0 : eval (fun i => q i) P = 0)
    (h : angle p q = π / (2 * n)) :
    ∃ u : EuclideanSpace ℝ ι, ‖u‖ = 1 ∧ ⟪p, u⟫ = 0 ∧ ∀ t : ℝ,
      eval (fun i => (cos t • p + sin t • u) i) P = eval (fun i => p i) P * cos (n * t) :=
  let ⟨u, hu, hpu, _, h'⟩ := exists_circle_through_of_angle_eq hn hP hp hq hmax hne h0 h
  ⟨u, hu, hpu, h'⟩

end TopComb.PolynomialPlanks

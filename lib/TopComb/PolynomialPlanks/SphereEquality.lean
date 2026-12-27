module

public import TopComb.PolynomialPlanks.Sphere
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
public import Mathlib.Data.Set.Card

@[expose] public section

/-!
# The equality case: equally spaced zeros and maxima on a great circle

Let `P` be a real polynomial of degree at most `n ≥ 1`, and let `p` be a point of the unit sphere
where `|P|` is maximal, with `P(p) ≠ 0`. Suppose that the smallest possible angle `π / (2n)` between
`p` and a zero of `P` on the sphere occurs.

* `TopComb.PolynomialPlanks.exists_equally_spaced_zeros_maxima`: there is a great circle through `p`
  on which `P` has exactly `2n` zeros and `|P|` has exactly `2n` maxima; they alternate and divide
  the circle into `4n` arcs of length `π / (2n)`.
* `TopComb.PolynomialPlanks.exists_equally_spaced_zeros_maxima_plane`: the case of the unit circle
  of the plane, where the great circle is the whole circle.

These are Theorem 1.3 and the second part of Lemma 2.1 of A. Glazyrin, R. Karasev and A. Polyanskii,
*Covering by planks and avoiding zeros of polynomials*, Int. Math. Res. Not. IMRN 2023, no. 13,
11684–11700, arXiv:2112.05382; the lemma is attributed there to Y. Zhao, *Exploring a planet,
revisited*, Amer. Math. Monthly 129 (2022), 678–680, arXiv:2110.04376.
-/

open Real MvPolynomial InnerProductGeometry

open scoped RealInnerProductSpace

namespace TopComb.PolynomialPlanks

section GreatCircle

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {p u : E}

/-- The unit vectors in the plane spanned by orthogonal unit vectors `p`, `u`. -/
theorem mem_span_pair_and_norm_eq_one_iff (hp : ‖p‖ = 1) (hu : ‖u‖ = 1) (hpu : ⟪p, u⟫ = 0)
    {y : E} : y ∈ Submodule.span ℝ {p, u} ∧ ‖y‖ = 1 ↔ ∃ t : ℝ, y = cos t • p + sin t • u := by
  constructor
  · rintro ⟨hy, hy1⟩
    obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.1 hy
    have h : a * a + b * b = 1 := by
      have h := norm_add_sq_real (a • p) (b • u)
      rw [hy1, real_inner_smul_left, real_inner_smul_right, hpu, norm_smul, norm_smul, hp, hu,
        mul_one, mul_one, norm_eq_abs, norm_eq_abs, sq_abs, sq_abs] at h
      linarith
    have hz : ‖(⟨a, b⟩ : ℂ)‖ = 1 := by
      rw [Complex.norm_def, Complex.normSq_mk, h, sqrt_one]
    have hz0 : (⟨a, b⟩ : ℂ) ≠ 0 := norm_ne_zero_iff.1 (by rw [hz]; exact one_ne_zero)
    refine ⟨Complex.arg ⟨a, b⟩, ?_⟩
    rw [Complex.cos_arg hz0, Complex.sin_arg, hz, div_one, div_one]
  · rintro ⟨t, rfl⟩
    exact ⟨Submodule.mem_span_pair.2 ⟨_, _, rfl⟩, norm_cos_smul_add_sin_smul hp hu hpu t⟩

theorem cos_smul_add_sin_smul_eq_iff (hp : ‖p‖ = 1) (hu : ‖u‖ = 1) (hpu : ⟪p, u⟫ = 0) {s t : ℝ} :
    cos s • p + sin s • u = cos t • p + sin t • u ↔ ∃ m : ℤ, (m : ℝ) * (2 * π) = s - t := by
  rw [← cos_eq_one_iff, ← inner_cos_smul_add_sin_smul hp hu hpu,
    inner_eq_one_iff_of_norm_eq_one (𝕜 := ℝ) (norm_cos_smul_add_sin_smul hp hu hpu s)
      (norm_cos_smul_add_sin_smul hp hu hpu t)]

theorem angle_cos_smul_add_sin_smul (hp : ‖p‖ = 1) (hu : ‖u‖ = 1) (hpu : ⟪p, u⟫ = 0) {s t : ℝ}
    (hst : s ≤ t) (hts : t - s ≤ π) :
    angle (cos s • p + sin s • u) (cos t • p + sin t • u) = t - s := by
  rw [angle, inner_cos_smul_add_sin_smul hp hu hpu, norm_cos_smul_add_sin_smul hp hu hpu,
    norm_cos_smul_add_sin_smul hp hu hpu, mul_one, div_one, ← cos_neg, neg_sub,
    arccos_cos (sub_nonneg.2 hst) hts]

theorem finrank_span_pair_eq_two (hp : ‖p‖ = 1) (hu : ‖u‖ = 1) (hpu : ⟪p, u⟫ = 0) :
    Module.finrank ℝ (Submodule.span ℝ {p, u}) = 2 := by
  have h : LinearIndependent ℝ ![p, u] := by
    rw [LinearIndependent.pair_iff]
    intro a b hab
    constructor
    · have h := congrArg (fun y => ⟪p, y⟫) hab
      simpa [inner_add_right, real_inner_smul_right, hpu, hp] using h
    · have h := congrArg (fun y => ⟪u, y⟫) hab
      simpa [inner_add_right, real_inner_smul_right, hpu, hu, real_inner_comm] using h
  have h' := finrank_span_eq_card h
  rwa [Matrix.range_cons_cons_empty, Fintype.card_fin] at h'

end GreatCircle

/-- A sequence of period `4n` without other repetitions takes `2n` values at the indices of a fixed
parity. -/
private theorem ncard_range_two_mul_add {α : Type*} {n : ℕ} (hn : 1 ≤ n) {x : ℤ → α}
    (hx : ∀ j k, x j = x k ↔ (4 * n : ℤ) ∣ j - k) (r : ℤ) :
    {y | ∃ k : ℤ, y = x (2 * k + r)}.ncard = 2 * n := by
  have e : {y | ∃ k : ℤ, y = x (2 * k + r)} =
      (fun k : ℕ => x (2 * k + r)) '' (Finset.range (2 * n) : Set ℕ) := by
    ext y
    constructor
    · rintro ⟨k, rfl⟩
      have h₀ : (2 * n : ℤ) ≠ 0 := by omega
      have h₁ := Int.emod_nonneg k h₀
      have h₂ := Int.emod_lt_of_pos k (show (0 : ℤ) < 2 * n by omega)
      refine ⟨(k % (2 * n)).toNat, by simp only [Finset.coe_range, Set.mem_Iio]; omega, ?_⟩
      beta_reduce
      rw [Int.toNat_of_nonneg h₁, hx]
      exact ⟨-(k / (2 * n)), by linear_combination 2 * Int.emod_add_mul_ediv k (2 * n)⟩
    · rintro ⟨k, -, rfl⟩
      exact ⟨k, rfl⟩
  rw [e, Set.InjOn.ncard_image, Set.ncard_coe_finset, Finset.card_range]
  intro j hj k hk h
  simp only [Finset.coe_range, Set.mem_Iio] at hj hk
  obtain ⟨m, hm⟩ := (hx _ _).1 h
  have h₁ : (j : ℤ) - k = 2 * n * m := by linarith
  have h₂ : m = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · nlinarith
    · nlinarith
  rw [h₂] at h₁
  omega

variable {ι : Type*} [Fintype ι]

/-- **The equality case for maxima of real polynomials on the sphere.** Let `P` be a real polynomial
of degree at most `n ≥ 1`, and let `p` be a point of the unit sphere where `|P|` is maximal, with
`P(p) ≠ 0`. Suppose that some zero `q` of `P` on the sphere has angle `π / (2n)` with `p`. Then
there is a great circle, the unit circle of the plane `V` spanned by `p` and a unit vector `u`
orthogonal to `p`, with the following properties. Let `x k` be the point of the circle at the angle
`k π / (2n)` from `p`. Then `x 0 = p` and `x 1 = q`, consecutive points have angle `π / (2n)`, and
there are `4n` distinct points `x k`. On the circle, `P` vanishes exactly at the `2n` points
`x (2k + 1)`, and `|P|` takes its maximal value exactly at the `2n` points `x (2k)`.

Theorem 1.3 of A. Glazyrin, R. Karasev and A. Polyanskii, *Covering by planks and avoiding zeros of
polynomials*, Int. Math. Res. Not. IMRN 2023, no. 13, 11684–11700, arXiv:2112.05382. -/
theorem exists_equally_spaced_zeros_maxima {P : MvPolynomial ι ℝ} {n : ℕ}
    (hn : 1 ≤ n) (hP : P.totalDegree ≤ n) {p q : EuclideanSpace ℝ ι} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1)
    (hmax : ∀ x : EuclideanSpace ℝ ι, ‖x‖ = 1 → |eval (fun i => x i) P| ≤ |eval (fun i => p i) P|)
    (hne : eval (fun i => p i) P ≠ 0) (h0 : eval (fun i => q i) P = 0)
    (h : angle p q = π / (2 * n)) :
    ∃ (u : EuclideanSpace ℝ ι) (V : Submodule ℝ (EuclideanSpace ℝ ι)) (x : ℤ → EuclideanSpace ℝ ι),
      ‖u‖ = 1 ∧ ⟪p, u⟫ = 0 ∧ V = Submodule.span ℝ {p, u} ∧ Module.finrank ℝ V = 2 ∧
      (∀ k : ℤ, x k = cos (k * (π / (2 * n))) • p + sin (k * (π / (2 * n))) • u) ∧
      x 0 = p ∧ x 1 = q ∧ (∀ k, x k ∈ V ∧ ‖x k‖ = 1) ∧
      (∀ k, angle (x k) (x (k + 1)) = π / (2 * n)) ∧
      (∀ j k, x j = x k ↔ (4 * n : ℤ) ∣ j - k) ∧
      (∀ y ∈ V, ‖y‖ = 1 → (eval (fun i => y i) P = 0 ↔ ∃ k, y = x (2 * k + 1))) ∧
      (∀ y ∈ V, ‖y‖ = 1 →
        (|eval (fun i => y i) P| = |eval (fun i => p i) P| ↔ ∃ k, y = x (2 * k))) ∧
      {y | y ∈ V ∧ ‖y‖ = 1 ∧ eval (fun i => y i) P = 0}.ncard = 2 * n ∧
      {y | y ∈ V ∧ ‖y‖ = 1 ∧ |eval (fun i => y i) P| = |eval (fun i => p i) P|}.ncard = 2 * n := by
  obtain ⟨u, hu, hpu, hqu, hcos⟩ := exists_circle_through_of_angle_eq hn hP hp hq hmax hne h0 h
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hπ := pi_pos
  let x : ℤ → EuclideanSpace ℝ ι := fun k =>
    cos (k * (π / (2 * n))) • p + sin (k * (π / (2 * n))) • u
  have hxV : ∀ k, x k ∈ Submodule.span ℝ {p, u} ∧ ‖x k‖ = 1 := fun k =>
    (mem_span_pair_and_norm_eq_one_iff hp hu hpu).2 ⟨_, rfl⟩
  have hx : ∀ j k, x j = x k ↔ (4 * n : ℤ) ∣ j - k := by
    intro j k
    refine (cos_smul_add_sin_smul_eq_iff hp hu hpu).trans (exists_congr fun m => ?_)
    have e : (j : ℝ) * (π / (2 * n)) - k * (π / (2 * n)) = (j - k) * (π / (2 * n)) := by ring
    have e' : (m : ℝ) * (2 * π) = (4 * n * m) * (π / (2 * n)) := by field_simp; ring
    rw [e, e', mul_left_inj' (by positivity), ← sub_eq_zero, ← sub_eq_zero (a := j - k)]
    constructor
    · intro h
      have : (4 * n * m - (j - k) : ℤ) = 0 := by exact_mod_cast h
      linarith
    · intro h
      have : (4 * n * m - (j - k) : ℤ) = 0 := by linarith
      exact_mod_cast this
  have hzero : ∀ y ∈ Submodule.span ℝ {p, u}, ‖y‖ = 1 →
      (eval (fun i => y i) P = 0 ↔ ∃ k, y = x (2 * k + 1)) := by
    intro y hy hy1
    constructor
    · intro h
      obtain ⟨t, rfl⟩ := (mem_span_pair_and_norm_eq_one_iff hp hu hpu).1 ⟨hy, hy1⟩
      rw [hcos, mul_eq_zero, or_iff_right hne] at h
      obtain ⟨k, hk⟩ := cos_eq_zero_iff.1 h
      have ht : t = ((2 * k + 1 : ℤ) : ℝ) * (π / (2 * n)) := by
        push_cast
        field_simp
        linarith
      exact ⟨k, by rw [ht]⟩
    · rintro ⟨k, rfl⟩
      have e : (n : ℝ) * (((2 * k + 1 : ℤ) : ℝ) * (π / (2 * n))) = (2 * k + 1) * π / 2 := by
        push_cast
        field_simp
      simp only [x]
      rw [hcos, e, cos_eq_zero_iff.2 ⟨k, rfl⟩, mul_zero]
  have hmaxi : ∀ y ∈ Submodule.span ℝ {p, u}, ‖y‖ = 1 →
      (|eval (fun i => y i) P| = |eval (fun i => p i) P| ↔ ∃ k, y = x (2 * k)) := by
    intro y hy hy1
    constructor
    · intro h
      obtain ⟨t, rfl⟩ := (mem_span_pair_and_norm_eq_one_iff hp hu hpu).1 ⟨hy, hy1⟩
      rw [hcos, abs_mul, mul_eq_left₀ (abs_ne_zero.2 hne), abs_cos_eq_one_iff] at h
      obtain ⟨k, hk⟩ := h
      have ht : t = ((2 * k : ℤ) : ℝ) * (π / (2 * n)) := by
        push_cast
        field_simp
        linarith
      exact ⟨k, by rw [ht]⟩
    · rintro ⟨k, rfl⟩
      have e : (n : ℝ) * (((2 * k : ℤ) : ℝ) * (π / (2 * n))) = k * π := by
        push_cast
        field_simp
      simp only [x]
      rw [hcos, e, abs_mul, abs_cos_eq_one_iff.2 ⟨k, rfl⟩, mul_one]
  refine ⟨u, _, x, hu, hpu, rfl, finrank_span_pair_eq_two hp hu hpu, fun _ => rfl, by simp [x], ?_,
    hxV, fun k => ?_, hx, hzero, hmaxi, ?_, ?_⟩
  · simp only [x, Int.cast_one, one_mul]
    exact hqu.symm
  · have hpos : 0 < π / (2 * n) := by positivity
    have hle : π / (2 * n) ≤ π := div_le_self hπ.le (by linarith)
    have e : ((k + 1 : ℤ) : ℝ) * (π / (2 * n)) - k * (π / (2 * n)) = π / (2 * n) := by
      push_cast; ring
    simp only [x]
    rw [angle_cos_smul_add_sin_smul hp hu hpu (by linarith) (by rw [e]; exact hle), e]
  · rw [← ncard_range_two_mul_add hn hx 1]
    congr 1
    ext y
    constructor
    · rintro ⟨h₁, h₂, h₃⟩
      exact (hzero y h₁ h₂).1 h₃
    · rintro ⟨k, rfl⟩
      exact ⟨(hxV _).1, (hxV _).2, (hzero _ (hxV _).1 (hxV _).2).2 ⟨k, rfl⟩⟩
  · rw [← ncard_range_two_mul_add hn hx 0]
    congr 1
    ext y
    simp only [Set.mem_ofPred_eq, add_zero]
    constructor
    · rintro ⟨h₁, h₂, h₃⟩
      exact (hmaxi y h₁ h₂).1 h₃
    · rintro ⟨k, rfl⟩
      exact ⟨(hxV _).1, (hxV _).2, (hmaxi _ (hxV _).1 (hxV _).2).2 ⟨k, rfl⟩⟩

/-- **The equality case on the circle.** Let `P` be a real polynomial in two variables of degree at
most `n ≥ 1`, and let `p` be a point of the unit circle where `|P|` is maximal, with `P(p) ≠ 0`. If
some zero `q` of `P` on the circle has angle `π / (2n)` with `p`, then there are points `x k`,
`k ∈ ℤ`, of the circle with `x 0 = p` and `x 1 = q`, of period `4n`, consecutive ones at the angle
`π / (2n)`, such that the zeros of `P` on the circle are the `2n` points `x (2k + 1)` and the maxima
of `|P|` are the `2n` points `x (2k)`.

The second part of Lemma 2.1 of A. Glazyrin, R. Karasev and A. Polyanskii, *Covering by planks and
avoiding zeros of polynomials*, arXiv:2112.05382 (after Y. Zhao, arXiv:2110.04376). The first part
is the case `ι = Fin 2` of `pi_div_le_angle_of_forall_abs_eval_le`. -/
theorem exists_equally_spaced_zeros_maxima_plane {P : MvPolynomial (Fin 2) ℝ} {n : ℕ}
    (hn : 1 ≤ n) (hP : P.totalDegree ≤ n) {p q : EuclideanSpace ℝ (Fin 2)} (hp : ‖p‖ = 1)
    (hq : ‖q‖ = 1) (hmax : ∀ x : EuclideanSpace ℝ (Fin 2), ‖x‖ = 1 →
      |eval (fun i => x i) P| ≤ |eval (fun i => p i) P|)
    (hne : eval (fun i => p i) P ≠ 0) (h0 : eval (fun i => q i) P = 0)
    (h : angle p q = π / (2 * n)) :
    ∃ x : ℤ → EuclideanSpace ℝ (Fin 2), x 0 = p ∧ x 1 = q ∧ (∀ k, ‖x k‖ = 1) ∧
      (∀ k, angle (x k) (x (k + 1)) = π / (2 * n)) ∧
      (∀ j k, x j = x k ↔ (4 * n : ℤ) ∣ j - k) ∧
      (∀ y, ‖y‖ = 1 → (eval (fun i => y i) P = 0 ↔ ∃ k, y = x (2 * k + 1))) ∧
      (∀ y, ‖y‖ = 1 →
        (|eval (fun i => y i) P| = |eval (fun i => p i) P| ↔ ∃ k, y = x (2 * k))) ∧
      {y : EuclideanSpace ℝ (Fin 2) | ‖y‖ = 1 ∧ eval (fun i => y i) P = 0}.ncard = 2 * n ∧
      {y : EuclideanSpace ℝ (Fin 2) | ‖y‖ = 1 ∧
        |eval (fun i => y i) P| = |eval (fun i => p i) P|}.ncard = 2 * n := by
  obtain ⟨u, V, x, -, -, -, hV, -, hx0, hx1, hxV, hang, hx, hz, hm, cz, cm⟩ :=
    exists_equally_spaced_zeros_maxima hn hP hp hq hmax hne h0 h
  have hV : V = ⊤ := Submodule.eq_top_of_finrank_eq (by simp [hV])
  subst hV
  simp only [Submodule.mem_top, true_and, forall_true_left] at hz hm cz cm
  exact ⟨x, hx0, hx1, fun k => (hxV k).2, hang, hx, hz, hm, cz, cm⟩

end TopComb.PolynomialPlanks

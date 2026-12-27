module

public import TopComb.PolynomialPlanks.Sphere
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic

/-!
# A point of the ball far from the zeros of a polynomial: maximizing `P(x) P(y)`

Let `P` be a nonzero real polynomial of degree at most `n ≥ 1` in `d` variables. If the pair
`(p, q)` maximizes the absolute value of `P(x) P(y)` over the unit sphere of `ℝ^d × ℝ^d`, then at
least one of the points `p` and `q` of the unit ball has distance at least `1 / (8n)` from every
zero of `P`. This is Theorem 1.4 of A. Glazyrin, R. Karasev, A. Polyanskii, *Covering by planks and
avoiding zeros of polynomials*, Int. Math. Res. Not. IMRN 2023, no. 13, 11684–11700,
arXiv:2112.05382, with the constant `1 / 8` of its proof.

The product `P(x) P(y)` is a polynomial of degree at most `2n` in `2d` variables, so the angle
between `(p, q)` and its zeros on the sphere is at least `π / (4n)`. A zero of `P` near the shorter
one of `p` and `q` can be lifted to a zero of the product on the sphere near `(p, q)`.

## Main results

* `exists_norm_sq_add_norm_sq_eq_one_eval_mul_eval_ne_zero`: the product `P(x) P(y)` does not vanish
  on the whole unit sphere
* `one_div_le_dist_or_one_div_le_dist_of_forall_abs_eval_mul_eval_le`: the theorem
-/

@[expose] public section

open InnerProductGeometry MvPolynomial
open scoped RealInnerProductSpace

namespace TopComb.PolynomialPlanks

/-- The angle between unit vectors is at most `π / 2` times their distance. -/
theorem angle_le_pi_div_two_mul_dist {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {x y : V} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) : angle x y ≤ Real.pi / 2 * dist x y := by
  have hpi := Real.pi_pos
  have h0 := angle_nonneg x y
  have h1 := Real.mul_le_sin (x := angle x y / 2) (by linarith) (by linarith [angle_le_pi x y])
  have h2 : dist x y ^ 2 = (2 * Real.sin (angle x y / 2)) ^ 2 := by
    rw [dist_eq_norm, norm_sub_sq_real, hx, hy, inner_eq_cos_angle_of_norm_eq_one hx hy, mul_pow,
      Real.sin_sq_eq_half_sub, mul_div_cancel₀ _ two_ne_zero]
    ring
  have h3 : 2 / Real.pi * (angle x y / 2) = angle x y / Real.pi := by ring
  have h4 : 0 ≤ Real.sin (angle x y / 2) := by
    refine le_trans ?_ h1
    positivity
  rw [(pow_left_inj₀ dist_nonneg (by linarith) two_ne_zero).1 h2]
  rw [h3, div_le_iff₀ hpi] at h1
  linarith

variable {ι : Type*} [Fintype ι]

/-- For a nonzero polynomial `P` in at least one variable the product `P(x) P(y)` does not vanish on
the whole unit sphere `‖x‖² + ‖y‖² = 1`. -/
theorem exists_norm_sq_add_norm_sq_eq_one_eval_mul_eval_ne_zero [Nonempty ι]
    {P : MvPolynomial ι ℝ} (hP : P ≠ 0) :
    ∃ x y : EuclideanSpace ℝ ι, ‖x‖ ^ 2 + ‖y‖ ^ 2 = 1 ∧
      eval (fun i => x i) P * eval (fun i => y i) P ≠ 0 := by
  classical
  -- a line through the origin on which `P` does not vanish identically
  obtain ⟨a, ha, r, hr⟩ : ∃ a : EuclideanSpace ℝ ι, ‖a‖ = 1 ∧ ∃ r : ℝ,
      eval (fun i => (r • a) i) P ≠ 0 := by
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    obtain ⟨z, hz⟩ : ∃ z : ι → ℝ, eval z (X i₀ * P) ≠ 0 := by
      by_contra! h
      exact mul_ne_zero (X_ne_zero i₀) hP (MvPolynomial.funext fun z => by rw [h z, map_zero])
    rw [map_mul, eval_X] at hz
    obtain ⟨w, hw⟩ : ∃ w : EuclideanSpace ℝ ι, w = WithLp.toLp 2 z := ⟨_, rfl⟩
    have hwi : ∀ i, w i = z i := fun i => by rw [hw]
    have hw0 : ‖w‖ ≠ 0 := by
      rw [norm_ne_zero_iff]
      rintro rfl
      exact left_ne_zero_of_mul hz (by rw [← hwi]; rfl)
    refine ⟨‖w‖⁻¹ • w, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hw0], ‖w‖, ?_⟩
    rw [smul_inv_smul₀ hw0]
    simpa only [hwi] using right_ne_zero_of_mul hz
  -- the restriction of `P` to this line
  let f : Polynomial ℝ := aeval (fun i => Polynomial.X * Polynomial.C (a i)) P
  have hf : ∀ s : ℝ, f.eval s = eval (fun i => (s • a) i) P := by
    intro s
    have h1 : (Polynomial.aeval s).comp
        (aeval (R := ℝ) fun i => (Polynomial.X * Polynomial.C (a i) : Polynomial ℝ)) =
        aeval (fun i => (s • a) i) := by
      ext i
      simp only [AlgHom.coe_comp, Function.comp_apply, aeval_X, map_mul, Polynomial.aeval_X,
        Polynomial.aeval_C, PiLp.smul_apply, smul_eq_mul, Algebra.algebraMap_self, RingHom.id_apply]
    have h2 := DFunLike.congr_fun h1 P
    simpa [f, Polynomial.coe_aeval_eq_eval, MvPolynomial.coe_aeval_eq_eval] using h2
  have hf0 : f ≠ 0 := by
    intro h
    exact hr (by rw [← hf, h, Polynomial.eval_zero])
  -- a point `(cos t, sin t)` whose coordinates are not zeros of the restriction
  have hfin : ((Set.Icc 0 (Real.pi / 2)) ∩ {t | f.eval (Real.cos t) = 0 ∨ f.eval (Real.sin t) = 0}
      ).Finite := by
    have hr : ({s : ℝ | f.eval s = 0}).Finite := Polynomial.finite_setOfPred_isRoot hf0
    have h1 : (Set.Icc 0 (Real.pi / 2) ∩ Real.cos ⁻¹' {s : ℝ | f.eval s = 0}).Finite := by
      refine Set.Finite.of_finite_image (f := Real.cos) (hr.subset ?_) ?_
      · rintro _ ⟨t, ht, rfl⟩
        exact ht.2
      · exact Real.injOn_cos.mono (Set.inter_subset_left.trans
          (Set.Icc_subset_Icc_right (by linarith [Real.pi_pos])))
    have h2 : (Set.Icc 0 (Real.pi / 2) ∩ Real.sin ⁻¹' {s : ℝ | f.eval s = 0}).Finite := by
      refine Set.Finite.of_finite_image (f := Real.sin) (hr.subset ?_) ?_
      · rintro _ ⟨t, ht, rfl⟩
        exact ht.2
      · exact Real.injOn_sin.mono (Set.inter_subset_left.trans
          (Set.Icc_subset_Icc_left (by linarith [Real.pi_pos])))
    refine (h1.union h2).subset ?_
    rintro t ⟨ht, h | h⟩
    · exact Or.inl ⟨ht, h⟩
    · exact Or.inr ⟨ht, h⟩
  obtain ⟨t, ht, htn⟩ := (Set.Icc_infinite (half_pos Real.pi_pos)).exists_notMem_finite hfin
  have ht' : ¬ (f.eval (Real.cos t) = 0 ∨ f.eval (Real.sin t) = 0) := fun h => htn ⟨ht, h⟩
  rw [not_or] at ht'
  refine ⟨Real.cos t • a, Real.sin t • a, ?_, ?_⟩
  · simp [norm_smul, ha]
  · rw [← hf, ← hf]
    exact mul_ne_zero ht'.1 ht'.2

/-- The polynomial `P(x) P(y)` in the variables `(x, y)`. -/
noncomputable def doubleProduct (P : MvPolynomial ι ℝ) : MvPolynomial (ι ⊕ ι) ℝ :=
  rename Sum.inl P * rename Sum.inr P

omit [Fintype ι] in
theorem totalDegree_doubleProduct_le {P : MvPolynomial ι ℝ} {n : ℕ} (hP : P.totalDegree ≤ n) :
    (doubleProduct P).totalDegree ≤ 2 * n := by
  refine (totalDegree_mul _ _).trans ?_
  have h1 := (totalDegree_rename_le (Sum.inl : ι → ι ⊕ ι) P).trans hP
  have h2 := (totalDegree_rename_le (Sum.inr : ι → ι ⊕ ι) P).trans hP
  omega

/-- The point `(x, y)` of the product of two Euclidean spaces with the Euclidean norm. -/
noncomputable def sumPoint (x y : EuclideanSpace ℝ ι) : EuclideanSpace ℝ (ι ⊕ ι) :=
  WithLp.toLp 2 (Sum.elim x y)

omit [Fintype ι] in
theorem eval_sumPoint_doubleProduct (P : MvPolynomial ι ℝ) (x y : EuclideanSpace ℝ ι) :
    eval (fun i => sumPoint x y i) (doubleProduct P) =
      eval (fun i => x i) P * eval (fun i => y i) P := by
  simp only [doubleProduct, map_mul, eval_rename]
  rfl

theorem norm_sumPoint_sq (x y : EuclideanSpace ℝ ι) :
    ‖sumPoint x y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  simp [EuclideanSpace.real_norm_sq_eq, sumPoint]

theorem dist_sumPoint_sq (x y x' y' : EuclideanSpace ℝ ι) :
    dist (sumPoint x y) (sumPoint x' y') ^ 2 = dist x x' ^ 2 + dist y y' ^ 2 := by
  simp [EuclideanSpace.dist_sq_eq, sumPoint]

/-- The lift of a zero near the shorter one of two points `p` and `q` with `‖p‖² + ‖q‖² = 1` to a
point of the unit sphere near `(p, q)`. -/
private theorem exists_smul_dist_sq_le {p q z : EuclideanSpace ℝ ι} {ε : ℝ} (hε : ε ≤ 1 / 8)
    (hpq : ‖p‖ ^ 2 + ‖q‖ ^ 2 = 1) (hle : ‖p‖ ≤ ‖q‖) (hz : dist p z < ε) :
    ∃ t : ℝ, ‖z‖ ^ 2 + ‖t • q‖ ^ 2 = 1 ∧ dist p z ^ 2 + dist q (t • q) ^ 2 ≤ 10 * ε ^ 2 := by
  have hε0 : 0 < ε := dist_nonneg.trans_lt hz
  have ha := norm_nonneg p
  have hb := norm_nonneg z
  have hA : 1 / 2 ≤ ‖q‖ := by nlinarith [norm_nonneg q]
  have hab : |‖p‖ - ‖z‖| < ε := (abs_norm_sub_norm_le p z).trans_lt (by rwa [← dist_eq_norm])
  have hab' := abs_lt.1 hab
  have hz1 : ‖z‖ ^ 2 ≤ 1 := by nlinarith
  set B : ℝ := √(1 - ‖z‖ ^ 2) with hB
  have hB0 : 0 ≤ B := Real.sqrt_nonneg _
  have hB2 : B ^ 2 = 1 - ‖z‖ ^ 2 := Real.sq_sqrt (by linarith)
  have hq0 : ‖q‖ ≠ 0 := by linarith
  refine ⟨B / ‖q‖, ?_, ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hq0, hB2]
    ring
  · have h1 : dist q ((B / ‖q‖) • q) = |‖q‖ - B| := by
      have : q - (B / ‖q‖) • q = (1 - B / ‖q‖) • q := by rw [sub_smul, one_smul]
      rw [dist_eq_norm, this, norm_smul, Real.norm_eq_abs, ← abs_of_nonneg (norm_nonneg q),
        ← abs_mul, abs_of_nonneg (norm_nonneg q), sub_mul, one_mul, div_mul_cancel₀ _ hq0]
    have h2 : |‖q‖ - B| ≤ 3 * ε := by
      have h3 : |‖q‖ - B| * (‖q‖ + B) = |‖p‖ - ‖z‖| * (‖p‖ + ‖z‖) := by
        have h4 : (‖q‖ - B) * (‖q‖ + B) = -((‖p‖ - ‖z‖) * (‖p‖ + ‖z‖)) := by
          linear_combination hpq - hB2
        have h5 := congrArg abs h4
        rwa [abs_neg, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖q‖ + B),
          abs_of_nonneg (by positivity : 0 ≤ ‖p‖ + ‖z‖)] at h5
      have h4 : |‖p‖ - ‖z‖| * (‖p‖ + ‖z‖) ≤ ε * (3 * ‖q‖) :=
        mul_le_mul hab.le (by linarith) (by positivity) hε0.le
      have h5 : |‖q‖ - B| * ‖q‖ ≤ |‖q‖ - B| * (‖q‖ + B) :=
        mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
      refine le_of_mul_le_mul_right (a := ‖q‖) ?_ (by linarith)
      linarith
    rw [h1]
    have h6 : dist p z ^ 2 ≤ ε ^ 2 := pow_le_pow_left₀ dist_nonneg hz.le 2
    have h7 : |‖q‖ - B| ^ 2 ≤ (3 * ε) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h2 2
    linarith

/-- The shorter one of the two points is far from the zeros. -/
private theorem one_div_le_dist_of_norm_le {P : MvPolynomial ι ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hP : P.totalDegree ≤ n) (hP0 : P ≠ 0) {p q : EuclideanSpace ℝ ι}
    (hpq : ‖p‖ ^ 2 + ‖q‖ ^ 2 = 1)
    (hmax : ∀ x y : EuclideanSpace ℝ ι, ‖x‖ ^ 2 + ‖y‖ ^ 2 = 1 →
      |eval (fun i => x i) P * eval (fun i => y i) P| ≤
        |eval (fun i => p i) P * eval (fun i => q i) P|)
    (hle : ‖p‖ ≤ ‖q‖) {z : EuclideanSpace ℝ ι} (hz : eval (fun i => z i) P = 0) :
    1 / (8 * n : ℝ) ≤ dist p z := by
  by_contra! hlt
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hne : Nonempty ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp [Subsingleton.elim p 0, Subsingleton.elim q 0] at hpq
  obtain ⟨t, ht, hdist⟩ := exists_smul_dist_sq_le (ε := 1 / (8 * n))
    (one_div_le_one_div_of_le (by norm_num) (by linarith)) hpq hle hlt
  have hunit : ∀ {x y : EuclideanSpace ℝ ι}, ‖x‖ ^ 2 + ‖y‖ ^ 2 = 1 → ‖sumPoint x y‖ = 1 :=
    fun h => (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 (by rw [norm_sumPoint_sq, h])
  have hang := pi_div_le_angle_of_forall_abs_eval_le (P := doubleProduct P) (n := 2 * n) (by omega)
    (totalDegree_doubleProduct_le hP) (hunit hpq) (hunit ht)
    (by
      intro w hw
      obtain ⟨x, y, rfl⟩ : ∃ x y : EuclideanSpace ℝ ι, w = sumPoint x y :=
        ⟨WithLp.toLp 2 fun i => w (Sum.inl i), WithLp.toLp 2 fun i => w (Sum.inr i), by
          ext (i | i) <;> rfl⟩
      rw [eval_sumPoint_doubleProduct, eval_sumPoint_doubleProduct]
      exact hmax x y (by rw [← norm_sumPoint_sq, hw, one_pow]))
    (by
      rw [eval_sumPoint_doubleProduct]
      obtain ⟨x, y, hxy, hne⟩ := exists_norm_sq_add_norm_sq_eq_one_eval_mul_eval_ne_zero hP0
      exact abs_pos.1 ((abs_pos.2 hne).trans_le (hmax x y hxy)))
    (by rw [eval_sumPoint_doubleProduct, hz, zero_mul])
  have h1 := hang.trans (angle_le_pi_div_two_mul_dist (hunit hpq) (hunit ht))
  rw [← dist_sumPoint_sq] at hdist
  set D := dist (sumPoint p q) (sumPoint z (t • q))
  have h2 : 4 * (1 / (8 * n : ℝ)) ≤ D := by
    have h3 : Real.pi / (2 * ((2 * n : ℕ) : ℝ)) = Real.pi / 2 * (4 * (1 / (8 * n : ℝ))) := by
      push_cast
      field_simp
      norm_num
    rw [h3] at h1
    exact le_of_mul_le_mul_left h1 (half_pos Real.pi_pos)
  have h4 : 0 < 1 / (8 * n : ℝ) := by positivity
  have h5 := pow_le_pow_left₀ (by positivity) h2 2
  nlinarith

/-- **Maximizing `P(x) P(y)` on the sphere.** Let `P` be a nonzero real polynomial of degree at most
`n ≥ 1`, and let `(p, q)` maximize `|P(x) P(y)|` over the unit sphere `‖x‖² + ‖y‖² = 1`. Then at
least one of the points `p` and `q` of the unit ball has distance at least `1 / (8n)` from all zeros
of `P`. This is Theorem 1.4 of A. Glazyrin, R. Karasev, A. Polyanskii, *Covering by planks and
avoiding zeros of polynomials*, Int. Math. Res. Not. IMRN 2023, no. 13, 11684–11700,
arXiv:2112.05382, with the constant `C = 1 / 8`. -/
theorem one_div_le_dist_or_one_div_le_dist_of_forall_abs_eval_mul_eval_le
    {P : MvPolynomial ι ℝ} {n : ℕ} (hn : 1 ≤ n) (hP : P.totalDegree ≤ n) (hP0 : P ≠ 0)
    {p q : EuclideanSpace ℝ ι} (hpq : ‖p‖ ^ 2 + ‖q‖ ^ 2 = 1)
    (hmax : ∀ x y : EuclideanSpace ℝ ι, ‖x‖ ^ 2 + ‖y‖ ^ 2 = 1 →
      |eval (fun i => x i) P * eval (fun i => y i) P| ≤
        |eval (fun i => p i) P * eval (fun i => q i) P|) :
    (∀ z : EuclideanSpace ℝ ι, eval (fun i => z i) P = 0 → 1 / (8 * n : ℝ) ≤ dist p z) ∨
      (∀ z : EuclideanSpace ℝ ι, eval (fun i => z i) P = 0 → 1 / (8 * n : ℝ) ≤ dist q z) := by
  rcases le_total ‖p‖ ‖q‖ with h | h
  · exact Or.inl fun z hz => one_div_le_dist_of_norm_le hn hP hP0 hpq hmax h hz
  · refine Or.inr fun z hz => one_div_le_dist_of_norm_le hn hP hP0 (by rw [add_comm, hpq]) ?_ h hz
    intro x y hxy
    rw [mul_comm (eval (fun i => q i) P)]
    exact hmax x y hxy

end TopComb.PolynomialPlanks

end

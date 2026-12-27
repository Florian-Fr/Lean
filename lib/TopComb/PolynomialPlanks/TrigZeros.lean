module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.SpecialFunctions.Complex.Log

@[expose] public section

/-!
# Trigonometric polynomials with maximal absolute value at a point

* `TopComb.PolynomialPlanks.trigPolySpace n`: the space of real trigonometric polynomials of degree
  at most `n`, the span of `cos (j t)` and `sin (j t)` for `j ≤ n`. Products add the degrees
  (`mul_mem_trigPolySpace`), and a polynomial of total degree at most `n` in functions of degree at
  most one is of degree at most `n` (`eval_mem_trigPolySpace`).
* `TopComb.PolynomialPlanks.eq_zero_of_card_zeros`: a trigonometric polynomial of degree at most
  `n` with more than `2n` zeros in a period is zero.
* `TopComb.PolynomialPlanks.not_alternating_of_mem_trigPolySpace`: a trigonometric polynomial of
  degree at most `n` cannot alternate at the points `s + kπ/n` and change its sign two more times
  between `s` and `s + π/n`.
* `TopComb.PolynomialPlanks.cos_le_of_abs_le_one`: if `|f| ≤ 1` and `f 0 = 1`, then
  `cos (n t) ≤ f t` for `|t| ≤ π/n`.
* `TopComb.PolynomialPlanks.eq_cos_of_abs_le_one`: if moreover `f t = cos (n t)` for one `t` with
  `0 < |t| < π/n`, then `f` is `cos (n t)`.

The two comparison theorems are the content of Lemma 2.1 of A. Glazyrin, R. Karasev and
A. Polyanskii, *Covering by planks and avoiding zeros of polynomials*, Int. Math. Res. Not. IMRN
2023, no. 13, 11684–11700, arXiv:2112.05382, which is attributed there to Y. Zhao, *Exploring a
planet, revisited*, Amer. Math. Monthly 129 (2022), 678–680, arXiv:2110.04376. The proof here
compares `f` with small perturbations of `cos (n t)`, so that all signs are strict and only distinct
zeros are counted.
-/

open Real Set Submodule Finset

namespace TopComb.PolynomialPlanks

/-- The space of real trigonometric polynomials of degree at most `n`: the span of the functions
`cos (j t)` and `sin (j t)`, `0 ≤ j ≤ n`. -/
def trigPolySpace (n : ℕ) : Submodule ℝ (ℝ → ℝ) :=
  span ℝ {f | ∃ j : ℕ, j ≤ n ∧ (f = (fun t => cos (j * t)) ∨ f = (fun t => sin (j * t)))}

theorem cos_mem_trigPolySpace {j n : ℕ} (h : j ≤ n) :
    (fun t : ℝ => cos (j * t)) ∈ trigPolySpace n :=
  subset_span ⟨j, h, Or.inl rfl⟩

theorem sin_mem_trigPolySpace {j n : ℕ} (h : j ≤ n) :
    (fun t : ℝ => sin (j * t)) ∈ trigPolySpace n :=
  subset_span ⟨j, h, Or.inr rfl⟩

theorem const_mem_trigPolySpace (n : ℕ) (c : ℝ) : (fun _ : ℝ => c) ∈ trigPolySpace n := by
  have h := smul_mem _ c (cos_mem_trigPolySpace (Nat.zero_le n))
  convert h using 1
  funext t
  simp

theorem trigPolySpace_mono {m n : ℕ} (h : m ≤ n) : trigPolySpace m ≤ trigPolySpace n :=
  span_mono fun _ ⟨j, hj, hf⟩ => ⟨j, hj.trans h, hf⟩

theorem cos_int_mem_trigPolySpace {m : ℤ} {n : ℕ} (h : m.natAbs ≤ n) :
    (fun t : ℝ => cos (m * t)) ∈ trigPolySpace n := by
  have h' := cos_mem_trigPolySpace h
  rcases Int.natAbs_eq m with e | e
  · rw [e]; simpa using h'
  · rw [e]; simpa using h'

theorem sin_int_mem_trigPolySpace {m : ℤ} {n : ℕ} (h : m.natAbs ≤ n) :
    (fun t : ℝ => sin (m * t)) ∈ trigPolySpace n := by
  have h' := sin_mem_trigPolySpace h
  rcases Int.natAbs_eq m with e | e
  · rw [e]; simpa using h'
  · rw [e]
    have h'' := neg_mem h'
    convert h'' using 1
    funext t
    simp

/-- The product of trigonometric polynomials of degrees at most `m` and `n` has degree at most
`m + n`. -/
theorem mul_mem_trigPolySpace {m n : ℕ} {f g : ℝ → ℝ} (hf : f ∈ trigPolySpace m)
    (hg : g ∈ trigPolySpace n) : f * g ∈ trigPolySpace (m + n) := by
  suffices h : trigPolySpace m * trigPolySpace n ≤ trigPolySpace (m + n) from
    h (mul_mem_mul hf hg)
  rw [trigPolySpace, trigPolySpace, span_mul_span, span_le]
  rintro _ ⟨f, ⟨j, hj, hf⟩, g, ⟨k, hk, hg⟩, rfl⟩
  have h₁ : ((j : ℤ) + k).natAbs ≤ m + n := by omega
  have h₂ : ((j : ℤ) - k).natAbs ≤ m + n := by omega
  have c₁ := cos_int_mem_trigPolySpace h₁
  have c₂ := cos_int_mem_trigPolySpace h₂
  have s₁ := sin_int_mem_trigPolySpace h₁
  have s₂ := sin_int_mem_trigPolySpace h₂
  rcases hf with rfl | rfl <;> rcases hg with rfl | rfl <;>
    change _ * _ ∈ trigPolySpace (m + n)
  · convert smul_mem _ (1 / 2 : ℝ) (add_mem c₁ c₂) using 1
    funext t
    simp [add_mul, sub_mul, cos_add, cos_sub]
    ring
  · convert smul_mem _ (1 / 2 : ℝ) (sub_mem s₁ s₂) using 1
    funext t
    simp [add_mul, sub_mul, sin_add, sin_sub]
    ring
  · convert smul_mem _ (1 / 2 : ℝ) (add_mem s₁ s₂) using 1
    funext t
    simp [add_mul, sub_mul, sin_add, sin_sub]
    ring
  · convert smul_mem _ (1 / 2 : ℝ) (sub_mem c₂ c₁) using 1
    funext t
    simp [add_mul, sub_mul, cos_add, cos_sub]
    ring

theorem pow_mem_trigPolySpace {f : ℝ → ℝ} (hf : f ∈ trigPolySpace 1) (k : ℕ) :
    f ^ k ∈ trigPolySpace k := by
  induction k with
  | zero => exact const_mem_trigPolySpace 0 1
  | succ k ih => exact pow_succ f k ▸ mul_mem_trigPolySpace ih hf

/-- A polynomial of total degree at most `n`, evaluated at trigonometric polynomials of degree at
most one, is a trigonometric polynomial of degree at most `n`. -/
theorem eval_mem_trigPolySpace {ι : Type*} {P : MvPolynomial ι ℝ} {n : ℕ}
    (hP : P.totalDegree ≤ n) {x : ι → ℝ → ℝ} (hx : ∀ i, x i ∈ trigPolySpace 1) :
    (fun t => MvPolynomial.eval (fun i => x i t) P) ∈ trigPolySpace n := by
  classical
  have key : ∀ (d : ι →₀ ℕ) (s : Finset ι),
      (∏ i ∈ s, x i ^ d i) ∈ trigPolySpace (∑ i ∈ s, d i) := by
    intro d s
    induction s using Finset.induction_on with
    | empty => exact const_mem_trigPolySpace 0 1
    | insert a s ha ih =>
      rw [prod_insert ha, sum_insert ha]
      exact mul_mem_trigPolySpace (pow_mem_trigPolySpace (hx a) _) ih
  have e : (fun t => MvPolynomial.eval (fun i => x i t) P) =
      ∑ d ∈ P.support, P.coeff d • ∏ i ∈ d.support, x i ^ d i := by
    funext t
    simp [MvPolynomial.eval_eq, Finset.sum_apply, Finset.prod_apply]
  rw [e]
  exact sum_mem fun d hd => smul_mem _ _
    (trigPolySpace_mono ((MvPolynomial.le_totalDegree hd).trans hP) (key d d.support))

theorem continuous_of_mem_trigPolySpace {n : ℕ} {f : ℝ → ℝ} (hf : f ∈ trigPolySpace n) :
    Continuous f := by
  induction hf using Submodule.span_induction with
  | mem g hg => obtain ⟨j, -, rfl | rfl⟩ := hg <;> fun_prop
  | zero => exact continuous_const
  | add f g _ _ hf hg => exact hf.add hg
  | smul a f _ hf => exact hf.const_smul a

theorem periodic_of_mem_trigPolySpace {n : ℕ} {f : ℝ → ℝ} (hf : f ∈ trigPolySpace n) :
    Function.Periodic f (2 * π) := by
  induction hf using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨j, -, rfl | rfl⟩ := hg <;> intro t <;> beta_reduce <;> rw [mul_add]
    · exact cos_add_nat_mul_two_pi _ _
    · exact sin_add_nat_mul_two_pi _ _
  | zero => exact fun _ => rfl
  | add f g _ _ hf hg => exact hf.add hg
  | smul a f _ hf => exact hf.smul a

/-! ### Zeros -/

/-- For a trigonometric polynomial `f` of degree at most `n`, the function `e^{int} f(t)` is a
polynomial of degree at most `2n` in `e^{it}`. -/
theorem exists_polynomial_of_mem_trigPolySpace {n : ℕ} {f : ℝ → ℝ} (hf : f ∈ trigPolySpace n) :
    ∃ Q : Polynomial ℂ, Q.natDegree ≤ 2 * n ∧ ∀ t : ℝ,
      Q.eval (Complex.exp (t * Complex.I)) = Complex.exp (t * Complex.I) ^ n * f t := by
  induction hf using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨j, hj, hg⟩ := hg
    have hd : ∀ a b : ℂ, (Polynomial.C a * Polynomial.X ^ (n + j) +
        Polynomial.C b * Polynomial.X ^ (n - j)).natDegree ≤ 2 * n := fun a b =>
      Polynomial.natDegree_add_le_of_degree_le
        ((Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega))
        ((Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega))
    have hz : ∀ t : ℝ, Complex.exp (t * Complex.I) ^ (n - j) * Complex.exp (t * Complex.I) ^ j =
        Complex.exp (t * Complex.I) ^ n := fun t => by rw [← pow_add, Nat.sub_add_cancel hj]
    have hw : ∀ t : ℝ, Complex.exp (t * Complex.I) ^ j =
        Complex.cos (j * t) + Complex.sin (j * t) * Complex.I := fun t => by
      rw [← Complex.exp_nat_mul, ← Complex.exp_mul_I]
      ring_nf
    have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
    rcases hg with rfl | rfl
    · refine ⟨_, hd (1 / 2) (1 / 2), fun t => ?_⟩
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_X, pow_add]
      rw [← hz t, hw t]
      push_cast
      linear_combination (Complex.exp (t * Complex.I) ^ (n - j) / 2) *
        ((Complex.sin (j * t)) ^ 2 * hI - Complex.sin_sq_add_cos_sq (j * t : ℂ))
    · refine ⟨_, hd (-Complex.I / 2) (Complex.I / 2), fun t => ?_⟩
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_X, pow_add]
      rw [← hz t, hw t]
      push_cast
      linear_combination (Complex.exp (t * Complex.I) ^ (n - j) / 2) *
        (-(Complex.sin (j * t)) ^ 2 * Complex.I * hI
          - 2 * Complex.sin (j * t) * Complex.cos (j * t) * hI
          - Complex.I * Complex.sin_sq_add_cos_sq (j * t : ℂ))
  | zero => exact ⟨0, by simp, fun t => by simp⟩
  | add f g _ _ hf hg =>
    obtain ⟨Q, hQ, eQ⟩ := hf
    obtain ⟨R, hR, eR⟩ := hg
    exact ⟨Q + R, Polynomial.natDegree_add_le_of_degree_le hQ hR, fun t => by
      simp [eQ, eR, mul_add]⟩
  | smul a f _ hf =>
    obtain ⟨Q, hQ, eQ⟩ := hf
    exact ⟨Polynomial.C (a : ℂ) * Q, (Polynomial.natDegree_C_mul_le _ _).trans hQ, fun t => by
      simp [eQ]; ring⟩

theorem injOn_exp_mul_I (s : ℝ) :
    InjOn (fun t : ℝ => Complex.exp (t * Complex.I)) (Ico s (s + 2 * π)) := by
  intro t ht u hu h
  obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  have h₁ : (t : ℂ) * Complex.I = ((u + m * (2 * π) : ℝ) : ℂ) * Complex.I := by
    rw [hm]; push_cast; ring
  have h₂ : t = u + m * (2 * π) := Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero h₁)
  have hπ := two_pi_pos
  have h₃ : (-1 : ℝ) < m := by
    by_contra! hc
    nlinarith [ht.1, ht.2, hu.1, hu.2]
  have h₄ : (m : ℝ) < 1 := by
    by_contra! hc
    nlinarith [ht.1, ht.2, hu.1, hu.2]
  have h₅ : m = 0 := by
    have a : -1 < m := by exact_mod_cast h₃
    have b : m < 1 := by exact_mod_cast h₄
    omega
  simpa [h₅] using h₂

/-- **Number of zeros.** A trigonometric polynomial of degree at most `n` with more than `2n`
zeros in a half-open interval of length `2π` is zero. -/
theorem eq_zero_of_card_zeros {n : ℕ} {f : ℝ → ℝ} (hf : f ∈ trigPolySpace n) {s : ℝ}
    {S : Finset ℝ} (hS : ∀ t ∈ S, t ∈ Ico s (s + 2 * π)) (h0 : ∀ t ∈ S, f t = 0)
    (hc : 2 * n < S.card) : f = 0 := by
  classical
  obtain ⟨Q, hQ, eQ⟩ := exists_polynomial_of_mem_trigPolySpace hf
  have hQ0 : Q = 0 := by
    refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' Q
      (S.image fun t : ℝ => Complex.exp (t * Complex.I)) (fun z hz => ?_) ?_
    · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hz
      rw [eQ, h0 t ht]
      simp
    · rw [card_image_of_injOn ((injOn_exp_mul_I s).mono hS)]
      omega
  funext t
  have h := eQ t
  rw [hQ0, Polynomial.eval_zero] at h
  simpa [Complex.exp_ne_zero] using h.symm

/-- A trigonometric polynomial of degree at most `n ≥ 1` cannot have alternating signs at the
points `s + kπ/n` and two further changes of sign between `s` and `s + π/n`: this would give
`2n + 2` zeros in a period. -/
theorem not_alternating_of_mem_trigPolySpace {n : ℕ} (hn : 1 ≤ n) {g : ℝ → ℝ}
    (hg : g ∈ trigPolySpace n) {s a b : ℝ} (hs : ∀ k : ℕ, (-1) ^ k * g (s + k * (π / n)) < 0)
    (hsa : s < a) (hab : a < b) (hbs : b < s + π / n) (ha : 0 < g a) (hb : g b < 0) : False := by
  classical
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hd : 0 < π / n := by positivity
  have hnd : (n : ℝ) * (π / n) = π := by field_simp
  have hcont : ∀ u v, ContinuousOn g (Icc u v) := fun u v =>
    (continuous_of_mem_trigPolySpace hg).continuousOn
  have hs0 : g s < 0 := by simpa using hs 0
  have hs1 : 0 < g (s + π / n) := by simpa using hs 1
  obtain ⟨x₀, hx₀, ex₀⟩ := intermediate_value_Ioo hsa.le (hcont _ _) ⟨hs0, ha⟩
  obtain ⟨x, hx, ex⟩ := intermediate_value_Ioo' hab.le (hcont _ _) ⟨hb, ha⟩
  obtain ⟨y, hy, ey⟩ := intermediate_value_Ioo hbs.le (hcont _ _) ⟨hb, hs1⟩
  have hz : ∀ k : ℕ, ∃ z ∈ Ioo (s + k * (π / n)) (s + (k + 1 : ℕ) * (π / n)), g z = 0 := by
    intro k
    have hlt : s + k * (π / n) ≤ s + (k + 1 : ℕ) * (π / n) := by push_cast; linarith
    have h₁ := hs k
    have h₂ := hs (k + 1)
    rcases neg_one_pow_eq_or ℝ k with e | e
    · rw [pow_succ, e] at h₂
      rw [e] at h₁
      exact intermediate_value_Ioo hlt (hcont _ _) ⟨by linarith, by linarith⟩
    · rw [pow_succ, e] at h₂
      rw [e] at h₁
      exact intermediate_value_Ioo' hlt (hcont _ _) ⟨by linarith, by linarith⟩
  choose z hz ez using hz
  have hzm : StrictMono z := strictMono_nat_of_lt_succ fun k => (hz k).2.trans (hz (k + 1)).1
  -- the zeros `x₀ < x < y` in the first interval, and one zero in each of the other `2n - 1`
  let S : Finset ℝ := insert x₀ (insert x (insert y ((Finset.Ico 1 (2 * n)).image z)))
  have hz1 : ∀ w ∈ (Finset.Ico 1 (2 * n)).image z, s + π / n < w ∧ w < s + 2 * π := by
    intro w hw
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hw
    obtain ⟨hk₁, hk₂⟩ := Finset.mem_Ico.1 hk
    have h₁ : (1 : ℝ) ≤ k := by exact_mod_cast hk₁
    have h₂ : ((k + 1 : ℕ) : ℝ) ≤ 2 * n := by exact_mod_cast hk₂
    constructor
    · nlinarith [(hz k).1]
    · nlinarith [(hz k).2]
  have hy' : y ∉ (Finset.Ico 1 (2 * n)).image z := fun h => (hy.2.trans (hz1 y h).1).false
  have hx' : x ∉ insert y ((Finset.Ico 1 (2 * n)).image z) := by
    rw [Finset.mem_insert]
    rintro (h | h)
    · exact (hx.2.trans hy.1).ne h
    · exact ((hx.2.trans hbs).trans (hz1 x h).1).false
  have hx₀' : x₀ ∉ insert x (insert y ((Finset.Ico 1 (2 * n)).image z)) := by
    rw [Finset.mem_insert, Finset.mem_insert]
    rintro (h | h | h)
    · exact (hx₀.2.trans hx.1).ne h
    · exact (hx₀.2.trans (hab.trans hy.1)).ne h
    · exact ((hx₀.2.trans (hab.trans hbs)).trans (hz1 x₀ h).1).false
  have hcard : S.card = 2 * n + 2 := by
    rw [card_insert_of_notMem hx₀', card_insert_of_notMem hx', card_insert_of_notMem hy',
      card_image_of_injective _ hzm.injective, Nat.card_Ico]
    omega
  have hn2 : π / n ≤ π := div_le_self pi_pos.le (by exact_mod_cast hn)
  have h0 : g = 0 := by
    refine eq_zero_of_card_zeros hg (s := s) (S := S) (fun t ht => ?_) (fun t ht => ?_) (by omega)
    · simp only [S, Finset.mem_insert] at ht
      rcases ht with rfl | rfl | rfl | ht
      · exact ⟨hx₀.1.le, by linarith [hx₀.2, pi_pos]⟩
      · exact ⟨(hsa.trans hx.1).le, by linarith [hx.2, pi_pos]⟩
      · exact ⟨(hsa.trans (hab.trans hy.1)).le, by linarith [hy.2, pi_pos]⟩
      · exact ⟨by linarith [(hz1 t ht).1], (hz1 t ht).2⟩
    · simp only [S, Finset.mem_insert] at ht
      rcases ht with rfl | rfl | rfl | ht
      · exact ex₀
      · exact ex
      · exact ey
      · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 ht
        exact ez k
  exact ha.ne' (congrFun h0 a)

/-! ### Comparison with `cos (n t)` -/

theorem cos_mul_add_mem_trigPolySpace (n : ℕ) (a b : ℝ) :
    (fun t : ℝ => a * cos (n * t) + b * sin (n * t)) ∈ trigPolySpace n :=
  add_mem (smul_mem _ a (cos_mem_trigPolySpace le_rfl))
    (smul_mem _ b (sin_mem_trigPolySpace le_rfl))

theorem comp_neg_mem_trigPolySpace {n : ℕ} {f : ℝ → ℝ} (hf : f ∈ trigPolySpace n) :
    (fun t => f (-t)) ∈ trigPolySpace n := by
  suffices h : trigPolySpace n ≤ (trigPolySpace n).comap (LinearMap.funLeft ℝ ℝ (- ·)) from h hf
  refine span_le.2 ?_
  rintro _ ⟨j, hj, rfl | rfl⟩
  · simpa [LinearMap.funLeft, Function.comp_def] using cos_mem_trigPolySpace hj
  · have h := neg_mem (sin_mem_trigPolySpace hj)
    simp only [SetLike.mem_coe, mem_comap, LinearMap.funLeft, LinearMap.coe_mk, AddHom.coe_mk]
    convert h using 1
    funext t
    simp

private theorem cos_nat_mul_node {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    cos (n * (k * (π / n))) = (-1) ^ k ∧ sin (n * (k * (π / n))) = 0 := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have e : (n : ℝ) * (k * (π / n)) = k * π := by field_simp
  rw [e]
  exact ⟨cos_nat_mul_pi k, sin_nat_mul_pi k⟩

private theorem cos_le_of_abs_le_one_aux {n : ℕ} (hn : 1 ≤ n) {f : ℝ → ℝ}
    (hf : f ∈ trigPolySpace n) (h1 : ∀ t, |f t| ≤ 1) (h0 : f 0 = 1) {t : ℝ} (ht : 0 < t)
    (ht' : t < π / n) : cos (n * t) ≤ f t := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  by_contra! hlt
  -- compare `λ f` with `cos (n (t - s))` for a small `s < 0` and `λ = (1 + cos (n s)) / 2`
  let G : ℝ → ℝ → ℝ := fun s u => (1 + cos (n * s)) / 2 * f u - cos (n * (u - s))
  have hc : Continuous fun s => G s t := by fun_prop
  have hG : ∀ᶠ s in nhds (0 : ℝ), G s t < 0 :=
    hc.continuousAt.eventually_lt continuousAt_const (by simpa [G] using hlt)
  have h₂ : ∀ᶠ s in nhds (0 : ℝ), t < s + π / n :=
    continuousAt_const.eventually_lt (by fun_prop) (by simpa using ht')
  have h₃ : ∀ᶠ s in nhds (0 : ℝ), -(π / n) < s := lt_mem_nhds (by
    have : 0 < π / n := by positivity
    linarith)
  obtain ⟨s, ⟨⟨hs₁, hs₂⟩, hs₃⟩, hs₀⟩ :=
    (((hG.and h₂).and h₃).filter_mono nhdsWithin_le_nhds |>.and
      (self_mem_nhdsWithin : Iio (0 : ℝ) ∈ nhdsWithin 0 (Iio 0))).exists
  have hs₀ : s < 0 := hs₀
  have hc1 : cos (n * s) < 1 := by
    have hlb : -π < n * s := by
      have := mul_lt_mul_of_pos_left hs₃ hn'
      have e : (n : ℝ) * -(π / n) = -π := by field_simp
      linarith
    have hub : n * s < 0 := mul_neg_of_pos_of_neg hn' hs₀
    refine lt_of_le_of_ne (cos_le_one _) fun h => ?_
    exact hub.ne ((cos_eq_one_iff_of_lt_of_lt (by linarith [pi_pos]) (by linarith [pi_pos])).1 h)
  have hc2 : -1 ≤ cos (n * s) := neg_one_le_cos _
  have hmem : G s ∈ trigPolySpace n := by
    have h := sub_mem (smul_mem _ ((1 + cos (n * s)) / 2) hf)
      (cos_mul_add_mem_trigPolySpace n (cos (n * s)) (sin (n * s)))
    convert h using 1
    funext u
    simp only [G, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub, cos_sub]
    ring
  refine not_alternating_of_mem_trigPolySpace hn hmem (s := s) (a := 0) (b := t)
    (fun k => ?_) hs₀ ht hs₂ ?_ hs₁
  · have hk := (cos_nat_mul_node hn k).1
    have e : (n : ℝ) * (s + k * (π / n) - s) = n * (k * (π / n)) := by ring
    simp only [G]
    rw [e, hk, mul_sub, ← mul_pow]
    have hle : |(-1) ^ k * f (s + k * (π / n))| ≤ 1 := by
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      exact h1 _
    have := (abs_le.1 hle).2
    norm_num
    nlinarith
  · simp only [G, h0]
    rw [show (n : ℝ) * (0 - s) = -(n * s) by ring, cos_neg]
    linarith

/-- **Comparison.** Let `f` be a trigonometric polynomial of degree at most `n` with `|f| ≤ 1` and
`f 0 = 1`. Then `cos (n t) ≤ f t` for `|t| ≤ π / n`. In particular `f` has no zero with
`|t| < π / (2n)`.

From the proof of Lemma 2.1 of A. Glazyrin, R. Karasev and A. Polyanskii, *Covering by planks and
avoiding zeros of polynomials*, arXiv:2112.05382 (after Y. Zhao, arXiv:2110.04376). -/
theorem cos_le_of_abs_le_one {n : ℕ} (hn : 1 ≤ n) {f : ℝ → ℝ} (hf : f ∈ trigPolySpace n)
    (h1 : ∀ t, |f t| ≤ 1) (h0 : f 0 = 1) {t : ℝ} (ht : |t| ≤ π / n) : cos (n * t) ≤ f t := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  rcases ht.lt_or_eq with ht | ht
  · rcases lt_trichotomy t 0 with h | rfl | h
    · have := cos_le_of_abs_le_one_aux hn (comp_neg_mem_trigPolySpace hf) (fun t => h1 (-t))
        (by simpa using h0) (t := -t) (by linarith) (by rwa [abs_of_neg h] at ht)
      simpa using this
    · simp [h0]
    · exact cos_le_of_abs_le_one_aux hn hf h1 h0 h (by rwa [abs_of_pos h] at ht)
  · have h : cos (n * t) = -1 := by
      have e : (n : ℝ) * (π / n) = π := by field_simp
      rw [← cos_abs, abs_mul, ht, Nat.abs_cast, e, cos_pi]
    rw [h]
    exact (abs_le.1 (h1 t)).1

private theorem eq_cos_of_abs_le_one_aux {n : ℕ} (hn : 1 ≤ n) {f : ℝ → ℝ}
    (hf : f ∈ trigPolySpace n) (h1 : ∀ t, |f t| ≤ 1) (h0 : f 0 = 1) {t : ℝ} (ht : 0 < t)
    (ht' : t < π / n) (he : f t = cos (n * t)) : f = fun u => cos (n * u) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hsin : 0 < sin (n * t) := by
    refine sin_pos_of_pos_of_lt_pi (by positivity) ?_
    rwa [lt_div_iff₀ hn', mul_comm] at ht'
  -- `f` and `cos (n u)` agree on `(0, t)`
  have hzero : ∀ u ∈ Ioo 0 t, f u = cos (n * u) := by
    intro m hm
    have hle : cos (n * m) ≤ f m := cos_le_of_abs_le_one hn hf h1 h0 (by
      rw [abs_of_pos hm.1]; exact (hm.2.trans ht').le)
    by_contra hne
    have hlt : cos (n * m) < f m := lt_of_le_of_ne hle (Ne.symm hne)
    -- subtract `ε (cos (n u) + c sin (n u))` with `c` large and `ε` small
    obtain ⟨c, hc⟩ : ∃ c : ℝ, 0 < cos (n * t) + c * sin (n * t) := by
      refine ⟨(1 - cos (n * t)) / sin (n * t), ?_⟩
      rw [div_mul_cancel₀ _ hsin.ne']
      linarith
    let G : ℝ → ℝ → ℝ := fun ε u =>
      f u - cos (n * u) - ε * (cos (n * u) + c * sin (n * u))
    have hcont : Continuous fun ε => G ε m := by fun_prop
    have hG : ∀ᶠ ε in nhds (0 : ℝ), 0 < G ε m :=
      continuousAt_const.eventually_lt hcont.continuousAt (by simpa [G] using hlt)
    obtain ⟨ε, hε, hε0⟩ := ((hG.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ nhdsWithin 0 (Ioi 0))).exists
    have hε0 : 0 < ε := hε0
    have hmem : G ε ∈ trigPolySpace n := by
      have h := sub_mem hf (cos_mul_add_mem_trigPolySpace n (1 + ε) (ε * c))
      convert h using 1
      funext u
      simp only [G, Pi.sub_apply]
      ring
    refine not_alternating_of_mem_trigPolySpace hn hmem (s := 0) (a := m) (b := t)
      (fun k => ?_) hm.1 hm.2 (by simpa using ht') hε ?_
    · obtain ⟨hk₁, hk₂⟩ := cos_nat_mul_node hn k
      simp only [G, zero_add]
      rw [hk₁, hk₂]
      have hle : |(-1) ^ k * f (k * (π / n))| ≤ 1 := by
        rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        exact h1 _
      have h₁ := (abs_le.1 hle).2
      have h₂ : ((-1 : ℝ) ^ k) * (-1) ^ k = 1 := by rw [← mul_pow]; norm_num
      linear_combination h₁ - (1 + ε) * h₂ + hε0
    · simp only [G, he]
      nlinarith
  have hinf : (Ioo 0 t).Infinite := Ioo_infinite ht
  obtain ⟨S, hS, hcard⟩ := hinf.exists_subset_card_eq (2 * n + 1)
  have hn2 : π / n ≤ π := div_le_self pi_pos.le (by exact_mod_cast hn)
  have h := eq_zero_of_card_zeros (sub_mem hf (cos_mem_trigPolySpace le_rfl)) (s := 0) (S := S)
    (fun u hu => ⟨(hS hu).1.le, by linarith [(hS hu).2, pi_pos]⟩)
    (fun u hu => by simp [hzero u (hS hu)]) (by omega)
  exact sub_eq_zero.1 h

/-- **Equality in the comparison.** Let `f` be a trigonometric polynomial of degree at most `n` with
`|f| ≤ 1` and `f 0 = 1`. If `f t = cos (n t)` for some `t` with `0 < |t| < π / n`, then `f` is the
function `cos (n t)`.

From the proof of Lemma 2.1 of A. Glazyrin, R. Karasev and A. Polyanskii, *Covering by planks and
avoiding zeros of polynomials*, arXiv:2112.05382 (after Y. Zhao, arXiv:2110.04376). -/
theorem eq_cos_of_abs_le_one {n : ℕ} (hn : 1 ≤ n) {f : ℝ → ℝ} (hf : f ∈ trigPolySpace n)
    (h1 : ∀ t, |f t| ≤ 1) (h0 : f 0 = 1) {t : ℝ} (ht : t ≠ 0) (ht' : |t| < π / n)
    (he : f t = cos (n * t)) : f = fun u => cos (n * u) := by
  rcases lt_or_gt_of_ne ht with h | h
  · have := eq_cos_of_abs_le_one_aux hn (comp_neg_mem_trigPolySpace hf) (fun t => h1 (-t))
      (by simpa using h0) (t := -t) (by linarith) (by rwa [abs_of_neg h] at ht') (by simpa using he)
    funext u
    simpa using congrFun this (-u)
  · exact eq_cos_of_abs_le_one_aux hn hf h1 h0 h (by rwa [abs_of_pos h] at ht') he

end TopComb.PolynomialPlanks

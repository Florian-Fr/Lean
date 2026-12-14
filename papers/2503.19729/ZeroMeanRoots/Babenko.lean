module

public import ZeroMeanRoots.Theorem11
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Algebra.Order.Archimedean.Real.Hom

@[expose] public section

/-!
# Remark 3.2 and Babenko's theorem (Theorem 2.1)

Remark 3.2 of arXiv:2503.19729 for linear equivariance: if `γ ∘ σ = L ∘ γ` for a map `σ` and a
linear map `L`, then zeros of all `⟨a, γ⟩` on a set `A` give zeros of all `⟨a, γ⟩` on `σ(A)`
(`remark_3_2`); for a group acting transitively by isometries, zeros on one closed ball give zeros
on every closed ball of the same radius (`remark_3_2_closedBall`).

The curve `γ_S(t) = (e^{2πikt})_{k ∈ S}` in `ℂ^S` (`trigCurve`), a real inner product space of
dimension `2|S|`, is equivariant for every rotation of `S¹`, which acts on `ℂ^S` by a diagonal
linear map (`trigCurve_add`). For a prime `p > max S` the rotation by `1/p` has no fixed vector
but `0`, so Theorem 1.1 applies; with Remark 3.2 this gives: every trigonometric polynomial with
spectrum `S ⊆ ℤ_{>0}` has a zero on every closed interval of length `|S|/(|S|+1)`
(`trigPoly_exists_zero_arc`), and Babenko's theorem (`theorem_2_1`) for `S = {1, …, d}`.
-/

noncomputable section

namespace ZeroMeanRoots

open Real Set

/-! ### Remark 3.2 -/

/-- **Remark 3.2** of arXiv:2503.19729, for linear equivariance: if `γ(σ x) = L(γ x)` for a map
`σ` and a linear map `L`, and every `⟨a, γ⟩` has a zero on `A`, then every `⟨a, γ⟩` has a zero on
`σ(A)`. -/
theorem remark_3_2 {X E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (γ : X → E) (σ : X → X) (L : E →L[ℝ] E) (hσ : ∀ x, γ (σ x) = L (γ x))
    {A : Set X} (hA : ∀ a : E, ∃ t ∈ A, inner ℝ a (γ t) = 0) (a : E) :
    ∃ t ∈ σ '' A, inner ℝ a (γ t) = 0 := by
  obtain ⟨t, ht, h0⟩ := hA (ContinuousLinearMap.adjoint L a)
  exact ⟨σ t, mem_image_of_mem σ ht, by rw [hσ, ← ContinuousLinearMap.adjoint_inner_left, h0]⟩

/-- **Remark 3.2** of arXiv:2503.19729 for a homogeneous space: let a group `G` act transitively
by isometries on `X`, and let `γ(g x) = L_g(γ x)` with `L_g` linear. If every `⟨a, γ⟩` has a zero
on one closed ball of radius `r`, then every `⟨a, γ⟩` has a zero on every closed ball of radius
`r`. -/
theorem remark_3_2_closedBall {G X E : Type*} [Group G] [PseudoMetricSpace X] [MulAction G X]
    [IsIsometricSMul G X] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (hG : ∀ x y : X, ∃ g : G, g • x = y) (γ : X → E) (L : G → E →L[ℝ] E)
    (hγ : ∀ (g : G) (x : X), γ (g • x) = L g (γ x)) {c : X} {r : ℝ}
    (h : ∀ a : E, ∃ t ∈ Metric.closedBall c r, inner ℝ a (γ t) = 0) (c' : X) (a : E) :
    ∃ t ∈ Metric.closedBall c' r, inner ℝ a (γ t) = 0 := by
  obtain ⟨g, rfl⟩ := hG c c'
  rw [← Metric.smul_closedBall, ← Set.image_smul]
  exact remark_3_2 γ (g • ·) (L g) (hγ g) h a

/-! ### Arcs -/

theorem image_add_const_arc (a ℓ s : ℝ) : (· + (s : S1)) '' arc a ℓ = arc (a + s) ℓ := by
  rw [arc, arc, image_image]
  have : (fun x : ℝ => (x : S1) + (s : S1)) = (fun x : ℝ => (x : S1)) ∘ (· + s) :=
    funext fun x => by rw [Function.comp_apply, AddCircle.coe_add]
  rw [this, image_comp, image_add_const_Icc]
  congr 2
  ring

theorem arc_subset_arc_of_le {a ℓ ℓ' : ℝ} (h : ℓ ≤ ℓ') : arc a ℓ ⊆ arc a ℓ' :=
  image_mono (Icc_subset_Icc le_rfl (by linarith))

theorem div_succ_le_div_succ_of_le {m n : ℕ} (h : m ≤ n) :
    (m : ℝ) / (m + 1) ≤ (n : ℝ) / (n + 1) := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have : (m : ℝ) ≤ n := by exact_mod_cast h
  nlinarith

/-- Remark 3.2 for curves `γ : S¹ → E` that are equivariant for every rotation of `S¹`, acting
linearly on `E`: zeros of every `⟨a, γ⟩` on one closed arc of length `ℓ` give zeros of every
`⟨a, γ⟩` on every closed arc of length `ℓ`. -/
theorem exists_zero_arc_of_rotation {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (γ : S1 → E) (L : ℝ → E →L[ℝ] E)
    (hγ : ∀ (s : ℝ) (t : S1), γ (t + (s : S1)) = L s (γ t)) {a₀ ℓ : ℝ}
    (h : ∀ a : E, ∃ t ∈ arc a₀ ℓ, inner ℝ a (γ t) = 0) (a₁ : ℝ) (a : E) :
    ∃ t ∈ arc a₁ ℓ, inner ℝ a (γ t) = 0 := by
  have := remark_3_2 γ (· + ((a₁ - a₀ : ℝ) : S1)) (L (a₁ - a₀)) (hγ _) h a
  rwa [image_add_const_arc, add_sub_cancel] at this

/-! ### Diagonal linear maps of `ℂ^ι` -/

/-- The diagonal real-linear map `v ↦ (c_k v_k)_k` of `ℂ^ι`. -/
def circleDiag {ι : Type*} [Fintype ι] (c : ι → ℂ) :
    EuclideanSpace ℂ ι →L[ℝ] EuclideanSpace ℂ ι :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => WithLp.toLp 2 fun k => c k * v k
      map_add' := fun v w => by ext k; simp [mul_add]
      map_smul' := fun r v => by ext k; simp [mul_left_comm] }

@[simp] theorem circleDiag_apply {ι : Type*} [Fintype ι] (c : ι → ℂ) (v : EuclideanSpace ℂ ι)
    (k : ι) : circleDiag c v k = c k * v k :=
  rfl

theorem circleDiag_pow {ι : Type*} [Fintype ι] (c : ι → ℂ) (n : ℕ) :
    circleDiag c ^ n = circleDiag (c ^ n) := by
  induction n with
  | zero => ext v k; simp
  | succ n ih =>
    ext v k
    rw [pow_succ, mul_apply_eq_comp, ih]
    simp [pow_succ, mul_assoc]

/-- `e^{2πin/p} ≠ 1` if `p ∤ n`. -/
theorem circle_exp_int_div_ne_one {n : ℤ} {p : ℕ} (hp : 0 < p) (hn : ¬ (p : ℤ) ∣ n) :
    Complex.exp (2 * π * Complex.I * n / p) ≠ 1 := by
  intro h
  obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.1 h
  have hpi : (2 * π * Complex.I : ℂ) ≠ 0 := by simp [pi_ne_zero]
  have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have : (n : ℂ) = m * p := by
    field_simp at hm
    linear_combination hm
  have hz : n = m * p := by exact_mod_cast this
  exact hn ⟨m, by rw [hz, mul_comm]⟩

/-- `e^{2πik/p} ≠ 1` if `p ∤ k`. -/
theorem circle_exp_nat_div_ne_one {k p : ℕ} (hp : 0 < p) (hk : ¬ p ∣ k) :
    Complex.exp (2 * π * Complex.I * k / p) ≠ 1 := by
  have := circle_exp_int_div_ne_one (n := k) hp (by exact_mod_cast hk)
  simpa using this

/-- The diagonal map with eigenvalues `e^{2πik/p}`, `p ∤ k`, has no fixed vector but `0`. -/
theorem circleDiag_fix {ι : Type*} [Fintype ι] {p : ℕ} (hp : 0 < p) (m : ι → ℕ)
    (hm : ∀ k, ¬ p ∣ m k)
    (v : EuclideanSpace ℂ ι)
    (hv : circleDiag (fun k => Complex.exp (2 * π * Complex.I * m k / p)) v = v) : v = 0 := by
  ext k
  have h := congrArg (fun w : EuclideanSpace ℂ ι => w k) hv
  simp only [circleDiag_apply] at h
  have h1 := circle_exp_nat_div_ne_one hp (hm k)
  have : (Complex.exp (2 * π * Complex.I * m k / p) - 1) * v k = 0 := by linear_combination h
  simpa [sub_eq_zero, h1] using this

/-- `(e^{2πik/p})^p = 1`. -/
theorem circleDiag_pow_prime {ι : Type*} [Fintype ι] {p : ℕ} (hp : p ≠ 0) (m : ι → ℕ) :
    circleDiag (fun k => Complex.exp (2 * π * Complex.I * m k / p)) ^ p = 1 := by
  rw [circleDiag_pow]
  ext v k
  simp only [circleDiag_apply, Pi.pow_apply, one_apply_eq_self]
  rw [← Complex.exp_nat_mul, show (p : ℂ) * (2 * π * Complex.I * m k / p) =
    (m k : ℕ) * (2 * π * Complex.I) by field_simp, Complex.exp_nat_mul_two_pi_mul_I, one_mul]

/-! ### The curve `γ_S(t) = (e^{2πikt})_{k ∈ S}` -/

/-- The curve `γ_S(t) = (e^{2πikt})_{k ∈ S}` in `ℂ^S`. -/
def trigCurve (S : Finset ℕ) : C(S1, EuclideanSpace ℂ S) where
  toFun t := WithLp.toLp 2 fun k => fourier (k : ℤ) t
  continuous_toFun :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => (fourier (k : ℤ)).continuous)

@[simp] theorem trigCurve_apply (S : Finset ℕ) (t : S1) (k : S) :
    trigCurve S t k = fourier (k : ℤ) t :=
  rfl

theorem fourier_coe_add_S1 (n : ℤ) (t : S1) (s : ℝ) :
    fourier n (t + (s : S1)) = Complex.exp (2 * π * Complex.I * n * s) * fourier n t := by
  rw [fourier_apply, fourier_apply, smul_add, AddCircle.toCircle_add, Circle.coe_mul, mul_comm,
    ← fourier_apply, fourier_coe_apply, Complex.ofReal_one, div_one]

theorem fourier_coe_eq_S1 (n : ℤ) (t : ℝ) :
    fourier n (t : S1) = Complex.exp ((2 * π * n * t : ℝ) * Complex.I) := by
  rw [fourier_coe_apply]
  congr 1
  push_cast
  ring

theorem fourier_coe_re_S1 (n : ℤ) (t : ℝ) : (fourier n (t : S1)).re = cos (2 * π * n * t) := by
  rw [fourier_coe_eq_S1, Complex.exp_ofReal_mul_I_re]

theorem fourier_coe_im_S1 (n : ℤ) (t : ℝ) : (fourier n (t : S1)).im = sin (2 * π * n * t) := by
  rw [fourier_coe_eq_S1, Complex.exp_ofReal_mul_I_im]

/-- Every rotation of `S¹` acts on `γ_S` by a diagonal linear map. -/
theorem trigCurve_add (S : Finset ℕ) (s : ℝ) (t : S1) :
    trigCurve S (t + (s : S1)) =
      circleDiag (fun k : S => Complex.exp (2 * π * Complex.I * (k : ℕ) * s)) (trigCurve S t) := by
  ext k
  simp only [trigCurve_apply, circleDiag_apply]
  exact fourier_coe_add_S1 _ _ _

/-- The coefficient vector `(b_k + i a_k)_{k ∈ S}`. -/
def trigCoeff (S : Finset ℕ) (a b : ℕ → ℝ) : EuclideanSpace ℂ S :=
  WithLp.toLp 2 fun k => (⟨b k, a k⟩ : ℂ)

/-- `Σ_{k ∈ S} (a_k sin 2πkt + b_k cos 2πkt) = ⟨(b_k + i a_k)_k, γ_S(t)⟩`. -/
theorem trigPoly_eq_inner (S : Finset ℕ) (a b : ℕ → ℝ) (t : ℝ) :
    ∑ k ∈ S, (a k * sin (2 * π * k * t) + b k * cos (2 * π * k * t)) =
      inner ℝ (trigCoeff S a b) (trigCurve S t) := by
  rw [PiLp.inner_apply, ← Finset.sum_coe_sort S]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [trigCoeff, trigCurve_apply, PiLp.toLp_apply, Complex.inner, Complex.mul_re,
    fourier_coe_re_S1, fourier_coe_im_S1, Complex.conj_re, Complex.conj_im]
  push_cast
  ring

/-- The rotation by `1/p` of `γ_S`. -/
theorem trigCurve_add_inv (S : Finset ℕ) (p : ℕ) (t : S1) :
    trigCurve S (t + ((1 / p : ℝ) : S1)) =
      circleDiag (fun k : S => Complex.exp (2 * π * Complex.I * (k : ℕ) / p)) (trigCurve S t) := by
  rw [trigCurve_add]
  congr 2
  ext k
  congr 1
  push_cast
  ring

/-- **Theorem 1.1 applied to `γ_S`**: for every finite `S ⊆ ℤ_{>0}` and every prime `p` that
divides no element of `S`, there is a closed arc of length `|S|/(|S|+1)` on which every
`⟨c, γ_S⟩` has a zero. -/
theorem trigCurve_exists_arc {S : Finset ℕ} {p : ℕ} [hp : Fact p.Prime] (hS : ∀ k ∈ S, ¬ p ∣ k) :
    ∃ a₀ : ℝ, ∀ c : EuclideanSpace ℂ S,
      ∃ t ∈ arc a₀ (S.card / (S.card + 1)), inner ℝ c (trigCurve S t) = 0 := by
  have hfin : Module.finrank ℝ (EuclideanSpace ℂ S) = 2 * S.card := by
    rw [finrank_real_euclideanSpace_complex, Fintype.card_coe]
  exact (theorem_1_1_of_finrank hfin _ (circleDiag_pow_prime hp.out.ne_zero _)
    (circleDiag_fix hp.out.pos _ fun k => hS k k.2) (trigCurve S) (trigCurve_add_inv S p)).1

/-- Every trigonometric polynomial with spectrum `S ⊆ ℤ_{>0}`, `|S| ≤ d`, has a zero on every
closed interval of `S¹` of length `d/(d+1)`: Theorem 1.1 for `γ_S` and a prime `p > max S`,
and Remark 3.2 for the rotations of `S¹`. -/
theorem trigPoly_exists_zero_arc {S : Finset ℕ} (hS : 0 ∉ S) {d : ℕ} (hd : S.card ≤ d)
    {f : S1 → ℝ} (hf : IsTrigPoly S f) (a₀ : ℝ) : ∃ t ∈ arc a₀ (d / (d + 1)), f t = 0 := by
  obtain ⟨p, hpS, hp⟩ := Nat.exists_infinite_primes (S.sup id + 1)
  have : Fact p.Prime := ⟨hp⟩
  have hdiv : ∀ k ∈ S, ¬ p ∣ k := fun k hk hpk => by
    have hk0 : k ≠ 0 := fun h => hS (h ▸ hk)
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero hk0) hpk
    have := Finset.le_sup (f := id) hk
    simp at this
    omega
  obtain ⟨a₁, ha₁⟩ := trigCurve_exists_arc hdiv
  obtain ⟨a, b, hab⟩ := hf
  obtain ⟨t, ht, h0⟩ := exists_zero_arc_of_rotation (trigCurve S)
    (fun s => circleDiag fun k : S => Complex.exp (2 * π * Complex.I * (k : ℕ) * s))
    (fun s t => trigCurve_add S s t) ha₁ a₀ (trigCoeff S a b)
  refine ⟨t, arc_subset_arc_of_le (div_succ_le_div_succ_of_le hd) ht, ?_⟩
  obtain ⟨r, -, rfl⟩ := ht
  rw [hab, trigPoly_eq_inner, h0]

/-- **Theorem 2.1** (Babenko) of arXiv:2503.19729: every trigonometric polynomial of degree at
most `d` (spectrum contained in `{1, …, d}`) has a zero on every closed interval of `S¹` of length
`d/(d+1)`. Proved, as the paper indicates after Theorem 1.1, from Theorem 1.1 and the circle
symmetry of the trigonometric moment curve (Remark 3.2). -/
theorem theorem_2_1 {d : ℕ} {f : S1 → ℝ} (hf : IsTrigPoly (Finset.Icc 1 d) f) (a₀ : ℝ) :
    ∃ t ∈ arc a₀ (d / (d + 1)), f t = 0 :=
  trigPoly_exists_zero_arc (by simp) (by simp) hf a₀

end ZeroMeanRoots

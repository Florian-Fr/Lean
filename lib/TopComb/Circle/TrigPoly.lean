module

public import TopComb.Circle.TrigMoment
public import Mathlib.Analysis.SpecialFunctions.Complex.Log

@[expose] public section

/-!
# Homogeneous trigonometric polynomials and the Gilbert–Smyth bound

* `TopComb.Circle.trigMomentCurve d t`: the trigonometric moment curve
  `γ̃_{2d}(t) = (cos 2πt, sin 2πt, cos 4πt, sin 4πt, …, cos 2πdt, sin 2πdt)` in `ℝ^{2d}`
  (Definition 5.3 of arXiv:1410.4336); it has period one (`trigMomentCurve_add_nat`).
* `TopComb.Circle.homTrigPoly z t = ⟪z, γ̃_{2d}(t)⟫`: the homogeneous trigonometric polynomial of
  degree `d` with coefficient vector `z` (Definition 5.5 of arXiv:1410.4336).
* `TopComb.Circle.homTrigSpace d`: the space of these functions, the span of the coordinates of
  `γ̃_{2d}`; it is invariant under translation (`homTrigSpace_translate`).
* `TopComb.Circle.sum_nodes_eq_zero`: the values of a homogeneous trigonometric polynomial of
  degree `d` at `d + 1` equally spaced nodes `s + m/(d+1)` sum to `0`.
* `TopComb.Circle.not_forall_pos_homTrigPoly`, `TopComb.Circle.exists_homTrigPoly_pos`: the
  theorem of Gilbert and Smyth (Theorem 5.6 of arXiv:1410.4336, cited there from Gilbert–Smyth,
  Corollary 1): for every `θ < d/(d+1)` some homogeneous trigonometric polynomial of degree `d`
  is positive on `[0, θ]`, and none is positive on `[0, d/(d+1)]`.
* `TopComb.Circle.exists_homTrigPoly_pos_Icc`: the translated form on any closed interval of
  length less than `d/(d+1)` (Corollary 5.7 of arXiv:1410.4336).
* `TopComb.Circle.sub_le_of_ne_zero_on_Ioo`: two zeros of a homogeneous trigonometric polynomial
  of degree `d` without a zero between them are at most `d/(d+1)` apart (Theorem 5.12 of
  arXiv:1410.4336), from the second part of Theorem 5.6 by translation and the intermediate value
  theorem.

The proof is elementary. The upper bound: the nodes `m/(d+1)`, `m = 0, …, d`, lie in
`[0, d/(d+1)]`, and the values of a homogeneous polynomial there sum to `0` (geometric sums of
roots of unity). The existence: with `N = d + 1`, the product
`P(t) = sin(πt) sin(π(t − d/N)) ∏_{m=1}^{d−1} sin²(π(t − m/N))` of `2d` sines is a trigonometric
polynomial of degree at most `d` (`TopComb.Circle.prod_sin_mem_span_trigGen`, at the angle `πt`,
from `mul_sin_mem_span_trigGen` and `mul_cos_mem_span_trigGen`) that vanishes at all nodes `m/N`,
so its constant term is `0` and it is homogeneous. It is `≤ 0` on `[0, d/N]` with zeros only at
the nodes, so `−P(t + δ) − P(t)` is positive on `[0, d/N − δ]` for `0 < δ < 1/N`.
-/

noncomputable section
open Real Set Submodule Finset

namespace TopComb.Circle

/-- The trigonometric moment curve `γ̃_{2d}` (Definition 5.3 of arXiv:1410.4336): coordinate `2j`
is `cos (2π (j + 1) t)` and coordinate `2j + 1` is `sin (2π (j + 1) t)`. -/
def trigMomentCurve (d : ℕ) (t : ℝ) : EuclideanSpace ℝ (Fin (2 * d)) :=
  WithLp.toLp 2 fun i =>
    if i.val % 2 = 0 then cos (2 * π * (i.val / 2 + 1 : ℕ) * t)
    else sin (2 * π * (i.val / 2 + 1 : ℕ) * t)

/-- The trigonometric moment curve has period one. -/
theorem trigMomentCurve_add_nat (d m : ℕ) (t : ℝ) :
    trigMomentCurve d (t + m) = trigMomentCurve d t := by
  ext i
  simp only [trigMomentCurve, PiLp.toLp_apply]
  have h : 2 * π * ((i.val / 2 + 1 : ℕ) : ℝ) * (t + m) =
      2 * π * ((i.val / 2 + 1 : ℕ) : ℝ) * t + (((i.val / 2 + 1) * m : ℕ) : ℝ) * (2 * π) := by
    push_cast
    ring
  split_ifs <;> rw [h]
  · exact cos_add_nat_mul_two_pi _ _
  · exact sin_add_nat_mul_two_pi _ _

/-- The homogeneous trigonometric polynomial `p_z(t) = ⟪z, γ̃_{2d}(t)⟫` of degree `d`
(Definition 5.5 of arXiv:1410.4336). -/
def homTrigPoly {d : ℕ} (z : EuclideanSpace ℝ (Fin (2 * d))) (t : ℝ) : ℝ :=
  inner ℝ z (trigMomentCurve d t)

theorem homTrigPoly_eq_sum {d : ℕ} (z : EuclideanSpace ℝ (Fin (2 * d))) (t : ℝ) :
    homTrigPoly z t = ∑ i, z i * trigMomentCurve d t i := by
  simp [homTrigPoly, PiLp.inner_apply, mul_comm]

@[simp] theorem homTrigPoly_zero {d : ℕ} (t : ℝ) :
    homTrigPoly (0 : EuclideanSpace ℝ (Fin (2 * d))) t = 0 := by
  simp [homTrigPoly]

/-- The space of homogeneous trigonometric polynomials of degree `d`, spanned by the coordinates
of `γ̃_{2d}`. -/
def homTrigSpace (d : ℕ) : Submodule ℝ (ℝ → ℝ) :=
  span ℝ (range fun i : Fin (2 * d) => fun t => trigMomentCurve d t i)

theorem mem_homTrigSpace_iff {d : ℕ} {f : ℝ → ℝ} :
    f ∈ homTrigSpace d ↔ ∃ z : EuclideanSpace ℝ (Fin (2 * d)), ∀ t, f t = homTrigPoly z t := by
  rw [homTrigSpace, mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c, rfl⟩
    refine ⟨WithLp.toLp 2 c, fun t => ?_⟩
    simp [homTrigPoly_eq_sum]
  · rintro ⟨z, hz⟩
    refine ⟨z.ofLp, funext fun t => ?_⟩
    simp [hz, homTrigPoly_eq_sum]

theorem homTrigPoly_mem {d : ℕ} (z : EuclideanSpace ℝ (Fin (2 * d))) :
    homTrigPoly z ∈ homTrigSpace d :=
  mem_homTrigSpace_iff.2 ⟨z, fun _ => rfl⟩

theorem cos_mem_homTrigSpace {d j : ℕ} (h₁ : 1 ≤ j) (h₂ : j ≤ d) :
    (fun t : ℝ => cos (2 * π * j * t)) ∈ homTrigSpace d := by
  refine subset_span ⟨⟨2 * (j - 1), by omega⟩, funext fun t => ?_⟩
  have h₃ : 2 * (j - 1) / 2 = j - 1 := by omega
  simp [trigMomentCurve, h₃, Nat.cast_sub h₁]

theorem sin_mem_homTrigSpace {d j : ℕ} (h₁ : 1 ≤ j) (h₂ : j ≤ d) :
    (fun t : ℝ => sin (2 * π * j * t)) ∈ homTrigSpace d := by
  refine subset_span ⟨⟨2 * (j - 1) + 1, by omega⟩, funext fun t => ?_⟩
  have h₃ : (2 * (j - 1) + 1) / 2 = j - 1 := by omega
  have h₄ : (2 * (j - 1) + 1) % 2 = 1 := by omega
  simp [trigMomentCurve, h₃, h₄, Nat.cast_sub h₁]

/-- The coordinates of `γ̃_{2d}` are `cos (2π j t)` or `sin (2π j t)` with `1 ≤ j ≤ d`. -/
theorem trigMomentCurve_apply {d : ℕ} (i : Fin (2 * d)) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ d ∧ ((fun t => trigMomentCurve d t i) = (fun t => cos (2 * π * j * t)) ∨
      (fun t => trigMomentCurve d t i) = (fun t => sin (2 * π * j * t))) := by
  refine ⟨i.val / 2 + 1, by omega, by omega, ?_⟩
  by_cases h : i.val % 2 = 0
  · exact Or.inl (funext fun t => by simp [trigMomentCurve, h])
  · exact Or.inr (funext fun t => by simp [trigMomentCurve, h])

/-- A property of all homogeneous trigonometric polynomials of degree `d` that holds for the
functions `cos (2π j t)`, `sin (2π j t)` (`1 ≤ j ≤ d`) and is linear. -/
theorem homTrigSpace_le {d : ℕ} {W : Submodule ℝ (ℝ → ℝ)}
    (hcos : ∀ j : ℕ, 1 ≤ j → j ≤ d → (fun t : ℝ => cos (2 * π * j * t)) ∈ W)
    (hsin : ∀ j : ℕ, 1 ≤ j → j ≤ d → (fun t : ℝ => sin (2 * π * j * t)) ∈ W) :
    homTrigSpace d ≤ W := by
  rw [homTrigSpace, span_le]
  rintro _ ⟨i, rfl⟩
  obtain ⟨j, h₁, h₂, h | h⟩ := trigMomentCurve_apply i <;>
    change (fun t => trigMomentCurve d t i) ∈ W <;> rw [h]
  · exact hcos j h₁ h₂
  · exact hsin j h₁ h₂

/-- **Translation invariance.** -/
theorem homTrigSpace_translate {d : ℕ} {f : ℝ → ℝ} (hf : f ∈ homTrigSpace d) (c : ℝ) :
    (fun t => f (t + c)) ∈ homTrigSpace d := by
  suffices h : homTrigSpace d ≤ (homTrigSpace d).comap (LinearMap.funLeft ℝ ℝ (· + c)) from h hf
  refine homTrigSpace_le (fun j h₁ h₂ => ?_) (fun j h₁ h₂ => ?_) <;>
    simp only [mem_comap]
  · have e : LinearMap.funLeft ℝ ℝ (· + c) (fun t : ℝ => cos (2 * π * j * t)) =
        cos (2 * π * j * c) • (fun t : ℝ => cos (2 * π * j * t)) -
          sin (2 * π * j * c) • (fun t : ℝ => sin (2 * π * j * t)) := by
      funext t
      simp only [LinearMap.funLeft_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_add,
        cos_add]
      ring
    rw [e]
    exact sub_mem (smul_mem _ _ (cos_mem_homTrigSpace h₁ h₂))
      (smul_mem _ _ (sin_mem_homTrigSpace h₁ h₂))
  · have e : LinearMap.funLeft ℝ ℝ (· + c) (fun t : ℝ => sin (2 * π * j * t)) =
        cos (2 * π * j * c) • (fun t : ℝ => sin (2 * π * j * t)) +
          sin (2 * π * j * c) • (fun t : ℝ => cos (2 * π * j * t)) := by
      funext t
      simp only [LinearMap.funLeft_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add,
        sin_add]
      ring
    rw [e]
    exact add_mem (smul_mem _ _ (sin_mem_homTrigSpace h₁ h₂))
      (smul_mem _ _ (cos_mem_homTrigSpace h₁ h₂))

/-! ### Equally spaced nodes -/

/-- For `0 < j < N`, the sums of `cos (2πj (s + m/N))` and `sin (2πj (s + m/N))` over
`m = 0, …, N - 1` vanish (geometric sums of an `N`-th root of unity `≠ 1`). -/
theorem sum_cos_sin_nodes {j N : ℕ} (h₁ : 1 ≤ j) (h₂ : j < N) (s : ℝ) :
    ∑ m ∈ range N, cos (2 * π * j * (s + m / N)) = 0 ∧
      ∑ m ∈ range N, sin (2 * π * j * (s + m / N)) = 0 := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  set w : ℂ := Complex.exp (((2 * π * j / N : ℝ) : ℂ) * Complex.I)
  have hw : w ≠ 1 := by
    intro h
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h
    have h' : ((2 * π * j / N : ℝ) : ℂ) * Complex.I = ((n * (2 * π) : ℝ) : ℂ) * Complex.I := by
      rw [hn]; push_cast; ring
    have hr := Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero h')
    rw [div_eq_iff hN] at hr
    have h2π : 2 * π ≠ 0 := by positivity
    have hn' : (j : ℝ) = n * N := mul_left_cancel₀ h2π (by rw [hr]; ring)
    have hn'' : (j : ℤ) = n * N := by exact_mod_cast hn'
    rcases lt_trichotomy n 0 with h | h | h
    · nlinarith
    · subst h; omega
    · nlinarith
  have hwN : w ^ N = 1 := by
    rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul_two_pi_mul_I j]
    congr 1
    push_cast
    field_simp
  have hsum : ∑ m ∈ range N, w ^ m = 0 := by
    rw [geom_sum_eq hw, hwN, sub_self, zero_div]
  have key : ∀ m : ℕ, Complex.exp (((2 * π * j * (s + m / N) : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((2 * π * j * s : ℝ) : ℂ) * Complex.I) * w ^ m := by
    intro m
    rw [← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    push_cast
    field_simp
  have htot : ∑ m ∈ range N, Complex.exp (((2 * π * j * (s + m / N) : ℝ) : ℂ) * Complex.I) =
      0 := by
    simp_rw [key, ← mul_sum, hsum, mul_zero]
  constructor
  · have := congrArg Complex.re htot
    simpa only [Complex.re_sum, Complex.exp_ofReal_mul_I_re, Complex.zero_re] using this
  · have := congrArg Complex.im htot
    simpa only [Complex.im_sum, Complex.exp_ofReal_mul_I_im, Complex.zero_im] using this

/-- **Quadrature at `d + 1` nodes.** The values of a homogeneous trigonometric polynomial of
degree `d` at the nodes `s + m/(d+1)`, `m = 0, …, d`, sum to `0`. -/
theorem sum_nodes_eq_zero {d : ℕ} {f : ℝ → ℝ} (hf : f ∈ homTrigSpace d) (s : ℝ) :
    ∑ m ∈ range (d + 1), f (s + m / (d + 1 : ℕ)) = 0 := by
  let ev : (ℝ → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun f => ∑ m ∈ range (d + 1), f (s + m / (d + 1 : ℕ))
      map_add' := fun f g => by simp [sum_add_distrib]
      map_smul' := fun a f => by simp [mul_sum] }
  suffices h : homTrigSpace d ≤ LinearMap.ker ev from h hf
  refine homTrigSpace_le (fun j h₁ h₂ => ?_) (fun j h₁ h₂ => ?_) <;> rw [LinearMap.mem_ker]
  · exact (sum_cos_sin_nodes h₁ (by omega) s).1
  · exact (sum_cos_sin_nodes h₁ (by omega) s).2

/-- **Theorem 5.6 of arXiv:1410.4336, second part** (Gilbert–Smyth): no homogeneous
trigonometric polynomial of degree `d` is positive on `[0, d/(d+1)]`. -/
theorem not_forall_pos_homTrigPoly {d : ℕ} (z : EuclideanSpace ℝ (Fin (2 * d))) :
    ¬ ∀ t ∈ Icc (0 : ℝ) (d / (d + 1)), 0 < homTrigPoly z t := by
  intro h
  have hsum := sum_nodes_eq_zero (homTrigPoly_mem z) 0
  have hpos : 0 < ∑ m ∈ range (d + 1), homTrigPoly z (0 + m / (d + 1 : ℕ)) := by
    refine sum_pos (fun m hm => h _ ⟨?_, ?_⟩) nonempty_range_add_one
    · positivity
    · rw [zero_add, Nat.cast_succ]
      have := mem_range.1 hm
      exact div_le_div_of_nonneg_right (by exact_mod_cast (by omega : m ≤ d)) (by positivity)
  exact hpos.ne' hsum

/-! ### The product of sines -/

/-- Multiplying by `sin (u - c)` raises the degree by one. -/
theorem mul_sin_sub_mem_span_trigGen {r : ℕ} {f : ℝ → ℝ} (hf : f ∈ span ℝ (trigGen r)) (c : ℝ) :
    (fun u => f u * sin (u - c)) ∈ span ℝ (trigGen (r + 1)) := by
  have e : (fun u => f u * sin (u - c)) = cos c • (f * sin) - sin c • (f * cos) := by
    funext u
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul, sin_sub]
    ring
  rw [e]
  exact sub_mem (smul_mem _ _ (mul_sin_mem_span_trigGen hf))
    (smul_mem _ _ (mul_cos_mem_span_trigGen hf))

/-- The product of sines `sin u · sin (u − a) · ∏_{m<k} sin² (u − b m)`. -/
theorem prod_sin_mem_span_trigGen (a : ℝ) (b : ℕ → ℝ) (k : ℕ) :
    (fun u => sin u * sin (u - a) * ∏ m ∈ range k, sin (u - b m) ^ 2) ∈
      span ℝ (trigGen (2 + 2 * k)) := by
  induction k with
  | zero =>
    have h0 : (fun _ : ℝ => (1 : ℝ)) ∈ span ℝ (trigGen 0) :=
      subset_span ⟨0, by simp, by simp, Or.inl (funext fun t => by simp)⟩
    have h2 := mul_sin_sub_mem_span_trigGen (mul_sin_sub_mem_span_trigGen h0 0) a
    simpa using h2
  | succ k ih =>
    have h2 := mul_sin_sub_mem_span_trigGen (mul_sin_sub_mem_span_trigGen ih (b k)) (b k)
    rw [show 2 + 2 * k + 1 + 1 = 2 + 2 * (k + 1) by ring] at h2
    convert h2 using 2 with u
    rw [prod_range_succ]
    ring

/-- A trigonometric polynomial in the angle `u` with even frequencies at most `2d` is, at
`u = πt`, a constant plus a homogeneous trigonometric polynomial of degree `d` in `t`. -/
theorem exists_const_add_of_mem_span_trigGen {d : ℕ} {F : ℝ → ℝ}
    (hF : F ∈ span ℝ (trigGen (2 * d))) :
    ∃ c : ℝ, ∃ h ∈ homTrigSpace d, ∀ t, F (π * t) = c + h t := by
  induction hF using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨m, hm₁, hm₂, hg⟩ := hg
    obtain ⟨j, rfl⟩ : Even m :=
      (Int.even_add.1 hm₂).2 ⟨d, by push_cast; ring⟩
    have key : ∀ t : ℝ, ((j + j : ℤ) : ℝ) * (π * t) = 2 * π * (j : ℝ) * t := fun t => by
      push_cast; ring
    have hm₁' : |j + j| ≤ 2 * (d : ℤ) := by exact_mod_cast hm₁
    obtain ⟨n₀, hn₀⟩ := Int.eq_nat_or_neg j
    have hn₀d : n₀ ≤ d := by
      rcases hn₀ with rfl | rfl
      · rw [abs_of_nonneg (by positivity)] at hm₁'; omega
      · rw [abs_of_nonpos (by omega)] at hm₁'; omega
    rcases Nat.eq_zero_or_pos n₀ with rfl | hpos
    · have hj0 : j = 0 := by rcases hn₀ with rfl | rfl <;> simp
      subst hj0
      rcases hg with rfl | rfl
      · exact ⟨1, 0, zero_mem _, fun t => by simp⟩
      · exact ⟨0, 0, zero_mem _, fun t => by simp⟩
    rcases hn₀ with rfl | rfl <;> rcases hg with rfl | rfl
    · refine ⟨0, _, cos_mem_homTrigSpace hpos hn₀d, fun t => ?_⟩
      beta_reduce
      rw [key, zero_add]
      push_cast
      rfl
    · refine ⟨0, _, sin_mem_homTrigSpace hpos hn₀d, fun t => ?_⟩
      beta_reduce
      rw [key, zero_add]
      push_cast
      rfl
    · refine ⟨0, _, cos_mem_homTrigSpace hpos hn₀d, fun t => ?_⟩
      beta_reduce
      rw [key, zero_add]
      push_cast
      rw [show 2 * π * -(n₀ : ℝ) * t = -(2 * π * n₀ * t) by ring, cos_neg]
    · refine ⟨0, _, neg_mem (sin_mem_homTrigSpace hpos hn₀d), fun t => ?_⟩
      beta_reduce
      rw [key, zero_add, Pi.neg_apply]
      push_cast
      rw [show 2 * π * -(n₀ : ℝ) * t = -(2 * π * n₀ * t) by ring, sin_neg]
  | zero => exact ⟨0, 0, zero_mem _, fun t => by simp⟩
  | add f g _ _ hf hg =>
    obtain ⟨c₁, h₁, hh₁, e₁⟩ := hf
    obtain ⟨c₂, h₂, hh₂, e₂⟩ := hg
    exact ⟨c₁ + c₂, h₁ + h₂, add_mem hh₁ hh₂, fun t => by simp [e₁, e₂]; ring⟩
  | smul a f _ hf =>
    obtain ⟨c, h, hh, e⟩ := hf
    exact ⟨a * c, a • h, smul_mem _ _ hh, fun t => by simp [e]; ring⟩

section Existence

variable (d : ℕ)

/-- The polynomial `P(t) = sin(πt) sin(π(t − d/N)) ∏_{m=1}^{d−1} sin²(π(t − m/N))`, `N = d + 1`.
-/
def gilbertSmythProd (t : ℝ) : ℝ :=
  sin (π * t) * sin (π * t - π * d / (d + 1 : ℕ)) *
    ∏ m ∈ range (d - 1), sin (π * t - π * (m + 1 : ℕ) / (d + 1 : ℕ)) ^ 2

variable {d}

theorem gilbertSmythProd_node {m : ℕ} (hm : m ≤ d) :
    gilbertSmythProd d (m / (d + 1 : ℕ)) = 0 := by
  have hN : ((d + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have he : ∀ a : ℕ,
      π * (m / (d + 1 : ℕ)) - π * a / (d + 1 : ℕ) = π * ((m : ℝ) - a) / (d + 1 : ℕ) :=
    fun a => by ring
  unfold gilbertSmythProd
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · simp
  rcases eq_or_lt_of_le hm with rfl | hmd
  · refine mul_eq_zero_of_left (mul_eq_zero_of_right _ ?_) _
    rw [he, sub_self, mul_zero, zero_div, sin_zero]
  · refine mul_eq_zero_of_right _ (prod_eq_zero (i := m - 1) (mem_range.2 (by omega)) ?_)
    rw [he, show ((m - 1 + 1 : ℕ) : ℝ) = m by rw [Nat.sub_add_cancel hm0]]
    simp

theorem exists_int_of_sin_eq_zero {t : ℝ} {N : ℕ} (hN : 0 < N) (a : ℕ)
    (h : sin (π * t - π * a / N) = 0) : ∃ m : ℤ, t * N = m := by
  obtain ⟨n, hn⟩ := sin_eq_zero_iff.1 h
  refine ⟨n * N + a, ?_⟩
  have hN' : (N : ℝ) ≠ 0 := by positivity
  have : t = n + a / N := by
    have := pi_pos
    field_simp at hn ⊢
    nlinarith [hn]
  rw [this]
  push_cast
  field_simp

/-- `P ≤ 0` on `[0, d/(d+1)]`. -/
theorem gilbertSmythProd_nonpos {t : ℝ} (h₀ : 0 ≤ t) (h₁ : t ≤ d / (d + 1 : ℕ)) :
    gilbertSmythProd d t ≤ 0 := by
  have hd : (d : ℝ) / (d + 1 : ℕ) ≤ 1 := by
    rw [div_le_one (by positivity)]
    push_cast
    linarith
  have hs₁ : 0 ≤ sin (π * t) :=
    sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith [pi_pos])
  have hs₂ : sin (π * t - π * d / (d + 1 : ℕ)) ≤ 0 := by
    apply sin_nonpos_of_nonpos_of_neg_pi_le
    · have : π * d / (d + 1 : ℕ) = π * (d / (d + 1 : ℕ)) := by ring
      nlinarith [pi_pos]
    · have : π * d / (d + 1 : ℕ) = π * (d / (d + 1 : ℕ)) := by ring
      nlinarith [pi_pos]
  have hs₃ : 0 ≤ ∏ m ∈ range (d - 1), sin (π * t - π * (m + 1 : ℕ) / (d + 1 : ℕ)) ^ 2 :=
    prod_nonneg fun _ _ => sq_nonneg _
  unfold gilbertSmythProd
  exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hs₁ hs₂) hs₃

/-- The zeros of `P` are multiples of `1/(d+1)`. -/
theorem exists_int_of_gilbertSmythProd_eq_zero {t : ℝ} (h : gilbertSmythProd d t = 0) :
    ∃ m : ℤ, t * (d + 1 : ℕ) = m := by
  unfold gilbertSmythProd at h
  rcases mul_eq_zero.1 h with h | h
  · rcases mul_eq_zero.1 h with h | h
    · exact exists_int_of_sin_eq_zero (Nat.succ_pos d) 0 (by simpa using h)
    · exact exists_int_of_sin_eq_zero (Nat.succ_pos d) d h
  · obtain ⟨m, -, hm⟩ := prod_eq_zero_iff.1 h
    exact exists_int_of_sin_eq_zero (Nat.succ_pos d) (m + 1) ((pow_eq_zero_iff two_ne_zero).1 hm)

/-- `P` is a homogeneous trigonometric polynomial of degree `d` (`d ≥ 1`). -/
theorem gilbertSmythProd_mem (hd : 1 ≤ d) : gilbertSmythProd d ∈ homTrigSpace d := by
  have hF := prod_sin_mem_span_trigGen (π * d / (d + 1 : ℕ))
    (fun m : ℕ => π * (m + 1 : ℕ) / (d + 1 : ℕ)) (d - 1)
  rw [show 2 + 2 * (d - 1) = 2 * d by omega] at hF
  obtain ⟨c, h, hh, e⟩ := exists_const_add_of_mem_span_trigGen hF
  have e' : ∀ t, gilbertSmythProd d t = c + h t := fun t => e t
  -- the constant term vanishes: `P` vanishes at the `d + 1` nodes
  have hsum := sum_nodes_eq_zero hh 0
  have hnode : ∀ m ∈ range (d + 1), h (0 + m / (d + 1 : ℕ)) = -c := fun m hm => by
    have := e' (m / (d + 1 : ℕ))
    rw [gilbertSmythProd_node (by have := mem_range.1 hm; omega)] at this
    rw [zero_add]
    linarith
  rw [sum_congr rfl hnode, sum_const, card_range, nsmul_eq_mul, mul_neg, neg_eq_zero,
    mul_eq_zero] at hsum
  have hc : c = 0 := hsum.resolve_left (by positivity)
  have : gilbertSmythProd d = h := funext fun t => by rw [e', hc, zero_add]
  rwa [this]

/-- A homogeneous trigonometric polynomial of degree `d ≥ 1` positive on `[0, θ]`, for
`0 ≤ θ < d/(d+1)`. -/
theorem exists_mem_homTrigSpace_pos (hd : 1 ≤ d) {θ : ℝ} (hθ : θ < d / (d + 1)) :
    ∃ f ∈ homTrigSpace d, ∀ t ∈ Icc 0 θ, 0 < f t := by
  set N : ℝ := ((d + 1 : ℕ) : ℝ) with hNdef
  have hN : 0 < N := by positivity
  have hθ' : θ < d / N := by rw [hNdef]; push_cast; exact hθ
  set δ := min (d / N - θ) (1 / (2 * N)) with hδ
  have hδ₀ : 0 < δ := lt_min (by linarith) (by positivity)
  have hδ₁ : δ ≤ d / N - θ := min_le_left _ _
  have hδ₂ : δ * N < 1 := by
    have := min_le_right (d / N - θ) (1 / (2 * N))
    calc δ * N ≤ 1 / (2 * N) * N := by gcongr
      _ < 1 := by field_simp; norm_num
  have hP := gilbertSmythProd_mem hd
  refine ⟨fun t => -gilbertSmythProd d (t + δ) - gilbertSmythProd d t,
    sub_mem (neg_mem (homTrigSpace_translate hP δ)) hP, fun t ⟨ht₀, ht₁⟩ => ?_⟩
  have h₁ := gilbertSmythProd_nonpos (d := d) (t := t) ht₀ (by rw [← hNdef]; linarith)
  have h₂ := gilbertSmythProd_nonpos (d := d) (t := t + δ) (by linarith)
    (by rw [← hNdef]; linarith)
  refine lt_of_le_of_ne (by linarith) fun h => ?_
  have e₁ : gilbertSmythProd d t = 0 := by linarith
  have e₂ : gilbertSmythProd d (t + δ) = 0 := by linarith
  obtain ⟨m₁, hm₁⟩ := exists_int_of_gilbertSmythProd_eq_zero e₁
  obtain ⟨m₂, hm₂⟩ := exists_int_of_gilbertSmythProd_eq_zero e₂
  rw [← hNdef] at hm₁ hm₂
  have hdiff : δ * N = ((m₂ - m₁ : ℤ) : ℝ) := by push_cast; linarith
  have hpos : (0 : ℝ) < ((m₂ - m₁ : ℤ) : ℝ) := by rw [← hdiff]; positivity
  have hlt : ((m₂ - m₁ : ℤ) : ℝ) < 1 := by rw [← hdiff]; exact hδ₂
  have h1 : (0 : ℤ) < m₂ - m₁ := by exact_mod_cast hpos
  have h2 : m₂ - m₁ < (1 : ℤ) := by exact_mod_cast hlt
  omega

/-- **Theorem 5.6 of arXiv:1410.4336, first part** (Gilbert–Smyth): for `d ≥ 1` and every
`θ < d/(d+1)` there is a homogeneous trigonometric polynomial of degree `d` positive on
`[0, θ]`. -/
theorem exists_homTrigPoly_pos (hd : 1 ≤ d) {θ : ℝ} (hθ : θ < d / (d + 1)) :
    ∃ z : EuclideanSpace ℝ (Fin (2 * d)), z ≠ 0 ∧ ∀ t ∈ Icc 0 θ, 0 < homTrigPoly z t := by
  have hθ' : max θ 0 < d / (d + 1) := max_lt hθ (by positivity)
  obtain ⟨f, hf, hpos⟩ := exists_mem_homTrigSpace_pos hd hθ'
  obtain ⟨z, hz⟩ := mem_homTrigSpace_iff.1 hf
  refine ⟨z, ?_, fun t ht => ?_⟩
  · rintro rfl
    have := hpos 0 ⟨le_rfl, le_max_right _ _⟩
    simp [hz] at this
  · rw [← hz]
    exact hpos t ⟨ht.1, ht.2.trans (le_max_left _ _)⟩

/-- **Corollary 5.7 of arXiv:1410.4336**: for `d ≥ 1` and a closed interval `[x, y]` of length
less than `d/(d+1)` there is `z ≠ 0` with `⟪z, γ̃_{2d}(t)⟫ > 0` on `[x, y]`, so the hyperplane
`z^⊥` has `γ̃_{2d}([x, y])` strictly on one side. -/
theorem exists_homTrigPoly_pos_Icc (hd : 1 ≤ d) {x y : ℝ} (hxy : y - x < d / (d + 1)) :
    ∃ z : EuclideanSpace ℝ (Fin (2 * d)), z ≠ 0 ∧ ∀ t ∈ Icc x y, 0 < homTrigPoly z t := by
  have hθ' : max (y - x) 0 < d / (d + 1) := max_lt hxy (by positivity)
  obtain ⟨f, hf, hpos⟩ := exists_mem_homTrigSpace_pos hd hθ'
  obtain ⟨z, hz⟩ := mem_homTrigSpace_iff.1 (homTrigSpace_translate hf (-x))
  refine ⟨z, ?_, fun t ht => ?_⟩
  · rintro rfl
    have := hpos 0 ⟨le_rfl, le_max_right _ _⟩
    have h := hz x
    simp only [add_neg_cancel, homTrigPoly_zero] at h
    linarith
  · rw [← hz]
    exact hpos _ ⟨by linarith [ht.1], by linarith [ht.2, le_max_left (y - x) 0]⟩

end Existence

/-! ### Successive roots -/

theorem continuous_homTrigPoly {d : ℕ} (z : EuclideanSpace ℝ (Fin (2 * d))) :
    Continuous (homTrigPoly z) := by
  have e : homTrigPoly z = fun t => ∑ i, z i * trigMomentCurve d t i :=
    funext (homTrigPoly_eq_sum z)
  rw [e]
  refine continuous_finsetSum _ fun i _ => continuous_const.mul ?_
  obtain ⟨j, -, -, h | h⟩ := trigMomentCurve_apply i <;> rw [h] <;> fun_prop

theorem homTrigPoly_neg {d : ℕ} (z : EuclideanSpace ℝ (Fin (2 * d))) (t : ℝ) :
    homTrigPoly (-z) t = -homTrigPoly z t := by
  simp [homTrigPoly, inner_neg_left]

/-- A continuous function without zeros on `(x, y)` that is positive at `c ∈ (x, y)` is positive
on `[c, c + L]` if `c + L < y`. -/
theorem pos_on_Icc_of_ne_zero_on_Ioo {g : ℝ → ℝ} (hg : Continuous g) {x y c L : ℝ}
    (hgap : ∀ t ∈ Ioo x y, g t ≠ 0) (hc : x < c) (hcL : c + L < y) (hpos : 0 < g c) :
    ∀ t ∈ Icc c (c + L), 0 < g t := by
  rintro t ⟨h₁, h₂⟩
  by_contra hneg
  push Not at hneg
  obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc' h₁ hg.continuousOn ⟨hneg, hpos.le⟩
  exact hgap s ⟨by linarith [hs.1], by linarith [hs.2]⟩ hs0

/-- **Successive roots** (Theorem 5.12 of arXiv:1410.4336): if a homogeneous trigonometric
polynomial of degree `d` has no zero on `(x, y)`, then `y - x ≤ d/(d+1)`. In particular two
successive roots are at most `d/(d+1)` apart. -/
theorem sub_le_of_ne_zero_on_Ioo {d : ℕ} (z : EuclideanSpace ℝ (Fin (2 * d))) {x y : ℝ}
    (hgap : ∀ t ∈ Ioo x y, homTrigPoly z t ≠ 0) : y - x ≤ d / (d + 1) := by
  by_contra hlt
  push Not at hlt
  have hL : (0 : ℝ) ≤ d / (d + 1) := by positivity
  set c := x + (y - x - d / (d + 1)) / 2 with hcdef
  have hc : x < c := by rw [hcdef]; linarith
  have hcL : c + d / (d + 1) < y := by rw [hcdef]; linarith
  have hc0 : homTrigPoly z c ≠ 0 := hgap c ⟨hc, by linarith⟩
  obtain ⟨w, hw, hwpos⟩ : ∃ w : EuclideanSpace ℝ (Fin (2 * d)),
      (∀ t ∈ Ioo x y, homTrigPoly w t ≠ 0) ∧ 0 < homTrigPoly w c := by
    rcases hc0.lt_or_gt with h | h
    · refine ⟨-z, fun t ht => ?_, ?_⟩
      · rw [homTrigPoly_neg]
        exact neg_ne_zero.2 (hgap t ht)
      · rw [homTrigPoly_neg]
        linarith
    · exact ⟨z, hgap, h⟩
  have hpos := pos_on_Icc_of_ne_zero_on_Ioo (continuous_homTrigPoly w) hw hc hcL hwpos
  obtain ⟨z', hz'⟩ := mem_homTrigSpace_iff.1 (homTrigSpace_translate (homTrigPoly_mem w) c)
  refine not_forall_pos_homTrigPoly z' fun t ht => ?_
  rw [← hz']
  exact hpos (t + c) ⟨by linarith [ht.1], by linarith [ht.2]⟩

end TopComb.Circle

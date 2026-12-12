module

public import TopComb.Circle.Separation
public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.Analysis.Complex.Trigonometric

@[expose] public section

/-!
# The symmetric trigonometric moment curve

`TopComb.Circle.symTrigMoment k t` is the symmetric trigonometric moment curve
`SM_{2k}(t) = (cos t, sin t, cos 3t, sin 3t, …, cos (2k−1)t, sin (2k−1)t)` in `ℝ^{2k}`, with
`t ∈ ℝ` an angle of the circle `ℝ/2πℤ`. Lemma 2.1 of arXiv:2106.14677 (H. Adams, J. Bush,
F. Frick), which is Theorem 5 of arXiv:1907.06276 (H. Adams, J. Bush, F. Frick): if the angles
`X` are at pairwise geodesic distance less than `2πk/(2k+1)` on the circle, the convex hull of
`SM_{2k}(X)` does not contain the origin
(`TopComb.Circle.zero_notMem_convexHull_symTrigMoment`).

The proof uses a different argument from that of arXiv:1907.06276 (a trigonometric Vandermonde
determinant). For a finite subset of `X`, `TopComb.Circle.circle_clique_separation` gives an odd
number, at most `2k − 1`, of linear forms on `ℝ²` whose product is positive on the corresponding
points `(cos t, sin t)`. A product of `r` linear forms in `(cos t, sin t)` is a trigonometric
polynomial whose frequencies are at most `r` and have the parity of `r` (`TopComb.Circle.trigGen`,
`TopComb.Circle.prod_mem_span_trigGen`, by the product-to-sum formulas); for odd `r ≤ 2k − 1` it is
therefore a linear functional of `SM_{2k}(t)`, which is positive on the finite subset and so
separates its moment points from the origin.

`TopComb.Circle.smOnCircle k` is the same curve as a continuous odd map on the unit circle
`Rips.S 1`, through the real and imaginary parts of the odd powers of `x₀ + i x₁`
(`smOnCircle_neg`, `smOnCircle_circlePoint`).
-/

noncomputable section
open Real Set Submodule

namespace TopComb.Circle

open TopComb.Rips (circlePoint)

/-- The symmetric trigonometric moment curve `SM_{2k}` of arXiv:2106.14677, Section 2.1:
coordinate `2j` is `cos ((2j+1) t)` and coordinate `2j+1` is `sin ((2j+1) t)`. -/
def symTrigMoment (k : ℕ) (t : ℝ) : EuclideanSpace ℝ (Fin (2 * k)) :=
  WithLp.toLp 2 fun i =>
    if i.val % 2 = 0 then cos ((2 * (i.val / 2) + 1 : ℕ) * t)
    else sin ((2 * (i.val / 2) + 1 : ℕ) * t)

/-- `SM_{2k}` is odd for the antipodal action `t ↦ t + π` of the circle. -/
theorem symTrigMoment_add_pi (k : ℕ) (t : ℝ) :
    symTrigMoment k (t + π) = -symTrigMoment k t := by
  ext i
  have h : ((2 * (i.val / 2) + 1 : ℕ) : ℝ) * (t + π) =
      ((2 * (i.val / 2) + 1 : ℕ) : ℝ) * t + (i.val / 2 : ℕ) * (2 * π) + π := by
    push_cast
    ring
  simp only [symTrigMoment, PiLp.neg_apply, h, cos_add_pi, sin_add_pi, cos_add_nat_mul_two_pi,
    sin_add_nat_mul_two_pi]
  split_ifs <;> rfl

/-- The functions `cos (m t)` and `sin (m t)` with `|m| ≤ r` and `m ≡ r (mod 2)`. -/
def trigGen (r : ℕ) : Set (ℝ → ℝ) :=
  {f | ∃ m : ℤ, |m| ≤ r ∧ Even (m + r) ∧
    (f = (fun t => cos (m * t)) ∨ f = (fun t => sin (m * t)))}

theorem cos_mem_span_trigGen {r : ℕ} {m : ℤ} (h₁ : |m| ≤ r) (h₂ : Even (m + r)) :
    (fun t : ℝ => cos (m * t)) ∈ span ℝ (trigGen r) :=
  subset_span ⟨m, h₁, h₂, Or.inl rfl⟩

theorem sin_mem_span_trigGen {r : ℕ} {m : ℤ} (h₁ : |m| ≤ r) (h₂ : Even (m + r)) :
    (fun t : ℝ => sin (m * t)) ∈ span ℝ (trigGen r) :=
  subset_span ⟨m, h₁, h₂, Or.inr rfl⟩

/-- Generators of degree `r` are generators of degree `r + 2`. -/
theorem trigGen_subset_add_two (r : ℕ) : trigGen r ⊆ trigGen (r + 2) := by
  rintro f ⟨m, h₁, h₂, h₃⟩
  refine ⟨m, by push_cast; linarith, ?_, h₃⟩
  have : m + ((r + 2 : ℕ) : ℤ) = (m + r) + 2 := by push_cast; ring
  rw [this]
  exact h₂.add even_two

theorem span_trigGen_mono (r j : ℕ) : span ℝ (trigGen r) ≤ span ℝ (trigGen (r + 2 * j)) := by
  induction j with
  | zero => simp
  | succ j ih =>
    refine ih.trans (span_mono ?_)
    rw [show r + 2 * (j + 1) = r + 2 * j + 2 by ring]
    exact trigGen_subset_add_two _

private theorem shift_mem {r : ℕ} {m : ℤ} (h₁ : |m| ≤ r) (h₂ : Even (m + r)) (e : ℤ)
    (he : e = 1 ∨ e = -1) : |m + e| ≤ ((r + 1 : ℕ) : ℤ) ∧ Even (m + e + ((r + 1 : ℕ) : ℤ)) := by
  constructor
  · rcases he with rfl | rfl <;> push_cast <;>
      exact (abs_add_le _ _).trans (by simp; linarith)
  · rcases he with rfl | rfl
    · have : m + 1 + ((r + 1 : ℕ) : ℤ) = (m + r) + 2 := by push_cast; ring
      rw [this]; exact h₂.add even_two
    · have : m + -1 + ((r + 1 : ℕ) : ℤ) = m + r := by push_cast; ring
      rw [this]; exact h₂

/-- Multiplying by `cos t` raises the degree by one (product-to-sum). -/
theorem mul_cos_mem_span_trigGen {r : ℕ} {f : ℝ → ℝ} (hf : f ∈ span ℝ (trigGen r)) :
    f * cos ∈ span ℝ (trigGen (r + 1)) := by
  suffices h : span ℝ (trigGen r) ≤ (span ℝ (trigGen (r + 1))).comap (LinearMap.mulRight ℝ cos)
    from h hf
  rw [span_le]
  rintro g ⟨m, h₁, h₂, rfl | rfl⟩ <;> simp only [SetLike.mem_coe, mem_comap,
    LinearMap.mulRight_apply]
  all_goals
    obtain ⟨a₁, a₂⟩ := shift_mem h₁ h₂ 1 (Or.inl rfl)
    obtain ⟨b₁, b₂⟩ := shift_mem h₁ h₂ (-1) (Or.inr rfl)
  · have e : (fun t : ℝ => cos (m * t)) * cos =
        (1 / 2 : ℝ) • (fun t => cos (((m + 1 : ℤ) : ℝ) * t))
        + (1 / 2 : ℝ) • (fun t => cos (((m + -1 : ℤ) : ℝ) * t)) := by
      funext t
      simp only [Pi.mul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_add,
        Int.cast_one, Int.cast_neg, add_mul, one_mul, neg_mul, cos_add, cos_neg, sin_neg]
      ring
    rw [e]
    exact add_mem (smul_mem _ _ (cos_mem_span_trigGen a₁ a₂))
      (smul_mem _ _ (cos_mem_span_trigGen b₁ b₂))
  · have e : (fun t : ℝ => sin (m * t)) * cos =
        (1 / 2 : ℝ) • (fun t => sin (((m + 1 : ℤ) : ℝ) * t))
        + (1 / 2 : ℝ) • (fun t => sin (((m + -1 : ℤ) : ℝ) * t)) := by
      funext t
      simp only [Pi.mul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_add,
        Int.cast_one, Int.cast_neg, add_mul, one_mul, neg_mul, sin_add, cos_neg, sin_neg]
      ring
    rw [e]
    exact add_mem (smul_mem _ _ (sin_mem_span_trigGen a₁ a₂))
      (smul_mem _ _ (sin_mem_span_trigGen b₁ b₂))

/-- Multiplying by `sin t` raises the degree by one (product-to-sum). -/
theorem mul_sin_mem_span_trigGen {r : ℕ} {f : ℝ → ℝ} (hf : f ∈ span ℝ (trigGen r)) :
    f * sin ∈ span ℝ (trigGen (r + 1)) := by
  suffices h : span ℝ (trigGen r) ≤ (span ℝ (trigGen (r + 1))).comap (LinearMap.mulRight ℝ sin)
    from h hf
  rw [span_le]
  rintro g ⟨m, h₁, h₂, rfl | rfl⟩ <;> simp only [SetLike.mem_coe, mem_comap,
    LinearMap.mulRight_apply]
  all_goals
    obtain ⟨a₁, a₂⟩ := shift_mem h₁ h₂ 1 (Or.inl rfl)
    obtain ⟨b₁, b₂⟩ := shift_mem h₁ h₂ (-1) (Or.inr rfl)
  · have e : (fun t : ℝ => cos (m * t)) * sin =
        (1 / 2 : ℝ) • (fun t => sin (((m + 1 : ℤ) : ℝ) * t))
        + (-1 / 2 : ℝ) • (fun t => sin (((m + -1 : ℤ) : ℝ) * t)) := by
      funext t
      simp only [Pi.mul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_add,
        Int.cast_one, Int.cast_neg, add_mul, one_mul, neg_mul, sin_add, cos_neg, sin_neg]
      ring
    rw [e]
    exact add_mem (smul_mem _ _ (sin_mem_span_trigGen a₁ a₂))
      (smul_mem _ _ (sin_mem_span_trigGen b₁ b₂))
  · have e : (fun t : ℝ => sin (m * t)) * sin =
        (-1 / 2 : ℝ) • (fun t => cos (((m + 1 : ℤ) : ℝ) * t))
        + (1 / 2 : ℝ) • (fun t => cos (((m + -1 : ℤ) : ℝ) * t)) := by
      funext t
      simp only [Pi.mul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_add,
        Int.cast_one, Int.cast_neg, add_mul, one_mul, neg_mul, cos_add, cos_neg, sin_neg]
      ring
    rw [e]
    exact add_mem (smul_mem _ _ (cos_mem_span_trigGen a₁ a₂))
      (smul_mem _ _ (cos_mem_span_trigGen b₁ b₂))

theorem circlePoint_val_eq (t : ℝ) : (circlePoint t).val =
    cos t • EuclideanSpace.single 0 1 + sin t • EuclideanSpace.single 1 1 := by
  ext i
  fin_cases i <;> simp [circlePoint]

/-- A product of `r` linear forms, evaluated at `(cos t, sin t)`, is a trigonometric polynomial
with frequencies at most `r` of the parity of `r`. -/
theorem prod_mem_span_trigGen (L : List (EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ)) :
    (fun t => (L.map fun g => g (circlePoint t).val).prod) ∈ span ℝ (trigGen L.length) := by
  induction L with
  | nil =>
    refine subset_span ⟨0, by simp, by simp, Or.inl ?_⟩
    funext t
    simp
  | cons g L ih =>
    have e : (fun t => ((g :: L).map fun g => g (circlePoint t).val).prod) =
        g (EuclideanSpace.single 0 1) • ((fun t => (L.map fun g => g (circlePoint t).val).prod)
          * cos) + g (EuclideanSpace.single 1 1) •
          ((fun t => (L.map fun g => g (circlePoint t).val).prod) * sin) := by
      funext t
      simp only [List.map_cons, List.prod_cons, circlePoint_val_eq, map_add, map_smul,
        smul_eq_mul, Pi.add_apply, Pi.smul_apply, Pi.mul_apply]
      ring
    rw [e, List.length_cons]
    exact add_mem (smul_mem _ _ (mul_cos_mem_span_trigGen ih))
      (smul_mem _ _ (mul_sin_mem_span_trigGen ih))

/-- The odd generators of degree `2k − 1` are coordinates of `SM_{2k}` up to sign. -/
theorem span_trigGen_le_symTrigMoment {k : ℕ} (hk : 0 < k) :
    span ℝ (trigGen (2 * k - 1)) ≤
      span ℝ (range fun i : Fin (2 * k) => fun t => symTrigMoment k t i) := by
  rw [span_le]
  rintro g ⟨m, h₁, h₂, hg⟩
  -- `|m| = 2j + 1` with `j < k`
  have hodd : Odd m := by
    have : Even (m + ((2 * k - 1 : ℕ) : ℤ)) := h₂
    have hc : ((2 * k - 1 : ℕ) : ℤ) = 2 * (k - 1 : ℕ) + 1 := by omega
    rw [hc] at this
    by_contra hne
    rw [Int.not_odd_iff_even] at hne
    have := (Int.even_add.mp this).mp hne
    exact Int.not_even_iff_odd.mpr (odd_two_mul_add_one _) this
  obtain ⟨j, hj⟩ : ∃ j : ℕ, |m| = 2 * j + 1 := by
    obtain ⟨q, hq⟩ := hodd.natAbs
    exact ⟨q, by rw [Int.abs_eq_natAbs, hq]; push_cast; ring⟩
  have hjk : j < k := by
    have : (2 * j + 1 : ℤ) ≤ ((2 * k - 1 : ℕ) : ℤ) := hj ▸ h₁
    omega
  let ic : Fin (2 * k) := ⟨2 * j, by omega⟩
  let is : Fin (2 * k) := ⟨2 * j + 1, by omega⟩
  have hc : (fun t => symTrigMoment k t ic) = fun t => cos ((2 * j + 1 : ℕ) * t) := by
    funext t
    simp [symTrigMoment, ic, Nat.mul_mod_right]
  have hs : (fun t => symTrigMoment k t is) = fun t => sin ((2 * j + 1 : ℕ) * t) := by
    funext t
    have h1 : (2 * j + 1) % 2 = 1 := by omega
    have h2 : (2 * j + 1) / 2 = j := by omega
    simp [symTrigMoment, is, h1, h2]
  have hmc : (fun t : ℝ => cos (m * t)) = fun t => cos ((2 * j + 1 : ℕ) * t) := by
    funext t
    rcases abs_choice m with h | h
    · rw [← h, hj]; push_cast; ring_nf
    · have : (m : ℝ) = -((2 * j + 1 : ℕ) : ℝ) := by
        have := congrArg (fun z : ℤ => (z : ℝ)) (h.symm.trans hj); push_cast at this ⊢; linarith
      rw [this, neg_mul, cos_neg]
  have hms : (fun t : ℝ => sin (m * t)) = (if 0 ≤ m then (1 : ℝ) else -1) •
      fun t => sin ((2 * j + 1 : ℕ) * t) := by
    funext t
    rcases le_or_gt 0 m with h | h
    · have : (m : ℝ) = ((2 * j + 1 : ℕ) : ℝ) := by
        have := congrArg (fun z : ℤ => (z : ℝ)) ((abs_of_nonneg h).symm.trans hj)
        push_cast at this ⊢; linarith
      simp [h, this]
    · have : (m : ℝ) = -((2 * j + 1 : ℕ) : ℝ) := by
        have := congrArg (fun z : ℤ => (z : ℝ)) ((abs_of_neg h).symm.trans hj)
        push_cast at this ⊢; linarith
      rw [this, neg_mul, sin_neg]
      simp [not_le.mpr h]
  rcases hg with rfl | rfl
  · rw [SetLike.mem_coe, hmc, ← hc]
    exact subset_span ⟨ic, rfl⟩
  · rw [SetLike.mem_coe, hms, ← hs]
    exact smul_mem _ _ (subset_span ⟨is, rfl⟩)

/-- A product of an odd number `r ≤ 2k − 1` of linear forms, evaluated at `(cos t, sin t)`, is a
linear functional of `SM_{2k}(t)`. -/
theorem exists_functional_symTrigMoment {k : ℕ} (L : List (EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ))
    (hodd : Odd L.length) (hlen : L.length ≤ 2 * k - 1) :
    ∃ g : EuclideanSpace ℝ (Fin (2 * k)) →ₗ[ℝ] ℝ,
      ∀ t, g (symTrigMoment k t) = (L.map fun f => f (circlePoint t).val).prod := by
  obtain ⟨q, hq⟩ := hodd
  have hj : L.length + 2 * ((2 * k - 1 - L.length) / 2) = 2 * k - 1 := by omega
  have hmem := span_trigGen_le_symTrigMoment (k := k) (by omega)
    (hj ▸ span_trigGen_mono L.length ((2 * k - 1 - L.length) / 2) (prod_mem_span_trigGen L))
  obtain ⟨c, hc⟩ := (mem_span_range_iff_exists_fun ℝ).mp hmem
  refine ⟨∑ i, c i • (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin (2 * k)) →L[ℝ] ℝ).toLinearMap,
    fun t => ?_⟩
  have := congrFun hc t
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
  simp [← this]

/-- Lemma 2.1 of arXiv:2106.14677, Theorem 5 of arXiv:1907.06276 (H. Adams, J. Bush, F. Frick):
if the angles `X` are at pairwise geodesic distance less than `2πk/(2k+1)` on the circle, the
convex hull of `SM_{2k}(X)` does not contain the origin. -/
theorem zero_notMem_convexHull_symTrigMoment {k : ℕ} {X : Set ℝ}
    (hX : ∀ s ∈ X, ∀ t ∈ X, Rips.θ (circlePoint s) (circlePoint t) < 2 * π * k / (2 * k + 1)) :
    (0 : EuclideanSpace ℝ (Fin (2 * k))) ∉ convexHull ℝ (symTrigMoment k '' X) := by
  classical
  intro h
  obtain ⟨ι, _, z, w, hz, -, hw, hsum, hzero⟩ := eq_pos_convex_span_of_mem_convexHull h
  choose t ht hzt using fun i => hz (mem_range_self i)
  have hne : Nonempty ι := by
    by_contra he
    rw [not_nonempty_iff] at he
    simp at hsum
  obtain ⟨i₀⟩ := hne
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have := hX _ (ht i₀) _ (ht i₀)
    simp at this
  let C : Finset (Rips.S 1) := Finset.univ.image fun i => circlePoint (t i)
  obtain ⟨L, hodd, hlen, hpos⟩ := circle_clique_separation k hk C
    ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ i₀)⟩ (by
      intro x hx y hy
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hy
      exact hX _ (ht i) _ (ht j))
  obtain ⟨g, hg⟩ := exists_functional_symTrigMoment (k := k) L hodd hlen
  have hval : g (∑ i, w i • z i) = ∑ i, w i * (L.map fun f => f (circlePoint (t i)).val).prod := by
    simp [map_sum, ← hzt, hg]
  rw [hzero, map_zero] at hval
  have : 0 < ∑ i, w i * (L.map fun f => f (circlePoint (t i)).val).prod :=
    Finset.sum_pos (fun i _ => mul_pos (hw i)
      (hpos _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))) ⟨i₀, Finset.mem_univ _⟩
  linarith

/-- The symmetric trigonometric moment curve as a continuous map on the unit circle: with
`z = x₀ + i x₁`, coordinate `2j` is `Re z^{2j+1}` and coordinate `2j+1` is `Im z^{2j+1}`. -/
def smOnCircle (k : ℕ) : C(Rips.S 1, Fin (2 * k) → ℝ) :=
  ⟨fun x i => if i.val % 2 = 0
      then (((x.val 0 : ℂ) + (x.val 1 : ℂ) * Complex.I) ^ (2 * (i.val / 2) + 1)).re
      else (((x.val 0 : ℂ) + (x.val 1 : ℂ) * Complex.I) ^ (2 * (i.val / 2) + 1)).im, by
    refine continuous_pi fun i => ?_
    split_ifs <;> fun_prop⟩

theorem smOnCircle_neg (k : ℕ) (x : Rips.S 1) : smOnCircle k (-x) = -smOnCircle k x := by
  funext i
  have hodd : Odd (2 * (i.val / 2) + 1) := odd_two_mul_add_one _
  have h : ((((-x : Rips.S 1).val 0 : ℝ) : ℂ) + ((-x : Rips.S 1).val 1 : ℂ) * Complex.I) =
      -(((x.val 0 : ℂ) + (x.val 1 : ℂ) * Complex.I)) := by
    simp only [coe_neg_sphere, PiLp.neg_apply, Complex.ofReal_neg]
    ring
  simp only [smOnCircle, ContinuousMap.coe_mk, Pi.neg_apply, h, hodd.neg_pow]
  split_ifs <;> simp

theorem smOnCircle_circlePoint (k : ℕ) (t : ℝ) :
    smOnCircle k (circlePoint t) = WithLp.ofLp (symTrigMoment k t) := by
  funext i
  have h : (((circlePoint t).val 0 : ℂ) + ((circlePoint t).val 1 : ℂ) * Complex.I) =
      Complex.cos t + Complex.sin t * Complex.I := by
    simp [circlePoint, Complex.ofReal_cos, Complex.ofReal_sin]
  simp only [smOnCircle, ContinuousMap.coe_mk, h, Complex.cos_add_sin_mul_I_pow, symTrigMoment]
  split_ifs
  · rw [show ((2 * (i.val / 2) + 1 : ℕ) : ℂ) * (t : ℂ) = (((2 * (i.val / 2) + 1 : ℕ) * t : ℝ) : ℂ)
      by push_cast; ring]
    simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.cos_ofReal_re,
      Complex.sin_ofReal_im, Complex.sin_ofReal_re]
    ring
  · rw [show ((2 * (i.val / 2) + 1 : ℕ) : ℂ) * (t : ℂ) = (((2 * (i.val / 2) + 1 : ℕ) * t : ℝ) : ℂ)
      by push_cast; ring]
    simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.cos_ofReal_im,
      Complex.sin_ofReal_re, Complex.sin_ofReal_im]
    ring

end TopComb.Circle

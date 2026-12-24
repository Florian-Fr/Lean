module

public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Hadamard's lemma in one variable with parameters, and even functions

For a smooth `u : ℝ × E → F` (`F` a Banach space) the function
`v(x, y) = ∫₀¹ ∂u/∂x (s x, y) ds` is smooth and `u(x, y) = u(0, y) + x v(x, y)`
(`TopComb.Whitney.hadamardQuot`). If `h` is even in `x`, applying this twice gives
`h(x, y) = h(0, y) + x² h₂(x, y)` with `h₂` smooth and even (`TopComb.Whitney.evenQuot`), and by
iteration `h(x, y) = ∑_{k < N} x^{2k} cₖ(y) + x^{2N} h_N(x, y)` with smooth `cₖ` and `h_N`
(`TopComb.Whitney.even_taylor`). These are the Taylor expansions of an even function used in the
proof of Theorem VI.5.1 of G. E. Bredon, *Introduction to Compact Transformation Groups*.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Function Finset
open scoped ContDiff

namespace TopComb.Whitney

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The partial derivative `∂u/∂x` of `u : ℝ × E → F`. -/
def partialX (u : ℝ × E → F) (p : ℝ × E) : F := fderiv ℝ u p (1, 0)

theorem contDiff_partialX {u : ℝ × E → F} (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (partialX u) :=
  (hu.fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const

/-- The Hadamard quotient `v(x, y) = ∫₀¹ ∂u/∂x (s x, y) ds`. -/
def hadamardQuot (u : ℝ × E → F) (p : ℝ × E) : F :=
  ∫ s in (0 : ℝ)..1, partialX u (s * p.1, p.2)

theorem contDiff_hadamardQuot {u : ℝ × E → F} (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (hadamardQuot u) := by
  have h : ContDiff ℝ ∞ fun q : (ℝ × E) × ℝ => partialX u (q.2 * q.1.1, q.1.2) :=
    (contDiff_partialX hu).comp ((contDiff_snd.mul (contDiff_fst.comp contDiff_fst)).prodMk
      (contDiff_snd.comp contDiff_fst))
  exact h.parametric_intervalIntegral (n := ⊤)

variable [CompleteSpace F]

/-- **Hadamard's lemma in `x` with parameter `y`.** -/
theorem hadamardQuot_spec {u : ℝ × E → F} (hu : ContDiff ℝ ∞ u) (p : ℝ × E) :
    u p = u (0, p.2) + p.1 • hadamardQuot u p := by
  obtain ⟨x, y⟩ := p
  have hd : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ => u (s * x, y))
      (x • partialX u (s * x, y)) s := by
    intro s _
    have h1 : HasDerivAt (fun s : ℝ => ((s * x, y) : ℝ × E)) ((x, 0) : ℝ × E) s := by
      simpa using ((hasDerivAt_id s).mul_const x).prodMk (hasDerivAt_const s y)
    have h2 := ((hu.differentiable (by simp)) (s * x, y)).hasFDerivAt.comp_hasDerivAt s h1
    have h3 : (fderiv ℝ u (s * x, y)) ((x, 0) : ℝ × E) = x • partialX u (s * x, y) := by
      rw [partialX, ← ContinuousLinearMap.map_smul]; simp
    rw [← h3]; exact h2
  have hint : IntervalIntegrable (fun s : ℝ => x • partialX u (s * x, y)) MeasureTheory.volume
      0 1 :=
    (continuous_const.smul ((contDiff_partialX hu).continuous.comp
      ((continuous_id.mul continuous_const).prodMk continuous_const))).intervalIntegrable _ _
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint
  rw [intervalIntegral.integral_smul] at this
  simp only [one_mul, zero_mul] at this
  simp only [hadamardQuot]
  rw [this]
  abel

/-- `u` is even in the first variable. -/
def IsEvenX (u : ℝ × E → F) : Prop := ∀ x y, u (-x, y) = u (x, y)

omit [CompleteSpace F] in
/-- **The `x`-derivative of an even function vanishes on `x = 0`.** -/
theorem partialX_eq_zero_of_even {u : ℝ × E → F} (hu : ContDiff ℝ ∞ u) (he : IsEvenX u)
    (y : E) : partialX u (0, y) = 0 := by
  have h1 : HasDerivAt (fun s : ℝ => ((s, y) : ℝ × E)) ((1, 0) : ℝ × E) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) y)
  have hD := ((hu.differentiable (by simp)) (0, y)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1
  have hneg : HasDerivAt (fun s : ℝ => u (s, y)) (-partialX u (0, y)) 0 := by
    have h1' : HasDerivAt (fun s : ℝ => ((-s, y) : ℝ × E)) ((-1, 0) : ℝ × E) 0 := by
      simpa using (hasDerivAt_neg (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) y)
    have h2 := ((hu.differentiable (by simp)) (0, y)).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
      h1' (by simp)
    convert h2 using 1
    · funext s; simp [he s y]
    · simp only [partialX]
      rw [show ((-1, 0) : ℝ × E) = (-1 : ℝ) • ((1, 0) : ℝ × E) by simp,
        ContinuousLinearMap.map_smul]
      simp
  have := hD.unique hneg
  simp only [partialX] at this ⊢
  have h2 : (2 : ℝ) • (fderiv ℝ u (0, y)) (1, 0) = 0 := by
    rw [two_smul]; nth_rw 1 [this]; simp
  exact (smul_eq_zero.1 h2).resolve_left two_ne_zero

/-- The even quotient `h₂` with `h(x, y) = h(0, y) + x² h₂(x, y)`. -/
def evenQuot (u : ℝ × E → F) : ℝ × E → F := hadamardQuot (hadamardQuot u)

omit [CompleteSpace F] in
theorem contDiff_evenQuot {u : ℝ × E → F} (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (evenQuot u) :=
  contDiff_hadamardQuot (contDiff_hadamardQuot hu)

theorem evenQuot_spec {u : ℝ × E → F} (hu : ContDiff ℝ ∞ u) (he : IsEvenX u) (p : ℝ × E) :
    u p = u (0, p.2) + p.1 ^ 2 • evenQuot u p := by
  have hv := contDiff_hadamardQuot hu
  have h0 : hadamardQuot u (0, p.2) = 0 := by
    simp [hadamardQuot, partialX_eq_zero_of_even hu he]
  rw [hadamardQuot_spec hu p, hadamardQuot_spec hv p, h0, zero_add, smul_smul, sq, evenQuot]

theorem evenQuot_even {u : ℝ × E → F} (hu : ContDiff ℝ ∞ u) (he : IsEvenX u) :
    IsEvenX (evenQuot u) := by
  intro x y
  by_cases hx : x = 0
  · subst hx; simp
  · have h1 := evenQuot_spec hu he (-x, y)
    have h2 := evenQuot_spec hu he (x, y)
    simp only [neg_sq] at h1 h2
    rw [he] at h1
    have h3 : x ^ 2 • evenQuot u (-x, y) = x ^ 2 • evenQuot u (x, y) :=
      add_left_cancel (h1.symm.trans h2)
    exact smul_right_injective F (pow_ne_zero 2 hx) h3

/-- The successive even quotients `h₀ = h`, `hₖ₊₁ = (hₖ)₂`. -/
def evenSeq (u : ℝ × E → F) : ℕ → ℝ × E → F
  | 0 => u
  | k + 1 => evenQuot (evenSeq u k)

theorem evenSeq_props {u : ℝ × E → F} (hu : ContDiff ℝ ∞ u) (he : IsEvenX u) (k : ℕ) :
    ContDiff ℝ ∞ (evenSeq u k) ∧ IsEvenX (evenSeq u k) := by
  induction k with
  | zero => exact ⟨hu, he⟩
  | succ k ih => exact ⟨contDiff_evenQuot ih.1, evenQuot_even ih.1 ih.2⟩

/-- **Taylor expansion of an even function.** For smooth `h` even in `x`,
`h(x, y) = ∑_{k < N} x^{2k} hₖ(0, y) + x^{2N} h_N(x, y)`. -/
theorem even_taylor {u : ℝ × E → F} (hu : ContDiff ℝ ∞ u) (he : IsEvenX u) (N : ℕ)
    (p : ℝ × E) :
    u p = ∑ k ∈ range N, (p.1 ^ 2) ^ k • evenSeq u k (0, p.2) +
      (p.1 ^ 2) ^ N • evenSeq u N p := by
  induction N with
  | zero => simp [evenSeq]
  | succ N ih =>
    obtain ⟨h1, h2⟩ := evenSeq_props hu he N
    rw [ih, evenQuot_spec h1 h2 p, Finset.sum_range_succ, smul_add, smul_smul, ← pow_succ,
      add_assoc]
    rfl

end TopComb.Whitney

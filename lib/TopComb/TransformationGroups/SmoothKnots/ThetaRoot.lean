module

public import TopComb.TransformationGroups.SmoothKnots.GramTheta

/-!
# A smooth root of the orbit map of `ℂⁿ`

The orbit map `θ : ℂⁿ → ℝ₊ × ℂ` has no smooth section near the points `(0, w)`, but the map
`(δ, w) ↦ (δ², w)` lifts: there is a map `ζ`, smooth on the complement of the ray
`{(δ, 0) | δ ≤ 0}`, with `θ(ζ(δ, w)) = (δ², w)`. It is the square root of the Gram matrix with
square root `δ` of the determinant.

* `TopComb.thetaRoot`, `TopComb.gramTheta_thetaRoot`, `TopComb.contDiffOn_thetaRoot`.
-/

@[expose] public section

noncomputable section

open Set Function Matrix Topology Complex

open scoped ContDiff ComplexConjugate InnerProductSpace

namespace TopComb

variable {n : ℕ}

/-- The number `√(δ² + |w|²) + δ`. -/
def thetaRootNum (p : ℝ × ℂ) : ℝ := √(p.1 ^ 2 + normSq p.2) + p.1

/-- The complement of the ray `{(δ, 0) | δ ≤ 0}`. -/
def slitSet : Set (ℝ × ℂ) := {p | 0 < p.1 ∨ p.2 ≠ 0}

theorem isOpen_slitSet : IsOpen slitSet :=
  (isOpen_lt continuous_const continuous_fst).union (isOpen_ne.preimage continuous_snd)

theorem sq_add_normSq_pos {p : ℝ × ℂ} (hp : p ∈ slitSet) : 0 < p.1 ^ 2 + normSq p.2 := by
  rcases hp with hp | hp
  · have := normSq_nonneg p.2
    positivity
  · have := normSq_pos.2 hp
    positivity

theorem thetaRootNum_pos {p : ℝ × ℂ} (hp : p ∈ slitSet) : 0 < thetaRootNum p := by
  rcases hp with hp | hp
  · exact add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) hp
  · have h1 : √(p.1 ^ 2) < √(p.1 ^ 2 + normSq p.2) :=
      Real.sqrt_lt_sqrt (sq_nonneg _) (lt_add_of_pos_right _ (normSq_pos.2 hp))
    rw [Real.sqrt_sq_eq_abs] at h1
    have := neg_abs_le p.1
    rw [thetaRootNum]
    linarith

theorem contDiffOn_thetaRootNum : ContDiffOn ℝ ∞ thetaRootNum slitSet := by
  refine ContDiffOn.add (ContDiffOn.sqrt ?_ fun p hp ↦ (sq_add_normSq_pos hp).ne')
    contDiff_fst.contDiffOn
  exact ((contDiff_fst.pow 2).add (contDiff_normSq.comp contDiff_snd)).contDiffOn

/-- **The root of the orbit map.** The pair `(e₀, e₁)` composed with `z ↦ a z + b z̄`,
`a = √(√(δ² + |w|²) + δ)/2` and `b = w/(4a)`. -/
def thetaRoot (hn : 2 ≤ n) (p : ℝ × ℂ) : FramePair n :=
  frameRight (√(thetaRootNum p) / 2 : ℝ) ((2 * √(thetaRootNum p))⁻¹ • p.2) (basePair hn)

/-- **`θ(ζ(δ, w)) = (δ², w)`.** -/
theorem gramTheta_thetaRoot (hn : 2 ≤ n) {p : ℝ × ℂ} (hp : p ∈ slitSet) :
    gramTheta (thetaRoot hn p) = (p.1 ^ 2, p.2) := by
  have h0 := thetaRootNum_pos hp
  set A := √(thetaRootNum p) with hA
  have hA0 : 0 < A := Real.sqrt_pos.2 h0
  have hA2 : A ^ 2 = thetaRootNum p := Real.sq_sqrt h0.le
  have hr := Real.sq_sqrt (sq_add_normSq_pos hp).le
  set r := √(p.1 ^ 2 + normSq p.2) with hrdef
  have hAr : A ^ 2 = r + p.1 := hA2
  have h1 : pairGram (thetaRoot hn p) = (r, p.2) := by
    rw [thetaRoot, ← hA, pairGram_frameRight, pairGram_basePair]
    refine Prod.ext ?_ ?_
    · simp only [map_zero, zero_mul, Complex.zero_re, mul_zero, add_zero, normSq_ofReal,
        Complex.real_smul, normSq_mul]
      field_simp
      linear_combination (A ^ 2 + p.1 - r) * hAr - hr
    · simp only [map_zero, zero_mul, add_zero, Complex.conj_ofReal, Complex.real_smul]
      push_cast
      have : (A : ℂ) ≠ 0 := by exact_mod_cast hA0.ne'
      field_simp
  rw [gramTheta, h1]
  exact Prod.ext (by rw [hr, add_sub_cancel_right]) rfl

theorem contDiffOn_thetaRoot (hn : 2 ≤ n) :
    ContDiffOn ℝ ∞ (thetaRoot hn : ℝ × ℂ → FramePair n) slitSet := by
  have h1 : ContDiffOn ℝ ∞ (fun p ↦ √(thetaRootNum p)) slitSet :=
    contDiffOn_thetaRootNum.sqrt fun p hp ↦ (thetaRootNum_pos hp).ne'
  have h2 : ContDiffOn ℝ ∞ (fun p ↦ (2 * √(thetaRootNum p))⁻¹ • p.2) slitSet :=
    ((contDiffOn_const.mul h1).inv fun p hp ↦
      mul_ne_zero two_ne_zero (Real.sqrt_pos.2 (thetaRootNum_pos hp)).ne').smul
      contDiff_snd.contDiffOn
  have h3 : ContDiffOn ℝ ∞ (fun p ↦ ((√(thetaRootNum p) / 2 : ℝ) : ℂ)) slitSet :=
    ofRealCLM.contDiff.comp_contDiffOn (h1.div_const 2)
  have hre : ∀ {f : ℝ × ℂ → ℂ}, ContDiffOn ℝ ∞ f slitSet →
      ContDiffOn ℝ ∞ (fun p ↦ (f p).re) slitSet := fun h ↦ reCLM.contDiff.comp_contDiffOn h
  have him : ∀ {f : ℝ × ℂ → ℂ}, ContDiffOn ℝ ∞ f slitSet →
      ContDiffOn ℝ ∞ (fun p ↦ (f p).im) slitSet := fun h ↦ imCLM.contDiff.comp_contDiffOn h
  unfold thetaRoot frameRight
  exact ((((hre h3).add (hre h2)).smul contDiffOn_const).add
    (((him h3).add (him h2)).smul contDiffOn_const)).prodMk
      ((((him h2).sub (him h3)).smul contDiffOn_const).add
        (((hre h3).sub (hre h2)).smul contDiffOn_const))

end TopComb

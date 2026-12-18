module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Normed.Operator.Bilinear

@[expose] public section

/-!
# A cubic lift in general position

Whitney's generic projections need an embedding whose secants and tangent spaces are in general
position: for distinct points `a`, `b`, the secant `a - b` and the tangent vectors at `a` and at
`b` are linearly independent, and the secants of three distinct points are independent. An
arbitrary embedding need not have this property (its image may contain a segment). Composing with
the cubic map

  `veronese z = (z, ‖z‖², ‖z‖² z, z ⊗ z)`

(`z ⊗ z` the rank-one operator `y ↦ ⟪z, y⟫ z`) restores it: a linear relation among these vectors
gives, paired with suitable linear functionals, a relation among the values and derivatives of
the polynomials `⟪z - a, f⟫ ‖z - b‖²` and `⟪z - a, e⟫ ⟪z - c, e'⟫`, which vanish to high order
where needed.

* `veronese`, `contDiff_veronese`, `fderiv_veronese_apply`.
* `veronese_injective`, `fderiv_veronese_injective`.
* `veronese_secant_tangent_indep`: `α (V a - V b) + DV_a t + DV_b s = 0` forces `α = 0`, `t = 0`,
  `s = 0` when `a ≠ b`.
* `veronese_secant_indep`: for pairwise distinct `a`, `b`, `c`,
  `α (V a - V b) + β (V a - V c) = 0` forces `α = β = 0`.
-/

noncomputable section

open Set Function
open scoped RealInnerProductSpace ContDiff

namespace TopComb.StrongWhitney

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- The rank-one operator `x ⊗ y : v ↦ ⟪x, v⟫ y`, as a continuous bilinear map. -/
def rankOne : W →L[ℝ] W →L[ℝ] (W →L[ℝ] W) :=
  (ContinuousLinearMap.smulRightL ℝ W W).comp (innerSL ℝ)

@[simp] theorem rankOne_apply (x y v : W) : rankOne x y v = ⟪x, v⟫ • y := by
  simp [rankOne]

/-- The cubic lift `z ↦ (z, ‖z‖², ‖z‖² z, z ⊗ z)`. -/
def veronese (z : W) : W × ℝ × W × (W →L[ℝ] W) :=
  (z, ‖z‖ ^ 2, ‖z‖ ^ 2 • z, rankOne z z)

theorem contDiff_veronese : ContDiff ℝ ∞ (veronese (W := W)) :=
  contDiff_id.prodMk ((contDiff_norm_sq ℝ).prodMk (((contDiff_norm_sq ℝ).smul contDiff_id).prodMk
    (show ContDiff ℝ ∞ fun x : W => rankOne x x from
      (rankOne (W := W)).contDiff.clm_apply contDiff_id)))

theorem hasFDerivAt_veronese (z : W) :
    HasFDerivAt (veronese (W := W))
      ((ContinuousLinearMap.id ℝ W).prod ((2 • innerSL ℝ z).prod
        ((‖z‖ ^ 2 • ContinuousLinearMap.id ℝ W + (2 • innerSL ℝ z).smulRight z).prod
          ((rankOne z).comp (ContinuousLinearMap.id ℝ W) + rankOne.flip z)))) z := by
  have hn := (hasStrictFDerivAt_norm_sq z).hasFDerivAt
  exact (hasFDerivAt_id z).prodMk (hn.prodMk ((hn.smul (hasFDerivAt_id z)).prodMk
    (rankOne.hasFDerivAt.clm_apply (hasFDerivAt_id z))))

theorem fderiv_veronese_apply (z t : W) :
    fderiv ℝ veronese z t =
      (t, 2 * ⟪z, t⟫, (2 * ⟪z, t⟫) • z + ‖z‖ ^ 2 • t, rankOne z t + rankOne t z) := by
  rw [(hasFDerivAt_veronese z).fderiv]
  ext <;> simp [nsmul_eq_mul, add_comm]

theorem veronese_injective : Injective (veronese (W := W)) := fun _ _ h => congrArg Prod.fst h

theorem fderiv_veronese_injective (z : W) : Injective (fderiv ℝ (veronese (W := W)) z) := by
  intro t s h
  have := congrArg Prod.fst h
  simpa [fderiv_veronese_apply] using this

/-- The tangent vector at `a` vanishes in a relation `α (V a - V b) + DV_a t + DV_b s = 0`. -/
private theorem secant_tangent_left {a b t s : W} {α : ℝ} (hab : a ≠ b)
    (h : α • (veronese a - veronese b) + fderiv ℝ veronese a t + fderiv ℝ veronese b s = 0) :
    t = 0 := by
  simp only [fderiv_veronese_apply, veronese, Prod.ext_iff, Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, Prod.fst_zero,
    Prod.snd_zero, smul_eq_mul] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hnorm : ‖a - b‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 (sub_ne_zero.2 hab))
  refine ext_inner_left ℝ fun f => ?_
  have E1f := congrArg (fun v => ⟪v, f⟫) h1
  have E1b := congrArg (fun v => ⟪v, b⟫) h1
  have E3f := congrArg (fun v => ⟪v, f⟫) h3
  have E4 := congrArg (fun L : W →L[ℝ] W => ⟪L b, f⟫) h4
  simp only [inner_add_left, inner_sub_left, inner_smul_left, inner_zero_left,
    _root_.add_apply, _root_.sub_apply, _root_.smul_apply,
    _root_.zero_apply, rankOne_apply, RCLike.conj_to_real] at E1f E1b E3f E4
  rw [norm_sub_sq_real] at hnorm
  rw [inner_zero_right, real_inner_comm]
  simp only [real_inner_self_eq_norm_sq] at E1b E4
  rw [real_inner_comm s b] at h2 E3f
  have key : ⟪t, f⟫ * (‖a‖ ^ 2 - 2 * ⟪a, b⟫ + ‖b‖ ^ 2) = 0 := by
    linear_combination E3f - 2 * E4 + ‖b‖ ^ 2 * E1f - ⟪a, f⟫ * h2 + 2 * ⟪a, f⟫ * E1b
  exact (mul_eq_zero.1 key).resolve_right hnorm

/-- **Secants and tangents of the cubic lift are independent.** For `a ≠ b`, a relation
`α (V a - V b) + DV_a t + DV_b s = 0` has `α = 0`, `t = 0` and `s = 0`. -/
theorem veronese_secant_tangent_indep {a b t s : W} {α : ℝ} (hab : a ≠ b)
    (h : α • (veronese a - veronese b) + fderiv ℝ veronese a t + fderiv ℝ veronese b s = 0) :
    α = 0 ∧ t = 0 ∧ s = 0 := by
  have ht := secant_tangent_left hab h
  have hs : s = 0 := by
    refine secant_tangent_left (α := -α) (t := s) (s := t) hab.symm ?_
    rw [← h]
    simp only [neg_smul, smul_sub]
    abel
  subst ht hs
  simp only [map_zero, add_zero] at h
  rcases smul_eq_zero.1 h with h | h
  · exact ⟨h, rfl, rfl⟩
  · exact absurd (veronese_injective (sub_eq_zero.1 h)) hab

/-- **Secants of three distinct points of the cubic lift are independent.** -/
theorem veronese_secant_indep {a b c : W} {α β : ℝ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h : α • (veronese a - veronese b) + β • (veronese a - veronese c) = 0) :
    α = 0 ∧ β = 0 := by
  have hα : α = 0 := by
    simp only [veronese, Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, Prod.fst_zero, Prod.snd_zero,
      smul_eq_mul] at h
    obtain ⟨h1, -, -, h4⟩ := h
    set e := b - a
    set e' := b - c
    have E1e := congrArg (fun v => ⟪v, e⟫) h1
    have E1e' := congrArg (fun v => ⟪v, e'⟫) h1
    have E4 := congrArg (fun L : W →L[ℝ] W => ⟪L e', e⟫) h4
    simp only [inner_add_left, inner_sub_left, inner_smul_left, inner_zero_left,
      _root_.add_apply, _root_.sub_apply,
      _root_.smul_apply, _root_.zero_apply, rankOne_apply,
      RCLike.conj_to_real] at E1e E1e' E4
    have key : α * (⟪b - a, e⟫ * ⟪b - c, e'⟫) = 0 := by
      simp only [inner_sub_left]
      linear_combination -E4 + ⟪c, e'⟫ * E1e + ⟪a, e⟫ * E1e'
    have hpos : ⟪b - a, e⟫ * ⟪b - c, e'⟫ ≠ 0 := by
      simp only [e, e', real_inner_self_eq_norm_sq]
      exact mul_ne_zero (pow_ne_zero 2 (norm_ne_zero_iff.2 (sub_ne_zero.2 hab.symm)))
        (pow_ne_zero 2 (norm_ne_zero_iff.2 (sub_ne_zero.2 hbc)))
    exact (mul_eq_zero.1 key).resolve_right hpos
  subst hα
  simp only [zero_smul, zero_add] at h
  rcases smul_eq_zero.1 h with h | h
  · exact ⟨rfl, h⟩
  · exact absurd (veronese_injective (sub_eq_zero.1 h)) hac

end TopComb.StrongWhitney

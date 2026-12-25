module

public import TopComb.TransformationGroups.FixedPointRepresentationsFamilies
public import TopComb.CircleBoundaryIndex.SphereFamilies
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Operator.Completeness
public import Mathlib.Analysis.Normed.Module.HahnBanach

@[expose] public section

/-!
# Families of automorphisms as maps to a topological group

* `TopComb.IsContinuousFamily.units`: a continuous family of automorphisms of a finite dimensional
  space `Z` as a map to the group of units of the algebra `Z →L[ℝ] Z`;
* `TopComb.unitsFamily`: the converse;
* `TopComb.partialReflection`: the reflections of `E × V` in the vectors `(v, s f₀)`,
  `(v, s) ∈ (E × ℝ) ∖ 0`.
-/

noncomputable section

open Set Function Module

open scoped RealInnerProductSpace

namespace TopComb

section Units

variable {X Z : Type} [TopologicalSpace X] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [FiniteDimensional ℝ Z]

/-- **A continuous family of automorphisms** as a map to the group of units. -/
def IsContinuousFamily.units {L : X → Z ≃ₗ[ℝ] Z} (h : IsContinuousFamily L) :
    C(X, (Z →L[ℝ] Z)ˣ) where
  toFun x := ContinuousLinearEquiv.toUnit (L x).toContinuousLinearEquiv
  continuous_toFun := by
    refine Units.continuous_iff.2 ⟨?_, ?_⟩
    · exact continuous_clm_apply.2 fun z ↦ h.continuous.comp (continuous_id.prodMk continuous_const)
    · exact continuous_clm_apply.2 fun z ↦
        h.symm.continuous.comp (continuous_id.prodMk continuous_const)

theorem IsContinuousFamily.units_apply {L : X → Z ≃ₗ[ℝ] Z} (h : IsContinuousFamily L) (x : X)
    (z : Z) : (h.units x : Z →L[ℝ] Z) z = L x z := rfl

omit [FiniteDimensional ℝ Z] in
/-- The family of automorphisms given by a map to the group of units. -/
def unitsFamily (f : C(X, (Z →L[ℝ] Z)ˣ)) (x : X) : Z ≃ₗ[ℝ] Z :=
  (ContinuousLinearEquiv.ofUnit (f x)).toLinearEquiv

omit [FiniteDimensional ℝ Z] in
theorem unitsFamily_apply (f : C(X, (Z →L[ℝ] Z)ˣ)) (x : X) (z : Z) :
    unitsFamily f x z = (f x : Z →L[ℝ] Z) z := rfl

omit [FiniteDimensional ℝ Z] in
theorem isContinuousFamily_unitsFamily (f : C(X, (Z →L[ℝ] Z)ˣ)) :
    IsContinuousFamily (unitsFamily f) :=
  ((Units.continuous_val.comp f.continuous).comp continuous_fst).clm_apply continuous_snd

end Units

/-- The composition of endomorphisms of a normed space is continuous. -/
theorem continuousMul_endomorphisms (Z : Type) [NormedAddCommGroup Z] [NormedSpace ℝ Z] :
    ContinuousMul (Z →L[ℝ] Z) := inferInstance

/-- The composition of endomorphisms of a product is continuous. -/
instance continuousMul_endomorphisms_prod {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] : ContinuousMul ((E × V) →L[ℝ] (E × V)) :=
  continuousMul_endomorphisms (E × V)

section Reflections

variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup V]
  [NormedSpace ℝ V] {l : V →ₗ[ℝ] ℝ} {f₀ : V}

omit [InnerProductSpace ℝ E] in
theorem norm_sq_add_sq_pos_of_ne (w : {w : E × ℝ // w ≠ 0}) : 0 < ‖w.1.1‖ ^ 2 + w.1.2 ^ 2 := by
  by_contra h
  have h1 := sq_nonneg ‖w.1.1‖
  have h2 := sq_nonneg w.1.2
  have h3 : ‖w.1.1‖ ^ 2 = 0 := by linarith
  have h4 : w.1.2 ^ 2 = 0 := by linarith
  exact w.2 (Prod.ext (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h3))
    (pow_eq_zero_iff two_ne_zero |>.1 h4))

/-- The coefficient of the reflection. -/
def reflectionCoeff (l : V →ₗ[ℝ] ℝ) (w : {w : E × ℝ // w ≠ 0}) (x : E × V) : ℝ :=
  2 * (⟪w.1.1, x.1⟫ + w.1.2 * l x.2) / (‖w.1.1‖ ^ 2 + w.1.2 ^ 2)

/-- The linear map `x ↦ x - c(x) (v, s f₀)` for `w = (v, s)`. -/
def reflectionMap (l : V →ₗ[ℝ] ℝ) (f₀ : V) (w : {w : E × ℝ // w ≠ 0}) : E × V →ₗ[ℝ] E × V where
  toFun x := x - reflectionCoeff l w x • (w.1.1, w.1.2 • f₀)
  map_add' x y := by
    have h : reflectionCoeff l w (x + y) = reflectionCoeff l w x + reflectionCoeff l w y := by
      simp only [reflectionCoeff, Prod.fst_add, Prod.snd_add, inner_add_right, map_add]
      ring
    rw [h, add_smul]
    abel
  map_smul' c x := by
    have h : reflectionCoeff l w (c • x) = c * reflectionCoeff l w x := by
      simp only [reflectionCoeff, Prod.smul_fst, Prod.smul_snd, inner_smul_right, map_smul,
        smul_eq_mul]
      ring
    rw [h, mul_smul, ← smul_sub]
    rfl

theorem involutive_reflectionMap (hl : l f₀ = 1) (w : {w : E × ℝ // w ≠ 0}) :
    Involutive (reflectionMap l f₀ w) := by
  intro x
  have h := (norm_sq_add_sq_pos_of_ne w).ne'
  have h1 : reflectionCoeff l w (x - reflectionCoeff l w x • (w.1.1, w.1.2 • f₀)) =
      -reflectionCoeff l w x := by
    conv_lhs => rw [reflectionCoeff]
    simp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, inner_sub_right,
      inner_smul_right, map_sub, map_smul, hl, smul_eq_mul, real_inner_self_eq_norm_sq]
    have h2 : reflectionCoeff l w x * (‖w.1.1‖ ^ 2 + w.1.2 ^ 2) =
        2 * (⟪w.1.1, x.1⟫ + w.1.2 * l x.2) := div_mul_cancel₀ _ h
    rw [div_eq_iff h]
    linear_combination -h2
  change x - reflectionCoeff l w x • (w.1.1, w.1.2 • f₀) - reflectionCoeff l w
    (x - reflectionCoeff l w x • (w.1.1, w.1.2 • f₀)) • (w.1.1, w.1.2 • f₀) = x
  rw [h1, neg_smul]
  abel

/-- **The reflection** of `E × V` in the vector `(v, s f₀)`, `w = (v, s) ≠ 0`, where `l(f₀) = 1`,
with respect to the form `⟨u, u'⟩ + l(a) l(a')`. -/
def partialReflection (hl : l f₀ = 1) (w : {w : E × ℝ // w ≠ 0}) : (E × V) ≃ₗ[ℝ] (E × V) :=
  .ofInvolutive (reflectionMap l f₀ w) (involutive_reflectionMap hl w)

theorem partialReflection_apply (hl : l f₀ = 1) (w : {w : E × ℝ // w ≠ 0}) (x : E × V) :
    partialReflection hl w x = x - reflectionCoeff l w x • (w.1.1, w.1.2 • f₀) := rfl

/-- The reflections in the vectors of `E`. -/
theorem partialReflection_left (hl : l f₀ = 1) {v : E} (hv : ‖v‖ = 1)
    (hw : ((v, 0) : E × ℝ) ≠ 0) (x : E × V) :
    partialReflection hl ⟨(v, 0), hw⟩ x = (x.1 - (2 * ⟪v, x.1⟫) • v, x.2) := by
  rw [partialReflection_apply]
  have h : reflectionCoeff l ⟨(v, 0), hw⟩ x = 2 * ⟪v, x.1⟫ := by
    simp [reflectionCoeff, hv]
  rw [h]
  ext <;> simp

theorem isContinuousFamily_partialReflection [FiniteDimensional ℝ V] (hl : l f₀ = 1) :
    IsContinuousFamily (partialReflection (E := E) hl) := by
  have h1 : Continuous l := l.continuous_of_finiteDimensional
  have h2 : Continuous fun p : {w : E × ℝ // w ≠ 0} × (E × V) ↦ reflectionCoeff l p.1 p.2 := by
    refine Continuous.div (by fun_prop) (by fun_prop) fun p ↦ (norm_sq_add_sq_pos_of_ne p.1).ne'
  exact continuous_snd.sub (h2.smul (by fun_prop))

end Reflections

end TopComb

module

public import TopComb.Cohomology.Singular
public import TauCeti.AlgebraicTopology.Cohomology.Sphere.Basic
public import TauCeti.AlgebraicTopology.Cohomology.Relative
public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.Algebra.Field.ZMod

/-! # A relative diagonal class for the sphere

Over F₂, the sum of the two pullbacks of the generator of the top cohomology of S²
vanishes on the complement of the diagonal. Indeed, on the complement the second
projection is homotopic to the antipodal map of the first projection, by normalized
straight-line segments. Exactness gives a relative cohomology class supported on the diagonal.
-/

@[expose] public section
noncomputable section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Set TauCeti Topology
open scoped unitInterval
open TopComb.Postnikov (H pull pull_comp pull_id pull_homotopic)

namespace TopComb.TopologicalPach

/-- The field with two elements, as the coefficient ring. -/
abbrev F₂ := ZMod 2
/-- The coefficient module of the cohomology classes: the field with two elements. -/
abbrev K₂ := ModuleCat.of F₂ F₂
/-- The two-sphere. -/
abbrev Sphere2 := TopCat.sphere.{0} 2

/-- The complement of the diagonal in a square. -/
def offDiag (M : TopCat.{0}) : Set (M ⊗ M : TopCat.{0}) := { z | z.1 ≠ z.2 }

theorem isOpen_offDiag (M : TopCat.{0}) [T2Space M] : IsOpen (offDiag M) :=
  isOpen_ne_fun continuous_fst continuous_snd

/-- The square of a space relative to the complement of its diagonal. -/
abbrev DiagonalPair (M : TopCat.{0}) := TopPair.ofSubset (offDiag M)

/-- The nonzero top cohomology class of the two-sphere over F₂. -/
def sphere2Class : H Sphere2 K₂ 2 :=
  (TauCeti.singularCohomologyTopCatSphereEquiv F₂ K₂ 1).symm 1

theorem sphere2Class_ne_zero : sphere2Class ≠ 0 := by
  simp [sphere2Class]

/-- A point of the two-sphere as a unit vector. -/
def sphere2Vec (x : Sphere2) : EuclideanSpace ℝ (Fin 3) := x.down.1
theorem sphere2Vec_inj : Function.Injective sphere2Vec := fun _ _ h => ULift.ext (Subtype.ext h)
theorem sphere2Vec_norm (x : Sphere2) : ‖sphere2Vec x‖ = 1 := mem_sphere_zero_iff_norm.1 x.down.2
theorem sphere2Vec_cont : Continuous sphere2Vec := continuous_subtype_val.comp continuous_uliftDown

/-- Antipodal reflection of the sphere. -/
def sphere2Neg : C(Sphere2,Sphere2) :=
  ⟨fun x => ⟨⟨-sphere2Vec x, mem_sphere_zero_iff_norm.2 (by rw [norm_neg, sphere2Vec_norm])⟩⟩,
    continuous_uliftUp.comp (sphere2Vec_cont.neg.subtype_mk _)⟩

theorem sphere2Neg_neg (x : Sphere2) : sphere2Vec (sphere2Neg x) = -sphere2Vec x := rfl
theorem sphere2Neg_invol : Function.Involutive sphere2Neg := fun x =>
  sphere2Vec_inj (by rw [sphere2Neg_neg, sphere2Neg_neg, neg_neg])

/-- Any homeomorphism of the sphere, including its antipodal reflection, fixes the unique
nonzero top class over F₂. -/
theorem pull_sphere2Neg_class : pull sphere2Neg K₂ 2 sphere2Class = sphere2Class := by
  have hnn : pull sphere2Neg K₂ 2 sphere2Class ≠ 0 := by
    intro hz
    have hc := pull_comp sphere2Neg sphere2Neg K₂ 2 sphere2Class
    rw [show sphere2Neg.comp sphere2Neg = ContinuousMap.id _ from ContinuousMap.ext sphere2Neg_invol,
      pull_id, hz, map_zero] at hc
    exact sphere2Class_ne_zero hc
  let e := TauCeti.singularCohomologyTopCatSphereEquiv F₂ K₂ 1
  apply e.injective
  have h₁ := e.map_ne_zero_iff.2 hnn
  have h₂ : e sphere2Class = 1 := e.apply_symm_apply _
  rw [h₂]
  exact (show ∀ a : F₂, a ≠ 0 → a = 1 by decide) _ h₁

/-- The product of two two-spheres. -/
abbrev Sphere2Square := (Sphere2 ⊗ Sphere2 : TopCat.{0})
/-- The pairs of distinct points of the two-sphere. -/
abbrev Sphere2OffDiag := offDiag Sphere2
/-- The first point of a pair of distinct points. -/
def offFirst : C(Sphere2OffDiag,Sphere2) := ⟨fun z => z.1.1, continuous_fst.comp continuous_subtype_val⟩
/-- The second point of a pair of distinct points. -/
def offSecond : C(Sphere2OffDiag,Sphere2) := ⟨fun z => z.1.2, continuous_snd.comp continuous_subtype_val⟩

/-- The segment from the second point to the antipode of the first point. -/
def sphere2Segment (w : unitInterval × Sphere2OffDiag) : EuclideanSpace ℝ (Fin 3) :=
  (1 - (w.1 : ℝ)) • sphere2Vec (w.2.1.2) - (w.1 : ℝ) • sphere2Vec (w.2.1.1)

theorem sphere2Segment_ne (w : unitInterval × Sphere2OffDiag) : sphere2Segment w ≠ 0 := by
  intro hz
  have hz' := sub_eq_zero.mp hz
  have hn := congrArg norm hz'
  rw [norm_smul, norm_smul, sphere2Vec_norm, sphere2Vec_norm, mul_one, mul_one, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr w.1.2.2), abs_of_nonneg w.1.2.1] at hn
  have ht : (w.1 : ℝ) = 1/2 := by linarith
  rw [ht, show (1 : ℝ) - 1/2 = 1/2 by norm_num] at hz'
  have hv : sphere2Vec w.2.1.2 = sphere2Vec w.2.1.1 :=
    (smul_right_injective _ (by norm_num : (1/2 : ℝ) ≠ 0)) hz'
  exact w.2.2 (sphere2Vec_inj hv).symm

theorem sphere2Segment_cont : Continuous sphere2Segment := by
  have ht : Continuous fun w : unitInterval × Sphere2OffDiag => (w.1 : ℝ) :=
    continuous_subtype_val.comp continuous_fst
  have h₁ : Continuous fun w : unitInterval × Sphere2OffDiag => sphere2Vec (offFirst w.2) :=
    sphere2Vec_cont.comp (offFirst.continuous.comp continuous_snd)
  have h₂ : Continuous fun w : unitInterval × Sphere2OffDiag => sphere2Vec (offSecond w.2) :=
    sphere2Vec_cont.comp (offSecond.continuous.comp continuous_snd)
  exact ((continuous_const.sub ht).smul h₂).sub (ht.smul h₁)

/-- The radial projection to the sphere of the segment `sphere2Segment`. -/
def normSphere2Segment (w : unitInterval × Sphere2OffDiag) : Sphere2 :=
  ⟨⟨‖sphere2Segment w‖⁻¹ • sphere2Segment w, mem_sphere_zero_iff_norm.2 (by
    rw [norm_smul,norm_inv,norm_norm,inv_mul_cancel₀]
    exact norm_ne_zero_iff.2 (sphere2Segment_ne w))⟩⟩

theorem normSphere2Segment_cont : Continuous normSphere2Segment :=
  continuous_uliftUp.comp (((sphere2Segment_cont.norm.inv₀
    fun w => norm_ne_zero_iff.2 (sphere2Segment_ne w)).smul sphere2Segment_cont).subtype_mk _)

/-- On the complement of the diagonal, the second projection is homotopic to the antipodal
reflection of the first one. -/
theorem offSecond_homotopic : offSecond.Homotopic (sphere2Neg.comp offFirst) := by
  refine ⟨{ toFun := normSphere2Segment
            continuous_toFun := normSphere2Segment_cont
            map_zero_left := ?_
            map_one_left := ?_ }⟩
  · intro z
    apply sphere2Vec_inj
    change ‖sphere2Segment (0,z)‖⁻¹ • sphere2Segment (0,z) = sphere2Vec z.1.2
    simp [sphere2Segment, sphere2Vec_norm]
  · intro z
    apply sphere2Vec_inj
    change ‖sphere2Segment (1,z)‖⁻¹ • sphere2Segment (1,z) = -sphere2Vec z.1.1
    simp [sphere2Segment, sphere2Vec_norm]

/-- The ambient diagonal class of the sphere is the sum of the two pullbacks of its generator. -/
def sphere2DiagonalAmbient : H Sphere2Square K₂ 2 :=
  TopCat.singularCohomologyMap (fst Sphere2 Sphere2) 2 sphere2Class +
  TopCat.singularCohomologyMap (snd Sphere2 Sphere2) 2 sphere2Class

set_option backward.isDefEq.respectTransparency false in
/-- The ambient class restricts to zero off the diagonal. -/
theorem sphere2DiagonalAmbient_restrict_zero :
    TopCat.singularCohomologyMap (R := K₂) (k := F₂) (M := K₂) (DiagonalPair Sphere2).map 2 sphere2DiagonalAmbient = 0 := by
  have he : pull offSecond K₂ 2 sphere2Class = pull offFirst K₂ 2 sphere2Class := by
    rw [pull_homotopic offSecond_homotopic, pull_comp, pull_sphere2Neg_class]
  let i : C(Sphere2OffDiag,Sphere2Square) := ⟨Subtype.val, continuous_subtype_val⟩
  change pull i K₂ 2 sphere2DiagonalAmbient = 0
  change pull i K₂ 2 (pull (fst Sphere2 Sphere2).hom K₂ 2 sphere2Class +
    pull (snd Sphere2 Sphere2).hom K₂ 2 sphere2Class) = 0
  rw [map_add, ← pull_comp, ← pull_comp]
  change pull offFirst K₂ 2 sphere2Class + pull offSecond K₂ 2 sphere2Class = 0
  rw [he, ← two_smul F₂]
  rw [show (2 : F₂) = 0 by decide, zero_smul]

/-- A diagonal-supported relative cohomology class, with the prescribed ordinary image. -/
theorem exists_sphere2DiagonalClass :
    ∃ u : (DiagonalPair Sphere2).singularCohomology K₂ F₂ K₂ 2,
      (DiagonalPair Sphere2).singularCohomologyπ K₂ F₂ K₂ 2 u = sphere2DiagonalAmbient :=
  (ShortComplex.moduleCat_exact_iff _).1
    ((DiagonalPair Sphere2).singularCohomology_exact_space K₂ F₂ K₂ 2)
    sphere2DiagonalAmbient sphere2DiagonalAmbient_restrict_zero

/-- A chosen diagonal class. -/
def sphere2DiagonalClass := exists_sphere2DiagonalClass.choose

@[simp] theorem sphere2DiagonalClass_image :
    (DiagonalPair Sphere2).singularCohomologyπ K₂ F₂ K₂ 2 sphere2DiagonalClass = sphere2DiagonalAmbient :=
  exists_sphere2DiagonalClass.choose_spec

end TopComb.TopologicalPach

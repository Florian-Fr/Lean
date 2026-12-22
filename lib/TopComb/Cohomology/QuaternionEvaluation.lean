module

public import TopComb.Cohomology.QuaternionSpecialization

/-!
# Evaluation on the central fixed space

When the residual action admits cohomology extensions of the fiber, the
Leray–Hirsch map identifies Borel classes with sums of products of base and
fiber classes. Evaluating the base factor gives the isomorphism after
specialization. This generalizes the Künneth argument in
`BorelSpecializationFixed` and does not assume a trivial residual action.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory TauCeti AlgebraicTopology
open scoped DirectSum TensorProduct

namespace TopComb.QuaternionAction.Specialization

open Volovikov.Periodicity (Fp)
open BorelCyclicDegrees (H TotalOrdinary inclOrdinary)

variable (G : Type) [Group G] {t : DegreeFour G} (η : Evaluation G t)
  {F : Type} [TopologicalSpace F] [MulAction G F]

/-- A degreewise extension of ordinary classes to Borel cohomology. -/
structure FiberLift (F : Type) [TopologicalSpace F] [MulAction G F] where
  lift : ∀ n, H 2 (TopCat.of F) n →ₗ[ZMod 2] H 2 (Base G F) n
  section_spec : ∀ n v, TopCat.singularCohomologyMap
    (R := Fp 2) (k := ZMod 2) (M := Fp 2) (TopCat.ofHom (borelFiberIncl G F)) n (lift n v) = v
  finite : ∀ n, Module.Finite (ZMod 2) (H 2 (TopCat.of F) n)

variable [ContinuousConstSMul G F] (l : FiberLift G F)

theorem bijective_lift (c : ℕ) : Function.Bijective (borelLerayHirschTensor G F (ZMod 2) l.lift c) :=
  bijective_borelLerayHirschTensor l.lift l.section_spec l.finite c

/-- A pure tensor in a given bidegree. -/
abbrev pureSummand {a b c : ℕ} (h : a + b = c) (x : Coh G a) (y : H 2 (TopCat.of F) b) :
    BorelTensorSource G F (ZMod 2) c :=
  DirectSum.lof (ZMod 2) _
    (fun uv : {uv : ℕ × ℕ // uv.1 + uv.2 = c} =>
      Coh G uv.1.1 ⊗[ZMod 2] H 2 (TopCat.of F) uv.1.2) ⟨(a, b), h⟩ (x ⊗ₜ y)

omit [ContinuousConstSMul G F] in
lemma lift_pure {a b c : ℕ} (h : a + b = c) (x : Coh G a) (y : H 2 (TopCat.of F) b) :
    borelLerayHirschTensor G F (ZMod 2) l.lift c (pureSummand G h x y) =
      action G F x b c h (l.lift b y) := by
  erw [borelLerayHirschTensor,pureSummand,DirectSum.toModule_lof,TensorProduct.lift.tmul]

/-- It suffices to compare linear maps on products of homogeneous classes from the two factors. -/
theorem lift_ext {N : Type} [AddCommGroup N] [Module (ZMod 2) N] {c : ℕ}
    {f g : H 2 (Base G F) c →ₗ[ZMod 2] N}
    (he : ∀ (a b : ℕ) (h : a + b = c) (x : Coh G a) (y : H 2 (TopCat.of F) b),
      f (action G F x b c h (l.lift b y)) =
        g (action G F x b c h (l.lift b y))) : f = g := by
  have h : f.comp (borelLerayHirschTensor G F (ZMod 2) l.lift c) =
      g.comp (borelLerayHirschTensor G F (ZMod 2) l.lift c) := by
    refine DirectSum.linearMap_ext _ fun ⟨⟨a, b⟩, h⟩ => TensorProduct.ext' fun x y => ?_
    change f (borelLerayHirschTensor G F (ZMod 2) l.lift c (pureSummand G h x y)) =
      g (borelLerayHirschTensor G F (ZMod 2) l.lift c (pureSummand G h x y))
    rw [lift_pure, he]
  apply LinearMap.ext
  intro z
  obtain ⟨w, rfl⟩ := (bijective_lift G l c).2 z
  exact LinearMap.congr_fun h w

variable (χ : ∀ a, Coh G a →ₗ[ZMod 2] ZMod 2)

/-- Apply a family of linear functionals to the first Leray–Hirsch factor. -/
def contract (c : ℕ) : H 2 (Base G F) c →ₗ[ZMod 2] TotalOrdinary 2 F :=
  (DirectSum.toModule (ZMod 2) _ _ fun uv : {uv : ℕ × ℕ // uv.1 + uv.2 = c} =>
    TensorProduct.lift ((LinearMap.lsmul (ZMod 2) (TotalOrdinary 2 F)).compl₁₂
      (χ uv.1.1) (inclOrdinary 2 F uv.1.2))).comp
        (LinearEquiv.ofBijective _ (bijective_lift G l c)).symm.toLinearMap

theorem contract_action {a b c : ℕ} (h : a + b = c) (x : Coh G a) (y : H 2 (TopCat.of F) b) :
    contract G l χ c (action G F x b c h (l.lift b y)) =
      χ a x • inclOrdinary 2 F b y := by
  erw [← lift_pure, contract, LinearMap.comp_apply]
  have h₁ := (LinearEquiv.ofBijective _ (bijective_lift G l c)).symm_apply_apply
    (pureSummand G h x y)
  erw [show (LinearEquiv.ofBijective _ (bijective_lift G l c)).symm.toLinearMap
    (borelLerayHirschTensor G F (ZMod 2) l.lift c (pureSummand G h x y)) = _ from h₁, pureSummand,
    DirectSum.toModule_lof, TensorProduct.lift.tmul]
  rfl

lemma contract_eta_action (a b c : ℕ) (h : a + b = c) (u : Coh G a) (z : H 2 (Base G F) b) :
    contract G l (η.value) c (action G F u b c h z) =
      η.value a u • contract G l (η.value) b z := by
  have h₁ : (contract G l (η.value) c).comp (action G F u b c h) =
      η.value a u • contract G l (η.value) b := by
    refine lift_ext G l fun i j hij x y => ?_
    subst b
    rw [LinearMap.comp_apply, ← LinearMap.comp_apply (action G F u _ _ h),
      ← action_mul G F rfl (by omega), contract_action, η.mul, LinearMap.smul_apply,
      contract_action, mul_smul]
  exact LinearMap.congr_fun h₁ z

/-- Evaluation on the first factor of the Leray–Hirsch decomposition, after specialization. -/
def evaluate : Specialized G η F →ₗ[ZMod 2] TotalOrdinary 2 F :=
  liftSpecialized G η F (contract G l (η.value)) (contract_eta_action G η l)

/-- The inverse on ordinary cohomology, induced by pullback from the second factor. -/
def fiberToSpecialized : TotalOrdinary 2 F →ₗ[ZMod 2] Specialized G η F :=
  DirectSum.toModule _ _ _ fun i => (specialize G η F i).comp (l.lift i)

lemma evaluate_apply {a b c : ℕ} (h : a + b = c) (x : Coh G a) (y : H 2 (TopCat.of F) b) :
    evaluate G η l (specialize G η F c (action G F x b c h (l.lift b y))) =
      η.value a x • inclOrdinary 2 F b y := by
  rw [evaluate, liftSpecialized_apply, contract_action]

omit [ContinuousConstSMul G F] in
lemma fiberToSpecialized_apply (i : ℕ) (x : H 2 (TopCat.of F) i) :
    fiberToSpecialized G η l (inclOrdinary 2 F i x) =
      specialize G η F i (l.lift i x) := by
  rw [fiberToSpecialized, inclOrdinary, DirectSum.toModule_lof, LinearMap.comp_apply]

/-- Evaluation and pullback from the fiber are mutually inverse. -/
theorem bijective_evaluate : Function.Bijective (evaluate G η l) := by
  have h₁ : (fiberToSpecialized G η l).comp (evaluate G η l) = LinearMap.id := by
    refine specialized_ext G η F fun i z => ?_
    have e : ((fiberToSpecialized G η l).comp (evaluate G η l)).comp
        (specialize G η F i) = specialize G η F i := by
      refine lift_ext G l fun a b h x y => ?_
      rw [LinearMap.comp_apply, LinearMap.comp_apply, evaluate_apply, map_smul,
        fiberToSpecialized_apply, specialize_action]
    exact LinearMap.congr_fun e z
  have h₂ : (evaluate G η l).comp (fiberToSpecialized G η l) = LinearMap.id := by
    refine DirectSum.linearMap_ext _ fun i => LinearMap.ext fun x => ?_
    change evaluate G η l (fiberToSpecialized G η l (inclOrdinary 2 F i x)) =
      inclOrdinary 2 F i x
    have h₀ : action G F (BG G).singularCohomologyZeroOne i i (zero_add i) = LinearMap.id := by
      exact action_one G F i
    have e := evaluate_apply G η l (zero_add i) (BG G).singularCohomologyZeroOne x
    rw [h₀, LinearMap.id_apply, η.unit, one_smul] at e
    rwa [fiberToSpecialized_apply]
  exact ⟨Function.LeftInverse.injective (g := fiberToSpecialized G η l)
      fun x => LinearMap.congr_fun h₁ x,
    Function.RightInverse.surjective (g := fiberToSpecialized G η l)
      fun y => LinearMap.congr_fun h₂ y⟩

/-- Restriction followed by evaluation of the base classes. -/
def fixedEquiv [Finite G] (X : Type) [TopologicalSpace X] [MulAction G X]
    [ContinuousConstSMul G X] [T2Space X] [ParacompactSpace X]
    {k : ℕ} (e : G ≃* QuaternionGroup (2^(k+1))) (hfin : Cech.Finitistic X)
    (htaut : IsBorelTaut (Fp 2) (fixedSpace e X))
    (L : FiberLift G (fixedSpace e X)) :
    Specialized G η X ≃ₗ[ZMod 2] TotalOrdinary 2 (fixedSpace e X) :=
  (LinearEquiv.ofBijective _ (bijective_restrictSpecialized G η X (fixedSpace e X)
    (localization e t (Fp 2) hfin htaut))).trans
      (LinearEquiv.ofBijective _ (bijective_evaluate G η L))

end TopComb.QuaternionAction.Specialization

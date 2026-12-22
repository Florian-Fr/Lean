module

public import TopComb.Cohomology.BorelGradedSpecialization

/-!
# Specializing a Leray–Hirsch decomposition

For any choice of cohomology extension of the fiber, specialize its lifts and then apply
restriction and evaluation on the fixed space. We prove that the resulting map is graded,
is natural for maps respecting the chosen lifts, and is an isomorphism under the hypotheses
of tom Dieck III.(4.20).
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory TauCeti AlgebraicTopology
open scoped DirectSum TensorProduct

namespace TopComb.BorelCyclicDegrees

open Volovikov.Periodicity (Cg Fp BG)
open CyclicCohomologyRing (Coh)

variable (p : ℕ) [Fact p.Prime] {t : Coh p 2} (ht : t ≠ 0) {s : Coh p 1} (hs : s ≠ 0)
  (X : Type) [TopologicalSpace X] [MulAction (Cg p) X]

/-- Linear lifts in each degree. The right inverse condition will be imposed separately. -/
abbrev LiftFamily := ∀ i, H p (TopCat.of X) i →ₗ[ZMod p] H p (Base p X) i

variable (l : LiftFamily p X)

/-- The Leray–Hirsch map associated to a choice of lifts. -/
def lerayMap (i : ℕ) : Volovikov.KSource (ZMod p) (BG p) (TopCat.of X) i →ₗ[ZMod p]
    H p (Base p X) i := borelLerayHirschTensor (Cg p) X (ZMod p) l i

lemma lerayMap_pureSummand {a b c : ℕ} (h : a + b = c) (x : Coh p a)
    (y : H p (TopCat.of X) b) :
    lerayMap p X l c (pureSummand p h x y) = action p X x b c h (l b y) := by
  unfold lerayMap borelLerayHirschTensor pureSummand
  erw [DirectSum.toModule_lof, TensorProduct.lift.tmul]

/-- Send an ordinary class to the specialization of its chosen lift. -/
def liftOrdinary : TotalOrdinary p X →ₗ[ZMod p] Specialized p ht hs X :=
  DirectSum.toModule _ _ _ fun i => (specialize p ht hs X i).comp (l i)

lemma liftOrdinary_apply (i : ℕ) (x : H p (TopCat.of X) i) :
    liftOrdinary p ht hs X l (inclOrdinary p X i x) = specialize p ht hs X i (l i x) := by
  rw [liftOrdinary, inclOrdinary, DirectSum.toModule_lof, LinearMap.comp_apply]

theorem liftOrdinary_graded (e : ZMod 2) :
    (specializedGrade p ht hs X e).comp (liftOrdinary p ht hs X l) =
      (liftOrdinary p ht hs X l).comp (ordinaryGrade p X e) := by
  refine DirectSum.linearMap_ext _ fun i => LinearMap.ext fun x => ?_
  change specializedGrade p ht hs X e (liftOrdinary p ht hs X l (inclOrdinary p X i x)) =
    liftOrdinary p ht hs X l (ordinaryGrade p X e (inclOrdinary p X i x))
  rw [liftOrdinary_apply, specializedGrade_apply, ordinaryGrade_apply, map_smul, liftOrdinary_apply]

variable (hl : ∀ i, Function.Bijective (lerayMap p X l i))

include hl in
lemma leray_ext {N : Type} [AddCommGroup N] [Module (ZMod p) N] {c : ℕ}
    {f g : H p (Base p X) c →ₗ[ZMod p] N}
    (he : ∀ (a b : ℕ) (h : a + b = c) (x : Coh p a) (y : H p (TopCat.of X) b),
      f (action p X x b c h (l b y)) = g (action p X x b c h (l b y))) : f = g := by
  have h : f.comp (lerayMap p X l c) = g.comp (lerayMap p X l c) := by
    refine DirectSum.linearMap_ext _ fun ⟨⟨a, b⟩, h⟩ => TensorProduct.ext' fun x y => ?_
    change f (lerayMap p X l c (pureSummand p h x y)) =
      g (lerayMap p X l c (pureSummand p h x y))
    rw [lerayMap_pureSummand, he]
  apply LinearMap.ext
  intro z
  obtain ⟨w, rfl⟩ := (hl c).2 z
  exact LinearMap.congr_fun h w

/-- Evaluate the coefficient of each lifted fiber class by `η`. -/
def evaluateLeray (c : ℕ) : H p (Base p X) c →ₗ[ZMod p] TotalOrdinary p X :=
  (DirectSum.toModule (ZMod p) _ _ fun uv : {uv : ℕ × ℕ // uv.1 + uv.2 = c} =>
    TensorProduct.lift ((LinearMap.lsmul (ZMod p) (TotalOrdinary p X)).compl₁₂
      (eta p ht hs uv.1.1) (inclOrdinary p X uv.1.2))).comp
        (LinearEquiv.ofBijective _ (hl c)).symm.toLinearMap

lemma evaluateLeray_apply {a b c : ℕ} (h : a + b = c) (x : Coh p a) (y : H p (TopCat.of X) b) :
    evaluateLeray p ht hs X l hl c (action p X x b c h (l b y)) =
      eta p ht hs a x • inclOrdinary p X b y := by
  rw [← lerayMap_pureSummand, evaluateLeray, LinearMap.comp_apply]
  have e := (LinearEquiv.ofBijective _ (hl c)).symm_apply_apply (pureSummand p h x y)
  rw [show (LinearEquiv.ofBijective _ (hl c)).symm.toLinearMap
    (lerayMap p X l c (pureSummand p h x y)) = _ from e, pureSummand, DirectSum.toModule_lof,
    TensorProduct.lift.tmul]
  rfl

lemma evaluateLeray_balanced (a b c : ℕ) (h : a + b = c) (x : Coh p a) (z : H p (Base p X) b) :
    evaluateLeray p ht hs X l hl c (action p X x b c h z) =
      eta p ht hs a x • evaluateLeray p ht hs X l hl b z := by
  have e : (evaluateLeray p ht hs X l hl c).comp (action p X x b c h) =
      eta p ht hs a x • evaluateLeray p ht hs X l hl b := by
    refine leray_ext p X l hl fun i j hij u y => ?_
    subst b
    rw [LinearMap.comp_apply, ← LinearMap.comp_apply (action p X x _ _ h),
      ← action_mul p X rfl (by omega), evaluateLeray_apply, eta_cup, LinearMap.smul_apply,
      evaluateLeray_apply, mul_smul]
  exact LinearMap.congr_fun e z

include hl in
/-- Specializing the Leray–Hirsch decomposition is inverse to specializing the lifts.
No cohomological dimension bound is needed. -/
theorem bijective_liftOrdinary : Function.Bijective (liftOrdinary p ht hs X l) := by
  let g := liftSpecialized p ht hs X (evaluateLeray p ht hs X l hl)
    (evaluateLeray_balanced p ht hs X l hl)
  have h₁ : g.comp (liftOrdinary p ht hs X l) = LinearMap.id := by
    refine DirectSum.linearMap_ext _ fun i => LinearMap.ext fun x => ?_
    change g (liftOrdinary p ht hs X l (inclOrdinary p X i x)) = inclOrdinary p X i x
    unfold g
    rw [liftOrdinary_apply, liftSpecialized_apply]
    have e := evaluateLeray_apply p ht hs X l hl (zero_add i) (BG p).singularCohomologyZeroOne x
    rw [action_one, LinearMap.id_apply] at e
    have hη : eta p ht hs 0 (BG p).singularCohomologyZeroOne = 1 :=
      by rw [show (BG p).singularCohomologyZeroOne (k := ZMod p) = CyclicCohomologyRing.one p from
        zeroOne_eq_one p, eta_one]
    rwa [hη, one_smul] at e
  have h₂ : (liftOrdinary p ht hs X l).comp g = LinearMap.id := by
    refine specialized_ext p ht hs X fun i x => ?_
    have e : ((liftOrdinary p ht hs X l).comp g).comp (specialize p ht hs X i) =
        specialize p ht hs X i := by
      refine leray_ext p X l hl fun a b h u y => ?_
      unfold g
      rw [LinearMap.comp_apply, LinearMap.comp_apply, liftSpecialized_apply, evaluateLeray_apply,
        map_smul, liftOrdinary_apply, specialize_action]
    exact LinearMap.congr_fun e x
  exact ⟨Function.LeftInverse.injective (g := g) fun x => LinearMap.congr_fun h₁ x,
    Function.RightInverse.surjective (g := g) fun y => LinearMap.congr_fun h₂ y⟩

local notation "FX" => (fixedSetSubMulAction (Cg p) X)

/-- The comparison from ordinary cohomology to fixed point cohomology determined by the
chosen lifts. -/
def compareFixed : TotalOrdinary p X →ₗ[ZMod p] TotalOrdinary p FX :=
  (toFixed p ht hs X).comp (liftOrdinary p ht hs X l)

theorem compareFixed_graded (e : ZMod 2) :
    (compareFixed p ht hs X l).comp (ordinaryGrade p X e) =
      (ordinaryGrade p FX e).comp (compareFixed p ht hs X l) := by
  rw [compareFixed, LinearMap.comp_assoc, ← liftOrdinary_graded, ← LinearMap.comp_assoc,
    toFixed_graded, LinearMap.comp_assoc]

section Natural

variable {Y : Type} [TopologicalSpace Y] [MulAction (Cg p) Y] (m : LiftFamily p Y)
  (f : EquivariantMap (Cg p) X Y)
  (hcomp : ∀ i x, borelPull p f i (m i x) = l i (ordinaryPull p f i x))

include hcomp

theorem liftOrdinary_natural :
    (specializedPull p ht hs f).comp (liftOrdinary p ht hs Y m) =
      (liftOrdinary p ht hs X l).comp (ordinaryTotalPull p f) := by
  refine DirectSum.linearMap_ext _ fun i => LinearMap.ext fun x => ?_
  change specializedPull p ht hs f (liftOrdinary p ht hs Y m (inclOrdinary p Y i x)) =
    liftOrdinary p ht hs X l (ordinaryTotalPull p f (inclOrdinary p Y i x))
  rw [liftOrdinary_apply, specializedPull_apply, hcomp, ordinaryTotalPull_apply, liftOrdinary_apply]

/-- Naturality of the comparison for equivariant maps respecting the cohomology extensions. -/
theorem compareFixed_natural :
    (compareFixed p ht hs X l).comp (ordinaryTotalPull p f) =
      (ordinaryTotalPull p (onFixed p f)).comp (compareFixed p ht hs Y m) := by
  rw [compareFixed, compareFixed, LinearMap.comp_assoc, ← liftOrdinary_natural p ht hs X l m f hcomp,
    ← LinearMap.comp_assoc, toFixed_natural, LinearMap.comp_assoc]

end Natural

variable [ContinuousConstSMul (Cg p) X] [T2Space X]
  (htaut : IsBorelTaut (Fp p) (fixedSetSubMulAction (Cg p) X))
  (hfin : IsFiniteSType (ZMod p) {a | BorelClass.Powers ⟨2, t⟩ a}
    (subMulActionCompl (fixedSetSubMulAction (Cg p) X)))
  (hfd : ∀ i, FiniteDimensional (ZMod p) (H p (TopCat.of X) i))
  (hsec : ∀ i x, fiberRestriction p X i (l i x) = x)

include htaut hfin hfd hsec in
/-- A cohomology extension of the fiber makes the comparison bijective. -/
theorem bijective_compareFixed : Function.Bijective (compareFixed p ht hs X l) := by
  have h₁ : Function.Bijective (toFixed p ht hs X) := (fixedEquiv p ht hs X htaut hfin).bijective
  have h₂ : ∀ i, Function.Bijective (lerayMap p X l i) :=
    bijective_borelLerayHirschTensor (G := Cg p) (X := X) (k := ZMod p) l hsec hfd
  exact h₁.comp (bijective_liftOrdinary p ht hs X l h₂)

/-- **The graded isomorphism of III.(4.20)** induced by the chosen lifts. -/
def compareFixedEquiv (e : ZMod 2) :
    LinearMap.range (ordinaryGrade p X e) ≃ₗ[ZMod p]
      LinearMap.range (ordinaryGrade p FX e) :=
  gradedEquiv (LinearEquiv.ofBijective _
    (bijective_compareFixed p ht hs X l htaut hfin hfd hsec)) _ _
      (compareFixed_graded p ht hs X l e)

include ht hs htaut hfin hfd in
/-- Under equality in (4.16)(i), an extension and its graded comparison exist. -/
theorem exists_graded_comparison {n : ℕ}
    (hX : ∀ i, n < i → Subsingleton (H p (TopCat.of X) i))
    (heq : bettiSum p FX n = bettiSum p X n) :
    ∃ l : LiftFamily p X, (∀ i x, fiberRestriction p X i (l i x) = x) ∧
      Function.Bijective (compareFixed p ht hs X l) ∧
      ∀ e, (compareFixed p ht hs X l).comp (ordinaryGrade p X e) =
        (ordinaryGrade p FX e).comp (compareFixed p ht hs X l) := by
  obtain ⟨l, h, _⟩ := free_of_betti_eq p X ht hX hfd htaut hfin heq
  exact ⟨l, h, bijective_compareFixed p ht hs X l htaut hfin hfd h,
    compareFixed_graded p ht hs X l⟩

end TopComb.BorelCyclicDegrees

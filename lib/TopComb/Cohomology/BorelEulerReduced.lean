module

public import TopComb.Cohomology.BorelGradedLerayHirsch

/-!
# Reduced ordinary and Borel cohomology of spheres

We use the quotient by constant classes in ordinary cohomology, and the quotient by classes
from `BG` in Borel cohomology. In particular the top reduced group of a cohomology zero-sphere
is one-dimensional. This is the quotient model for the connecting summand in the cohomology
of the cone pair, with the suspension shift suppressed. No fixed basepoint is chosen.

This file constructs functorial pullbacks and the map from reduced Borel to reduced ordinary
cohomology induced by fiber inclusion. These are used for the Euler class and degree formula
in tom Dieck, *Transformation Groups*, III.(4.24)–(4.29).
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory TauCeti AlgebraicTopology

namespace TopComb.BorelEuler

open BorelCyclicDegrees
open Volovikov.Periodicity (Cg Fp BG)
open CyclicCohomologyRing (Coh)

variable (p : ℕ) [Fact p.Prime] (X : Type) [TopologicalSpace X]

/-- Singular cohomology sphere of nonnegative dimension. These are the conditions of
`Volovikov.IsCohomologySphere` with coefficients in `𝔽_p`. -/
def IsSphere (n : ℕ) : Prop :=
  Module.finrank (ZMod p) (H p (TopCat.of X) 0) = (if n = 0 then 2 else 1) ∧
    (0 < n → Module.finrank (ZMod p) (H p (TopCat.of X) n) = 1) ∧
    ∀ j, 0 < j → j ≠ n → Subsingleton (H p (TopCat.of X) j)

/-- The constant-one cohomology class. -/
def unitClass : H p (TopCat.of X) 0 := (TopCat.of X).singularCohomologyZeroOne

/-- The space of constant classes, supported in degree zero. -/
def constants : (i : ℕ) → Submodule (ZMod p) (H p (TopCat.of X) i)
  | 0 => Submodule.span (ZMod p) {unitClass p X}
  | _ + 1 => ⊥

/-- Reduced ordinary cohomology. -/
abbrev Reduced (i : ℕ) := H p (TopCat.of X) i ⧸ constants p X i

/-- The quotient by constants. -/
abbrev reduce (i : ℕ) := (constants p X i).mkQ

section Sphere

variable {p X} {n : ℕ} (h : IsSphere p X n)

include h

lemma IsSphere.nonempty : Nonempty X := by
  by_contra! he
  have : Subsingleton (H p (TopCat.of X) 0) := ModuleCat.subsingleton_of_isZero
    (isZero_singularCohomology_of_isEmpty (Fp p) (ZMod p) (Fp p) (TopCat.of X) 0)
  have e := h.1
  rw [Module.finrank_zero_of_subsingleton] at e
  split at e <;> omega

lemma IsSphere.finite (i : ℕ) : FiniteDimensional (ZMod p) (H p (TopCat.of X) i) := by
  by_cases hi : i = 0
  · subst i
    exact Module.finite_of_finrank_pos (by rw [h.1]; split <;> omega)
  by_cases hni : i = n
  · subst i
    exact Module.finite_of_finrank_pos (by rw [h.2.1 (by omega)]; omega)
  have := h.2.2 i (by omega) hni
  infer_instance

lemma IsSphere.vanish : ∀ i, n < i → Subsingleton (H p (TopCat.of X) i) :=
  fun i hi => h.2.2 i (by omega) (by omega)

lemma IsSphere.betti : bettiSum p X n = 2 := by
  cases n with
  | zero => rw [bettiSum, Finset.sum_range_one, h.1, ite_eq_left rfl]
  | succ n =>
    rw [bettiSum, Finset.sum_range_succ, h.2.1 (by omega)]
    rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (by omega)), h.1, ite_eq_right (by omega)]
    · intro i hi hi'
      have := Finset.mem_range.mp hi
      have := h.2.2 i (by omega) (by omega)
      exact Module.finrank_zero_of_subsingleton

lemma IsSphere.rank_reduced : Module.finrank (ZMod p) (Reduced p X n) = 1 := by
  have := h.finite n
  have e := (constants p X n).finrank_quotient_add_finrank
  cases n with
  | zero =>
    have h1 : unitClass p X ≠ 0 := Volovikov.singularCohomologyZeroOne_ne_zero
      (F := ZMod p) (X := TopCat.of X) h.nonempty.some
    rw [h.1, ite_eq_left rfl, constants, finrank_span_singleton h1] at e
    exact Nat.add_right_cancel e
  | succ i =>
    rw [h.2.1 (by omega), constants, finrank_bot, add_zero] at e
    exact e

lemma IsSphere.exists_orientation : ∃ u : Reduced p X n, u ≠ 0 := by
  have := h.finite n
  have : Nontrivial (Reduced p X n) :=
    (Module.finrank_pos_iff (R := ZMod p)).mp (by rw [h.rank_reduced]; omega)
  exact exists_ne 0

/-- Coordinates relative to a chosen generator of the top reduced cohomology. -/
def IsSphere.orientation (h : IsSphere p X n) {u : Reduced p X n} (hu : u ≠ 0) :
    ZMod p ≃ₗ[ZMod p] Reduced p X n :=
  LinearEquiv.ofBijective (LinearMap.toSpanSingleton (ZMod p) _ u)
    ⟨smul_left_injective (ZMod p) hu, (finrank_eq_one_iff_of_ne_zero' u hu).mp h.rank_reduced⟩

end Sphere

variable [MulAction (Cg p) X] {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]
  [MulAction (Cg p) Y] [MulAction (Cg p) Z]

/-- Pullback from the base of the Borel construction. -/
def baseClass (i : ℕ) : Coh p i →ₗ[ZMod p] H p (Base p X) i :=
  (TopCat.singularCohomologyMap (R := Fp p) (k := ZMod p) (M := Fp p) (projB p X) i).hom

/-- The quotient of Borel cohomology by the image of the classifying space. -/
abbrev ReducedBorel (i : ℕ) := H p (Base p X) i ⧸ LinearMap.range (baseClass p X i)

/-- Quotient map to reduced Borel classes. -/
abbrev reduceB (i : ℕ) := (LinearMap.range (baseClass p X i)).mkQ

lemma fiber_baseClass (i : ℕ) (u : Coh p i) :
    fiberRestriction p X i (baseClass p X i u) ∈ constants p X i := by
  cases i with
  | zero =>
    obtain ⟨c, rfl⟩ := CyclicCohomologyRing.exists_smul_eq_of_ne_zero p
      (CyclicCohomologyRing.one_ne_zero p) u
    rw [map_smul, map_smul]
    refine Submodule.smul_mem _ _ ?_
    have he : fiberRestriction p X 0 (baseClass p X 0 (CyclicCohomologyRing.one p)) =
        unitClass p X := by
      rw [← zeroOne_eq_one, baseClass, fiberRestriction, unitClass]
      change TopCat.singularCohomologyMap (TopCat.ofHom (borelFiberIncl (Cg p) X)) 0
        (TopCat.singularCohomologyMap (projB p X) 0 (BG p).singularCohomologyZeroOne) = _
      rw [singularCohomologyMap_singularCohomologyZeroOne,
        singularCohomologyMap_singularCohomologyZeroOne]
    rw [he, constants]
    exact Submodule.subset_span (Set.mem_singleton _)
  | succ i =>
    let a : TopCat.of X ⟶ TopCat.of Unit := TopCat.ofHom (ContinuousMap.const X ())
    let b : TopCat.of Unit ⟶ BG p := TopCat.ofHom
      (ContinuousMap.const Unit (classifyingSpaceProj (Cg p) (universalGSpaceBasepoint (Cg p))))
    have he : TopCat.ofHom (borelFiberIncl (Cg p) X) ≫ projB p X = a ≫ b := by
      refine TopCat.ext fun x => ?_
      exact borelBaseProj_mk _ _
    have : Subsingleton (H p (TopCat.of Unit) (i + 1)) := ModuleCat.subsingleton_of_isZero
      (isZero_singularCohomology_of_contractibleSpace _ _ _ _ (by omega))
    have hz : TopCat.singularCohomologyMap b (i + 1) u = 0 := Subsingleton.elim _ _
    rw [constants, Submodule.mem_bot]
    change TopCat.singularCohomologyMap (TopCat.ofHom (borelFiberIncl (Cg p) X)) (i + 1)
      (TopCat.singularCohomologyMap (projB p X) (i + 1) u) = 0
    rw [← ConcreteCategory.comp_apply, ← TopCat.singularCohomologyMap_comp, he,
      TopCat.singularCohomologyMap_comp, ConcreteCategory.comp_apply, hz, map_zero]

/-- Restriction to the fiber on reduced groups. -/
def reducedFiber (i : ℕ) : ReducedBorel p X i →ₗ[ZMod p] Reduced p X i :=
  (LinearMap.range (baseClass p X i)).mapQ (constants p X i) (fiberRestriction p X i) (by
    rintro _ ⟨u, rfl⟩
    exact fiber_baseClass p X i u)

lemma reducedFiber_apply {i : ℕ} (z : H p (Base p X) i) :
    reducedFiber p X i (reduceB p X i z) = reduce p X i (fiberRestriction p X i z) := rfl

variable {X}

lemma ordinaryPull_unit (f : EquivariantMap (Cg p) X Y) :
    ordinaryPull p f 0 (unitClass p Y) = unitClass p X := by
  unfold ordinaryPull unitClass
  exact singularCohomologyMap_singularCohomologyZeroOne _

lemma borelPull_baseClass (f : EquivariantMap (Cg p) X Y) (i : ℕ) (u : Coh p i) :
    borelPull p f i (baseClass p Y i u) = baseClass p X i u := by
  have he : TopCat.ofHom (borelMap f) ≫ projB p Y = projB p X := by
    exact congrArg TopCat.ofHom (borelBaseProj_comp_borelMap f)
  change TopCat.singularCohomologyMap (TopCat.ofHom (borelMap f)) i
    (TopCat.singularCohomologyMap (projB p Y) i u) = TopCat.singularCohomologyMap (projB p X) i u
  rw [← ConcreteCategory.comp_apply, ← TopCat.singularCohomologyMap_comp, he]

lemma fiber_borelPull (f : EquivariantMap (Cg p) X Y) (i : ℕ) (z : H p (Base p Y) i) :
    fiberRestriction p X i (borelPull p f i z) = ordinaryPull p f i (fiberRestriction p Y i z) := by
  have he : TopCat.ofHom (borelFiberIncl (Cg p) X) ≫ TopCat.ofHom (borelMap f) =
      underlying p f ≫ TopCat.ofHom (borelFiberIncl (Cg p) Y) :=
    congrArg TopCat.ofHom (borelMap_comp_borelFiberIncl f)
  change TopCat.singularCohomologyMap (TopCat.ofHom (borelFiberIncl (Cg p) X)) i
    (TopCat.singularCohomologyMap (TopCat.ofHom (borelMap f)) i z) =
    TopCat.singularCohomologyMap (underlying p f) i
      (TopCat.singularCohomologyMap (TopCat.ofHom (borelFiberIncl (Cg p) Y)) i z)
  rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
    ← TopCat.singularCohomologyMap_comp, ← TopCat.singularCohomologyMap_comp, he]

/-- Pullback of reduced ordinary classes. -/
def reducedPull (f : EquivariantMap (Cg p) X Y) (i : ℕ) :
    Reduced p Y i →ₗ[ZMod p] Reduced p X i :=
  (constants p Y i).mapQ (constants p X i) (ordinaryPull p f i) (by
    cases i with
    | zero =>
      rw [constants, constants, Submodule.span_le]
      rintro _ rfl
      rw [SetLike.mem_coe, Submodule.mem_comap, ordinaryPull_unit]
      exact Submodule.subset_span (Set.mem_singleton _)
    | succ i => rw [constants]; exact bot_le)

/-- Pullback of reduced Borel classes. -/
def reducedBorelPull (f : EquivariantMap (Cg p) X Y) (i : ℕ) :
    ReducedBorel p Y i →ₗ[ZMod p] ReducedBorel p X i :=
  (LinearMap.range (baseClass p Y i)).mapQ (LinearMap.range (baseClass p X i)) (borelPull p f i)
    (by
      rintro _ ⟨u, rfl⟩
      exact ⟨u, (borelPull_baseClass p f i u).symm⟩)

lemma reducedPull_apply (f : EquivariantMap (Cg p) X Y) (i : ℕ) (x : H p (TopCat.of Y) i) :
    reducedPull p f i (reduce p Y i x) = reduce p X i (ordinaryPull p f i x) := rfl

lemma reducedBorelPull_apply (f : EquivariantMap (Cg p) X Y) (i : ℕ) (z : H p (Base p Y) i) :
    reducedBorelPull p f i (reduceB p Y i z) = reduceB p X i (borelPull p f i z) := rfl

theorem reducedFiber_natural (f : EquivariantMap (Cg p) X Y) (i : ℕ) (z : ReducedBorel p Y i) :
    reducedFiber p X i (reducedBorelPull p f i z) = reducedPull p f i (reducedFiber p Y i z) := by
  obtain ⟨z, rfl⟩ := (LinearMap.range (baseClass p Y i)).mkQ_surjective z
  rw [reducedBorelPull_apply, reducedFiber_apply, reducedFiber_apply, reducedPull_apply,
    fiber_borelPull]

theorem reducedBorelPull_comp (f : EquivariantMap (Cg p) X Y) (g : EquivariantMap (Cg p) Y Z)
    (i : ℕ) (z : ReducedBorel p Z i) :
    reducedBorelPull p (g.comp f) i z = reducedBorelPull p f i (reducedBorelPull p g i z) := by
  obtain ⟨z, rfl⟩ := (LinearMap.range (baseClass p Z i)).mkQ_surjective z
  rw [reducedBorelPull_apply, reducedBorelPull_apply, reducedBorelPull_apply, borelPull_comp]

/-- The degree in `𝔽_p` relative to an orientation on each reduced cohomology sphere. -/
def degree {n : ℕ} (hX : IsSphere p X n) {x : Reduced p X n} (hx : x ≠ 0)
    (y : Reduced p Y n) (f : EquivariantMap (Cg p) X Y) : ZMod p :=
  (hX.orientation hx).symm (reducedPull p f n y)

theorem degree_spec {n : ℕ} (hX : IsSphere p X n) {x : Reduced p X n} (hx : x ≠ 0)
    (y : Reduced p Y n) (f : EquivariantMap (Cg p) X Y) :
    reducedPull p f n y = degree p hX hx y f • x :=
  ((hX.orientation hx).apply_symm_apply _).symm

end TopComb.BorelEuler

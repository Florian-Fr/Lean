module

public import TopComb.Cohomology.BorelCyclicDimension

/-!
# Naturality of cyclic Borel specialization

Equivariant maps induce pullback on the balanced quotient defining specialization. We prove
that the restriction and Künneth evaluation of tom Dieck III.(4.15) commute with these maps.
The square commutes even on spaces for which localization has not been established.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory TauCeti AlgebraicTopology
open scoped DirectSum

namespace TopComb.BorelCyclicDegrees

open Volovikov.Periodicity (Cg Fp BG)
open CyclicCohomologyRing (Coh)

variable (p : ℕ) [Fact p.Prime] {t : Coh p 2} (ht : t ≠ 0) {s : Coh p 1} (hs : s ≠ 0)
  {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [MulAction (Cg p) X] [MulAction (Cg p) Y] [MulAction (Cg p) Z]

/-- Pullback in Borel cohomology. -/
def borelPull (f : EquivariantMap (Cg p) X Y) (i : ℕ) :
    H p (Base p Y) i →ₗ[ZMod p] H p (Base p X) i :=
  (borelCohomologyMap (R := Fp p) (k := ZMod p) (M := Fp p) f i).hom

/-- The underlying map of spaces. -/
def underlying (f : EquivariantMap (Cg p) X Y) : TopCat.of X ⟶ TopCat.of Y :=
  TopCat.ofHom ⟨f, f.continuous_toFun⟩

/-- Pullback in ordinary cohomology. -/
def ordinaryPull (f : EquivariantMap (Cg p) X Y) (i : ℕ) :
    H p (TopCat.of Y) i →ₗ[ZMod p] H p (TopCat.of X) i :=
  (TopCat.singularCohomologyMap (R := Fp p) (M := Fp p) (k := ZMod p) (underlying p f) i).hom

lemma borelPull_comp (f : EquivariantMap (Cg p) X Y) (g : EquivariantMap (Cg p) Y Z)
    (i : ℕ) (x : H p (Base p Z) i) :
    borelPull p (g.comp f) i x = borelPull p f i (borelPull p g i x) := by
  unfold borelPull
  rw [borelCohomologyMap_comp]
  rfl

lemma borelPull_action (f : EquivariantMap (Cg p) X Y) {a b c : ℕ} (h : a + b = c)
    (u : Coh p a) (z : H p (Base p Y) b) :
    borelPull p f c (action p Y u b c h z) = action p X u b c h (borelPull p f b z) :=
  (borelCupAction_borelCohomologyMap (ZMod p) (Fp p) f a b c h u z).symm

/-- The induced map on ordinary total cohomology. -/
def ordinaryTotalPull (f : EquivariantMap (Cg p) X Y) :
    TotalOrdinary p Y →ₗ[ZMod p] TotalOrdinary p X :=
  DirectSum.toModule _ _ _ fun i => (inclOrdinary p X i).comp (ordinaryPull p f i)

theorem ordinaryTotalPull_apply (f : EquivariantMap (Cg p) X Y) (i : ℕ)
    (x : H p (TopCat.of Y) i) :
    ordinaryTotalPull p f (inclOrdinary p Y i x) = inclOrdinary p X i (ordinaryPull p f i x) := by
  rw [ordinaryTotalPull, inclOrdinary, DirectSum.toModule_lof, LinearMap.comp_apply]

/-- The pullback induced on the tensor product along `η`. -/
def specializedPull (f : EquivariantMap (Cg p) X Y) :
    Specialized p ht hs Y →ₗ[ZMod p] Specialized p ht hs X :=
  liftSpecialized p ht hs Y (fun i => (specialize p ht hs X i).comp (borelPull p f i)) (by
    intro a b c h u x
    rw [LinearMap.comp_apply, borelPull_action, specialize_action, LinearMap.comp_apply])

theorem specializedPull_apply (f : EquivariantMap (Cg p) X Y) (i : ℕ)
    (x : H p (Base p Y) i) :
    specializedPull p ht hs f (specialize p ht hs Y i x) =
      specialize p ht hs X i (borelPull p f i x) := by
  rw [specializedPull, liftSpecialized_apply, LinearMap.comp_apply]

theorem specializedPull_comp (f : EquivariantMap (Cg p) X Y) (g : EquivariantMap (Cg p) Y Z) :
    specializedPull p ht hs (g.comp f) =
      (specializedPull p ht hs f).comp (specializedPull p ht hs g) := by
  refine specialized_ext p ht hs Z fun i x => ?_
  rw [LinearMap.comp_apply, specializedPull_apply, specializedPull_apply, specializedPull_apply,
    borelPull_comp]

section Trivial

variable (hX : ∀ (g : Cg p) (x : X), g • x = x) (hY : ∀ (g : Cg p) (y : Y), g • y = y)

lemma borelPull_fromFiber (f : EquivariantMap (Cg p) X Y) (i : ℕ) (x : H p (TopCat.of Y) i) :
    borelPull p f i (fromFiber p hY i x) = fromFiber p hX i (ordinaryPull p f i x) := by
  let rX := (borelTrivialIso hX).hom ≫ snd (BG p) (TopCat.of X)
  let rY := (borelTrivialIso hY).hom ≫ snd (BG p) (TopCat.of Y)
  have he : TopCat.ofHom (borelMap f) ≫ rY = rX ≫ underlying p f := by
    refine TopCat.ext fun z => ?_
    obtain ⟨⟨e, w⟩, rfl⟩ := borelMk_surjective z
    change (borelTrivialHomeomorph hY (borelMap f (borelMk (Cg p) e w))).2 =
      f (borelTrivialHomeomorph hX (borelMk (Cg p) e w)).2
    rw [borelMap_mk, borelTrivialHomeomorph_mk, borelTrivialHomeomorph_mk]
  change TopCat.singularCohomologyMap (R := Fp p) (M := Fp p) (k := ZMod p)
    (TopCat.ofHom (borelMap f)) i (TopCat.singularCohomologyMap rY i x) =
      TopCat.singularCohomologyMap rX i (TopCat.singularCohomologyMap (underlying p f) i x)
  rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
    ← TopCat.singularCohomologyMap_comp, ← TopCat.singularCohomologyMap_comp, he]

theorem evalTrivial_natural (f : EquivariantMap (Cg p) X Y) :
    (evalTrivial p ht hs hX).comp (specializedPull p ht hs f) =
      (ordinaryTotalPull p f).comp (evalTrivial p ht hs hY) := by
  refine specialized_ext p ht hs Y fun i z => ?_
  have h : ((evalTrivial p ht hs hX).comp (specializedPull p ht hs f)).comp
        (specialize p ht hs Y i) =
      ((ordinaryTotalPull p f).comp (evalTrivial p ht hs hY)).comp (specialize p ht hs Y i) := by
    refine trivial_ext p hY fun a b hab x y => ?_
    simp only [LinearMap.comp_apply, specializedPull_apply, borelPull_action,
      borelPull_fromFiber p hX hY, evalTrivial_apply, map_smul, ordinaryTotalPull_apply]
  exact LinearMap.congr_fun h z

end Trivial

section Fixed

local notation "FX" => (fixedSetSubMulAction (Cg p) X)
local notation "FY" => (fixedSetSubMulAction (Cg p) Y)

/-- An equivariant map restricts to a map of fixed point spaces. -/
def onFixed (f : EquivariantMap (Cg p) X Y) : EquivariantMap (Cg p) FX FY where
  toFun x := ⟨f x, (mem_fixedSetSubMulAction _ _).mpr fun g => by
    exact (f.map_smul' g x).symm.trans (congrArg f ((mem_fixedSetSubMulAction _ _).mp x.property g))⟩
  continuous_toFun := (f.continuous_toFun.comp continuous_subtype_val).subtype_mk _
  map_smul' g x := Subtype.ext (f.map_smul' g x)

lemma onFixed_square (f : EquivariantMap (Cg p) X Y) :
    (Volovikov.subMulActionIncl FY).comp (onFixed p f) =
      f.comp (Volovikov.subMulActionIncl FX) := by ext x; rfl

theorem restrictSpecialized_natural (f : EquivariantMap (Cg p) X Y) :
    (restrictSpecialized p ht hs X).comp (specializedPull p ht hs f) =
      (specializedPull p ht hs (onFixed p f)).comp (restrictSpecialized p ht hs Y) := by
  have h (W : Type) [TopologicalSpace W] [MulAction (Cg p) W] :
      restrictSpecialized p ht hs W =
        specializedPull p ht hs (Volovikov.subMulActionIncl (fixedSetSubMulAction (Cg p) W)) := by
    refine specialized_ext p ht hs W fun i x => ?_
    rw [restrictSpecialized_apply, specializedPull_apply]
    rfl
  rw [h, h, ← specializedPull_comp, ← specializedPull_comp, onFixed_square]

/-- **Naturality of (4.15)**. Pulling back a specialized Borel class and evaluating gives
the same result as evaluating first and pulling back along the map of fixed spaces. -/
theorem toFixed_natural (f : EquivariantMap (Cg p) X Y) :
    (toFixed p ht hs X).comp (specializedPull p ht hs f) =
      (ordinaryTotalPull p (onFixed p f)).comp (toFixed p ht hs Y) := by
  unfold toFixed
  rw [LinearMap.comp_assoc, restrictSpecialized_natural, ← LinearMap.comp_assoc,
    evalTrivial_natural p ht hs _
      (fun g x => Subtype.ext ((mem_fixedSetSubMulAction _ _).mp x.property g)),
    LinearMap.comp_assoc]

end Fixed

end TopComb.BorelCyclicDegrees

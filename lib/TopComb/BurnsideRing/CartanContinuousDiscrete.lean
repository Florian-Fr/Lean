module

public import TopComb.BurnsideRing.CartanContinuousMaps

/-!
# Comparison on finite discrete spaces

A finite family is a retract of the product with its representation of global
sections. Evaluation on a fibre has a canonical splitting by the section
supported at that point. For a discrete space all matrix families are
continuous, so forgetting topology is then an equivalence of categories and
induces an isomorphism of K-rings.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits TauCeti
open scoped Classical

namespace TopComb.BurnsideRing

namespace DiscreteBundle

variable {G : Type*} [Group G] {X : Type*} [MulAction G X]
  (B : DiscreteBundle ℂ G X)

/-- The vector space of sections of the underlying family. -/
abbrev Sections := ∀ x : ActionCategory G X, B.obj x

def incoming (g : G) (y : ActionCategory G X) :
    (ActionCategory.objEquiv G X (g⁻¹ • y.back)) ⟶ y :=
  Functor.Elements.homMk g (smul_inv_smul g y.back)

/-- Translate a section by g. -/
def translate (g : G) : Sections B →ₗ[ℂ] Sections B where
  toFun u y := (B.map (incoming g y)).hom.hom (u _)
  map_add' _ _ := funext fun y => map_add (B.map (incoming g y)).hom.hom _ _
  map_smul' _ _ := funext fun y => map_smul (B.map (incoming g y)).hom.hom _ _

theorem translate_apply {x y : ActionCategory G X} (a : x ⟶ y) (u : Sections B) :
    translate B (a.hom : G) u y = (B.map a).hom.hom (u x) := by
  have h {z : ActionCategory G X} (b : z ⟶ y)
      (he : (b.hom : G) = (a.hom : G)) :
      (B.map b).hom.hom (u z) = (B.map a).hom.hom (u x) := by
    have hx : z = x := by
      apply (ActionCategory.objEquiv G X).symm.injective
      apply MulAction.injective (a.hom : G)
      change (a.hom : G) • z.back = (a.hom : G) • x.back
      exact (congrArg (· • z.back) he.symm).trans (b.map_val.trans a.map_val.symm)
    subst z
    rw [show b = a from Functor.Elements.Hom.ext he]
  exact h (incoming (a.hom : G) y) rfl

/-- The induced representation on sections. -/
def sectionsRep : Representation ℂ G (Sections B) where
  toFun := translate B
  map_one' := by
    ext u x
    have h := translate_apply B (𝟙 x) u
    rw [B.map_id] at h
    exact h
  map_mul' g h := by
    ext u x
    let a := incoming g x
    let b := incoming h (ActionCategory.objEquiv G X (g⁻¹ • x.back))
    have he := translate_apply B (b ≫ a) u
    rw [B.map_comp] at he
    exact he

/-- Transport takes the section supported at x to the corresponding section
supported at its translate. -/
theorem translate_single {x y : ActionCategory G X} (a : x ⟶ y) (u : B.obj x) :
    translate B (a.hom : G) (Pi.single (M := fun z => B.obj z) x u) =
      Pi.single (M := fun z => B.obj z) y ((B.map a).hom.hom u) := by
  funext z
  by_cases he : z = y
  · subst z
    rw [translate_apply B a, Pi.single_eq_same, Pi.single_eq_same]
  · have hx : ActionCategory.objEquiv G X ((a.hom : G)⁻¹ • z.back) ≠ x := by
      intro h
      apply he
      apply (ActionCategory.objEquiv G X).symm.injective
      change z.back = y.back
      have h' : (a.hom : G)⁻¹ • z.back = x.back := congrArg (ActionCategory.objEquiv G X).symm h
      rw [← smul_inv_smul (a.hom : G) z.back, h']
      exact a.map_val
    rw [Pi.single_eq_of_ne he]
    change (B.map (incoming (G := G) a.hom z)).hom.hom
      (Pi.single (M := fun t => B.obj t) x u _) = 0
    rw [Pi.single_eq_of_ne hx, map_zero]

variable {V : Type} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    (e : Sections B ≃ₗ[ℂ] V)

/-- Transport the section representation along a choice of finite coordinates. -/
def sectionSpace : FDRep ℂ G :=
  FDRep.of (e.conjRingEquiv.toRingHom.toMonoidHom.comp (sectionsRep B))

/-- Embed the fibre as the sections supported at that point. -/
def insertSection : B ⟶ (fromPointBundle ℂ G X).obj (sectionSpace B e) where
  app x := FGModuleCat.ofHom (e.toLinearMap.comp (LinearMap.single ℂ (fun y => B.obj y) x))
  naturality {x y} a := by
    apply FGModuleCat.hom_ext
    ext u
    change e (Pi.single (M := fun t => B.obj t) y ((B.map a).hom.hom u)) =
      e (translate B (a.hom : G) (e.symm (e (Pi.single (M := fun t => B.obj t) x u))))
    rw [LinearEquiv.symm_apply_apply, translate_single]

/-- Project a section to its value. -/
def evaluateSection : (fromPointBundle ℂ G X).obj (sectionSpace B e) ⟶ B where
  app x := FGModuleCat.ofHom ((LinearMap.proj x).comp e.symm.toLinearMap)
  naturality {x y} a := by
    apply FGModuleCat.hom_ext
    ext u
    change e.symm (e (translate B (a.hom : G) (e.symm u))) y =
      (B.map a).hom.hom (e.symm u x)
    rw [LinearEquiv.symm_apply_apply, translate_apply B a]

theorem insert_evaluate : insertSection B e ≫ evaluateSection B e = 𝟙 B := by
  apply NatTrans.ext
  funext x
  apply FGModuleCat.hom_ext
  ext u
  change e.symm (e (Pi.single (M := fun t => B.obj t) x u)) x = u
  rw [LinearEquiv.symm_apply_apply, Pi.single_eq_same]

end DiscreteBundle

variable (G : Type*) [Group G] (X : Type*) [TopologicalSpace X] [MulAction G X]
    [DiscreteTopology X]

namespace ContinuousBundle

instance : (forget G X).Full where
  map_surjective {E F} f :=
    ⟨⟨f, show Regular (E.proj ≫ f ≫ F.incl) from fun _ => continuous_of_discreteTopology⟩, rfl⟩

instance [Finite X] : (forget G X).EssSurj where
  mem_essImage B := by
    have : Finite (ActionCategory G X) := (ActionCategory.objEquiv G X).finite_iff.mp inferInstance
    let e := (Module.finBasis ℂ (DiscreteBundle.Sections B)).equivFun
    let E : ContinuousBundle G X := {
      family := B
      ambient := DiscreteBundle.sectionSpace B e
      incl := DiscreteBundle.insertSection B e
      proj := DiscreteBundle.evaluateSection B e
      retract := DiscreteBundle.insert_evaluate B e
      regular := fun _ => continuous_of_discreteTopology }
    exact ⟨E, ⟨Iso.refl B⟩⟩

instance [Finite X] : (forget G X).IsEquivalence := {}

end ContinuousBundle

/-- On finite discrete G-spaces the continuous K-ring recovers the split K-ring
of all equivariant families, with no restriction on the acting group. -/
def continuousKDiscreteEquiv [Finite X] : ContinuousK G X ≃+* DiscreteK ℂ G X := by
  let e := (ContinuousBundle.forget G X).asEquivalence
  refine RingEquiv.ofBijective (forgetContinuousK G X) ?_
  have h : (forgetContinuousK G X).toAddMonoidHom =
      (SplitK0.mapEquiv e).toAddMonoidHom := by
    apply SplitK0.hom_ext
    intro E
    exact (forgetContinuousK_of G X E).trans (SplitK0.mapEquiv_of e E).symm
  change Function.Bijective (forgetContinuousK G X).toAddMonoidHom
  rw [h]
  exact (SplitK0.mapEquiv e).bijective

theorem continuousKDiscreteEquiv_apply [Finite X] (x : ContinuousK G X) :
    continuousKDiscreteEquiv G X x = forgetContinuousK G X x := rfl

end TopComb.BurnsideRing

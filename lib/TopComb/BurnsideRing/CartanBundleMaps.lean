module

public import TopComb.BurnsideRing.CartanBundles

/-!
# Functoriality of the equivariant K-ring of discrete G-sets

Pullback along an equivariant map commutes with the decomposition of IV (10.21).
Taking the fibre at a point gives a virtual representation of its stabilizer.
For a transitive G-set this is an isomorphism.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits TauCeti MulAction

namespace TopComb.BurnsideRing

universe u

variable (k : Type u) [Field k] {G : Type*} [Group G]
  {X Y : Type*} [MulAction G X] [MulAction G Y]

/-- The functor on action groupoids induced by an equivariant map. -/
def actionMap (f : X →[G] Y) : ActionCategory G X ⥤ ActionCategory G Y where
  obj x := f x.back
  map {x y} a := Functor.Elements.homMk a.hom (by
    change (a.hom : G) • f x.back = f y.back
    rw [← map_smul]
    exact congrArg f a.map_val)
  map_id _ := Functor.Elements.Hom.ext rfl
  map_comp _ _ := Functor.Elements.Hom.ext rfl

/-- Restriction of equivariant bundles along f. -/
abbrev pullBundle (f : X →[G] Y) : DiscreteBundle k G Y ⥤ DiscreteBundle k G X :=
  (Functor.whiskeringLeft _ _ (FGModuleCat.{u} k)).obj (actionMap f)

/-- Pullback in K-theory. -/
def pullK (f : X →[G] Y) : DiscreteK k G Y →+* DiscreteK k G X :=
  SplitK0.mapRingHom (pullBundle k f)

theorem pullK_bundleClass (f : X →[G] Y) (B : DiscreteBundle k G Y) :
    pullK k f (bundleClass k G Y B) = bundleClass k G X (actionMap f ⋙ B) :=
  SplitK0.mapRingHom_of _ B

theorem pullK_fromPointK (f : X →[G] Y) (x : repRing k G) :
    pullK k f (fromPointK k G Y x) = fromPointK k G X x := by
  induction x using SplitK0.induction_on with
  | zero => rw [map_zero, map_zero, map_zero]
  | of V =>
    rw [fromPointK_of, fromPointK_of, pullK_bundleClass]
    rfl
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
  | neg a ha => rw [map_neg, map_neg, map_neg, ha]

section Localization

variable [Finite G] [CharZero k]

/-- Pullback is linear over A(G) through the linearization homomorphism. -/
def pullKLinear (f : X →[G] Y) : DiscreteK k G Y →ₗ[BurnsideRing G] DiscreteK k G X :=
  { (pullK k f).toAddMonoidHom with
    map_smul' := fun r x => by
      rw [Algebra.smul_def, RingHom.id_apply, Algebra.smul_def]
      change pullK k f (fromPointK k G Y (linearization k G r) * x) =
        fromPointK k G X (linearization k G r) * pullK k f x
      rw [map_mul, pullK_fromPointK] }

/-- Naturality of the Cartan splitting in the discrete G-set. -/
theorem discreteKCartanEquiv_natural {p : ℕ} [Fact p.Prime] (f : X →[G] Y)
    (x : LocalizedModule (pSubmonoid G p) (DiscreteK k G Y)) (i : RegularCartanClass G p) :
    discreteKCartanEquiv k G X p (LocalizedModule.map _ (pullKLinear k f) x) i =
      LocalizedModule.map _ (pullKLinear k f) (discreteKCartanEquiv k G Y p x i) :=
  pToCartan_natural _ (pullKLinear k f) x i

end Localization

variable (G) (x : X)

/-- The one-object groupoid of the stabilizer includes into the action groupoid. -/
def stabilizerInclusion : SingleObj (stabilizer G x) ⥤ ActionCategory G X where
  obj _ := x
  map {_ _} g := Functor.Elements.homMk (g : stabilizer G x).val (g : stabilizer G x).2
  map_id _ := Functor.Elements.Hom.ext rfl
  map_comp _ _ := Functor.Elements.Hom.ext rfl

instance : (stabilizerInclusion G x).Full where
  map_surjective f := ⟨⟨f.hom, f.map_val⟩, Functor.Elements.Hom.ext rfl⟩

instance : (stabilizerInclusion G x).Faithful where
  map_injective h := Subtype.ext (congrArg Functor.Elements.Hom.hom h)

instance [IsPretransitive G X] : (stabilizerInclusion G x).EssSurj where
  mem_essImage y := by
    obtain ⟨g, hg⟩ := exists_smul_eq G x y.back
    exact ⟨SingleObj.star _, ⟨asIso (Functor.Elements.homMk g hg)⟩⟩

/-- Take the fibre at x with the action of the stabilizer of x. -/
abbrev fibreBundle : DiscreteBundle k G X ⥤ FDRep k (stabilizer G x) :=
  (Functor.whiskeringLeft _ _ (FGModuleCat.{u} k)).obj (stabilizerInclusion G x) ⋙
    (Action.functorCategoryEquivalence (FGModuleCat.{u} k) (stabilizer G x)).inverse

/-- The induced ring homomorphism on classes. -/
def fibreK : DiscreteK k G X →+* repRing k (stabilizer G x) :=
  SplitK0.mapRingHom (fibreBundle k G x)

theorem fibreK_bundleClass (B : DiscreteBundle k G X) :
    fibreK k G x (bundleClass k G X B) = SplitK0.of ((fibreBundle k G x).obj B) :=
  SplitK0.mapRingHom_of _ B

theorem fibreK_fromPointK (r : repRing k G) :
    fibreK k G x (fromPointK k G X r) = repRingRes k (stabilizer G x).subtype r := by
  induction r using SplitK0.induction_on with
  | zero => rw [map_zero, map_zero, map_zero]
  | of V =>
    rw [fromPointK_of, fibreK_bundleClass, repRingRes_of]
    rfl
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
  | neg a ha => rw [map_neg, map_neg, map_neg, ha]

/-- On an orbit, the fibre identifies K⁰ with the representation ring of the stabilizer. -/
def fibreKEquiv [IsPretransitive G X] : DiscreteK k G X ≃+* repRing k (stabilizer G x) := by
  letI : (stabilizerInclusion G x).IsEquivalence := {}
  let e : DiscreteBundle k G X ≌ FDRep k (stabilizer G x) :=
    (stabilizerInclusion G x).asEquivalence.symm.congrLeft.trans
      (Action.functorCategoryEquivalence (FGModuleCat.{u} k) (stabilizer G x)).symm
  refine RingEquiv.ofBijective (fibreK k G x) ?_
  have h : (SplitK0.mapRingHom (fibreBundle k G x)).toAddMonoidHom =
      (SplitK0.mapEquiv e).toAddMonoidHom := by
    apply SplitK0.hom_ext
    intro B
    exact (SplitK0.mapRingHom_of _ _).trans (SplitK0.mapEquiv_of e B).symm
  change Function.Bijective (SplitK0.mapRingHom (fibreBundle k G x)).toAddMonoidHom
  rw [h]
  exact (SplitK0.mapEquiv e).bijective

end TopComb.BurnsideRing

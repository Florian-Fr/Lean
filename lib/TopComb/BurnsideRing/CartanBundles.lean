module

public import TopComb.BurnsideRing.CartanSplitting
public import Mathlib.CategoryTheory.Action
public import Mathlib.CategoryTheory.Monoidal.Linear

/-!
# The Cartan splitting for equivariant vector bundles on discrete G-sets

A vector bundle on a discrete G-set X is a family of finite-dimensional vector spaces
with coherent transport along the action of G. We use the functor category from the
action groupoid to finite-dimensional vector spaces and its split Grothendieck ring.
The representation ring acts by tensor product with the pullback of a representation
from the point. This gives IV (10.21) for finite groups on finite discrete spaces.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits TauCeti

namespace TopComb.BurnsideRing

universe u v w

variable (k : Type u) [Field k] (G : Type v) [Group G] (X : Type w) [MulAction G X]

/-- Equivariant finite-dimensional vector bundles over a discrete G-set. -/
abbrev DiscreteBundle := ActionCategory G X ⥤ FGModuleCat.{u} k

scoped instance bundleEssentiallySmall :
    EssentiallySmall.{max u v w} (DiscreteBundle k G X) :=
  (essentiallySmall_congr (equivSmallModel.{u} (FGModuleCat.{u} k)).congrRight).2 inferInstance

scoped instance bundleMonoidalPreadditive : MonoidalPreadditive (DiscreteBundle k G X) where
  whiskerLeft_zero := by
    intro A B C
    apply NatTrans.ext
    funext x
    exact MonoidalPreadditive.whiskerLeft_zero (X := A.obj x) (Y := B.obj x) (Z := C.obj x)
  zero_whiskerRight := by
    intro A B C
    apply NatTrans.ext
    funext x
    exact MonoidalPreadditive.zero_whiskerRight (X := A.obj x) (Y := B.obj x) (Z := C.obj x)
  whiskerLeft_add := by
    intro A B C f g
    apply NatTrans.ext
    funext x
    exact MonoidalPreadditive.whiskerLeft_add (X := A.obj x) (f.app x) (g.app x)
  add_whiskerRight := by
    intro A B C f g
    apply NatTrans.ext
    funext x
    exact MonoidalPreadditive.add_whiskerRight (X := A.obj x) (f.app x) (g.app x)

/-- Equivariant K⁰ of a discrete G-set via direct sum and tensor product of bundles. -/
def DiscreteK := SplitK0.{max u v w} (DiscreteBundle k G X)

instance : CommRing (DiscreteK k G X) :=
  inferInstanceAs (CommRing (SplitK0.{max u v w} (DiscreteBundle k G X)))

/-- A bundle determines a class in K⁰. -/
def bundleClass (B : DiscreteBundle k G X) : DiscreteK k G X := SplitK0.of B

/-- The constant bundle with fibre a representation of G and its given action. -/
abbrev fromPointBundle : FDRep k G ⥤ DiscreteBundle k G X :=
  (Action.functorCategoryEquivalence (FGModuleCat.{u} k) G).functor ⋙
    (Functor.whiskeringLeft _ _ (FGModuleCat.{u} k)).obj (ActionCategory.π G X)

/-- Pullback of representations from the point. -/
def fromPointK : repRing k G →+* DiscreteK k G X :=
  SplitK0.mapRingHom (fromPointBundle k G X)

lemma fromPointK_of (V : FDRep k G) :
    fromPointK k G X (SplitK0.of V) = bundleClass k G X ((fromPointBundle k G X).obj V) :=
  SplitK0.mapRingHom_of _ V

instance : Algebra (repRing k G) (DiscreteK k G X) := (fromPointK k G X).toAlgebra

variable [Finite G] [CharZero k]

instance : Algebra (BurnsideRing G) (DiscreteK k G X) :=
  ((fromPointK k G X).comp (linearization k G)).toAlgebra

instance : IsScalarTower (BurnsideRing G) (repRing k G) (DiscreteK k G X) :=
  IsScalarTower.of_algebraMap_smul fun _ _ => rfl

/-- **IV (10.21)** in degree zero on discrete G-sets, for finite groups. -/
def discreteKCartanEquiv (p : ℕ) [Fact p.Prime] :
    LocalizedModule (pSubmonoid G p) (DiscreteK k G X) ≃+*
      ∀ i : RegularCartanClass G p,
        LocalizedModule (primeIdeal i.val.out p).primeCompl (DiscreteK k G X) :=
  cartanRingEquiv k p

lemma discreteKCartanEquiv_apply {p : ℕ} [Fact p.Prime]
    (x : LocalizedModule (pSubmonoid G p) (DiscreteK k G X)) (i : RegularCartanClass G p) :
    discreteKCartanEquiv k G X p x i = pToMark _ i.val.out p x := rfl

end TopComb.BurnsideRing

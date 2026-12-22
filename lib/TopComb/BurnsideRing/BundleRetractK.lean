module

public import TopComb.BurnsideRing.BundleRetractEquivalence

/-!
# Equivariant K⁰ from local trivializations

Transport the tensor structure along the explicit equivalence between
equivariant atlases and continuous retracts. On the underlying families this
is the ordinary pointwise tensor product. The two split Grothendieck rings
are isomorphic. The splitting at the p-regular Cartan classes therefore
applies to locally trivial bundles on compact Hausdorff spaces.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti
open scoped Classical MonoidalCategory

namespace TopComb.BurnsideRing

universe u

variable (G : Type) [Group G] [Fintype G] (X : Type u)
  [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X] [CompactSpace X] [T2Space X]

namespace AtlasBundle

instance : MonoidalCategory (AtlasBundle G X) :=
  Monoidal.transport (equivalence G X).symm

instance : (toRetract G X).Monoidal :=
  inferInstanceAs (Monoidal.equivalenceTransported (equivalence G X).symm).inverse.Monoidal

instance : BraidedCategory (AtlasBundle G X) :=
  BraidedCategory.ofFullyFaithful (toRetract G X)

instance : MonoidalPreadditive (AtlasBundle G X) where
  whiskerLeft_zero := by
    intro E F H
    exact Subtype.ext (MonoidalPreadditive.whiskerLeft_zero
      (X := E.family) (Y := F.family) (Z := H.family))
  zero_whiskerRight := by
    intro E F H
    exact Subtype.ext (MonoidalPreadditive.zero_whiskerRight
      (X := E.family) (Y := F.family) (Z := H.family))
  whiskerLeft_add := by
    intro E F H f g
    exact Subtype.ext (MonoidalPreadditive.whiskerLeft_add (X := E.family) f.val g.val)
  add_whiskerRight := by
    intro E F H f g
    exact Subtype.ext (MonoidalPreadditive.add_whiskerRight (X := E.family) f.val g.val)

theorem tensor_family (P Q : AtlasBundle G X) :
    (P ⊗ Q).family = P.family ⊗ Q.family := rfl

theorem unit_family : (𝟙_ (AtlasBundle G X)).family = 𝟙_ (DiscreteBundle ℂ G X) := rfl

end AtlasBundle

/-- The split Grothendieck ring of equivariant vector bundles given by local charts. -/
abbrev AtlasK := SplitK0.{u + 1} (AtlasBundle G X)

/-- Passing from charts to continuous idempotents preserves sums and tensor products. -/
def atlasKEquiv : AtlasK G X ≃+* ContinuousK G X := by
  let a := SplitK0.mapRingHom.{u + 1, max 1 u} (AtlasBundle.toRetract G X)
  let b := SplitK0.mapEquiv.{u + 1, max 1 u} (AtlasBundle.equivalence G X)
  refine RingEquiv.ofBijective a ?_
  have he : a.toAddMonoidHom = b.toAddMonoidHom := by
    apply SplitK0.hom_ext
    intro P
    exact (SplitK0.mapRingHom_of.{u + 1, max 1 u} (AtlasBundle.toRetract G X) P).trans
      (SplitK0.mapEquiv_of.{u + 1, max 1 u} (AtlasBundle.equivalence G X) P).symm
  change Function.Bijective a.toAddMonoidHom
  rw [he]
  exact b.bijective

theorem atlasKEquiv_of (P : AtlasBundle G X) :
    atlasKEquiv G X (SplitK0.of.{u + 1} P) = P.atlas.kClass :=
  SplitK0.mapRingHom_of.{u + 1, max 1 u} (AtlasBundle.toRetract G X) P

/-- Pullback from a point in the atlas model. -/
def productAtlasK : repRing ℂ G →+* AtlasK G X :=
  (atlasKEquiv G X).symm.toRingHom.comp (productBundleK G X)

theorem productAtlasK_of (V : FDRep ℂ G) :
    productAtlasK G X (SplitK0.of V) =
      SplitK0.of.{u + 1} ((AtlasBundle.fromRetract G X).obj ((ContinuousBundle.trivial G X).obj V)) := by
  apply (atlasKEquiv G X).injective
  rw [atlasKEquiv_of]
  unfold productAtlasK
  rw [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
    RingEquiv.apply_symm_apply, productBundleK_of]
  exact (BundleAtlas.kClass_of_realizes ((ContinuousBundle.trivial G X).obj V).realizes_atlas).symm

instance : Algebra (repRing ℂ G) (AtlasK G X) := (productAtlasK G X).toAlgebra

instance : Algebra (BurnsideRing G) (AtlasK G X) :=
  ((productAtlasK G X).comp (linearization ℂ G)).toAlgebra

instance : IsScalarTower (BurnsideRing G) (repRing ℂ G) (AtlasK G X) :=
  IsScalarTower.of_algebraMap_smul fun _ _ => rfl

/-- **IV (10.21)** for locally trivial equivariant complex vector bundles. -/
def atlasKCartanEquiv (p : ℕ) [Fact p.Prime] :
    LocalizedModule (pSubmonoid G p) (AtlasK G X) ≃+*
      ∀ i : RegularCartanClass G p,
        LocalizedModule (primeIdeal i.val.out p).primeCompl (AtlasK G X) :=
  cartanRingEquiv ℂ p

theorem atlasKCartanEquiv_apply {p : ℕ} [Fact p.Prime]
    (x : LocalizedModule (pSubmonoid G p) (AtlasK G X)) (i : RegularCartanClass G p) :
    atlasKCartanEquiv G X p x i = pToMark _ i.val.out p x := rfl

end TopComb.BurnsideRing

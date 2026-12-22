module

public import TopComb.BurnsideRing.CartanContinuousCategory

/-!
# Equivariant K⁰ in the continuous idempotent model

For a finite group G and a compact Hausdorff G-space X, use the split
Grothendieck ring of equivariant bundles presented by continuous idempotents
on products X × V. This is the retract model of complex equivariant K⁰.
The proofs of the ring formulas do not require compactness.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits TauCeti
open scoped MonoidalCategory Classical

namespace TopComb.BurnsideRing

universe u v

/-- Equivariant K⁰ via split classes of continuously presented complex bundles. -/
abbrev ContinuousK (G : Type u) [Group G] (X : Type v) [TopologicalSpace X] [MulAction G X] :=
  SplitK0.{max 1 u v} (ContinuousBundle G X)

variable (G : Type u) [Group G] (X : Type v) [TopologicalSpace X] [MulAction G X]

namespace ContinuousBundle

/-- The product bundle of a tensor product is the tensor product of the two
product bundles. -/
def trivialTensor (V W : FDRep ℂ G) :
    (trivial G X).obj (V ⊗ W) ≅ (trivial G X).obj V ⊗ (trivial G X).obj W := by
  refine liftIso (Iso.refl _) (Iso.refl _) ?_ ?_ ?_
  · exact MatrixContinuous.const (𝟙 (V ⊗ W).V)
  · exact MatrixContinuous.const (𝟙 (V ⊗ W).V)
  · erw [Iso.refl_hom, Category.id_comp, Category.comp_id]
    exact MonoidalCategory.id_tensorHom_id ((fromPointBundle ℂ G X).obj V)
      ((fromPointBundle ℂ G X).obj W)

/-- The additive invariant sending a representation to its product bundle. -/
def productInvariant : SplitK0.AdditiveInvariant (FDRep ℂ G) (ContinuousK G X) where
  obj V := SplitK0.of ((trivial G X).obj V)
  map_iso _ _ i := SplitK0.of_congr ((trivial G X).mapIso i)
  map_biprod V W := by
    rw [← SplitK0.map_of (trivial G X), SplitK0.of_biprod, map_add,
      SplitK0.map_of, SplitK0.map_of]

theorem productInvariant_tensor (V W : FDRep ℂ G) :
    (productInvariant G X).obj (V ⊗ W) =
      (productInvariant G X).obj V * (productInvariant G X).obj W :=
  by
    unfold productInvariant
    dsimp only
    rw [SplitK0.of_mul_of]
    exact SplitK0.of_congr (trivialTensor G X V W)

end ContinuousBundle

open ContinuousBundle

/-- Pull back representations along the map to a point. -/
def productBundleK : repRing ℂ G →+* ContinuousK G X :=
  SplitK0.liftRingHom (productInvariant G X) SplitK0.one_def.symm (productInvariant_tensor G X)

theorem productBundleK_of (V : FDRep ℂ G) :
    productBundleK G X (SplitK0.of V) = SplitK0.of ((trivial G X).obj V) :=
  SplitK0.liftRingHom_of (productInvariant G X) SplitK0.one_def.symm (productInvariant_tensor G X) V

/-- The comparison with equivariant bundles on the underlying discrete G-set. -/
def forgetContinuousK : ContinuousK G X →+* DiscreteK ℂ G X :=
  SplitK0.mapRingHom (ContinuousBundle.forget G X)

theorem forgetContinuousK_of (E : ContinuousBundle G X) :
    forgetContinuousK G X (SplitK0.of E) = bundleClass ℂ G X E.family :=
  SplitK0.mapRingHom_of _ E

theorem forgetContinuousK_productBundleK (r : repRing ℂ G) :
    forgetContinuousK G X (productBundleK G X r) = fromPointK ℂ G X r := by
  suffices h : (forgetContinuousK G X).comp (productBundleK G X) = fromPointK ℂ G X from
    DFunLike.congr_fun h r
  apply SplitK0.ringHom_ext
  intro V
  rw [RingHom.comp_apply, productBundleK_of, forgetContinuousK_of, fromPointK_of]
  rfl

instance : Algebra (repRing ℂ G) (ContinuousK G X) := (productBundleK G X).toAlgebra

variable [Finite G]

instance : Algebra (BurnsideRing G) (ContinuousK G X) :=
  ((productBundleK G X).comp (linearization ℂ G)).toAlgebra

instance : IsScalarTower (BurnsideRing G) (repRing ℂ G) (ContinuousK G X) :=
  IsScalarTower.of_algebraMap_smul fun _ _ => rfl

/-- **IV (10.21)** for the continuous retract model of equivariant K⁰. -/
def continuousKCartanEquiv (p : ℕ) [Fact p.Prime] :
    LocalizedModule (pSubmonoid G p) (ContinuousK G X) ≃+*
      ∀ i : RegularCartanClass G p,
        LocalizedModule (primeIdeal i.val.out p).primeCompl (ContinuousK G X) :=
  cartanRingEquiv ℂ p

theorem continuousKCartanEquiv_apply {p : ℕ} [Fact p.Prime]
    (x : LocalizedModule (pSubmonoid G p) (ContinuousK G X)) (i : RegularCartanClass G p) :
    continuousKCartanEquiv G X p x i = pToMark _ i.val.out p x := rfl

end TopComb.BurnsideRing

module

public import TopComb.BandDiamonds.Excision
public import TopComb.BandDiamonds.Coordinates

/-!
# Identifying the three subspaces of the total band

The subspaces in the Mayer–Vietoris sequence are nested subtypes.
Flattening them preserves the underlying points and commutes with
all four inclusion maps.
-/

@[expose] public section

noncomputable section

open Set CategoryTheory AlgebraicTopology
open scoped Classical ContinuousMap

universe u

namespace TopComb.BandDiamonds

open CategoryTheory.Limits

variable {X : Type u} [TopologicalSpace X] (f : X → ℝ) {a b c d : ℝ}

/-- Left subspace of the total band. -/
abbrev L (a c d : ℝ) : Set (TopCat.of (space f a d)) := part f a d (Iic c)

/-- Right subspace of the total band. -/
abbrev R (a b d : ℝ) : Set (TopCat.of (space f a d)) := part f a d (Ici b)

/-- Flattening homeomorphism on the left subspace. -/
def left (a : ℝ) (hd : c ≤ d) : L f a c d ≃ₜ space f a c where
  toFun x := ⟨x.val.val,x.val.property.1,x.property⟩
  invFun x := ⟨⟨x.val,x.property.1,x.property.2.trans hd⟩,x.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_subtype_val.subtype_val.subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

/-- Flattening homeomorphism on the right subspace. -/
def right (ha : a ≤ b) (d : ℝ) : R f a b d ≃ₜ space f b d where
  toFun x := ⟨x.val.val,x.property,x.val.property.2⟩
  invFun x := ⟨⟨x.val,ha.trans x.property.1,x.property.2⟩,x.property.1⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_subtype_val.subtype_val.subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

/-- Flattening homeomorphism on the intersection. -/
def middle (ha : a ≤ b) (hd : c ≤ d) :
    ↥(L f a c d ∩ R f a b d) ≃ₜ space f b c where
  toFun x := ⟨x.val.val,x.property.2,x.property.1⟩
  invFun x := ⟨⟨x.val,ha.trans x.property.1,x.property.2.trans hd⟩,x.property.2,x.property.1⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_subtype_val.subtype_val.subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

variable (k : Type u) [Field k] (p : ℕ)

/-- Homology isomorphism induced by a homeomorphism. -/
abbrev changeSpace {U V : Type u} [TopologicalSpace U] [TopologicalSpace V] (e : U ≃ₜ V) :
    (hom k p).obj (TopCat.of U) ≃ₗ[k] (hom k p).obj (TopCat.of V) :=
  ((hom k p).mapIso (TopCat.isoOfHomeo (X := TopCat.of U) (Y := TopCat.of V) e)).toLinearEquiv

/-- Coordinates on homology of the intersection. -/
abbrev center (ha : a ≤ b) (hd : c ≤ d) := changeSpace k p (middle f ha hd)

/-- Coordinates on the sum of homologies of the two pieces. -/
abbrev pieces (ha : a ≤ b) (hd : c ≤ d) :=
  (coords _ _).trans (LinearEquiv.prodCongr
    (changeSpace k p (left f a hd)) (changeSpace k p (right f ha d)))

theorem low (ha : a ≤ b) (hd : c ≤ d)
    (x : (hom k p).obj (TopCat.of ↥(L f a c d ∩ R f a b d))) :
    pieces f k p ha hd (incoming k p (L f a c d) (R f a b d) x) =
      lower k p f ha hd (center f k p ha hd x) := by
  unfold pieces
  erw [LinearEquiv.trans_apply]
  erw [incoming_apply]
  refine Prod.ext ?_ ?_
  · let i := TopCat.ofHom (ContinuousMap.inclusion
      (inter_subset_left (s := L f a c d) (t := R f a b d)))
    let j := TopCat.ofHom (left f a hd : C(L f a c d,space f a c))
    let v := TopCat.ofHom (middle f ha hd : C(↥(L f a c d ∩ R f a b d),space f b c))
    let w := TopCat.ofHom (ContinuousMap.inclusion
      (preimage_mono (f := f) (Icc_subset_Icc ha (le_refl c))))
    have e := ((hom k p).map_comp i j).symm.trans ((hom k p).map_comp v w)
    exact congrArg (fun q => q x) e
  let i := TopCat.ofHom (ContinuousMap.inclusion
    (inter_subset_right (s := L f a c d) (t := R f a b d)))
  let j := TopCat.ofHom (right f ha d : C(R f a b d,space f b d))
  let v := TopCat.ofHom (middle f ha hd : C(↥(L f a c d ∩ R f a b d),space f b c))
  let w := TopCat.ofHom (ContinuousMap.inclusion
    (preimage_mono (f := f) (Icc_subset_Icc (le_refl b) hd)))
  have e := ((hom k p).map_comp i j).symm.trans ((hom k p).map_comp v w)
  change ((hom k p).map j).hom (-((hom k p).map i) x) = -((hom k p).map w) ((hom k p).map v x)
  rw [map_neg]
  exact congrArg (fun q => -(q x)) e

theorem high (ha : a ≤ b) (hd : c ≤ d)
    (x : ((hom k p).obj (TopCat.of (L f a c d)) ⊞
      (hom k p).obj (TopCat.of (R f a b d)) : ModuleCat.{u} k)) :
    outgoing k p (L f a c d) (R f a b d) x =
      upper k p f ha hd (pieces f k p ha hd x) := by
  erw [outgoing_apply]
  apply congrArg₂ (· + ·)
  · let j := TopCat.ofHom (left f a hd : C(L f a c d,space f a c))
    let w := TopCat.ofHom (ContinuousMap.inclusion
      (preimage_mono (f := f) (Icc_subset_Icc (le_refl a) hd)))
    exact congrArg (fun q => q (coords _ _ x).1) ((hom k p).map_comp j w)
  let j := TopCat.ofHom (right f ha d : C(R f a b d,space f b d))
  let w := TopCat.ofHom (ContinuousMap.inclusion
    (preimage_mono (f := f) (Icc_subset_Icc ha (le_refl d))))
  exact congrArg (fun q => q (coords _ _ x).2) ((hom k p).map_comp j w)

end TopComb.BandDiamonds

module

public import TopComb.InvolutionInfiniteOrder.FibreClasses
public import TauCeti.Topology.VectorBundle.Orientation.Tautological

@[expose] public section

/-!
# The Thom class over the orientation cover

Let `E → B` be a real vector bundle of rank `r` with model fibre `F`, `p : B' → B` its double cover
of orientations and `τ` the deck involution. The bundle `p^*E` carries the tautological orientation,
so it has a Thom class `Θ` with coefficients in any commutative ring. The map `(b, v) ↦ (τ b, v)` of
the total space of `p^*E` to itself reverses the tautological orientation, so it carries `Θ` to
`-Θ` (`TopComb.OrientationCovers.singularCohomologyMap_deckPair`): both classes have the same
restrictions to the fibres.
-/

noncomputable section

open Set Topology TauCeti Module Bundle CategoryTheory
open TauCeti.VectorBundleOrientationCover

namespace TopComb.OrientationCovers

variable {B F : Type} [TopologicalSpace B] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type} [TopologicalSpace (TotalSpace F E)] [∀ b, AddCommGroup (E b)]
  [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E] [VectorBundle ℝ F E]
  {ι : Type}

variable (F E ι) in
/-- The pull-back of a bundle to its double cover of orientations. -/
abbrev CoverBundle : VectorBundleOrientationCover F E ι → Type :=
  (projection : VectorBundleOrientationCover F E ι → B) *ᵖ E

variable (F E ι) in
/-- The involution of the double cover of orientations that reverses the orientation. -/
def orientationReversal :
    C(VectorBundleOrientationCover F E ι, VectorBundleOrientationCover F E ι) where
  toFun p := ⟨p.proj, -p.orientation⟩
  continuous_toFun := (deck (F := F) (E := E) (ι := ι)).continuous.congr deck_apply

variable (F E ι) in
/-- **The involution of the bundle over the orientation cover**: `(b, v) ↦ (τ b, v)`. -/
def deckTotal : C(TotalSpace F (CoverBundle F E ι), TotalSpace F (CoverBundle F E ι)) where
  toFun v := ⟨orientationReversal F E ι v.proj, v.2⟩
  continuous_toFun := by
    refine (inducing_pullbackTotalSpaceEmbedding F E
      (projection : VectorBundleOrientationCover F E ι → B)).continuous_iff.2 ?_
    exact ((orientationReversal F E ι).continuous.comp
      (FiberBundle.continuous_proj F (CoverBundle F E ι))).prodMk
        (Pullback.continuous_lift F E (projection : C(VectorBundleOrientationCover F E ι, B)))

theorem mapsTo_deckTotal : MapsTo (deckTotal F E ι) (zeroSectionCompl F (CoverBundle F E ι))
    (zeroSectionCompl F (CoverBundle F E ι)) :=
  fun v hv => by
    have h : v.2 ≠ 0 := mem_zeroSectionCompl.1 hv
    exact (mem_zeroSectionCompl (v := deckTotal F E ι v)).2 h

variable (F E ι) in
/-- The involution of the bundle over the orientation cover, as a map of the Thom pair. -/
def deckPair : thomPair F (CoverBundle F E ι) ⟶ thomPair F (CoverBundle F E ι) :=
  TopPair.ofSubsetMap (TopCat.ofHom (deckTotal F E ι)) mapsTo_deckTotal

theorem fiberThomPairMap_comp_deckPair (p : VectorBundleOrientationCover F E ι) :
    fiberThomPairMap F (CoverBundle F E ι) p ≫ deckPair F E ι =
      fiberThomPairMap F (CoverBundle F E ι) (orientationReversal F E ι p) := by
  rw [fiberThomPairMap_eq_ofSubsetMap, fiberThomPairMap_eq_ofSubsetMap]
  exact (TopPair.ofSubsetMap_comp _ _ _ _ _).symm

variable [FiniteDimensional ℝ F] [Fintype ι] {K : Type} [CommRing K] {R M : ModuleCat.{0} K}
  [Module.Projective K R]

/-- **The deck involution reverses the Thom class**: the Thom class of the tautological orientation
is carried to its negative by `(b, v) ↦ (τ b, v)`. -/
theorem singularCohomologyMap_deckPair (hι : Fintype.card ι = finrank ℝ F) (ω : Orientation ℝ F ι)
    (g : (TopPair.ofSubset (X := TopCat.of F) ({0}ᶜ : Set F)).singularCohomology R K M
      (finrank ℝ F)) :
    TopPair.singularCohomologyMap (deckPair F E ι) (finrank ℝ F)
        ((tautologicalOrientation (F := F) (E := E) (ι := ι)).thomClassOfModel hι ω g) =
      -(tautologicalOrientation (F := F) (E := E) (ι := ι)).thomClassOfModel hι ω g := by
  refine singularCohomology_thomPair_ext fun p => ?_
  let o := tautologicalOrientation (F := F) (E := E) (ι := ι)
  let e₀ := trivializationAt F E p.proj
  let e := e₀.pullback (projection : C(VectorBundleOrientationCover F E ι, B))
  let q := orientationReversal F E ι p
  have hb : p ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' p.proj
  have hb' : q ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' p.proj
  have h₁ : e.mapOrientation ι hb (o p) = e₀.mapOrientation ι hb p.orientation := by
    refine (congrArg (e.mapOrientation ι hb) (tautologicalOrientation_apply p)).trans ?_
    exact e₀.mapOrientation_pullback _ hb p.orientation
  have h₂ : e.mapOrientation ι hb' (o q) = -e₀.mapOrientation ι hb p.orientation := by
    refine (congrArg (e.mapOrientation ι hb') (tautologicalOrientation_apply q)).trans ?_
    exact (e₀.mapOrientation_pullback _ hb' q.orientation).trans
      (e₀.mapOrientation_neg hb p.orientation)
  have hc : TopPair.singularCohomologyMap
      (e.continuousLinearEquivAt ℝ q hb').complZeroPairIso.hom (finrank ℝ F) g =
        TopPair.singularCohomologyMap
          (e.continuousLinearEquivAt ℝ p hb).complZeroPairIso.hom (finrank ℝ F) g := by
    rfl
  rw [map_neg, ← TopPair.singularCohomologyMap_comp_apply]
  refine (congrArg (fun φ => TopPair.singularCohomologyMap φ (finrank ℝ F)
    (o.thomClassOfModel hι ω g)) (fiberThomPairMap_comp_deckPair p)).trans ?_
  rcases Orientation.eq_or_eq_neg (e₀.mapOrientation ι hb p.orientation) ω hι with h | h
  · refine (o.singularCohomologyMap_fiberThomPairMap_thomClassOfModel_of_mapOrientation_eq_neg e hb'
      (h₂.trans (congrArg _ h))).trans (congrArg Neg.neg (hc.trans ?_))
    exact (o.singularCohomologyMap_fiberThomPairMap_thomClassOfModel_of_mapOrientation_eq e hb
      (h₁.trans h)).symm
  · refine (o.singularCohomologyMap_fiberThomPairMap_thomClassOfModel_of_mapOrientation_eq e hb'
      (h₂.trans ((congrArg _ h).trans (neg_neg (G := Orientation ℝ F ι) ω)))).trans (hc.trans ?_)
    rw [o.singularCohomologyMap_fiberThomPairMap_thomClassOfModel_of_mapOrientation_eq_neg e hb
      (h₁.trans h)]
    exact (neg_neg _).symm

end TopComb.OrientationCovers

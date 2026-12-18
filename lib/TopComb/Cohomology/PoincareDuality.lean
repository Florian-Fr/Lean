module

public import TopComb.Cohomology.CapDualityOpenCover
public import TopComb.Cohomology.CapDualityConvexChart
public import TopComb.Cohomology.DualityOpenUnion
public import TopComb.Cohomology.MayerVietorisDirected

@[expose] public section

/-! # Poincaré duality for oriented manifolds -/

noncomputable section

open CategoryTheory Limits Module MonoidalCategory Set TauCeti TopCat Topology TopologicalSpace

namespace TopComb

set_option quotPrecheck false in
local notation "ℤ₀" => ModuleCat.of ℤ (ULift.{0} ℤ)

attribute [local instance] MonoidalPreadditive.monoidalLinearInt

section Manifold

variable {M E : Type} [TopologicalSpace M] [T2Space M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
  {n : ℕ} (o : HomologicalOrientation M E n) (hn : finrank ℝ E = n)
  (F : ModuleCat.{0} ℤ)

/-- Cap duality is bijective in complementary degrees, and compactly
supported cohomology vanishes above the manifold dimension. -/
def HasCompactSupportDuality : Prop :=
  (∀ p q (h : p + q = n), Function.Bijective (o.dualityMap hn F p q h)) ∧
    ∀ p, n < p → IsZero ((TopCat.of M).compactSupportCohomology ℤ₀ ℤ F p)

set_option backward.isDefEq.respectTransparency false in
/-- Compact-support cap duality on two opens and on their intersection
implies compact-support cap duality on their union. -/
theorem hasCompactSupportDuality_sup (U V : Opens M)
    (hU : HasCompactSupportDuality (o.comap U.isOpenEmbedding') hn F)
    (hV : HasCompactSupportDuality (o.comap V.isOpenEmbedding') hn F)
    (hI : HasCompactSupportDuality (o.comap (U ⊓ V).isOpenEmbedding') hn F) :
    HasCompactSupportDuality (o.comap (U ⊔ V).isOpenEmbedding') hn F := by
  let W := U ⊔ V
  let A : Opens W := opensComapSubtype W U
  let B : Opens W := opensComapSubtype W V
  let oW := o.comap W.isOpenEmbedding'
  have hA : HasCompactSupportDuality (oW.comap A.isOpenEmbedding') hn F := by
    exact ⟨fun p q h => (bijective_dualityMap_comap_opens_iff o hn F h
        (le_sup_left : U ≤ W)).mp (hU.1 p q h),
      fun p hp => (isZero_compactSupportCohomology_comap_opens_iff F p
        (le_sup_left : U ≤ W)).mp (hU.2 p hp)⟩
  have hB : HasCompactSupportDuality (oW.comap B.isOpenEmbedding') hn F := by
    exact ⟨fun p q h => (bijective_dualityMap_comap_opens_iff o hn F h
        (le_sup_right : V ≤ W)).mp (hV.1 p q h),
      fun p hp => (isZero_compactSupportCohomology_comap_opens_iff F p
        (le_sup_right : V ≤ W)).mp (hV.2 p hp)⟩
  have hAB : A ⊓ B = opensComapSubtype W (U ⊓ V) := rfl
  have hAB' : HasCompactSupportDuality (oW.comap (A ⊓ B).isOpenEmbedding') hn F := by
    rw [hAB]
    have hle : U ⊓ V ≤ W := inf_le_left.trans le_sup_left
    exact ⟨fun p q h => (bijective_dualityMap_comap_opens_iff o hn F h hle).mp (hI.1 p q h),
      fun p hp => (isZero_compactSupportCohomology_comap_opens_iff F p hle).mp (hI.2 p hp)⟩
  have hcover : A ⊔ B = ⊤ := SetLike.ext' (Set.eq_univ_of_forall fun x => x.property)
  refine ⟨fun p q h => ?_, fun p hp => ?_⟩
  · have hiso := isIso_dualityMap_of_open_cover oW hn F A B hcover
      (fun _ _ h => (ConcreteCategory.isIso_iff_bijective _).2 (hA.1 _ _ h))
      (fun _ _ h => (ConcreteCategory.isIso_iff_bijective _).2 (hB.1 _ _ h))
      (fun _ _ h => (ConcreteCategory.isIso_iff_bijective _).2 (hAB'.1 _ _ h))
      (hAB'.2 (n + 1) (by omega)) p q h
    exact ConcreteCategory.bijective_of_isIso _
  · exact isZero_compactSupportCohomology_of_open_cover F A B hcover n hA.2 hB.2 hAB'.2 p hp

/-- Compact-support duality is preserved under an increasing union of open
sets carrying the induced orientations. -/
theorem hasCompactSupportDuality_iSup_of_monotone
    {ι : Type} [Preorder ι] [IsDirected ι (· ≤ ·)] [Nonempty ι] {U : ι → Opens M}
    (hmono : Monotone U)
    (hU : ∀ i, HasCompactSupportDuality (o.comap (U i).isOpenEmbedding') hn F) :
    HasCompactSupportDuality (o.comap (iSup U).isOpenEmbedding') hn F :=
  ⟨fun p q h => bijective_dualityMap_iSup_of_monotone o hn F h hmono (fun i => (hU i).1 p q h),
    fun p hp => isZero_compactSupportCohomology_iSup_of_monotone hmono F p (fun i => (hU i).2 p hp)⟩

/-- The empty open set satisfies compact-support cap duality. -/
theorem hasCompactSupportDuality_bot :
    HasCompactSupportDuality (o.comap (⊥ : Opens M).isOpenEmbedding') hn F := by
  let U : Opens M := ⊥
  let oU := o.comap U.isOpenEmbedding'
  have : IsEmpty U := ⟨fun x => x.property⟩
  exact ⟨fun p q h => oU.bijective_dualityMap_of_isEmpty hn F h, fun p _ =>
    (isZero_singularCohomology_of_isEmpty ℤ₀ ℤ F (TopCat.of U) p).of_iso
      (compactSupportCohomologyIsoOfCompactSpace p)⟩

/-- Compact-support Poincaré duality holds on each open subset of an
oriented Hausdorff manifold without boundary. -/
theorem hasCompactSupportDuality_on_open (U : Opens M) :
    HasCompactSupportDuality (o.comap U.isOpenEmbedding') hn F := by
  let P (W : Opens M) := HasCompactSupportDuality (o.comap W.isOpenEmbedding') hn F
  refine mayerVietoris_induction_chartAt_of_monotone_iSup (E := E) P (hasCompactSupportDuality_bot o hn F)
    ?_ (hasCompactSupportDuality_sup o hn F)
    (fun hMono hV => hasCompactSupportDuality_iSup_of_monotone o hn F hMono hV) U
  intro x C hC hCt
  let e := chartAt E x
  let V := e.symm.imageOpens C
  have hV : (V : Set M) ⊆ e.source := fun _ hx => e.symm.imageOpens_subset_target hx
  have himage : e '' (V : Set M) = (C : Set E) := by
    change e '' (e.symm.imageOpens C : Set M) = _
    rw [OpenPartialHomeomorph.coe_imageOpens, e.symm_target, OpenPartialHomeomorph.symm_symm,
      image_inter_preimage, e.image_source_eq_target, inter_eq_right.mpr hCt]
  have hconv : Convex ℝ (e '' (V : Set M)) := himage.symm ▸ hC
  exact ⟨fun p q h => bijective_dualityMap_of_convex_chart_image e V hV hconv
      (o.comap V.isOpenEmbedding') hn F h,
    fun p hp => isZero_compactSupportCohomology_of_convex_chart_image e V hV hconv F
      (fun he => (Nat.ne_of_gt hp) (he.trans hn))⟩

/-- Compactly supported Poincaré duality for an oriented Hausdorff manifold
without boundary. -/
theorem hasCompactSupportDuality :
    HasCompactSupportDuality o hn F := by
  have hU := hasCompactSupportDuality_on_open o hn F ⊤
  exact ⟨fun p q h => (bijective_dualityMap_comap_top_iff o hn F h).mp (hU.1 p q h),
    fun p hp => (isZero_compactSupportCohomology_top_iff F p).mp (hU.2 p hp)⟩

/-- Capping with the orientation identifies compactly supported cohomology
and singular homology in complementary degrees. -/
theorem bijective_dualityMap (p q : ℕ) (h : p + q = n) :
    Function.Bijective (o.dualityMap hn F p q h) :=
  (hasCompactSupportDuality o hn F).1 p q h

/-- For a compact oriented manifold without boundary, the cap-duality
isomorphism identifies ordinary cohomology and singular homology. -/
def poincareDualityIso [CompactSpace M] (p q : ℕ) (h : p + q = n) :
    (TopCat.of M).singularCohomology ℤ₀ ℤ F p ≅ (toSSet.obj (TopCat.of M)).homology F q := by
  have hiso : IsIso (o.dualityMap hn F p q h) :=
    (ConcreteCategory.isIso_iff_bijective _).2 (bijective_dualityMap o hn F p q h)
  exact (compactSupportCohomologyIsoOfCompactSpace (X := TopCat.of M) p).symm ≪≫
    @asIso _ _ _ _ (o.dualityMap hn F p q h) hiso

end Manifold

end TopComb

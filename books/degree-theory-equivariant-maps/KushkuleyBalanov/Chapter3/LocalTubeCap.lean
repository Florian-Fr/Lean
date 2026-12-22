module

public import KushkuleyBalanov.Chapter3.TubeCap
public import TopComb.Index.EquivHopf.RetractCap

/-!
# Chapter 3, §3.2. The cap calculation in a local trivialization

In a single product chart of a retraction, the normal class caps the ambient
local orientation to the local orientation of the base after projection.
No global trivialization or compactness of the base is needed.
-/

@[expose] public section

noncomputable section

open CategoryTheory TopPair Set Module TauCeti Topology TopComb.EquivHopf
open CartesianMonoidalCategory

namespace KushkuleyBalanov

attribute [local instance] MonoidalPreadditive.monoidalLinearInt

variable {M N E F : Type} [TopologicalSpace M] [TopologicalSpace N]
  (π : C(M, N)) (i : C(N, M)) (hi : Function.LeftInverse π i)
  [NormedAddCommGroup E] [NormedAddCommGroup F]

include hi in
/-- A local chart over the projection takes punctured normal coordinates
off the section. -/
theorem tube_mapsTo_compl (g : C(E, N)) (j : C(F × E, M)) (hj : IsOpenEmbedding j)
    (hzero : ∀ y, j (0, y) = i (g y)) (hπ : ∀ z, π (j z) = g z.2) :
    MapsTo j ((fst (TopCat.of F) (TopCat.of E)) ⁻¹' {0}ᶜ) (range i)ᶜ := by
  rintro z hz ⟨y, hy⟩
  have he : y = g z.2 := (hi y).symm.trans ((congrArg π hy).trans (hπ z))
  subst y
  exact hz (congrArg Prod.fst (hj.injective ((hzero z.2).trans hy)).symm)

variable [T2Space M] [T2Space N]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E N]
  [NormedSpace ℝ F] [FiniteDimensional ℝ F] [ChartedSpace (F × E) M]
  (s : HomologicalOrientation F F (finrank ℝ F))
  (o : HomologicalOrientation N E (finrank ℝ E))
  (w : HomologicalOrientation M (F × E) (finrank ℝ (F × E)))
  (x : N) (g : C(E, N)) (hg : IsOpenEmbedding g) (hx : g 0 = x)
  (j : C(F × E, M)) (hj : IsOpenEmbedding j)
  (hzero : ∀ y, j (0, y) = i (g y)) (hπ : ∀ z, π (j z) = g z.2)
  (t : (ofSubset (X := TopCat.of M) (range i)ᶜ).singularCohomology intCoeff ℤ intCoeff
    (finrank ℝ F))
  (ht : TopPair.singularCohomologyMap
    (ofSubsetMap (TopCat.ofHom j) (tube_mapsTo_compl π i hi g j hj hzero hπ)) (finrank ℝ F) t =
    TopPair.singularCohomologyMap
      (ofSubsetMap (fst (TopCat.of F) (TopCat.of E)) (mapsTo_preimage _ {0}ᶜ)) (finrank ℝ F)
      ((s 0).cohomologyClass (chartAt F 0) (mem_chart_source F 0)))
  (hc : CupOriented Module.finrank_prod.symm (s 0) (o.comap hg 0) (w.comap hj (0, 0)))

include hx ht hc in
/-- The projected cap formula for a point of a locally trivial tube. Only
the chart at the given point enters the hypotheses. -/
theorem retractPointCapProj_orientation :
    retractPointCapProj π i hi x Module.finrank_prod.symm t (w (i x)).val = (o x).val := by
  subst x
  have hv : MapsTo j ((snd (TopCat.of F) (TopCat.of E)) ⁻¹' {0}ᶜ) (π ⁻¹' {g 0}ᶜ) := by
    intro z hz
    exact fun he => hz (hg.injective ((hπ z).symm.trans he))
  have hout : (range j)ᶜ ⊆ (range i)ᶜ ∪ π ⁻¹' {g 0}ᶜ := by
    intro y hy
    exact retractCap_point_compl_subset π i hi (g 0) fun he =>
      hy ⟨(0, 0), (hzero 0).trans (Eq.symm he)⟩
  have hcap (K : Set M) (hK : IsCompact K)
      (he : K = j '' (Prod.mk (0 : F) '' {(0 : E)}))
      (hs : Kᶜ ⊆ (range i)ᶜ ∪ π ⁻¹' {g 0}ᶜ) :
      capOnSupport (retractCapExcisive π i hi isClosed_singleton) hs
          Module.finrank_prod.symm t (w.fundamentalClassOn rfl hK) =
        TopPair.singularHomologyMap (tubeSection j hv) intCoeff (finrank ℝ E)
          (o.comap hg 0).val := by
    subst K
    rw [← (o.comap hg).fundamentalClassOn_singleton rfl 0 isCompact_singleton]
    exact lemma_3_2_tube j _ hv hout s (o.comap hg) w hj isCompact_singleton _ t ht
      (fun y hy => (mem_singleton_iff.mp hy).symm ▸ hc)
  have hz := hcap {i (g 0)} isCompact_singleton
    (by rw [image_singleton, image_singleton, hzero])
    (retractCap_point_compl_subset π i hi (g 0))
  rw [w.fundamentalClassOn_singleton] at hz
  have hs : tubeSection j hv ≫ retractProjection π {g 0} = pointMap hg 0 := by
    apply TopPair.hom_ext_of_fst
    erw [Hom.fst_comp, tubeSection, Hom.fst_comp, productZeroSection, retractProjection,
      pointMap, ofSubsetMap_fst, ofSubsetMap_fst, ofSubsetMap_fst, ofSubsetMap_fst]
    ext y
    exact hπ (0, y)
  unfold retractPointCapProj
  erw [hz, ← ConcreteCategory.comp_apply, ← TopPair.singularHomologyMap_comp, hs]
  exact pointMap_comap_val hg o 0

end KushkuleyBalanov

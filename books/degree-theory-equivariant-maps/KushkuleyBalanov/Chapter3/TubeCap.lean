module

public import KushkuleyBalanov.Chapter3.ProductCap
public import TopComb.Index.EquivHopf.SupportedCap
public import TopComb.Index.EquivHopf.CapNormalization
public import TopComb.Index.EquivHopf.TubeClass

/-!
# Chapter 3, §3.2. The cap formula in an open product tube

An open embedding of a normal-first product into a manifold transports the
supported cap identity. The normal cohomology class is specified by restriction
to the tube, and the sign is fixed by the local cup products over the support.
-/

@[expose] public section

noncomputable section

open CategoryTheory TopPair Set Module TauCeti Topology TopComb.EquivHopf
open CartesianMonoidalCategory

namespace KushkuleyBalanov

attribute [local instance] MonoidalPreadditive.monoidalLinearInt

variable {M N E F : Type} [TopologicalSpace M] [TopologicalSpace N]
  [NormedAddCommGroup F] {U V : Set M} {A : Set N} (j : C(F × N, M))
  (hu : MapsTo j ((fst (TopCat.of F) (TopCat.of N)) ⁻¹' {0}ᶜ) U)
  (hv : MapsTo j ((snd (TopCat.of F) (TopCat.of N)) ⁻¹' Aᶜ) V)
  (hout : (range j)ᶜ ⊆ U ∪ V)

include hu hv hout in
/-- The two ambient relative sets cover the complement of the support. -/
theorem tubeCap_compl_subset : (j '' (Prod.mk (0 : F) '' A))ᶜ ⊆ U ∪ V := by
  intro m hm
  by_cases hr : m ∈ range j
  · obtain ⟨z, rfl⟩ := hr
    exact (hu.union_union hv) (productCap_compl_subset F A (a := z) (fun hz => hm ⟨z, hz, rfl⟩))
  exact hout hr

/-- The zero section followed by the tube map, as a map of pairs. -/
abbrev tubeSection : ofSubset (Aᶜ : Set (TopCat.of N)) ⟶ ofSubset (X := TopCat.of M) V :=
  productZeroSection F A ≫ ofSubsetMap (TopCat.ofHom j) hv

variable [T2Space M] [T2Space N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E N]
  [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [ChartedSpace (F × E) (F × N)] [ChartedSpace (F × E) M]
  (s : HomologicalOrientation F F (finrank ℝ F))
  (o : HomologicalOrientation N E (finrank ℝ E))
  (w : HomologicalOrientation M (F × E) (finrank ℝ (F × E)))
  (hj : IsOpenEmbedding j) (hA : IsCompact A)
  (he : IsExcisiveTriad (X := TopCat.of M) intCoeff U V)
  (t : (ofSubset (X := TopCat.of M) U).singularCohomology intCoeff ℤ intCoeff (finrank ℝ F))
  (ht : TopPair.singularCohomologyMap (ofSubsetMap (TopCat.ofHom j) hu) (finrank ℝ F) t =
    TopPair.singularCohomologyMap
      (ofSubsetMap (fst (TopCat.of F) (TopCat.of N)) (mapsTo_preimage _ {0}ᶜ)) (finrank ℝ F)
      ((s 0).cohomologyClass (chartAt F 0) (mem_chart_source F 0)))
  (hc : ∀ x ∈ A, CupOriented Module.finrank_prod.symm (s 0) (o x) (w.comap hj (0, x)))

include ht hc in
/-- **Lemma 3.2 for a submanifold with an open product tube.** Capping the
ambient fundamental class along the image of a compact set with the normal
class gives the image of the fundamental class of the base along that set. -/
theorem lemma_3_2_tube :
    capOnSupport he (tubeCap_compl_subset j hu hv hout) Module.finrank_prod.symm t
        (w.fundamentalClassOn rfl
          ((hA.image (continuous_const.prodMk continuous_id)).image j.continuous)) =
      TopPair.singularHomologyMap (tubeSection j hv) intCoeff (finrank ℝ E)
        (o.fundamentalClassOn rfl hA) := by
  have hk : IsCompact (Prod.mk (0 : F) '' A) := hA.image (continuous_const.prodMk continuous_id)
  have hr := capOnSupport_naturality (X := F × N) (Y := M) (productCapExcisive hA.isClosed)
    he (productCap_compl_subset F A) (tubeCap_compl_subset j hu hv hout)
    j hu hv (hj.injective.preimage_image _).subset
    (Module.finrank_prod (M := F) (M' := E) (R := ℝ)).symm t
  erw [ht] at hr
  have hz := ConcreteCategory.congr_hom hr ((w.comap hj).fundamentalClassOn rfl hk)
  let a := (s 0).cohomologyClass (chartAt F 0) (mem_chart_source F 0)
  have hp := lemma_3_2_product_of_point o (w.comap hj) a hA
    (fun x hx => pointCapProj_orientation s o (w.comap hj) x (hc x hx))
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hz
  erw [w.localHomologyMap_fundamentalClassOn_comap rfl hj hk] at hz
  change TopPair.singularHomologyMap (ofSubsetMap (TopCat.ofHom j) hv) intCoeff (finrank ℝ E)
    (productCap hA.isClosed Module.finrank_prod.symm a
      ((w.comap hj).fundamentalClassOn rfl hk)) = _ at hz
  erw [hp] at hz
  erw [tubeSection, TopPair.singularHomologyMap_comp]
  exact hz.symm

variable (hcore : IsClosed (tubeCore j))

omit [T2Space M] [T2Space N] [NormedSpace ℝ F] [FiniteDimensional ℝ F] in
/-- Outside the tube every point lies off the zero section. -/
theorem outside_tube (V : Set M) : (range j)ᶜ ⊆ (tubeCore j)ᶜ ∪ V := by
  intro x hx
  exact Or.inl fun ⟨y, hy⟩ => hx ⟨(0, y), hy⟩

include hc in
/-- For a closed zero section, excision supplies the ambient class.
The resulting formula holds relative to any open set containing the part
of the tube over the complement of the support. -/
theorem lemma_3_2_closed_tube (hV : IsOpen V) :
    capOnSupport (X := M) (isExcisiveTriad_of_isOpen intCoeff hcore.isOpen_compl hV)
        (tubeCap_compl_subset j (mapsTo_tubeCore_compl hj) hv (outside_tube j V))
        Module.finrank_prod.symm
        (tubeClass hj hcore ((s 0).cohomologyClass (chartAt F 0) (mem_chart_source F 0)))
        (w.fundamentalClassOn rfl
          ((hA.image (continuous_const.prodMk continuous_id)).image j.continuous)) =
      TopPair.singularHomologyMap (tubeSection j hv) intCoeff (finrank ℝ E)
        (o.fundamentalClassOn rfl hA) :=
  lemma_3_2_tube j (mapsTo_tubeCore_compl hj) hv (outside_tube j V) s o w hj hA _ _
    (tubeClass_restrict hj hcore _) hc

end KushkuleyBalanov

module

public import TopComb.Index.EquivHopf.ProductCapSupport

/-!
# Chapter 3, §3.2. Capping the fundamental class in a trivial tube

Lemma 3.2 (p. 55) in normal-first product coordinates. The base can be
noncompact. The fundamental classes are taken along a compact subset of
the base and its image in the zero section. The compatibility of the
orientations is expressed by projecting the point caps to the base.
-/

@[expose] public section

noncomputable section

open CategoryTheory TopPair Set Module TauCeti TopComb.EquivHopf

namespace KushkuleyBalanov

attribute [local instance] MonoidalPreadditive.monoidalLinearInt

variable {N E F : Type} [TopologicalSpace N] [T2Space N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E N]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [ChartedSpace (F × E) (F × N)]
  (o : HomologicalOrientation N E (finrank ℝ E))
  (w : HomologicalOrientation (F × N) (F × E) (finrank ℝ (F × E)))
  (a : PointClass (0 : F) (finrank ℝ F)) {A : Set N} (hA : IsCompact A)
  (h : ∀ x ∈ A, pointCapProj Module.finrank_prod.symm x a (w (0, x)).val = (o x).val)

include h

/-- Project the supported cap class to the base. It suffices to compare
the restrictions at the points of the compact support. -/
theorem project_productCap_fundamentalClassOn :
    TopPair.singularHomologyMap (productBaseProjection F A) intCoeff (finrank ℝ E)
      (productCap hA.isClosed Module.finrank_prod.symm a
        (w.fundamentalClassOn rfl (hA.image (continuous_const.prodMk continuous_id)))) =
      o.fundamentalClassOn rfl hA := by
  apply o.eq_fundamentalClassOn rfl hA
  intro x hx
  rw [productCap_restrict hA.isClosed hx,
    w.localHomologyRestriction_fundamentalClassOn rfl _ (mem_image_of_mem (Prod.mk (0 : F)) hx)]
  exact h x hx

/-- **Lemma 3.2 in a trivial tube**, assuming the pointwise orientation
identity. The cap lies in homology relative to `F × (N ∖ A)`. It equals
the image under the zero section of the fundamental class along `A`. -/
theorem lemma_3_2_product_of_point :
    productCap hA.isClosed Module.finrank_prod.symm a
        (w.fundamentalClassOn rfl (hA.image (continuous_const.prodMk continuous_id))) =
      TopPair.singularHomologyMap (productZeroSection F A) intCoeff (finrank ℝ E)
        (o.fundamentalClassOn rfl hA) := by
  rw [← project_productCap_fundamentalClassOn o w a hA h]
  exact (ConcreteCategory.congr_hom
    (productBaseProjectionIso F A (finrank ℝ E)).hom_inv_id _).symm

end KushkuleyBalanov

module

public import KushkuleyBalanov.Chapter3.ProductCap
public import TopComb.Index.EquivHopf.OrderedProduct

/-!
# Chapter 3, §3.2. The Thom cap identity on the product of a normal space and a manifold

The normal coordinate comes first. The ordered local cup products determine
the ambient orientation uniquely. With this orientation the same formula holds
for every compact support in the base, including disconnected supports.
-/

@[expose] public section

noncomputable section

open CategoryTheory TopPair Set Module TauCeti TopComb.EquivHopf

namespace KushkuleyBalanov

attribute [local instance] MonoidalPreadditive.monoidalLinearInt prodModel

variable {N E F : Type} [TopologicalSpace N] [T2Space N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E N]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  (s : HomologicalOrientation F F (finrank ℝ F))
  (o : HomologicalOrientation N E (finrank ℝ E))
  (hf : 0 < finrank ℝ F) (he : 0 < finrank ℝ E)

/-- Orient the product using the normal factor first. -/
def normalFirstOrientation (hf : 0 < finrank ℝ F) (he : 0 < finrank ℝ E) :
    HomologicalOrientation (F × N) (F × E) (finrank ℝ (F × E)) :=
  (existsUnique_cupOriented s o hf he Module.finrank_prod.symm).exists.choose

/-- This orientation works for all local normal and tangential duals. -/
theorem normalFirstOrientation_pairing (y : F) (x : N) :
    CupOriented Module.finrank_prod.symm (s y) (o x)
      (normalFirstOrientation s o hf he (y, x)) :=
  (existsUnique_cupOriented s o hf he Module.finrank_prod.symm).exists.choose_spec y x

/-- **Lemma 3.2 for a product.** Capping with the normal generator pulled
back along the first projection gives the image of the fundamental class
along A under the zero section. The base need not be compact or connected. -/
theorem lemma_3_2_product {A : Set N} (hA : IsCompact A) :
    productCap hA.isClosed Module.finrank_prod.symm
      ((s 0).cohomologyClass (chartAt F 0) (mem_chart_source F 0))
      ((normalFirstOrientation s o hf he).fundamentalClassOn rfl
        (hA.image (continuous_const.prodMk continuous_id))) =
    TopPair.singularHomologyMap (productZeroSection F A) intCoeff (finrank ℝ E)
      (o.fundamentalClassOn rfl hA) :=
  lemma_3_2_product_of_point o _ _ hA fun x _ =>
    pointCapProj_orientation s o _ x (normalFirstOrientation_pairing s o hf he 0 x)

end KushkuleyBalanov

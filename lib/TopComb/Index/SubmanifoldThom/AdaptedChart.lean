module

public import TopComb.Index.SubmanifoldThom.OpenSupport
public import TopComb.Index.EquivHopf.OrderedProduct
public import TopComb.Index.EquivHopf.NormalChart
public import TopComb.Index.EquivHopf.ProductCapSupport
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-!
# Positive charts adapted to a submanifold

Let `i : N → M` be an embedding of an oriented manifold modelled on `E` into an oriented manifold
modelled on `F × E`. A chart `j : F × E → M` is adapted to `N` if it meets `N` exactly in
`{0} × E`. Together with an orientation of the normal space `F` it is positive if the orientation
of `M` is the product of the normal and the tangential orientation, in this order. A class of
`(M, M ∖ N)` in the degree of the codimension has a value on the normal fibre of such a chart.

The second part treats the linear model `F × E`: positivity at the origin implies positivity
everywhere, and the cap product of the product orientation with the generator of the normal space is
the orientation of `E`.
-/

@[expose] public section

noncomputable section

open CategoryTheory TopPair Set Module TauCeti Topology TopComb.EquivHopf
open CartesianMonoidalCategory

namespace TopComb.SubmanifoldThom

attribute [local instance] MonoidalPreadditive.monoidalLinearInt

variable {M N E F : Type} [TopologicalSpace M] [TopologicalSpace N] [T2Space M] [T2Space N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E N]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [ChartedSpace (F × E) M]

/-- A chart of the ambient manifold adapted to a submanifold, with an orientation of the normal
space for which it is positive: the ambient orientation is the ordered product of the normal and
the tangential orientation. -/
structure AdaptedChart (i : C(N, M)) (o : HomologicalOrientation N E (finrank ℝ E))
    (w : HomologicalOrientation M (F × E) (finrank ℝ (F × E))) (x : N) where
  /-- The orientation of the normal space. -/
  s : HomologicalOrientation F F (finrank ℝ F)
  /-- The chart of the submanifold. -/
  g : C(E, N)
  isOpenEmbedding_g : IsOpenEmbedding g
  center : g 0 = x
  /-- The chart of the ambient manifold, with the normal coordinate first. -/
  j : C(F × E, M)
  isOpenEmbedding_j : IsOpenEmbedding j
  zero : ∀ y, j (0, y) = i (g y)
  off : ∀ z : F × E, z.1 ≠ 0 → j z ∉ range i
  pos : CupOriented Module.finrank_prod.symm (s 0) (o.comap isOpenEmbedding_g 0)
    (w.comap isOpenEmbedding_j (0, 0))

/-- A class in the degree of the dimension is determined by its value on an orientation. -/
theorem pointClass_eq_zsmul (s : LocalOrientation F 0 (finrank ℝ F))
    (b : PointClass (0 : F) (finrank ℝ F)) :
    b = ((pointPair (0 : F)).singularKronecker ℤ (finrank ℝ F) b s.val).down •
      s.cohomologyClass (chartAt F 0) (mem_chart_source F 0) := by
  apply s.cohomology_ext (chartAt F 0) (mem_chart_source F 0)
  rw [map_zsmul, ModuleCat.hom_zsmul, LinearMap.smul_apply, s.kronecker_cohomologyClass]
  apply ULift.down_injective
  simp

/-- Evaluation of a pulled back point class on the restriction of an orientation. -/
theorem kronecker_comap_of_eq {f : C(F, F)} (hf : IsOpenEmbedding f)
    (s : HomologicalOrientation F F (finrank ℝ F)) {x y : F} (hy : f x = y)
    (hm : MapsTo f {x}ᶜ {y}ᶜ) (b : PointClass y (finrank ℝ F)) :
    (pointPair x).singularKronecker ℤ (finrank ℝ F)
        (TopPair.singularCohomologyMap (ofSubsetMap (TopCat.ofHom f) hm) (finrank ℝ F) b)
        (s.comap hf x).val =
      (pointPair y).singularKronecker ℤ (finrank ℝ F) b (s y).val := by
  subst y
  exact kronecker_comap_point hf s x b

namespace AdaptedChart

variable {i : C(N, M)} {o : HomologicalOrientation N E (finrank ℝ E)}
  {w : HomologicalOrientation M (F × E) (finrank ℝ (F × E))} {x : N}
  (c : AdaptedChart i o w x)

/-- Off the zero section the chart avoids the submanifold. -/
theorem mapsTo_off (c : AdaptedChart i o w x) :
    MapsTo c.j ((fst (TopCat.of F) (TopCat.of E)) ⁻¹' {0}ᶜ) (range i)ᶜ :=
  fun z hz => c.off z hz

/-- The normal fibre of the chart at its centre, as a map of pairs. -/
def fibre : pointPair (0 : F) ⟶ ofSubset (X := TopCat.of M) (range i)ᶜ :=
  normalChartFibre c.j c.mapsTo_off

/-- The value of a class on the oriented normal fibre of the chart. -/
def value (t : (ofSubset (X := TopCat.of M) (range i)ᶜ).singularCohomology intCoeff ℤ intCoeff
    (finrank ℝ F)) : ℤ :=
  ((pointPair (0 : F)).singularKronecker ℤ (finrank ℝ F)
    (TopPair.singularCohomologyMap c.fibre (finrank ℝ F) t) (c.s 0).val).down

variable (t : (ofSubset (X := TopCat.of M) (range i)ᶜ).singularCohomology intCoeff ℤ intCoeff
    (finrank ℝ F))

/-- The restriction of a class to the normal fibre is a multiple of the generator. -/
theorem fibre_eq : TopPair.singularCohomologyMap c.fibre (finrank ℝ F) t =
    c.value t • (c.s 0).cohomologyClass (chartAt F 0) (mem_chart_source F 0) :=
  pointClass_eq_zsmul _ _

end AdaptedChart

/-! ### The linear model -/

section Model

variable (E F)

/-- The zero section of the linear model. -/
def modelSection : C(E, F × E) := ⟨Prod.mk 0, by fun_prop⟩

/-- The projection of the linear model. -/
def modelProjection : C(F × E, E) := ContinuousMap.snd

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedSpace ℝ F] [FiniteDimensional ℝ F] in
theorem model_leftInverse :
    Function.LeftInverse (modelProjection E F) (modelSection E F) := fun _ => rfl

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedSpace ℝ F] [FiniteDimensional ℝ F] in
theorem range_modelSection : range (modelSection E F) = Prod.fst ⁻¹' {0} := by
  ext z
  exact ⟨fun ⟨_, hy⟩ => hy ▸ rfl, fun hz => ⟨z.2, Prod.ext (Eq.symm hz) rfl⟩⟩

/-- The contraction of the normal coordinate. -/
def modelContraction : ((modelSection E F).comp (modelProjection E F)).Homotopy
    (ContinuousMap.id (F × E)) where
  toFun := fun z => ((z.1 : ℝ) • z.2.1, z.2.2)
  continuous_toFun := by fun_prop
  map_zero_left _ := Prod.ext (zero_smul _ _) rfl
  map_one_left _ := Prod.ext (one_smul _ _) rfl

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedSpace ℝ F] [FiniteDimensional ℝ F] in
theorem mapsTo_modelSection_compl :
    MapsTo (𝟙 (TopCat.of (F × E))) (range (modelSection E F))ᶜ
      ((fst (TopCat.of F) (TopCat.of E)) ⁻¹' {0}ᶜ) := fun _ hz h =>
  hz ((range_modelSection E F).symm ▸ h)

variable {E F}

/-- The class of the linear model given by a class of the normal space. -/
def modelClass (b : PointClass (0 : F) (finrank ℝ F)) :
    (ofSubset (X := TopCat.of (F × E)) (range (modelSection E F))ᶜ).singularCohomology
      intCoeff ℤ intCoeff (finrank ℝ F) :=
  TopPair.singularCohomologyMap (ofSubsetMap _ (mapsTo_modelSection_compl E F)) _
    (TopPair.singularCohomologyMap
      (ofSubsetMap (fst (TopCat.of F) (TopCat.of E)) (mapsTo_preimage _ {0}ᶜ)) _ b)

/-- The ordered product orientation of the linear model, for its standard atlas. -/
theorem exists_cupOriented_model (hE : 0 < finrank ℝ E) (hF : 0 < finrank ℝ F)
    (s : HomologicalOrientation F F (finrank ℝ F))
    (o : HomologicalOrientation E E (finrank ℝ E)) :
    ∃ w : HomologicalOrientation (F × E) (F × E) (finrank ℝ (F × E)),
      ∀ v y, CupOriented Module.finrank_prod.symm (s v) (o y) (w (v, y)) := by
  have key : ∀ C : ChartedSpace (F × E) (F × E), prodModel = C →
      letI := C
      ∃ w : HomologicalOrientation (F × E) (F × E) (finrank ℝ (F × E)),
        ∀ v y, CupOriented Module.finrank_prod.symm (s v) (o y) (w (v, y)) := by
    rintro _ rfl
    exact exists_cupOriented_linear hF hE s o Module.finrank_prod.symm
  exact key _ chartedSpaceSelf_prod

/-- In the linear model positivity at the origin implies positivity everywhere. -/
theorem cupOriented_model (hE : 0 < finrank ℝ E) (hF : 0 < finrank ℝ F)
    {s : HomologicalOrientation F F (finrank ℝ F)}
    {o : HomologicalOrientation E E (finrank ℝ E)}
    {w : HomologicalOrientation (F × E) (F × E) (finrank ℝ (F × E))}
    (h : CupOriented Module.finrank_prod.symm (s 0) (o 0) (w (0, 0))) (v : F) (y : E) :
    CupOriented Module.finrank_prod.symm (s v) (o y) (w (v, y)) := by
  obtain ⟨w', hw'⟩ := exists_cupOriented_model hE hF s o
  have he : w = w' := HomologicalOrientation.eq_of_apply_eq (x := ((0 : F), (0 : E)))
    (CupOriented.unique h (hw' 0 0))
  rw [he]
  exact hw' v y

/-- The cap product of the local orientation of the linear model with the normal generator. -/
theorem retractPointCapProj_model (hE : 0 < finrank ℝ E) (hF : 0 < finrank ℝ F)
    {s : HomologicalOrientation F F (finrank ℝ F)}
    {o : HomologicalOrientation E E (finrank ℝ E)}
    {w : HomologicalOrientation (F × E) (F × E) (finrank ℝ (F × E))}
    (h : CupOriented Module.finrank_prod.symm (s 0) (o 0) (w (0, 0))) (y : E) :
    retractPointCapProj (modelProjection E F) (modelSection E F) (model_leftInverse E F) y
        Module.finrank_prod.symm
        (modelClass ((s 0).cohomologyClass (chartAt F 0) (mem_chart_source F 0)))
        (w (modelSection E F y)).val = (o y).val := by
  have hp := pointCapProj_orientation s o w y (cupOriented_model hE hF h 0 y)
  have hv : MapsTo (ContinuousMap.id (F × E)) (modelProjection E F ⁻¹' {y}ᶜ)
      ((snd (TopCat.of F) (TopCat.of E)) ⁻¹' {y}ᶜ) := fun _ hx => hx
  have hn := capOnSupport_naturality
    (retractCapExcisive (modelProjection E F) (modelSection E F) (model_leftInverse E F)
      (isClosed_singleton (x := y)))
    (productCapExcisive (isClosed_singleton (x := y)))
    (retractCap_point_compl_subset _ _ (model_leftInverse E F) y)
    (K' := {((0 : F), y)}) (point_compl_subset (0 : F) y) (ContinuousMap.id (F × E))
    (mapsTo_modelSection_compl E F) hv (subset_refl _)
    (Module.finrank_prod (R := ℝ) (M := F) (M' := E)).symm
    (TopPair.singularCohomologyMap
      (ofSubsetMap (fst (TopCat.of F) (TopCat.of E)) (mapsTo_preimage _ {0}ᶜ)) _
      ((s 0).cohomologyClass (chartAt F 0) (mem_chart_source F 0)))
  have hid : ofSubsetMap (TopCat.ofHom (ContinuousMap.id (F × E))) hv =
      𝟙 (ofSubset (X := TopCat.of (F × E)) (modelProjection E F ⁻¹' {y}ᶜ)) := ofSubsetMap_id hv
  erw [hid, TopPair.singularHomologyMap_id, Category.comp_id, localHomologyMap_id,
    localHomologyRestriction_refl, Category.id_comp] at hn
  refine Eq.trans ?_ hp
  exact congrArg (fun f => TopPair.singularHomologyMap
    (retractProjection (modelProjection E F) {y}) intCoeff (finrank ℝ E)
    (f (w ((0 : F), y)).val)) hn

end Model

end TopComb.SubmanifoldThom

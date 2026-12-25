module

public import TopComb.Index.SubmanifoldThom.AdaptedChart

/-!
# The cap product at a point of a submanifold

Let `N ⊆ M` be oriented manifolds and let `W ⊆ M` be open with `N ∖ {x} ⊆ W`. The cap product of
the local orientation of `M` at `x` with a class of `(M, M ∖ N)` in the degree of the codimension
is the image of the local orientation of `N` in the homology of `(M, W)`, multiplied by the value
of the class on the normal fibre of any positive adapted chart at `x`.
-/

@[expose] public section

noncomputable section

open CategoryTheory TopPair Set Module TauCeti Topology TopComb.EquivHopf
open CartesianMonoidalCategory

namespace TopComb.SubmanifoldThom

attribute [local instance] MonoidalPreadditive.monoidalLinearInt

/-- The cap product with supports is linear in the cohomology class. -/
theorem capOnSupport_zsmul {X : Type} [TopologicalSpace X] {U V K : Set X} {p q n : ℕ}
    (he : IsExcisiveTriad (X := TopCat.of X) intCoeff U V) (hs : Kᶜ ⊆ U ∪ V) (h : p + q = n)
    (m : ℤ) (a : (ofSubset (X := TopCat.of X) U).singularCohomology intCoeff ℤ intCoeff p)
    (z : (localHomology intCoeff K n : ModuleCat ℤ)) :
    capOnSupport he hs h (m • a) z = m • capOnSupport he hs h a z := by
  unfold capOnSupport
  rw [map_zsmul, Preadditive.comp_zsmul]
  rfl

variable {M N E F : Type} [TopologicalSpace M] [TopologicalSpace N] [T2Space M] [T2Space N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E N]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [ChartedSpace (F × E) M]

/-- An open embedding carries the fundamental class along a compact set to the fundamental class
along its image; the image is given by an equation. -/
theorem localHomologyMap_fundamentalClassOn_of_eq {P : Type} [TopologicalSpace P] [T2Space P]
    [ChartedSpace E P] {f : C(P, N)} (hf : IsOpenEmbedding f)
    (o : HomologicalOrientation N E (finrank ℝ E)) {K : Set P} (hK : IsCompact K)
    {K' : Set N} (hK' : IsCompact K') (he : K' = f '' K) (hk : f ⁻¹' K' ⊆ K) :
    localHomologyMap intCoeff f hk (finrank ℝ E) ((o.comap hf).fundamentalClassOn rfl hK) =
      o.fundamentalClassOn rfl hK' := by
  subst he
  exact o.localHomologyMap_fundamentalClassOn_comap rfl hf hK

variable {i : C(N, M)} {o : HomologicalOrientation N E (finrank ℝ E)}
  {w : HomologicalOrientation M (F × E) (finrank ℝ (F × E))} {x : N}

namespace AdaptedChart

variable (c : AdaptedChart i o w x)
  (t : (ofSubset (X := TopCat.of M) (range i)ᶜ).singularCohomology intCoeff ℤ intCoeff
    (finrank ℝ F))

/-- The chart as a map of pairs from the linear model. -/
theorem mapsTo_range_compl : MapsTo c.j (range (modelSection E F))ᶜ (range i)ᶜ := fun _ hz =>
  c.mapsTo_off (mapsTo_modelSection_compl E F hz)

/-- In the coordinates of the chart the class is a multiple of the class of the linear model. -/
theorem pullback_eq :
    TopPair.singularCohomologyMap (ofSubsetMap (TopCat.ofHom c.j) c.mapsTo_range_compl)
        (finrank ℝ F) t =
      c.value t • modelClass ((c.s 0).cohomologyClass (chartAt F 0) (mem_chart_source F 0)) := by
  have h := normalChart_restrict_of_fibre c.j c.mapsTo_off t _ (c.fibre_eq t)
  have hc : ofSubsetMap (TopCat.ofHom c.j) c.mapsTo_range_compl =
      ofSubsetMap (𝟙 (TopCat.of (F × E))) (mapsTo_modelSection_compl E F) ≫
        ofSubsetMap (TopCat.ofHom c.j) c.mapsTo_off :=
    (ofSubsetMap_comp_ofSubsetMap_of_comp_eq (mapsTo_modelSection_compl E F) c.mapsTo_off
      c.mapsTo_range_compl (Category.id_comp _)).symm
  rw [hc, TopPair.singularCohomologyMap_comp_apply, h, modelClass, map_zsmul]
  exact map_zsmul _ _ _

/-- **The cap product at a point of a submanifold.** For every open `W ⊆ M` containing `N ∖ {x}`
the cap product of the local orientation of `M` at `x` with a class `t` of `(M, M ∖ N)` is the
image of the local orientation of `N` in the homology of `(M, W)`, times the value of `t` on the
normal fibre of the chart. -/
theorem capOnSupport_point (hE : 0 < finrank ℝ E) (hF : 0 < finrank ℝ F)
    {W : Set M} (hWo : IsOpen W) (hW : MapsTo i {x}ᶜ W)
    (he : IsExcisiveTriad (X := TopCat.of M) intCoeff (range i)ᶜ W) :
    capOnSupport he (compl_image_subset hW) Module.finrank_prod.symm t
        (w.fundamentalClassOn rfl (isCompact_singleton.image i.continuous)) =
      c.value t • TopPair.singularHomologyMap (sectionPairMap i hW) intCoeff (finrank ℝ E)
        (o.fundamentalClassOn rfl isCompact_singleton) := by
  have hgx : ∀ y, y ≠ 0 → c.g y ≠ x := fun y hy h =>
    hy (c.isOpenEmbedding_g.injective (h.trans c.center.symm))
  have hW' : MapsTo (modelSection E F) {0}ᶜ (c.j ⁻¹' W) := fun y hy => by
    change c.j (0, y) ∈ W
    rw [c.zero]
    exact hW (hgx y hy)
  have he' : IsExcisiveTriad (X := TopCat.of (F × E)) intCoeff (range (modelSection E F))ᶜ
      (c.j ⁻¹' W) :=
    isExcisiveTriad_of_isOpen intCoeff ((model_leftInverse E F).isClosed_range
      (modelProjection E F).continuous (modelSection E F).continuous).isOpen_compl
      (hWo.preimage c.j.continuous)
  have hm := capOnSupport_fundamentalClassOn (modelProjection E F) (modelSection E F)
    (model_leftInverse E F) (modelContraction E F)
    (fun t y => Prod.ext (smul_zero _) rfl) (o.comap c.isOpenEmbedding_g)
    (w.comap c.isOpenEmbedding_j) _ (retractPointCapProj_model hE hF c.pos)
    (isCompact_singleton (x := (0 : E))) (hWo.preimage c.j.continuous) hW' he'
  have himg : i '' {x} = c.j '' (modelSection E F '' {0}) := by
    rw [image_singleton, image_singleton, image_singleton]
    change {i x} = {c.j (0, 0)}
    rw [c.zero, c.center]
  have hk : c.j ⁻¹' (i '' {x}) ⊆ modelSection E F '' {0} := by
    rw [himg, c.isOpenEmbedding_j.injective.preimage_image]
  have hn := ConcreteCategory.congr_hom (capOnSupport_naturality he' he
    (compl_image_subset hW') (compl_image_subset hW) c.j c.mapsTo_range_compl
    (mapsTo_preimage c.j W) hk (Module.finrank_prod (R := ℝ) (M := F) (M' := E)).symm t)
    ((w.comap c.isOpenEmbedding_j).fundamentalClassOn rfl
      (isCompact_singleton.image (modelSection E F).continuous))
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
    localHomologyMap_fundamentalClassOn_of_eq c.isOpenEmbedding_j w _
      (isCompact_singleton.image i.continuous) himg hk, c.pullback_eq, capOnSupport_zsmul, hm,
    map_zsmul] at hn
  rw [← hn]
  congr 1
  have hg : c.g ⁻¹' {x} ⊆ {0} := fun y hy => by_contra fun h => hgx y h hy
  rw [← localHomologyMap_fundamentalClassOn_of_eq c.isOpenEmbedding_g o isCompact_singleton
    isCompact_singleton (by rw [image_singleton, c.center]) hg, localHomologyMap_def]
  have sq : sectionPairMap (modelSection E F) hW' ≫
      ofSubsetMap (TopCat.ofHom c.j) (mapsTo_preimage c.j W) =
      ofSubsetMap (TopCat.ofHom c.g) ((mapsTo_preimage c.g {x}ᶜ).mono_left
        (compl_subset_compl.mpr hg)) ≫ sectionPairMap i hW :=
    ofSubsetMap_comp_ofSubsetMap_eq _ _ _ _ (by ext y; exact c.zero y)
  have sq' := congrArg (fun f => TopPair.singularHomologyMap f intCoeff (finrank ℝ E)) sq
  simp only [TopPair.singularHomologyMap_comp] at sq'
  exact ConcreteCategory.congr_hom sq' _

end AdaptedChart

end TopComb.SubmanifoldThom

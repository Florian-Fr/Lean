module

public import TopComb.Index.SubmanifoldThom.PointCap

/-!
# The value of a class on the normal fibre does not depend on the chart

Two positive adapted charts of an oriented submanifold at the same point give the same value to
every class of `(M, M ∖ N)` in the degree of the codimension. After shrinking one of the charts,
both are compared in the coordinates of the other one, where the cap product relative to the
complement of the normal fibre detects the value.
-/

@[expose] public section

noncomputable section

open CategoryTheory TopPair Set Module TauCeti Topology TopComb.EquivHopf
open CartesianMonoidalCategory

namespace TopComb.SubmanifoldThom

attribute [local instance] MonoidalPreadditive.monoidalLinearInt

section Model

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- A normed space embeds openly in each ball about the origin, fixing the origin. -/
theorem exists_isOpenEmbedding_ball (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] {r : ℝ}
    (hr : 0 < r) :
    ∃ ρ : C(V, V), IsOpenEmbedding ρ ∧ ρ 0 = 0 ∧ ∀ v, ρ v ∈ Metric.ball 0 r := by
  let e := OpenPartialHomeomorph.univBall (0 : V) r
  have he : IsOpenEmbedding e :=
    e.isOpenEmbedding (OpenPartialHomeomorph.univBall_source _ _)
  refine ⟨⟨e, he.continuous⟩, he, OpenPartialHomeomorph.univBall_apply_zero _ _, fun v => ?_⟩
  have h := e.map_source (x := v) (by simp [e])
  rwa [OpenPartialHomeomorph.univBall_target _ hr] at h

/-- Positivity in the linear model is preserved by products of open embeddings. -/
theorem cupOriented_comap_model {f : C(F, F)} {g : C(E, E)}
    (hf : IsOpenEmbedding f) (hg : IsOpenEmbedding g)
    (s : HomologicalOrientation F F (finrank ℝ F))
    (o : HomologicalOrientation E E (finrank ℝ E))
    (w : HomologicalOrientation (F × E) (F × E) (finrank ℝ (F × E))) (v : F) (y : E)
    (h : CupOriented Module.finrank_prod.symm (s (f v)) (o (g y)) (w (f v, g y))) :
    CupOriented Module.finrank_prod.symm (s.comap hf v) (o.comap hg y)
      (w.comap (hf.prodMap hg) (v, y)) := by
  have key : ∀ C : ChartedSpace (F × E) (F × E), prodModel = C →
      letI := C
      ∀ w : HomologicalOrientation (F × E) (F × E) (finrank ℝ (F × E)),
        CupOriented Module.finrank_prod.symm (s (f v)) (o (g y)) (w (f v, g y)) →
        CupOriented Module.finrank_prod.symm (s.comap hf v) (o.comap hg y)
          (w.comap (hf.prodMap hg) (v, y)) := by
    rintro _ rfl w h
    exact CupOriented.comap hf hg s o w v y h
  exact key _ chartedSpaceSelf_prod w h

/-- The identity as an adapted chart of the linear model. -/
def modelChart {s : HomologicalOrientation F F (finrank ℝ F)}
    {o : HomologicalOrientation E E (finrank ℝ E)}
    {w : HomologicalOrientation (F × E) (F × E) (finrank ℝ (F × E))}
    (h : CupOriented Module.finrank_prod.symm (s 0) (o 0) (w (0, 0))) :
    AdaptedChart (modelSection E F) o w 0 where
  s := s
  g := ContinuousMap.id E
  isOpenEmbedding_g := IsOpenEmbedding.id
  center := rfl
  j := ContinuousMap.id (F × E)
  isOpenEmbedding_j := IsOpenEmbedding.id
  zero _ := rfl
  off z hz := by
    rw [range_modelSection]
    exact hz
  pos := by
    have ho : o.comap (j := ContinuousMap.id E) IsOpenEmbedding.id = o := o.comap_id
    have hw : w.comap (j := ContinuousMap.id (F × E)) IsOpenEmbedding.id = w := w.comap_id
    rw [ho, hw]
    exact h

/-- In the linear model all positive charts at the origin give the same value. -/
theorem value_modelChart (hE : 0 < finrank ℝ E) (hF : 0 < finrank ℝ F)
    {s : HomologicalOrientation F F (finrank ℝ F)}
    {o : HomologicalOrientation E E (finrank ℝ E)}
    {w : HomologicalOrientation (F × E) (F × E) (finrank ℝ (F × E))}
    (h : CupOriented Module.finrank_prod.symm (s 0) (o 0) (w (0, 0)))
    (c : AdaptedChart (modelSection E F) o w 0)
    (t : (ofSubset (X := TopCat.of (F × E)) (range (modelSection E F))ᶜ).singularCohomology
      intCoeff ℤ intCoeff (finrank ℝ F)) :
    c.value t = (modelChart h).value t := by
  let W : Set (F × E) := modelProjection E F ⁻¹' {0}ᶜ
  have hWo : IsOpen W := isClosed_singleton.isOpen_compl.preimage (modelProjection E F).continuous
  have hW : MapsTo (modelSection E F) {0}ᶜ W := fun _ hy => hy
  have he : IsExcisiveTriad (X := TopCat.of (F × E)) intCoeff (range (modelSection E F))ᶜ W :=
    retractCapExcisive _ _ (model_leftInverse E F) isClosed_singleton
  have h₁ := (c.capOnSupport_point t hE hF hWo hW he).symm.trans
    ((modelChart h).capOnSupport_point t hE hF hWo hW he)
  have h₂ := congrArg (TopPair.singularHomologyMap (retractProjection (modelProjection E F) {0})
    intCoeff (finrank ℝ E)) h₁
  have hid : sectionPairMap (modelSection E F) hW ≫ retractProjection (modelProjection E F) {0} =
      𝟙 (ofSubset (X := TopCat.of E) {0}ᶜ) := by
    rw [← ofSubsetMap_id (B := ({0}ᶜ : Set (TopCat.of E))) fun _ hx => hx]
    exact ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _ _ (by ext x; rfl)
  rw [map_zsmul, map_zsmul, ← ConcreteCategory.comp_apply, ← TopPair.singularHomologyMap_comp,
    hid, TopPair.singularHomologyMap_id, ConcreteCategory.id_apply,
    o.fundamentalClassOn_singleton] at h₂
  exact o.zsmul_left_injective rfl 0 h₂

/-- The normal coordinate of the central normal fibre of a chart of the linear model. -/
def normalCoordinate {o : HomologicalOrientation E E (finrank ℝ E)}
    {w : HomologicalOrientation (F × E) (F × E) (finrank ℝ (F × E))}
    (c : AdaptedChart (modelSection E F) o w 0) : C(F, F) :=
  ⟨fun v => (c.j (v, 0)).1, by fun_prop⟩

/-- The normal coordinate vanishes only at the origin. -/
theorem mapsTo_normalCoordinate {o : HomologicalOrientation E E (finrank ℝ E)}
    {w : HomologicalOrientation (F × E) (F × E) (finrank ℝ (F × E))}
    (c : AdaptedChart (modelSection E F) o w 0) : MapsTo (normalCoordinate c) {0}ᶜ {0}ᶜ :=
  fun v hv h => c.off (v, 0) hv ((range_modelSection E F).symm ▸ h)

/-- The value of a class of the linear model, read in the normal space. -/
theorem value_modelClass_eq {o : HomologicalOrientation E E (finrank ℝ E)}
    {w : HomologicalOrientation (F × E) (F × E) (finrank ℝ (F × E))}
    (c : AdaptedChart (modelSection E F) o w 0) (b : PointClass (0 : F) (finrank ℝ F)) :
    c.value (modelClass b) = ((pointPair (0 : F)).singularKronecker ℤ (finrank ℝ F)
      (TopPair.singularCohomologyMap (ofSubsetMap (TopCat.ofHom (normalCoordinate c))
        (mapsTo_normalCoordinate c)) (finrank ℝ F) b) (c.s 0).val).down := by
  have h₁ : c.fibre ≫ ofSubsetMap _ (mapsTo_modelSection_compl E F) =
      ofSubsetMap (X := TopCat.of F) (Y := TopCat.of (F × E)) (B := {0}ᶜ)
        (B' := (fst (TopCat.of F) (TopCat.of E)) ⁻¹' {0}ᶜ)
        (TopCat.ofHom ⟨fun v => c.j (v, 0), by fun_prop⟩) (mapsTo_normalCoordinate c) :=
    ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _ _ (Category.comp_id _)
  have h₂ : ofSubsetMap (X := TopCat.of F) (Y := TopCat.of (F × E)) (B := {0}ᶜ)
        (B' := (fst (TopCat.of F) (TopCat.of E)) ⁻¹' {0}ᶜ)
        (TopCat.ofHom ⟨fun v => c.j (v, 0), by fun_prop⟩) (mapsTo_normalCoordinate c) ≫
      ofSubsetMap (fst (TopCat.of F) (TopCat.of E)) (mapsTo_preimage _ {0}ᶜ) =
      ofSubsetMap (TopCat.ofHom (normalCoordinate c)) (mapsTo_normalCoordinate c) :=
    ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _ _ rfl
  unfold AdaptedChart.value modelClass
  erw [← TopPair.singularCohomologyMap_comp_apply, h₁, ← TopPair.singularCohomologyMap_comp_apply,
    h₂]

/-- The generator of the linear model has value one in all positive charts at the origin. -/
theorem value_modelClass (hE : 0 < finrank ℝ E) (hF : 0 < finrank ℝ F)
    {s : HomologicalOrientation F F (finrank ℝ F)}
    {o : HomologicalOrientation E E (finrank ℝ E)}
    {w : HomologicalOrientation (F × E) (F × E) (finrank ℝ (F × E))}
    (h : CupOriented Module.finrank_prod.symm (s 0) (o 0) (w (0, 0)))
    (c : AdaptedChart (modelSection E F) o w 0) :
    c.value (modelClass ((s 0).cohomologyClass (chartAt F 0) (mem_chart_source F 0))) = 1 := by
  rw [value_modelChart hE hF h, value_modelClass_eq]
  have hid : ofSubsetMap (TopCat.ofHom (normalCoordinate (modelChart h)))
      (mapsTo_normalCoordinate (modelChart h)) = 𝟙 (pointPair (0 : F)) :=
    ofSubsetMap_id (B := ({0}ᶜ : Set (TopCat.of F))) fun _ hx => hx
  rw [hid, TopPair.singularCohomologyMap_id]
  exact congrArg ULift.down ((s 0).kronecker_cohomologyClass _ _)

end Model

variable {M N E F : Type} [TopologicalSpace M] [TopologicalSpace N] [T2Space M] [T2Space N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E N]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [ChartedSpace (F × E) M]
  {i : C(N, M)} {o : HomologicalOrientation N E (finrank ℝ E)}
  {w : HomologicalOrientation M (F × E) (finrank ℝ (F × E))} {x : N}

namespace AdaptedChart

/-- A positive chart can be shrunk into any neighbourhood of its centre. -/
theorem exists_shrink (hE : 0 < finrank ℝ E) (hF : 0 < finrank ℝ F)
    (c : AdaptedChart i o w x) {Ω : Set M} (hΩ : Ω ∈ 𝓝 (i x)) :
    ∃ (c' : AdaptedChart i o w x) (ρ : C(F, F)) (hρ : IsOpenEmbedding ρ),
      ρ 0 = 0 ∧ c'.s = c.s.comap hρ ∧ (∀ v, c'.j (v, 0) = c.j (ρ v, 0)) ∧
        range c'.j ⊆ Ω := by
  have h0 : c.j (0, 0) = i x := (c.zero 0).trans (congrArg i c.center)
  have hn : c.j ⁻¹' Ω ∈ 𝓝 ((0 : F), (0 : E)) :=
    c.j.continuous.continuousAt.preimage_mem_nhds (h0.symm ▸ hΩ)
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp hn
  obtain ⟨ρ, hρ, hρ0, hρr⟩ := exists_isOpenEmbedding_ball F hr
  obtain ⟨σ, hσ, hσ0, hσr⟩ := exists_isOpenEmbedding_ball E hr
  have hpos := cupOriented_comap_model hρ hσ c.s (o.comap c.isOpenEmbedding_g)
    (w.comap c.isOpenEmbedding_j) 0 0 (cupOriented_model hE hF c.pos _ _)
  refine ⟨{
    s := c.s.comap hρ
    g := c.g.comp σ
    isOpenEmbedding_g := c.isOpenEmbedding_g.comp hσ
    center := (congrArg c.g hσ0).trans c.center
    j := c.j.comp (ρ.prodMap σ)
    isOpenEmbedding_j := c.isOpenEmbedding_j.comp (hρ.prodMap hσ)
    zero := fun y => (congrArg c.j
      (show (ρ 0, σ y) = (0, σ y) from Prod.ext hρ0 rfl)).trans (c.zero (σ y))
    off := fun z hz => c.off _ fun h => hz (hρ.injective (h.trans hρ0.symm))
    pos := ?_ }, ρ, hρ, hρ0, rfl, fun v => congrArg c.j
      (show (ρ v, σ 0) = (ρ v, 0) from Prod.ext rfl hσ0), ?_⟩
  · rw [o.comap_comap c.isOpenEmbedding_g hσ, w.comap_comap c.isOpenEmbedding_j] at hpos
    exact hpos
  · rintro _ ⟨z, rfl⟩
    refine hb ?_
    rw [← ball_prod_same]
    exact ⟨hρr z.1, hσr z.2⟩

/-- A chart with range in another chart, read in the coordinates of the latter. -/
theorem exists_factor (hi : Function.Injective i) (c₀ c : AdaptedChart i o w x)
    (hr : range c.j ⊆ range c₀.j) :
    ∃ κ : AdaptedChart (modelSection E F) (o.comap c₀.isOpenEmbedding_g)
        (w.comap c₀.isOpenEmbedding_j) 0,
      κ.s = c.s ∧ ∀ z, c₀.j (κ.j z) = c.j z := by
  choose k hk using fun z => hr (mem_range_self z)
  have hkc : Continuous k := by
    rw [c₀.isOpenEmbedding_j.isInducing.continuous_iff]
    exact (show c₀.j ∘ k = c.j from funext hk) ▸ c.j.continuous
  have hko : IsOpenEmbedding k := by
    refine (c₀.isOpenEmbedding_j.of_comp_iff k).mp ?_
    exact (show c₀.j ∘ k = c.j from funext hk) ▸ c.isOpenEmbedding_j
  have hk0 (y : E) : (k (0, y)).1 = 0 := by
    by_contra h
    exact c₀.off _ h (by rw [hk, c.zero]; exact mem_range_self _)
  let γ : C(E, E) := ⟨fun y => (k (0, y)).2, by fun_prop⟩
  have hγ (y : E) : k (0, y) = (0, γ y) := Prod.ext (hk0 y) rfl
  have hγg (y : E) : c₀.g (γ y) = c.g y := hi <| by
    rw [← c₀.zero, ← hγ, hk, c.zero]
  have hγo : IsOpenEmbedding γ := by
    refine (c₀.isOpenEmbedding_g.of_comp_iff γ).mp ?_
    exact (show c₀.g ∘ γ = c.g from funext hγg) ▸ c.isOpenEmbedding_g
  refine ⟨{
    s := c.s
    g := γ
    isOpenEmbedding_g := hγo
    center := c₀.isOpenEmbedding_g.injective ((hγg 0).trans (c.center.trans c₀.center.symm))
    j := ⟨k, hkc⟩
    isOpenEmbedding_j := hko
    zero := hγ
    off := fun z hz h => ?_
    pos := ?_ }, rfl, hk⟩
  · obtain ⟨y, hy⟩ := h
    refine c.off z hz ⟨c₀.g y, ?_⟩
    rw [← c₀.zero, ← hk]
    exact congrArg c₀.j hy
  · rw [o.comap_comap_of_comp_eq c₀.isOpenEmbedding_g hγo c.isOpenEmbedding_g (funext hγg),
      w.comap_comap_of_comp_eq c₀.isOpenEmbedding_j hko c.isOpenEmbedding_j (funext hk)]
    exact c.pos

/-- Shrinking the chart does not change the value of a class. -/
theorem value_shrink (c c' : AdaptedChart i o w x) {ρ : C(F, F)} (hρ : IsOpenEmbedding ρ)
    (h0 : ρ 0 = 0) (hs : c'.s = c.s.comap hρ) (hj : ∀ v, c'.j (v, 0) = c.j (ρ v, 0))
    (t : (ofSubset (X := TopCat.of M) (range i)ᶜ).singularCohomology intCoeff ℤ intCoeff
      (finrank ℝ F)) : c'.value t = c.value t := by
  have hm : MapsTo ρ {0}ᶜ {0}ᶜ := fun v hv h => hv (hρ.injective (h.trans h0.symm))
  have hf : c'.fibre = ofSubsetMap (TopCat.ofHom ρ) hm ≫ c.fibre :=
    (ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _ _ (by ext v; exact (hj v).symm)).symm
  unfold value
  rw [hf, TopPair.singularCohomologyMap_comp_apply, hs, kronecker_comap_of_eq hρ c.s h0 hm]

variable (hE : 0 < finrank ℝ E) (hF : 0 < finrank ℝ F) (hi : Function.Injective i)
  (c₀ c : AdaptedChart i o w x)

include hE hF hi

/-- **The value of a class on the normal fibre is the same in all positive charts.** -/
theorem value_eq (t : (ofSubset (X := TopCat.of M) (range i)ᶜ).singularCohomology
    intCoeff ℤ intCoeff (finrank ℝ F)) : c.value t = c₀.value t := by
  have hx : range c₀.j ∈ 𝓝 (i x) := c₀.isOpenEmbedding_j.isOpen_range.mem_nhds
    ⟨(0, 0), (c₀.zero 0).trans (congrArg i c₀.center)⟩
  obtain ⟨c', ρ, hρ, h0, hs, hj, hr⟩ := c.exists_shrink hE hF hx
  obtain ⟨κ, hκ, hκj⟩ := exists_factor hi c₀ c' hr
  let u := TopPair.singularCohomologyMap (R := intCoeff) (k := ℤ) (M := intCoeff)
    (ofSubsetMap (TopCat.ofHom c₀.j) c₀.mapsTo_range_compl) (finrank ℝ F) t
  have h₁ : c'.fibre = κ.fibre ≫ ofSubsetMap (TopCat.ofHom c₀.j) c₀.mapsTo_range_compl :=
    (ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _ _ (by ext v; exact hκj (v, 0))).symm
  have h₂ : c₀.fibre = (modelChart c₀.pos).fibre ≫
      ofSubsetMap (TopCat.ofHom c₀.j) c₀.mapsTo_range_compl :=
    (ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _ _ (by ext v; rfl)).symm
  have h₃ : c'.value t = κ.value u := by
    unfold value
    rw [h₁, TopPair.singularCohomologyMap_comp_apply, hκ]
  have h₄ : c₀.value t = (modelChart c₀.pos).value u := by
    unfold value
    rw [h₂, TopPair.singularCohomologyMap_comp_apply]
    rfl
  rw [← value_shrink c c' hρ h0 hs hj, h₃, h₄, value_modelChart hE hF c₀.pos]

/-- **Comparison of the normal generators of two positive charts.** If `φ` expresses the normal
fibre of the second chart in the first one, it pulls back the generator of the first chart to the
generator of the second one. -/
theorem generator_eq (φ : C(F, F)) (hφ : ∀ v, c₀.j (φ v, 0) = c.j (v, 0))
    (hm : MapsTo φ {0}ᶜ {0}ᶜ) :
    TopPair.singularCohomologyMap (ofSubsetMap (TopCat.ofHom φ) hm) (finrank ℝ F)
        ((c₀.s 0).cohomologyClass (chartAt F 0) (mem_chart_source F 0)) =
      (c.s 0).cohomologyClass (chartAt F 0) (mem_chart_source F 0) := by
  have hx : range c₀.j ∈ 𝓝 (i x) := c₀.isOpenEmbedding_j.isOpen_range.mem_nhds
    ⟨(0, 0), (c₀.zero 0).trans (congrArg i c₀.center)⟩
  obtain ⟨c', ρ, hρ, h0, hs, hj, hr⟩ := c.exists_shrink hE hF hx
  obtain ⟨κ, hκ, hκj⟩ := exists_factor hi c₀ c' hr
  have h1 := value_modelClass hE hF c₀.pos κ
  rw [value_modelClass_eq] at h1
  have hmρ : MapsTo ρ {0}ᶜ {0}ᶜ := fun v hv h => hv (hρ.injective (h.trans h0.symm))
  have hn : ofSubsetMap (TopCat.ofHom (normalCoordinate κ)) (mapsTo_normalCoordinate κ) =
      ofSubsetMap (TopCat.ofHom ρ) hmρ ≫ ofSubsetMap (TopCat.ofHom φ) hm := by
    refine (ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _ _ ?_).symm
    ext v
    have h := c₀.isOpenEmbedding_j.injective
      ((hφ (ρ v)).trans ((hj v).symm.trans (hκj (v, 0)).symm))
    exact congrArg Prod.fst h
  rw [hn, TopPair.singularCohomologyMap_comp_apply, hκ, hs,
    kronecker_comap_of_eq hρ c.s h0 hmρ] at h1
  apply ((c.s 0).eq_cohomologyClass_iff (chartAt F 0) (mem_chart_source F 0) _).mpr
  exact ULift.down_injective h1

end AdaptedChart

end TopComb.SubmanifoldThom

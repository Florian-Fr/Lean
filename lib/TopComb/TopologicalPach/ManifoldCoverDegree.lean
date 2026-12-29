module

public import TopComb.TopologicalPach.Covering
public import TopComb.TopologicalPach.CompactFieldFiniteLoop
public import TauCeti.AlgebraicTopology.Singular.Transfer.Degree
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.IsFundamentalClass
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.OpenEmbedding
public import TauCeti.AlgebraicTopology.Singular.ModuleChains.Basic

@[expose] public section

/-!
# Top-dimensional transfer through a finite covering

Transfer is nonzero in top degree between compact connected manifolds over
the fields for which they admit a fundamental class. To see this without
integral orientability, localize at one sheet: in an open neighborhood
of the basepoint, only the chosen lift of a simplex survives in the local
quotient at the point of that sheet.
-/

noncomputable section
open CategoryTheory Limits AlgebraicTopology HomologicalComplex Simplicial TauCeti
open Set Topology TopologicalSpace Module
open scoped Simplicial
open TopComb.Postnikov (H pull pull_comp)
namespace TopComb.TopologicalPach

set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

variable {k : Type} [Field k]
local notation "𝕜ₘ" => ModuleCat.of k k

/-- The pair of `X` and the complement of the point `x`. -/
abbrev pointPair (X : TopCat.{0}) (x : X) := TopPair.ofSubset ({x}ᶜ : Set X)

/-- A singular simplex avoiding a point is zero in the relative chain group
at that point. -/
theorem pointPair_simplex_quotient_zero {X : TopCat.{0}} {x : X} {n : ℕ}
    (σ : (TopCat.toSSet.obj X) _⦋n⦌)
    (hσ : range (X.toSSetObjEquiv _ σ) ⊆ ({x}ᶜ : Set X)) :
    (TopCat.toSSet.obj X).ιChainComplex (R := 𝕜ₘ) σ ≫
      ((pointPair X x).singularChainComplexπ 𝕜ₘ).f n = 0 := by
  obtain ⟨τ,hτ⟩ := (TopCat.mem_range_toSSet_subtypeVal_iff ({x}ᶜ : Set X) _ σ).2 hσ
  let P := pointPair X x
  change (TopCat.toSSet.obj X).ιChainComplex (R := 𝕜ₘ) σ ≫ (P.singularChainComplexπ 𝕜ₘ).f n = 0
  rw [← hτ, ← SSet.ι_chainComplexMap_f, Category.assoc]
  exact (congrArg (fun f => (TopCat.toSSet.obj P.snd).ιChainComplex (R := 𝕜ₘ) τ ≫ f)
    ((TopPair.toSSetPair.obj P).chainComplex_condition_f 𝕜ₘ n)).trans (comp_zero)

variable {X Y : TopCat.{0}} {p : X ⟶ Y}

/-- The transfer on singular chains descends from the pair at a basepoint to
the pair at any particular point of the covering fibre. -/
def pointChainTransfer (hp : IsCoveringMap p) (hfin : ∀ y, Finite ↥(p ⁻¹' {y})) (x : X) :
    (pointPair Y (p x)).singularChainComplex 𝕜ₘ ⟶ (pointPair X x).singularChainComplex 𝕜ₘ :=
  (CokernelCofork.IsColimit.desc' ((pointPair Y (p x)).isColimitCokernelCoforkSingularChainComplex 𝕜ₘ)
    (hp.singularTransfer hfin 𝕜ₘ ≫ (pointPair X x).singularChainComplexπ 𝕜ₘ) (by
      ext1 n
      apply SSet.chainComplex_hom_ext
      intro σ
      simp only [HomologicalComplex.comp_f, HomologicalComplex.zero_f,
        SSet.ι_chainComplexMap_f_assoc, comp_zero]
      change (TopCat.toSSet.obj Y).ιChainComplex (R := 𝕜ₘ)
        ((TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal ({p x}ᶜ : Set Y)))).app _ σ) ≫
        (hp.singularTransfer hfin 𝕜ₘ).f n ≫ ((pointPair X x).singularChainComplexπ 𝕜ₘ).f n = 0
      rw [IsCoveringMap.ιChainComplex_singularTransfer_f_assoc, Preadditive.sum_comp]
      apply Finset.sum_eq_zero
      intro τ hτ
      apply pointPair_simplex_quotient_zero
      rintro _ ⟨v,rfl⟩ hτx
      let v' : SimplexCategory.toTop.{0}.obj (SimplexCategory.mk n) := ULift.up v
      have ht := (hp.finite_preimage_singleton_toSSet_map_app hfin
        ((TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal ({p x}ᶜ : Set Y)))).app _ σ)).mem_toFinset.1 hτ
      have he := (hp.bijOn_simplexMap_apply _ v').mapsTo ht
      change p (TopCat.simplexMap τ v') =
        TopCat.simplexMap ((TopCat.toSSet.map (TopCat.ofHom
          (ContinuousMap.subtypeVal ({p x}ᶜ : Set Y)))).app _ σ) v' at he
      rw [TopCat.simplexMap_app, ContinuousMap.comp_apply] at he
      have hτx' : TopCat.simplexMap τ v' = x := mem_singleton_iff.mp hτx
      exact (TopCat.simplexMap σ v').property (he.symm.trans (congrArg p hτx')))).1

theorem pointChainTransfer_π (hp : IsCoveringMap p) (hfin : ∀ y, Finite ↥(p ⁻¹' {y})) (x : X) :
    (pointPair Y (p x)).singularChainComplexπ 𝕜ₘ ≫ pointChainTransfer (k := k) hp hfin x =
      hp.singularTransfer hfin 𝕜ₘ ≫ (pointPair X x).singularChainComplexπ 𝕜ₘ :=
  (CokernelCofork.IsColimit.desc' ((pointPair Y (p x)).isColimitCokernelCoforkSingularChainComplex 𝕜ₘ)
    _ _).2


/-- A map of pointed local pairs when the preimage of the chosen point is
contained in the chosen singleton. -/
def pointPairMap {U V : TopCat.{0}} (j : U ⟶ V) {u : U} {v : V}
    (h : j ⁻¹' {v} ⊆ {u}) : pointPair U u ⟶ pointPair V v :=
  TopPair.ofSubsetMap j fun _ hx hy => hx (h hy)

/-- In a covering chart, all lifts of a simplex but the chosen lift avoid
the chosen point of the covering space. Transfer followed by projection to
local chains is therefore the map induced by the chosen local section. -/
theorem chainComplexMap_comp_transfer_point_eq {U : TopCat.{0}}
    (hp : IsCoveringMap p) (hfin : ∀ y, Finite ↥(p ⁻¹' {y}))
    (i : U ⟶ Y) (s : U ⟶ X) (hpi : s ≫ p = i) (hi : Function.Injective i)
    {u : U} {x : X} (hs : s u = x) :
    SSet.chainComplexMap (TopCat.toSSet.map i) 𝕜ₘ ≫ hp.singularTransfer hfin 𝕜ₘ ≫
        (pointPair X x).singularChainComplexπ 𝕜ₘ =
      SSet.chainComplexMap (TopCat.toSSet.map s) 𝕜ₘ ≫ (pointPair X x).singularChainComplexπ 𝕜ₘ := by
  classical
  ext1 n
  apply SSet.chainComplex_hom_ext
  intro σ
  simp only [HomologicalComplex.comp_f, SSet.ι_chainComplexMap_f_assoc,
    IsCoveringMap.ιChainComplex_singularTransfer_f_assoc, Preadditive.sum_comp]
  let σY := (TopCat.toSSet.map i).app _ σ
  let σX := (TopCat.toSSet.map s).app _ σ
  have hσX : σX ∈ ((TopCat.toSSet.map p).app _ ⁻¹' {σY}) := by
    change (TopCat.toSSet.map p).app _ ((TopCat.toSSet.map s).app _ σ) = _
    rw [← NatTrans.comp_app_apply, ← Functor.map_comp, hpi]
  rw [Finset.sum_eq_single σX]
  · intro τ hτ hne
    apply pointPair_simplex_quotient_zero
    rintro _ ⟨v,rfl⟩ hv
    let v' : SimplexCategory.toTop.{0}.obj (SimplexCategory.mk n) := ULift.up v
    have hτ' : τ ∈ ((TopCat.toSSet.map p).app _ ⁻¹' {σY}) :=
      (hp.finite_preimage_singleton_toSSet_map_app hfin σY).mem_toFinset.1 hτ
    have hτx : TopCat.simplexMap τ v' = x := mem_singleton_iff.mp hv
    let hb := hp.bijOn_simplexMap_apply σY v'
    have hpτ := hb.mapsTo hτ'
    change p (TopCat.simplexMap τ v') = TopCat.simplexMap σY v' at hpτ
    have hσu : TopCat.simplexMap σ v' = u := by
      apply hi
      calc
        _ = TopCat.simplexMap σY v' := by rw [show σY = (TopCat.toSSet.map i).app _ σ from rfl, TopCat.simplexMap_app]; rfl
        _ = p x := by rw [← hpτ, hτx]
        _ = i u := by rw [← hpi]; change p x = p (s u); rw [hs]
    apply hne
    apply hb.injOn hτ' hσX
    change TopCat.simplexMap τ v' = TopCat.simplexMap σX v'
    rw [hτx, show TopCat.simplexMap σX v' = s (TopCat.simplexMap σ v') from by
      rw [show σX = (TopCat.toSSet.map s).app _ σ from rfl, TopCat.simplexMap_app]
      rfl, hσu, hs]
  · intro h
    exact (h ((hp.finite_preimage_singleton_toSSet_map_app hfin σY).mem_toFinset.2 hσX)).elim


/-- The relative transfer is the map of local pairs induced by the local section. -/
theorem pointChainTransfer_comp_section {U : TopCat.{0}}
    (hp : IsCoveringMap p) (hfin : ∀ y, Finite ↥(p ⁻¹' {y}))
    (i : U ⟶ Y) (s : U ⟶ X) (hpi : s ≫ p = i) (hi : Function.Injective i)
    {u : U} {x : X} (hs : s u = x)
    (h₁ : i ⁻¹' {p x} ⊆ {u}) (h₂ : s ⁻¹' {x} ⊆ {u}) :
    TopPair.singularChainComplexMap (pointPairMap i h₁) 𝕜ₘ ≫ pointChainTransfer hp hfin x =
      TopPair.singularChainComplexMap (pointPairMap s h₂) 𝕜ₘ := by
  rw [← cancel_epi ((pointPair U u).singularChainComplexπ 𝕜ₘ), ← Category.assoc]
  change (SSetPair.chainComplexπ (TopPair.toSSetPair.obj (pointPair U u)) 𝕜ₘ ≫
    SSetPair.chainComplexMap (TopPair.toSSetPair.map (pointPairMap i h₁)) 𝕜ₘ) ≫ _ =
    SSetPair.chainComplexπ (TopPair.toSSetPair.obj (pointPair U u)) 𝕜ₘ ≫
      SSetPair.chainComplexMap (TopPair.toSSetPair.map (pointPairMap s h₂)) 𝕜ₘ
  rw [← SSetPair.chainComplexπ_naturality, ← SSetPair.chainComplexπ_naturality,
    Category.assoc, TopPair.toSSetPair_map_right, TopPair.toSSetPair_map_right,
    pointPairMap, TopPair.ofSubsetMap_fst, pointPairMap, TopPair.ofSubsetMap_fst]
  change SSet.chainComplexMap (TopCat.toSSet.map i) 𝕜ₘ ≫
      (pointPair Y (p x)).singularChainComplexπ 𝕜ₘ ≫ pointChainTransfer hp hfin x =
    SSet.chainComplexMap (TopCat.toSSet.map s) 𝕜ₘ ≫ (pointPair X x).singularChainComplexπ 𝕜ₘ
  rw [pointChainTransfer_π]
  exact chainComplexMap_comp_transfer_point_eq hp hfin i s hpi hi hs

/-- The transfer on local homology into a single sheet is an isomorphism. -/
theorem isIso_pointHomologyTransfer [T2Space X] [T2Space Y]
    (hp : IsCoveringMap p) (hfin : ∀ y, Finite ↥(p ⁻¹' {y})) (x : X) (n : ℕ) :
    IsIso (homologyMap (pointChainTransfer (k := k) hp hfin x) n) := by
  obtain ⟨e,hx,he⟩ := hp.isLocalHomeomorph x
  let U := TopCat.of e.target
  let u : U := ⟨p x, he ▸ e.map_source hx⟩
  let i : U ⟶ Y := TopCat.ofHom (ContinuousMap.subtypeVal e.target)
  let s : U ⟶ X := TopCat.ofHom ⟨fun y => e.symm y,
    e.continuousOn_symm.domRestrict⟩
  have hpi : s ≫ p = i := by
    ext y
    change p (e.symm y) = y
    rw [he, e.right_inv y.2]
  have hs : s u = x := by change e.symm (p x) = x; rw [he, e.left_inv hx]
  have hi : IsOpenEmbedding i := e.open_target.isOpenEmbedding_subtypeVal
  have hse : IsOpenEmbedding s :=
    (e.open_source.isOpenEmbedding_subtypeVal).comp e.toHomeomorphSourceTarget.symm.isOpenEmbedding
  have h₁ : i ⁻¹' {p x} = {u} := by ext z; exact ⟨fun h => Subtype.ext h, fun h => h ▸ rfl⟩
  have h₂ : s ⁻¹' {x} = {u} := by
    ext z
    exact ⟨fun h => hse.injective (h.trans hs.symm), fun h => h ▸ hs⟩
  have hiIso : IsIso (TopPair.singularHomologyMap (pointPairMap i h₁.subset) 𝕜ₘ n) := by
    have h := isIso_localHomologyMap 𝕜ₘ i.hom hi h₁ isClosed_singleton
      (singleton_subset_iff.2 ⟨u,rfl⟩) n
    rw [localHomologyMap_def] at h
    exact h
  have hsIso : IsIso (TopPair.singularHomologyMap (pointPairMap s h₂.subset) 𝕜ₘ n) := by
    have h := isIso_localHomologyMap 𝕜ₘ s.hom hse h₂ isClosed_singleton
      (singleton_subset_iff.2 ⟨u,hs⟩) n
    rw [localHomologyMap_def] at h
    exact h
  have hh := congrArg (fun f => homologyMap f n)
    (pointChainTransfer_comp_section (k := k) hp hfin i s hpi hi.injective hs h₁.subset h₂.subset)
  rw [homologyMap_comp] at hh
  change TopPair.singularHomologyMap (pointPairMap i h₁.subset) 𝕜ₘ n ≫
    homologyMap (pointChainTransfer (k := k) hp hfin x) n =
    TopPair.singularHomologyMap (pointPairMap s h₂.subset) 𝕜ₘ n at hh
  have : IsIso (TopPair.singularHomologyMap (pointPairMap i h₁.subset) 𝕜ₘ n ≫
    homologyMap (pointChainTransfer (k := k) hp hfin x) n) := hh ▸ hsIso
  exact IsIso.of_isIso_comp_left (TopPair.singularHomologyMap (pointPairMap i h₁.subset) 𝕜ₘ n) _


/-- Transfer takes a class whose restriction at one point of the base is
nonzero to a class whose restriction at a point of that sheet is nonzero. -/
theorem singularTransfer_ne_zero_of_local_ne_zero [T2Space X] [T2Space Y]
    (hp : IsCoveringMap p) (hfin : ∀ y, Finite ↥(p ⁻¹' {y})) (x : X) {n : ℕ}
    {μ : ((TopCat.toSSet.obj Y).homology 𝕜ₘ n : ModuleCat.{0} k)}
    (hμ : (pointPair Y (p x)).singularHomologyπ 𝕜ₘ n μ ≠ 0) :
    homologyMap (hp.singularTransfer hfin 𝕜ₘ) n μ ≠ 0 := by
  have := isIso_pointHomologyTransfer (k := k) hp hfin x n
  have hh := congrArg (fun f => homologyMap f n) (pointChainTransfer_π (k := k) hp hfin x)
  rw [homologyMap_comp, homologyMap_comp] at hh
  intro h0
  have hz := ConcreteCategory.congr_hom hh μ
  change homologyMap (pointChainTransfer (k := k) hp hfin x) n
    ((pointPair Y (p x)).singularHomologyπ 𝕜ₘ n μ) =
    (pointPair X x).singularHomologyπ 𝕜ₘ n (homologyMap (hp.singularTransfer hfin 𝕜ₘ) n μ) at hz
  rw [h0,map_zero] at hz
  have hne := (ConcreteCategory.bijective_of_isIso
    (homologyMap (pointChainTransfer (k := k) hp hfin x) n)).1.ne hμ
  exact hne (hz.trans (map_zero _).symm)

/-- In the top degree of compact connected manifolds, a finite covering
whose number of sheets vanishes in the coefficient field induces the
zero map on cohomology, provided the base has nonzero top homology.
This does not assume orientability over the integers. -/
theorem pull_top_eq_zero_of_finite_cover [T2Space X] [T2Space Y] [CompactSpace X]
    [CompactSpace Y] [ConnectedSpace X] [ConnectedSpace Y]
    {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [ChartedSpace E X] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [ChartedSpace F Y] {d N : ℕ} (hdX : finrank ℝ E = d) (hdY : finrank ℝ F = d)
    (hp : IsCoveringMap p) (hfin : ∀ y, Finite ↥(p ⁻¹' {y}))
    (hcard : ∀ y, Nat.card (p ⁻¹' {y}) = N) (hN : (N : k) = 0)
    (μ : ((TopCat.toSSet.obj Y).homology 𝕜ₘ d : ModuleCat.{0} k)) (hμ : μ ≠ 0)
    (a : H Y 𝕜ₘ d) : TopCat.singularCohomologyMap p d a = 0 := by
  obtain ⟨x⟩ : Nonempty X := inferInstance
  have hloc : (pointPair Y (p x)).singularHomologyπ 𝕜ₘ d μ ≠ 0 := by
    rw [← singularHomologyToLocalHomology_eq_singularHomologyπ]
    intro h0
    apply hμ
    apply singularHomologyToLocalHomology_injective 𝕜ₘ hdY (p x)
    rw [h0,map_zero]
  let v := homologyMap (hp.singularTransfer hfin 𝕜ₘ) d μ
  have hv : v ≠ 0 := singularTransfer_ne_zero_of_local_ne_zero hp hfin x hloc
  have hF := (isFundamentalClass_iff_ne_zero hdX v).2 hv
  obtain ⟨e,he⟩ := hF.exists_linearEquiv_isUnit hdX (LinearEquiv.refl k k)
  have hproj : SSet.homologyMap (TopCat.toSSet.map p) 𝕜ₘ d v = 0 := by
    have h := ConcreteCategory.congr_hom
      (hp.homologyMap_singularTransfer_comp_homologyMap hfin 𝕜ₘ hcard d) μ
    rw [ConcreteCategory.comp_apply] at h
    change SSet.homologyMap (TopCat.toSSet.map p) 𝕜ₘ d v =
      N • μ at h
    rw [← Nat.cast_smul_eq_nsmul k, hN, zero_smul] at h
    exact h
  have hz (w : ((TopCat.toSSet.obj X).homology 𝕜ₘ d : ModuleCat.{0} k)) :
      SSet.homologyMap (TopCat.toSSet.map p) 𝕜ₘ d w = 0 := by
    have hspan := (e.span_singleton_eq_top_iff_isUnit).2 he
    obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.1
      (hspan.symm ▸ Submodule.mem_top : w ∈ Submodule.span k {v})
    rw [← hr, map_smul, hproj, smul_zero]
  apply (X.singularCohomologyDualEquiv (k := k) d).injective
  ext w
  rw [map_zero, LinearMap.zero_apply, TopCat.singularCohomologyDualEquiv_apply,
    TopCat.singularKronecker_naturality, ConcreteCategory.comp_apply]
  exact (congrArg (Y.singularKronecker k d a) (hz w)).trans (map_zero _)


/-- For a compact connected manifold with finite nontrivial fundamental
group, every top-degree pullback from a simply connected source vanishes
over the prime field of characteristic the least prime divisor of that
group's order. -/
theorem pull_eq_zero_of_finite_fundamentalGroup_card {W B E : Type}
    [TopologicalSpace W] [SimplyConnectedSpace W] [LocallyPathConnectedSpace W]
    [TopologicalSpace B] [T2Space B] [CompactSpace B] [PathConnectedSpace B]
    [LocallyPathConnectedSpace B] [SemilocallySimplyConnectedSpace B]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E B]
    {d : ℕ} (hd : finrank ℝ E = d) (y : B)
    (hN : 1 < Nat.card (FundamentalGroup B y)) (q : ℕ) [Fact q.Prime]
    (hq : q = (Nat.card (FundamentalGroup B y)).minFac)
    (f : C(W,B)) (a : H B (ModuleCat.of (ZMod q) (ZMod q)) d) :
    pull f (ModuleCat.of (ZMod q) (ZMod q)) d a = 0 := by
  let N := Nat.card (FundamentalGroup B y)
  let Z := UniversalCover y
  have : Finite (FundamentalGroup B y) := Nat.finite_of_card_ne_zero (by omega)
  have hp := UniversalCover.isCoveringMap y
  let : T2Space Z := hp.t2Space
  let : ChartedSpace E Z := hp.isLocalHomeomorph.chartedSpaceComap
  let : CompactSpace Z := UniversalCover.compactSpace_of_finite_fundamentalGroup y
  let π : TopCat.of Z ⟶ TopCat.of B := TopCat.ofHom ⟨UniversalCover.proj, hp.continuous⟩
  have hcard (b : B) : Nat.card (π ⁻¹' {b}) = N := by
    change Nat.card ((UniversalCover.proj : Z → B) ⁻¹' {b}) = _
    rw [← hp.degree_apply, hp.degree.apply_eq_of_preconnectedSpace b y, hp.degree_apply]
    exact Nat.card_congr (UniversalCover.fiberEquivFundamentalGroup y)
  have hfin (b : B) : Finite (π ⁻¹' {b}) :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; omega)
  have hc : (N : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff N q).2 (hq ▸ Nat.minFac_dvd N)
  obtain ⟨μ,hμ⟩ := exists_nonzero_field_top_of_finite_fundamentalGroup_card q hd y hN hq
  have hz := pull_top_eq_zero_of_finite_cover (p := π) hd hd hp hfin hcard hc μ hμ a
  obtain ⟨g,rfl⟩ := exists_cover_lift hp UniversalCover.proj_surjective f
  rw [pull_comp]
  change pull g _ d (TopCat.singularCohomologyMap π d a) = 0
  rw [hz,map_zero]

end TopComb.TopologicalPach

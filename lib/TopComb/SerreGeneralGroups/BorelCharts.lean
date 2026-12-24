module

public import TopComb.SerreGeneralGroups.SingularCharts
public import TopComb.SerreGeneralGroups.SimplexLifts

/-!
# The charts of the Borel construction

Let `G` be a topological group, `F` a `G`-space, `A ⊆ F` an invariant subset and `(F_G, A_G)` the
pair of Borel constructions, formed with Milnor's countable join `EG`. For a singular simplex
`e : Δᵖ → EG` the map `(t, y) ↦ [e(t), y]` is a chart over the simplex of `BG` below `e`. These
charts are a chart system (`TopComb.JoinBorel.chartSystem`): every simplex of `BG` lifts to `EG`,
two lifts differ by a continuous function `γ : Δᵖ → G`, and the classes for the lifts `e` and `γ e`
differ by the operation of `γ(v)⁻¹` on `H*(F, A)`, for a point `v`, since `Δᵖ` is contractible.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Opposite Simplicial MonoidalCategory SSet TauCeti HomologicalComplex
  Convexity Topology MulAction

namespace TopComb.JoinBorel

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {F : Type}
  [TopologicalSpace F] [MulAction G F] [ContinuousSMul G F] (A : SubMulAction G F)

/-- The pair `(F_G, A_G)` of simplicial sets. -/
abbrev singularPair : SSetPair.{0} := TopPair.toSSetPair.obj (pair A)

/-- The pair `(F, A)` of simplicial sets. -/
abbrev singularFibre : SSetPair.{0} :=
  TopPair.toSSetPair.obj (TopPair.ofSubset (X := TopCat.of F) (A : Set F))

/-- The projection of `F_G` to `BG` on singular simplices. -/
abbrev singularProj : (singularPair A).right ⟶ TopCat.toSSet.obj (TopCat.of (MilnorJoin.Base G)) :=
  TopCat.toSSet.map (projHom G F)

/-- The operation of a group element on the pair `(F, A)` of simplicial sets. -/
abbrev singularSmul (g : G) : singularFibre A ⟶ singularFibre A :=
  TopPair.toSSetPair.map (smulPairMap A g)

/-- The map `EG → BG` on singular simplices. -/
def singularQuotient (G : Type) [Group G] [TopologicalSpace G] :
    TopCat.toSSet.obj (TopCat.of (MilnorJoin G)) ⟶
      TopCat.toSSet.obj (TopCat.of (MilnorJoin.Base G)) :=
  TopCat.toSSet.map (TopCat.ofHom ⟨Quotient.mk _, continuous_quotient_mk'⟩)

/-- The map `(t, y) ↦ [e(t), y]`. -/
def borelMap {p : ℕ} (e : C(TopSimplex p, MilnorJoin G)) : C(TopSimplex p × F, Space G F) :=
  ⟨fun z ↦ Quotient.mk _ (e z.1, z.2), continuous_quotient_mk'.comp (by fun_prop)⟩

theorem borelMap_mem {p : ℕ} (e : C(TopSimplex p, MilnorJoin G)) (s : TopSimplex p) {y : F}
    (hy : y ∈ A) : borelMap e (s, y) ∈ Set.range (pair A).map :=
  (mk_mem_range_incl A (e s, y)).2 hy

omit [IsTopologicalGroup G] [ContinuousSMul G F] in
theorem singularSimplex_borelMap {p n : ℕ} (e : C(TopSimplex p, MilnorJoin G))
    (z : (Δ[p] ⊗ (singularFibre A).right : SSet.{0}) _⦋n⦌) (t : TopSimplex n) :
    singularSimplex ((productSimplexMap (Z := TopCat.of F) (X := TopCat.of (Space G F))
      (borelMap e)).app _ z) t =
        Quotient.mk _ (e (affineMap z.1 t), singularSimplex (X := TopCat.of F) z.2 t) := rfl

/-- **The chart** `(t, y) ↦ [e(t), y]` over a singular simplex. -/
def borelChart {p : ℕ} (e : (TopCat.toSSet.obj (TopCat.of (MilnorJoin G))) _⦋p⦌) :
    SimplexChart (singularFibre A) (singularProj A) ((singularQuotient G).app _ e) :=
  singularChart (R := TopPair.ofSubset (X := TopCat.of F) (A : Set F)) (S := pair A)
    (projHom G F) (borelMap (F := F) (singularSimplex e)) (fun _ _ ↦ rfl)
    fun s a ↦ borelMap_mem A _ s a.2

omit [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace F] [ContinuousSMul G F] in
theorem eq_of_mk_eq (e : MilnorJoin G) {y y' : F}
    (h : (Quotient.mk _ (e, y) : Space G F) = Quotient.mk _ (e, y')) : y = y' := by
  obtain ⟨i, hi⟩ := e.exists_pos
  have h' := congrArg (chartInv i) h
  rw [chartInv_mk hi, chartInv_mk hi] at h'
  exact smul_left_cancel _ h'

/-- A map to `F_G` over the map given by `e` comes from a map to `F`. -/
theorem exists_continuous_mk_eq {K : Type} [TopologicalSpace K] (e : C(K, MilnorJoin G))
    (ρ : C(K, Space G F)) (h : ∀ t, proj G F (ρ t) = Quotient.mk _ (e t)) :
    ∃ f : C(K, F), ∀ t, (Quotient.mk _ (e t, f t) : Space G F) = ρ t := by
  have h₀ (t : K) : ∃ y : F, (Quotient.mk _ (e t, y) : Space G F) = ρ t := by
    obtain ⟨⟨e', y⟩, hz⟩ := Quotient.exists_rep (ρ t)
    have h₁ := h t
    rw [← hz] at h₁
    obtain ⟨g, hg⟩ : ∃ g : G, g • e t = e' := Quotient.exact h₁
    refine ⟨g⁻¹ • y, Eq.trans (Quotient.sound ⟨g⁻¹, Prod.ext ?_ rfl⟩) hz⟩
    exact inv_smul_eq_iff.2 hg.symm
  choose f hf using h₀
  refine ⟨⟨f, continuous_iff_continuousAt.2 fun t ↦ ?_⟩, hf⟩
  obtain ⟨i, hi⟩ := (e t).exists_pos
  let U : Set K := {t | 0 < (e t).weight i}
  have hU : IsOpen U := isOpen_Ioi.preimage ((MilnorJoin.continuous_weight i).comp e.continuous)
  refine ContinuousOn.continuousAt (s := U) ?_ (hU.mem_nhds hi)
  rw [continuousOn_iff_continuous_domRestrict]
  have hU' (t : U) : ρ t ∈ proj G F ⁻¹' columnSet G i := by
    change proj G F (ρ t) ∈ columnSet G i
    rw [h]
    exact t.2
  have hc : Continuous fun t : U ↦ columnLabel i (e t) • chartInv i (ρ t) :=
    ((continuous_columnLabel i).comp ((e.continuous.comp continuous_subtype_val).subtype_mk
      fun t ↦ t.2)).smul ((continuousOn_chartInv subset_rfl).comp
        ((ρ.continuous.comp continuous_subtype_val).subtype_mk hU'))
  refine hc.congr fun t ↦ ?_
  rw [← hf, chartInv_mk t.2, smul_inv_smul]
  rfl

theorem isPullback_borelChart {p : ℕ} (e : (TopCat.toSSet.obj (TopCat.of (MilnorJoin G))) _⦋p⦌) :
    (borelChart A e).IsPullback where
  mem_iff n z hz := mem_pairSub_toSSetPair.2 fun t ↦
    ⟨⟨_, (mk_mem_range_incl A (singularSimplex e (affineMap z.1 t),
      singularSimplex (X := TopCat.of F) z.2 t)).1 (mem_pairSub_toSSetPair.1 hz t)⟩, rfl⟩
  injective n α f f' h := singularSimplex.injective (ContinuousMap.ext fun t ↦ eq_of_mk_eq (F := F)
    (singularSimplex e (affineMap α t)) (DFunLike.congr_fun (congrArg singularSimplex h) t))
  surjective n α ρ h := by
    obtain ⟨f, hf⟩ := exists_continuous_mk_eq ((singularSimplex e).comp (affineMap α))
      (singularSimplex ρ) fun t ↦ DFunLike.congr_fun (congrArg singularSimplex h) t
    exact ⟨singularSimplex.symm f, singularSimplex.injective (ContinuousMap.ext fun t ↦ hf t)⟩

variable {k : Type} [CommRing k]

/-- **Change of the lift.** The classes for two lifts of a simplex of `BG` differ by the operation
of an element of `G`. -/
theorem exists_valueClass_borelChart_eq {p : ℕ}
    (e e' : (TopCat.toSSet.obj (TopCat.of (MilnorJoin G))) _⦋p⦌)
    (h : (singularQuotient G).app _ e = (singularQuotient G).app _ e') :
    ∃ g : G, ∀ {q n : ℕ} (hn : p + q = n) (x : filteredCochains k (singularProj A) 1 p n),
      (borelChart A e').valueClass hn x =
        relPullback k (singularSmul A g) q ((borelChart A e).valueClass hn x) := by
  obtain ⟨γ, hγ⟩ := exists_continuous_smul_eq (singularSimplex e) (singularSimplex e')
    fun t ↦ DFunLike.congr_fun (congrArg singularSimplex h) t
  obtain ⟨v, ⟨H⟩⟩ := (contractible_iff_id_nullhomotopic (TopSimplex p)).1 inferInstance
  refine ⟨(γ v)⁻¹, fun {q n} hn x ↦ ?_⟩
  have hc : Continuous fun z : TopSimplex p × F ↦ (γ v)⁻¹ • z.2 := by fun_prop
  let H₁ : C(TopSimplex p × F, Space G F) :=
    (borelMap (singularSimplex e)).comp ⟨fun z ↦ (z.1, (γ v)⁻¹ • z.2), by fun_prop⟩
  have h₁ := valueClass_singularChart_comp (S := pair A) (g := projHom G F) (smulPairMap A (γ v)⁻¹)
    (H := borelMap (F := F) (singularSimplex e)) (σ := (singularQuotient G).app _ e) (fun _ _ ↦ rfl)
    (fun s a ↦ borelMap_mem A _ s a.2) (H' := H₁) (fun _ _ ↦ rfl)
    (fun s a ↦ borelMap_mem A _ s (A.smul_mem _ a.2)) (fun s y ↦ congrArg
      (fun y ↦ borelMap (singularSimplex e) (s, y)) (smulPairMap_fst_apply A _ y).symm) hn x
  refine Eq.trans ?_ h₁
  let K : C(TopSimplex p × (unitInterval × F), Space G F) :=
    (borelMap (singularSimplex e)).comp ⟨fun z ↦ (z.1, (γ (H (z.2.1, z.1)))⁻¹ • z.2.2), by fun_prop⟩
  have h₂ (s : TopSimplex p) (y : F) : borelMap (singularSimplex e') (s, y) = K (s, 0, y) := by
    refine Quotient.sound ⟨γ s, Prod.ext (hγ s) ?_⟩
    change γ s • (γ (H (0, s)))⁻¹ • y = y
    rw [H.apply_zero, ContinuousMap.id_apply, smul_inv_smul]
  have h₃ (s : TopSimplex p) (y : F) : H₁ (s, y) = K (s, 1, y) := by
    exact congrArg (fun v ↦ borelMap (singularSimplex e) (s, (γ v)⁻¹ • y)) (H.apply_one s).symm
  have h₄ := valueClass_singularChart_eq_of_homotopy (S := pair A) (g := projHom G F)
    (R := TopPair.ofSubset (X := TopCat.of F) (A : Set F))
    (H₀ := borelMap (F := F) (singularSimplex e'))
    (σ := (singularQuotient G).app _ e) (H₁ := H₁)
    (fun s _ ↦ (DFunLike.congr_fun (congrArg singularSimplex h) s).symm)
    (fun s a ↦ borelMap_mem A _ s a.2) (fun _ _ ↦ rfl)
    (fun s a ↦ borelMap_mem A _ s (A.smul_mem _ a.2)) K (fun _ _ ↦ rfl)
    (fun s _ a ↦ borelMap_mem A _ s (A.smul_mem _ a.2)) (fun s y ↦ (h₂ s y).symm)
    (fun s y ↦ (h₃ s y).symm) hn x
  exact (SimplexChart.valueClass_congr rfl hn x).trans h₄

/-- The constant simplex of dimension zero at a point of `EG`. -/
def pointSimplex (e : MilnorJoin G) : (TopCat.toSSet.obj (TopCat.of (MilnorJoin G))) _⦋0⦌ :=
  singularSimplex.symm (.const _ e)

omit [Group G] [IsTopologicalGroup G] in
theorem exists_eq_pointSimplex (e : (TopCat.toSSet.obj (TopCat.of (MilnorJoin G))) _⦋0⦌) :
    ∃ x, e = pointSimplex x :=
  ⟨singularSimplex e default, singularSimplex.injective (ContinuousMap.ext fun t ↦
    congrArg (singularSimplex e) (Subsingleton.elim t default))⟩

variable (k) in
/-- **The chart system of the Borel construction.** -/
def chartSystem : ChartSystem k (singularProj A) (singularSmul A) where
  total := TopCat.toSSet.obj (TopCat.of (MilnorJoin G))
  proj := singularQuotient G
  surjective {p} σ := by
    obtain ⟨e, he⟩ := exists_lift (singularSimplex σ)
    exact ⟨singularSimplex.symm e, singularSimplex.injective (ContinuousMap.ext he)⟩
  chart := borelChart A
  isPullback := isPullback_borelChart A
  chart_map f e := by
    ext n z
    refine (TopCat.toSSetObjEquiv _ n).injective (ContinuousMap.ext fun t ↦ ?_)
    have h := StdSimplex.map_map t (show n.unop ⟶ ⦋_⦌ from stdSimplex.objEquiv z.1) f
    exact congrArg (fun s ↦ (Quotient.mk _ (singularSimplex e s,
      TopCat.toSSetObjEquiv (TopCat.of F) n z.2 t) : Space G F)) h
  change e e' h := exists_valueClass_borelChart_eq A e e' h
  translate g e := by
    obtain ⟨x, rfl⟩ := exists_eq_pointSimplex e
    refine ⟨pointSimplex (g⁻¹ • x), fun n f ↦ singularSimplex.injective (ContinuousMap.ext
      fun t ↦ Quotient.sound (s := orbitRel G (MilnorJoin G × F)) ⟨g⁻¹, Prod.ext rfl ?_⟩)⟩
    refine (congrArg (g⁻¹ • ·) (smulPairMap_fst_apply A g _)).trans ?_
    exact inv_smul_smul g _
  edge a b := by
    obtain ⟨x, rfl⟩ := exists_eq_pointSimplex a
    obtain ⟨y, rfl⟩ := exists_eq_pointSimplex b
    have := Lashof.contractible G
    let δ : Path x y := (PathConnectedSpace.joined _ _).somePath
    have h₁ (j : Fin 2) (t : TopSimplex 0) :
        (StdSimplex.map j.succAbove t : TopSimplex 1) = StdSimplex.single (j.succAbove 0) := by
      rw [Subsingleton.elim t (StdSimplex.single 0), StdSimplex.map_single]
    refine ⟨singularSimplex.symm (δ.toContinuousMap.comp
      ⟨StdSimplex.homeomorphI, StdSimplex.homeomorphI.continuous⟩), ?_, ?_⟩
    · refine singularSimplex.injective (ContinuousMap.ext fun t ↦ ?_)
      refine (congrArg (fun s ↦ δ (StdSimplex.homeomorphI s)) (h₁ 0 t)).trans ?_
      exact (congrArg δ StdSimplex.homeomorphI_single_one).trans δ.target
    · refine singularSimplex.injective (ContinuousMap.ext fun t ↦ ?_)
      refine (congrArg (fun s ↦ δ (StdSimplex.homeomorphI s)) (h₁ 1 t)).trans ?_
      exact (congrArg δ StdSimplex.homeomorphI_single_zero).trans δ.source

/-- The inclusion `y ↦ [e, y]` of the fibre is the one of the chart. -/
theorem isFibre_fiberAt (e : MilnorJoin G) : (chartSystem A k).IsFibre (pointSimplex e)
    (TopPair.toSSetPair.map (fiberAt A e)) := fun _ _ ↦
  singularSimplex.injective (ContinuousMap.ext fun _ ↦ rfl)

end TopComb.JoinBorel

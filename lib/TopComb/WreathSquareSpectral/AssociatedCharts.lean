module

public import TopComb.SerreGeneralGroups.SingularCharts

/-!
# The charts of an associated bundle of a covering

Let `Γ` be a discrete group, `p : E → B` a covering that is the quotient map of a free action of
`Γ` on a path connected space `E`, let `F` be a `Γ`-space and `q : E × F → W` the quotient map of
the diagonal action, with the projection `π : W → B`
(`TopComb.WreathSquareSpectral.IsAssociatedBundle`). For a singular simplex `e : Δⁿ → E` the map
`(t, y) ↦ q (e t, y)` is a chart of `π` over the simplex `p e` of `B`. These charts are a chart
system (`TopComb.WreathSquareSpectral.IsAssociatedBundle.chartSystem`): every simplex of `B` lifts
to `E`, and the classes for the lifts `e` and `g e` differ by the operation of `g⁻¹` on `H*(F)`.

The absolute cohomology groups are the cohomology groups of the pairs with empty subspace
(`TopComb.WreathSquareSpectral.absoluteEquiv`).
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Opposite Simplicial MonoidalCategory SSet TauCeti HomologicalComplex
  Convexity Topology

namespace TopComb.WreathSquareSpectral

variable {k : Type} [CommRing k]

/-! ### Pairs with empty subspace -/

/-- The pair `(X, ∅)`. -/
abbrev absolutePair (X : Type) [TopologicalSpace X] : TopPair.{0} :=
  TopPair.ofSubset (X := TopCat.of X) (∅ : Set X)

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- The map `(X, ∅) → (Y, ∅)` of a map `f : X → Y`. -/
def absoluteMap (f : C(X, Y)) : absolutePair X ⟶ absolutePair Y :=
  TopPair.ofSubsetMap (TopCat.ofHom f) (fun _ h ↦ h)

theorem absoluteMap_fst_apply (f : C(X, Y)) (x : X) :
    @Eq Y (TopPair.Hom.fst (absoluteMap f) x) (f x) :=
  TopPair.ofSubsetMap_fst_apply ..

/-- The pair `(X, ∅)` of singular simplicial sets. -/
abbrev singularAbsolute (X : Type) [TopologicalSpace X] : SSetPair.{0} :=
  TopPair.toSSetPair.obj (absolutePair X)

/-- The map of the pairs of singular simplicial sets of a continuous map. -/
abbrev singularAbsoluteMap (f : C(X, Y)) : singularAbsolute X ⟶ singularAbsolute Y :=
  TopPair.toSSetPair.map (absoluteMap f)

instance (X : Type) [TopologicalSpace X] : IsEmpty (absolutePair X).snd :=
  Set.isEmpty_coe_sort.2 rfl

theorem notMem_pairSub_absolute {n : ℕ} (σ : (singularAbsolute X).right _⦋n⦌) :
    σ ∉ (pairSub (singularAbsolute X)).obj (op ⦋n⦌) := fun h ↦ by
  obtain ⟨a, -⟩ := mem_pairSub_toSSetPair.1 h (StdSimplex.single 0)
  exact a.2.elim

variable (k X) in
/-- `Hⁿ(X, ∅; k) ≅ Hⁿ(X; k)`. -/
def absoluteEquiv (n : ℕ) : (relCochains k (singularAbsolute X)).homology n ≃ₗ[k]
    (TopCat.of X).singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) n :=
  (asIso ((absolutePair X).singularCohomologyπ
    (ModuleCat.of k k) k (ModuleCat.of k k) n)).toLinearEquiv

theorem absoluteEquiv_relPullback (f : C(X, Y)) (n : ℕ)
    (u : (relCochains k (singularAbsolute Y)).homology n) :
    absoluteEquiv k X n (relPullback k (singularAbsoluteMap f) n u) =
      TopCat.singularCohomologyMap (TopCat.ofHom f) n (absoluteEquiv k Y n u) :=
  TopPair.singularCohomologyπ_singularCohomologyMap_ofSubsetMap (R := ModuleCat.of k k) (k := k)
    (M := ModuleCat.of k k) (TopCat.ofHom f) (fun _ h ↦ h) n u

/-! ### Associated bundles -/

variable {Γ E B F W : Type} [Group Γ] [TopologicalSpace E] [TopologicalSpace B]
  [TopologicalSpace F] [TopologicalSpace W] [MulAction Γ E] [MulAction Γ F]

/-- The map `π : W → B` is the bundle associated with the principal covering `p : E → B` with group
`Γ` and the `Γ`-space `F`, with the quotient map `q : E × F → W` of the diagonal action. -/
structure IsAssociatedBundle (Γ : Type) [Group Γ] [MulAction Γ E] [MulAction Γ F]
    (p : C(E, B)) (q : C(E × F, W)) (π : C(W, B)) : Prop where
  cover : IsQuotientCoveringMap p Γ
  total : IsQuotientCoveringMap q Γ
  proj : ∀ z, π (q z) = p z.1

/-- The operation of a group element on the pair `(F, ∅)`. -/
abbrev fibreAct [ContinuousConstSMul Γ F] (g : Γ) : singularAbsolute F ⟶ singularAbsolute F :=
  singularAbsoluteMap ⟨fun y : F ↦ g • y, continuous_const_smul g⟩

namespace IsAssociatedBundle

variable {p : C(E, B)} {q : C(E × F, W)} {π : C(W, B)} (h : IsAssociatedBundle Γ p q π)

/-- The projection on singular simplices. -/
abbrev singularProj (π : C(W, B)) : (singularAbsolute W).right ⟶ TopCat.toSSet.obj (TopCat.of B) :=
  TopCat.toSSet.map (TopCat.ofHom π)

/-- The map `(t, y) ↦ q (e t, y)`. -/
def chartMap (q : C(E × F, W)) {n : ℕ} (e : C(TopSimplex n, E)) : C(TopSimplex n × F, W) :=
  q.comp ⟨fun z ↦ (e z.1, z.2), by fun_prop⟩

/-- **The chart** `(t, y) ↦ q (e t, y)` over a singular simplex. -/
def chart {n : ℕ} (e : (TopCat.toSSet.obj (TopCat.of E)) _⦋n⦌) :
    SimplexChart (singularAbsolute F) (singularProj π)
      ((TopCat.toSSet.map (TopCat.ofHom p)).app _ e) :=
  singularChart (R := absolutePair F) (S := absolutePair W) (TopCat.ofHom π)
    (chartMap q (singularSimplex e)) (fun s y ↦ h.proj (singularSimplex e s, y))
    fun _ a ↦ a.2.elim

include h in
theorem eq_of_apply_eq {e : E} {y y' : F} (h' : q (e, y) = q (e, y')) : y = y' := by
  obtain ⟨g, hg⟩ := h.total.apply_eq_iff_mem_orbit.1 h'
  have h₁ : g • e = e := congrArg Prod.fst hg
  have h₂ : g • y' = y := congrArg Prod.snd hg
  have := h.cover.isCancelSMul
  have h₃ : g = 1 := IsCancelSMul.right_cancel g 1 e (h₁.trans (one_smul Γ e).symm)
  rw [← h₂, h₃, one_smul]

theorem isPullback_chart {n : ℕ} (e : (TopCat.toSSet.obj (TopCat.of E)) _⦋n⦌) :
    (h.chart e).IsPullback where
  mem_iff m z hz := (notMem_pairSub_absolute _ hz).elim
  injective m α f f' h' := singularSimplex.injective (ContinuousMap.ext fun t ↦
    h.eq_of_apply_eq (e := singularSimplex e (affineMap α t))
      (DFunLike.congr_fun (congrArg singularSimplex h') t))
  surjective m α ρ h' := by
    obtain ⟨z, hz⟩ := h.total.toSSet_map_app_surjective (p := TopCat.ofHom q) (op ⦋m⦌) ρ
    let z' : C(TopSimplex m, E × F) := singularSimplex (X := TopCat.of (E × F)) z
    have hz' (t : TopSimplex m) : q (z' t) = singularSimplex (X := TopCat.of W) ρ t :=
      DFunLike.congr_fun (congrArg singularSimplex hz) t
    let a : (TopCat.toSSet.obj (TopCat.of E)) _⦋m⦌ :=
      singularSimplex.symm ((singularSimplex e).comp (affineMap α))
    let b : (TopCat.toSSet.obj (TopCat.of E)) _⦋m⦌ :=
      singularSimplex.symm (ContinuousMap.fst.comp z')
    have hab : (TopCat.toSSet.map (TopCat.ofHom p)).app _ a =
        (TopCat.toSSet.map (TopCat.ofHom p)).app _ b := by
      refine singularSimplex.injective (ContinuousMap.ext fun t ↦ ?_)
      refine (DFunLike.congr_fun (congrArg singularSimplex h') t).symm.trans ?_
      exact (congrArg π (hz' t)).symm.trans (h.proj _)
    obtain ⟨g, hg⟩ := (h.cover.toSSet_map_app_eq_iff (p := TopCat.ofHom p) a b).1 hab
    have hg' (t : TopSimplex m) : g • (z' t).1 = singularSimplex e (affineMap α t) :=
      DFunLike.congr_fun (congrArg singularSimplex hg) t
    have := h.total.toContinuousConstSMul
    refine ⟨singularSimplex.symm (ContinuousMap.snd.comp
      (⟨fun t ↦ g • z' t, z'.continuous.const_smul g⟩ : C(TopSimplex m, E × F))),
      singularSimplex.injective (ContinuousMap.ext fun t ↦ ?_)⟩
    refine Eq.trans ?_ (hz' t)
    refine (congrArg (fun e ↦ q (e, g • (z' t).2)) (hg' t)).symm.trans ?_
    exact h.total.map_smul g

variable [ContinuousConstSMul Γ F]

/-- **Change of the lift.** The classes for the lift `g e` arise from the classes for the lift `e`
by the operation of `g⁻¹`. -/
theorem valueClass_chart_smul {n : ℕ} (e e' : (TopCat.toSSet.obj (TopCat.of E)) _⦋n⦌) (g : Γ)
    (hg : ∀ t, singularSimplex e' t = g • singularSimplex e t) {r m : ℕ} (hn : n + r = m)
    (x : filteredCochains k (singularProj π) 1 n m) :
    (h.chart e').valueClass hn x =
      relPullback k (fibreAct g⁻¹) r ((h.chart e).valueClass hn x) := by
  have hs : (TopCat.toSSet.map (TopCat.ofHom p)).app _ e' =
      (TopCat.toSSet.map (TopCat.ofHom p)).app _ e :=
    singularSimplex.injective (ContinuousMap.ext fun t ↦
      (congrArg p (hg t)).trans (h.cover.map_smul g))
  have h₁ := valueClass_singularChart_comp (R := absolutePair F) (S := absolutePair W)
    (g := TopCat.ofHom π) (absoluteMap ⟨fun y : F ↦ g⁻¹ • y, continuous_const_smul g⁻¹⟩)
    (H := chartMap q (singularSimplex e)) (σ := (TopCat.toSSet.map (TopCat.ofHom p)).app _ e)
    (fun s y ↦ h.proj (singularSimplex e s, y))
    (fun _ a ↦ a.2.elim) (H' := chartMap q (singularSimplex e'))
    (fun s y ↦ (h.proj (singularSimplex e' s, y)).trans
      (DFunLike.congr_fun (congrArg singularSimplex hs) s))
    (fun _ a ↦ a.2.elim) (fun s y ↦ by
      refine Eq.trans ?_ (h.total.map_smul g)
      refine congrArg q (Prod.ext (hg s) ?_)
      refine (smul_inv_smul g (show F from y)).symm.trans (congrArg (g • ·) ?_)
      exact (absoluteMap_fst_apply (⟨fun y : F ↦ g⁻¹ • y, continuous_const_smul g⁻¹⟩ : C(F, F))
        y).symm) hn x
  exact (SimplexChart.valueClass_congr rfl hn x).trans h₁

variable (E) in
/-- The constant simplex of dimension zero at a point. -/
def pointSimplex (e : E) : (TopCat.toSSet.obj (TopCat.of E)) _⦋0⦌ :=
  singularSimplex.symm (.const _ e)

omit [MulAction Γ E] in
theorem exists_eq_pointSimplex (e : (TopCat.toSSet.obj (TopCat.of E)) _⦋0⦌) :
    ∃ x, e = pointSimplex E x :=
  ⟨singularSimplex e default, singularSimplex.injective (ContinuousMap.ext fun t ↦
    congrArg (singularSimplex e) (Subsingleton.elim t default))⟩

omit [MulAction Γ E] in
theorem exists_edge [PathConnectedSpace E] (a b : (TopCat.toSSet.obj (TopCat.of E)) _⦋0⦌) :
    ∃ e : (TopCat.toSSet.obj (TopCat.of E)) _⦋1⦌,
      (TopCat.toSSet.obj (TopCat.of E)).δ 0 e = b ∧
        (TopCat.toSSet.obj (TopCat.of E)).δ 1 e = a := by
  obtain ⟨x, rfl⟩ := exists_eq_pointSimplex a
  obtain ⟨y, rfl⟩ := exists_eq_pointSimplex b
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

variable (k) in
/-- **The chart system of the associated bundle** `π : W → B`. -/
def chartSystem [PathConnectedSpace E] :
    ChartSystem k (singularProj π) (fibreAct (Γ := Γ) (F := F)) where
  total := TopCat.toSSet.obj (TopCat.of E)
  proj := TopCat.toSSet.map (TopCat.ofHom p)
  surjective {n} σ := h.cover.toSSet_map_app_surjective (p := TopCat.ofHom p) (op ⦋n⦌) σ
  chart := h.chart
  isPullback := h.isPullback_chart
  chart_map f e := by
    ext n z
    refine (TopCat.toSSetObjEquiv _ n).injective (ContinuousMap.ext fun t ↦ ?_)
    have h := StdSimplex.map_map t (show n.unop ⟶ ⦋_⦌ from stdSimplex.objEquiv z.1) f
    exact congrArg (fun s ↦ q (singularSimplex e s, TopCat.toSSetObjEquiv (TopCat.of F) n z.2 t)) h
  change {n} e e' he := by
    obtain ⟨g, hg⟩ := (h.cover.toSSet_map_app_eq_iff (p := TopCat.ofHom p) e' e).1 he.symm
    exact ⟨g⁻¹, fun hn x ↦ h.valueClass_chart_smul e e' g
      (fun t ↦ (DFunLike.congr_fun (congrArg singularSimplex hg) t).symm) hn x⟩
  translate g e := by
    obtain ⟨x, rfl⟩ := exists_eq_pointSimplex e
    refine ⟨pointSimplex E (g⁻¹ • x), fun n f ↦ singularSimplex.injective (ContinuousMap.ext
      fun t ↦ (h.total.map_smul g).symm.trans (congrArg q (Prod.ext ?_ ?_)))⟩
    · exact smul_inv_smul g x
    · exact (absoluteMap_fst_apply (⟨fun y : F ↦ g • y, continuous_const_smul g⟩ : C(F, F))
        _).symm
  edge := exists_edge

/-- The inclusion `y ↦ q (e, y)` of the fibre over `p e`. -/
def fibreMap (q : C(E × F, W)) (e : E) : C(F, W) := q.comp ⟨fun y ↦ (e, y), by fun_prop⟩

/-- The inclusion `y ↦ q (e, y)` of the fibre is the one of the chart. -/
theorem isFibre_fibreMap [PathConnectedSpace E] (e : E) : (h.chartSystem k).IsFibre
    (pointSimplex E e) (singularAbsoluteMap (fibreMap q e)) := fun _ _ ↦
  singularSimplex.injective (ContinuousMap.ext fun _ ↦ absoluteMap_fst_apply _ _)

end IsAssociatedBundle

end TopComb.WreathSquareSpectral

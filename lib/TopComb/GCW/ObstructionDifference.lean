module

public import TopComb.GCW.ObstructionExtension
public import TopComb.GCW.FreeExtension
public import TopComb.GCW.Cylinder

/-!
# Difference cochains and the obstruction class

T. tom Dieck, *Transformation Groups*, II.3, for a discrete group `G` and the homological
obstruction cochain `c^{n+1}(h) = h_* ∘ ∂` of `TopComb.GCW.Obstruction`, with values in
`Hₙ(Y; R)`.

* **Difference cochain.** For two `G`-maps `g₀, g₁ : Xₙ → Y` that agree on `Xₙ₋₁`, the chain map
  `g₀♯ − g₁♯` of singular chains vanishes on the chains of `Xₙ₋₁` and so factors through the
  relative chains of `(Xₙ, Xₙ₋₁)`; in homology it is an equivariant cochain
  `d(g₀, g₁) : Hₙ(Xₙ, Xₙ₋₁) → Hₙ(Y; R)` (`TopComb.RelGCWComplex.differenceCochain`) with
  `d(g₀, g₁) ∘ j = g₀_* − g₁_*` on `Hₙ(Xₙ)`. Hence
  `c^{n+1}(g₀) − c^{n+1}(g₁) = δ d(g₀, g₁)`
  (`TopComb.RelGCWComplex.obstructionCochain_sub_eq`), the coboundary formula of tom Dieck
  II(3.14) for the constant homotopy on `Xₙ₋₁`.
* **Homotopy invariance.** Homotopic maps have the same obstruction cochain
  (`TopComb.RelGCWComplex.obstructionCochain_eq_of_homotopic`).
* **The obstruction class** (tom Dieck II(3.10), one half of the exactness): if the restriction
  of `g` to `Xₙ₋₁` extends to a `G`-map on `Xₙ₊₁`, then `c^{n+1}(g)` is a coboundary
  (`TopComb.RelGCWComplex.obstructionCochain_isCoboundary_of_extends`).
* **The primary obstruction** (tom Dieck II(3.15) and p. 119), for free action on `C ∖ D` and
  `π_k(Y) = 0` for `k < n`: two `G`-maps on `Xₙ` that agree on `D` are `G`-homotopic on `Xₙ₋₁`
  relative to `D` (`TopComb.RelGCWComplex.exists_gHomotopy_skeletonLT_of_free`), so their
  obstruction cochains are cohomologous
  (`TopComb.RelGCWComplex.obstructionCochain_sub_isCoboundary_of_free`), and a `G`-map on `D`
  whose class is nonzero has no extension over `Xₙ₊₁`
  (`TopComb.RelGCWComplex.not_exists_extend_of_not_isCoboundary`).
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Set Topology Topology.RelCWComplex unitInterval

namespace TopComb

namespace RelGCWComplex

universe u

variable {G X : Type u} [Group G] [TopologicalSpace G] [DiscreteTopology G] [TopologicalSpace X]
  [T2Space X] [MulAction G X] [ContinuousSMul G X] {C D : Set X}
  (K : RelGCWComplex.{u, u} G C D) (R : Type u) [CommRing R]
  {Y : Type u} [TopologicalSpace Y] [MulAction G Y]

variable {K} in
/-- Two `G`-maps on `Xₙ` agree on `Xₙ₋₁`. -/
def SkeletonGMap.EqOnBelow {n : ℕ} (g₀ g₁ : SkeletonGMap K (Y := Y) n) : Prop :=
  ∀ x (hx : x ∈ K.skeletonLT n), g₀.toFun ⟨x, K.skeletonLT_subset_succ n hx⟩ =
    g₁.toFun ⟨x, K.skeletonLT_subset_succ n hx⟩

/-- The chain map `g₀♯ − g₁♯` on the singular chains of `Xₙ`. -/
def diffChains {n : ℕ} (g₀ g₁ : SkeletonGMap K (Y := Y) n) :
    letI := K.toRelCWComplex
    ((𝟭 SSet).obj (TopPair.toSSetPair.obj (TauCeti.skeletonPair C n)).right).chainComplex
      (ModuleCat.of R R) ⟶
      (TopCat.toSSet.obj (TopCat.of Y)).chainComplex (ModuleCat.of R R) :=
  letI := K.toRelCWComplex
  SSet.chainComplexMap (TopCat.toSSet.map g₀.top) (ModuleCat.of R R) -
    SSet.chainComplexMap (TopCat.toSSet.map g₁.top) (ModuleCat.of R R)

variable {K} in
/-- Maps agreeing on `Xₙ₋₁` agree after the inclusion `Xₙ₋₁ ⊆ Xₙ`. -/
theorem SkeletonGMap.map_comp_top_eq {n : ℕ} {g₀ g₁ : SkeletonGMap K (Y := Y) n}
    (h : g₀.EqOnBelow g₁) :
    letI := K.toRelCWComplex
    (TauCeti.skeletonPair C n).map ≫ g₀.top = (TauCeti.skeletonPair C n).map ≫ g₁.top := by
  let := K.toRelCWComplex
  ext x
  exact h _ (by rw [← K.coe_skeletonLT_toRelCWComplex n]; exact x.2)

theorem diffChains_condition {n : ℕ} {g₀ g₁ : SkeletonGMap K (Y := Y) n}
    (h : g₀.EqOnBelow g₁) :
    letI := K.toRelCWComplex
    SSet.chainComplexMap (TopPair.toSSetPair.obj (TauCeti.skeletonPair C n)).hom
        (ModuleCat.of R R) ≫ K.diffChains R g₀ g₁ = 0 := by
  let := K.toRelCWComplex
  have e3 : (TopPair.toSSetPair.obj (TauCeti.skeletonPair C n)).hom ≫ TopCat.toSSet.map g₀.top =
      (TopPair.toSSetPair.obj (TauCeti.skeletonPair C n)).hom ≫ TopCat.toSSet.map g₁.top :=
    (Functor.map_comp _ _ _).symm.trans ((congrArg TopCat.toSSet.map
      (SkeletonGMap.map_comp_top_eq h)).trans (Functor.map_comp _ _ _))
  have e2 : SSet.chainComplexMap (TopPair.toSSetPair.obj (TauCeti.skeletonPair C n)).hom
        (ModuleCat.of R R) ≫ SSet.chainComplexMap (TopCat.toSSet.map g₀.top) (ModuleCat.of R R) =
      SSet.chainComplexMap (TopPair.toSSetPair.obj (TauCeti.skeletonPair C n)).hom
        (ModuleCat.of R R) ≫ SSet.chainComplexMap (TopCat.toSSet.map g₁.top) (ModuleCat.of R R) :=
    (Functor.map_comp _ _ _).symm.trans ((congrArg _ e3).trans (Functor.map_comp _ _ _))
  exact (Preadditive.comp_sub _ _ _).trans (sub_eq_zero.2 e2)

/-- The chain map `g₀♯ − g₁♯` on the relative singular chains of `(Xₙ, Xₙ₋₁)`. -/
def diffRelChains {n : ℕ} (g₀ g₁ : SkeletonGMap K (Y := Y) n) (h : g₀.EqOnBelow g₁) :
    letI := K.toRelCWComplex
    (TauCeti.skeletonPair C n).singularChainComplex (ModuleCat.of R R) ⟶
      (TopCat.toSSet.obj (TopCat.of Y)).chainComplex (ModuleCat.of R R) :=
  letI := K.toRelCWComplex
  (CokernelCofork.IsColimit.desc'
    ((TopPair.toSSetPair.obj (TauCeti.skeletonPair C n)).isColimitCokernelCoforkChainComplex
      (ModuleCat.of R R)) (K.diffChains R g₀ g₁) (K.diffChains_condition R h)).1

theorem singularChainComplexπ_diffRelChains {n : ℕ} (g₀ g₁ : SkeletonGMap K (Y := Y) n)
    (h : g₀.EqOnBelow g₁) :
    letI := K.toRelCWComplex
    (TauCeti.skeletonPair C n).singularChainComplexπ (ModuleCat.of R R) ≫
      K.diffRelChains R g₀ g₁ h = K.diffChains R g₀ g₁ :=
  letI := K.toRelCWComplex
  (CokernelCofork.IsColimit.desc'
    ((TopPair.toSSetPair.obj (TauCeti.skeletonPair C n)).isColimitCokernelCoforkChainComplex
      (ModuleCat.of R R)) (K.diffChains R g₀ g₁) (K.diffChains_condition R h)).2

variable [ContinuousConstSMul G Y]

/-- The chain map of a map into `Y` composed with a chain map, as the chain map of the
composite. -/
theorem chainComplexMap_comp_chainComplexMap {A B : TopCat.{u}} (a : A ⟶ B)
    (b : B ⟶ TopCat.of Y) :
    SSet.chainComplexMap (TopCat.toSSet.map a) (ModuleCat.of R R) ≫
        SSet.chainComplexMap (TopCat.toSSet.map b) (ModuleCat.of R R) =
      SSet.chainComplexMap (TopCat.toSSet.map (a ≫ b)) (ModuleCat.of R R) := by
  rw [← Functor.map_comp, ← Functor.map_comp]

theorem diffRelChains_naturality {n : ℕ} (g₀ g₁ : SkeletonGMap K (Y := Y) n)
    (h : g₀.EqOnBelow g₁) (g : G) :
    letI := K.toRelCWComplex
    TopPair.singularChainComplexMap
        (TauCeti.skeletonPairMap C C (K.isCellular_smulHom g) n) (ModuleCat.of R R) ≫
        K.diffRelChains R g₀ g₁ h =
      K.diffRelChains R g₀ g₁ h ≫
        SSet.chainComplexMap (TopCat.toSSet.map (smulTop G Y g)) (ModuleCat.of R R) := by
  let := K.toRelCWComplex
  rw [← cancel_epi ((TauCeti.skeletonPair C n).singularChainComplexπ (ModuleCat.of R R))]
  have e₀ := g₀.skeletonMap_comp_top g
  have e₁ := g₁.skeletonMap_comp_top g
  have A : (TauCeti.skeletonPair C n).singularChainComplexπ (ModuleCat.of R R) ≫
      TopPair.singularChainComplexMap
        (TauCeti.skeletonPairMap C C (K.isCellular_smulHom g) n) (ModuleCat.of R R) ≫
        K.diffRelChains R g₀ g₁ h =
      SSet.chainComplexMap (TopCat.toSSet.map
        (TauCeti.skeletonMap C C (K.isCellular_smulHom g) (n + 1))) (ModuleCat.of R R) ≫
        K.diffChains R g₀ g₁ := by
    rw [← Category.assoc, ← TopPair.singularChainComplexπ_pair_naturality,
      TauCeti.skeletonPairMap_fst]
    exact (Category.assoc _ _ _).trans
      (congrArg _ (K.singularChainComplexπ_diffRelChains R g₀ g₁ h))
  have B : (TauCeti.skeletonPair C n).singularChainComplexπ (ModuleCat.of R R) ≫
      K.diffRelChains R g₀ g₁ h ≫
        SSet.chainComplexMap (TopCat.toSSet.map (smulTop G Y g)) (ModuleCat.of R R) =
      K.diffChains R g₀ g₁ ≫
        SSet.chainComplexMap (TopCat.toSSet.map (smulTop G Y g)) (ModuleCat.of R R) := by
    rw [← Category.assoc, K.singularChainComplexπ_diffRelChains R g₀ g₁ h]
  have c₀ : SSet.chainComplexMap (TopCat.toSSet.map
        (TauCeti.skeletonMap C C (K.isCellular_smulHom g) (n + 1))) (ModuleCat.of R R) ≫
        SSet.chainComplexMap (TopCat.toSSet.map g₀.top) (ModuleCat.of R R) =
      SSet.chainComplexMap (TopCat.toSSet.map g₀.top) (ModuleCat.of R R) ≫
        SSet.chainComplexMap (TopCat.toSSet.map (smulTop G Y g)) (ModuleCat.of R R) :=
    (chainComplexMap_comp_chainComplexMap R _ _).trans ((congrArg
      (fun f ↦ SSet.chainComplexMap (TopCat.toSSet.map f) (ModuleCat.of R R)) e₀).trans
        (chainComplexMap_comp_chainComplexMap R _ _).symm)
  have c₁ : SSet.chainComplexMap (TopCat.toSSet.map
        (TauCeti.skeletonMap C C (K.isCellular_smulHom g) (n + 1))) (ModuleCat.of R R) ≫
        SSet.chainComplexMap (TopCat.toSSet.map g₁.top) (ModuleCat.of R R) =
      SSet.chainComplexMap (TopCat.toSSet.map g₁.top) (ModuleCat.of R R) ≫
        SSet.chainComplexMap (TopCat.toSSet.map (smulTop G Y g)) (ModuleCat.of R R) :=
    (chainComplexMap_comp_chainComplexMap R _ _).trans ((congrArg
      (fun f ↦ SSet.chainComplexMap (TopCat.toSSet.map f) (ModuleCat.of R R)) e₁).trans
        (chainComplexMap_comp_chainComplexMap R _ _).symm)
  have Cc : SSet.chainComplexMap (TopCat.toSSet.map
        (TauCeti.skeletonMap C C (K.isCellular_smulHom g) (n + 1))) (ModuleCat.of R R) ≫
        K.diffChains R g₀ g₁ =
      K.diffChains R g₀ g₁ ≫
        SSet.chainComplexMap (TopCat.toSSet.map (smulTop G Y g)) (ModuleCat.of R R) :=
    (Preadditive.comp_sub _ _ _).trans ((congrArg₂ (· - ·) c₀ c₁).trans
      (Preadditive.sub_comp _ _ _).symm)
  exact A.trans (Cc.trans B.symm)

/-- **The difference cochain** `d(g₀, g₁) : Hₙ(Xₙ, Xₙ₋₁) → Hₙ(Y; R)` of two `G`-maps
`g₀, g₁ : Xₙ → Y` that agree on `Xₙ₋₁`: the map induced in homology by `g₀♯ − g₁♯` on relative
chains. It is a morphism of representations. -/
def differenceCochain {n : ℕ} (g₀ g₁ : SkeletonGMap K (Y := Y) n) (h : g₀.EqOnBelow g₁) :
    (K.cellularChains R).X n ⟶ homologyRep G R Y n :=
  letI := K.toRelCWComplex
  Rep.ofHom
    { toLinearMap := (HomologicalComplex.homologyMap (K.diffRelChains R g₀ g₁ h) n).hom
      isIntertwining' g := by
        change (HomologicalComplex.homologyMap (K.diffRelChains R g₀ g₁ h) n).hom ∘ₗ
            (TauCeti.cellularChainGroupMap C C (K.isCellular_smulHom g)
              (ModuleCat.of R R) n).hom =
          (SSet.homologyMap (TopCat.toSSet.map (smulTop G Y g)) (ModuleCat.of R R) n).hom ∘ₗ
            (HomologicalComplex.homologyMap (K.diffRelChains R g₀ g₁ h) n).hom
        rw [← ModuleCat.hom_comp, ← ModuleCat.hom_comp]
        congr 1
        rw [TauCeti.cellularChainGroupMap_def]
        refine (HomologicalComplex.homologyMap_comp _ _ n).symm.trans ?_
        refine Eq.trans ?_ (HomologicalComplex.homologyMap_comp _ _ n)
        exact congrArg (HomologicalComplex.homologyMap · n)
          (K.diffRelChains_naturality R g₀ g₁ h g) }

theorem differenceCochain_hom {n : ℕ} (g₀ g₁ : SkeletonGMap K (Y := Y) n)
    (h : g₀.EqOnBelow g₁) :
    letI := K.toRelCWComplex
    (K.differenceCochain R g₀ g₁ h).hom.toLinearMap =
      (HomologicalComplex.homologyMap (K.diffRelChains R g₀ g₁ h) n).hom := rfl

omit [ContinuousConstSMul G Y] in
/-- `d(g₀, g₁) ∘ j = g₀_* − g₁_*` on `Hₙ(Xₙ)`, for `j : Hₙ(Xₙ) → Hₙ(Xₙ, Xₙ₋₁)`. -/
theorem skeletonPairπ_differenceCochain {n : ℕ} (g₀ g₁ : SkeletonGMap K (Y := Y) n)
    (h : g₀.EqOnBelow g₁) :
    letI := K.toRelCWComplex
    TauCeti.skeletonPairπ C (ModuleCat.of R R) n ≫
        HomologicalComplex.homologyMap (K.diffRelChains R g₀ g₁ h) n =
      SSet.homologyMap (TopCat.toSSet.map g₀.top) (ModuleCat.of R R) n -
        SSet.homologyMap (TopCat.toSSet.map g₁.top) (ModuleCat.of R R) n := by
  let := K.toRelCWComplex
  refine (HomologicalComplex.homologyMap_comp _ _ n).symm.trans ?_
  refine (congrArg (HomologicalComplex.homologyMap · n)
    (K.singularChainComplexπ_diffRelChains R g₀ g₁ h)).trans ?_
  exact HomologicalComplex.homologyMap_sub _ _ n

/-- **The coboundary formula** (tom Dieck II(3.14), for the constant homotopy): for `G`-maps
`g₀, g₁ : Xₙ → Y` that agree on `Xₙ₋₁`, `c^{n+1}(g₀) − c^{n+1}(g₁) = δ d(g₀, g₁)`. -/
theorem obstructionCochain_sub_eq {n : ℕ} (g₀ g₁ : SkeletonGMap K (Y := Y) n)
    (h : g₀.EqOnBelow g₁) :
    K.obstructionCochain R g₀ - K.obstructionCochain R g₁ =
      (K.cellularChains R).d (n + 1) n ≫ K.differenceCochain R g₀ g₁ h := by
  let := K.toRelCWComplex
  refine Rep.hom_ext (Representation.IntertwiningMap.toLinearMap_injective _ _ ?_)
  dsimp only
  rw [Rep.hom_comp_toLinearMap, differenceCochain_hom, cellularChains_d_hom]
  have key : TauCeti.skeletonPairδ C (ModuleCat.of R R) n ≫
        SSet.homologyMap (TopCat.toSSet.map g₀.top) (ModuleCat.of R R) n -
      TauCeti.skeletonPairδ C (ModuleCat.of R R) n ≫
        SSet.homologyMap (TopCat.toSSet.map g₁.top) (ModuleCat.of R R) n =
      TauCeti.cellularDifferential C (ModuleCat.of R R) n ≫
        HomologicalComplex.homologyMap (K.diffRelChains R g₀ g₁ h) n := by
    rw [← Preadditive.comp_sub, ← skeletonPairπ_differenceCochain,
      TauCeti.cellularDifferential_eq_skeletonPairδ_comp_skeletonPairπ, Category.assoc]
  exact congrArg ModuleCat.Hom.hom key

variable {K} in
/-- The restriction of a `G`-map on `Xₙ₊₁` to `Xₙ`. -/
def SkeletonGMap.restrictSucc {n : ℕ} (g : SkeletonGMap K (Y := Y) (n + 1)) :
    SkeletonGMap K (Y := Y) n :=
  ⟨g.toFun.comp ⟨Set.inclusion (K.skeletonLT_subset_succ (n + 1)), continuous_inclusion _⟩,
    fun g' x ↦ g.map_smul g' ⟨x.1, K.skeletonLT_subset_succ (n + 1) x.2⟩⟩

/-- **Homotopy invariance**: homotopic maps `Xₙ → Y` have the same obstruction cochain. -/
theorem obstructionCochain_eq_of_homotopic {n : ℕ} {g₀ g₁ : SkeletonGMap K (Y := Y) n}
    (H : g₀.toFun.Homotopic g₁.toFun) :
    K.obstructionCochain R g₀ = K.obstructionCochain R g₁ := by
  let := K.toRelCWComplex
  have H' : TopCat.Homotopy g₀.top g₁.top :=
    (H.comp (ContinuousMap.Homotopic.refl _)).some
  have e := (H'.toSSet.chainComplexMap (ModuleCat.of R R)).homologyMap_eq n
  refine Rep.hom_ext (Representation.IntertwiningMap.toLinearMap_injective _ _ ?_)
  dsimp only
  rw [obstructionCochain_hom, obstructionCochain_hom]
  exact congrArg (fun φ ↦ (TauCeti.skeletonPairδ C (ModuleCat.of R R) n ≫ φ).hom) e

/-- **The obstruction class vanishes if the map extends after restriction** (tom Dieck II(3.10),
one half of the exactness): if the restriction of `g : Xₙ → Y` to `Xₙ₋₁` extends to a `G`-map
`g₂ : Xₙ₊₁ → Y`, then `c^{n+1}(g) = δ d(g, g₂|Xₙ)` is a coboundary. -/
theorem obstructionCochain_isCoboundary_of_extends {n : ℕ} (g : SkeletonGMap K (Y := Y) n)
    (g₂ : SkeletonGMap K (Y := Y) (n + 1))
    (hg : ∀ x (hx : x ∈ K.skeletonLT n),
      g₂.toFun ⟨x, K.skeletonLT_mono (by omega) hx⟩ =
        g.toFun ⟨x, K.skeletonLT_subset_succ n hx⟩) :
    ∃ c : (K.cellularChains R).X n ⟶ homologyRep G R Y n,
      K.obstructionCochain R g = (K.cellularChains R).d (n + 1) n ≫ c := by
  have h0 : K.obstructionCochain R g₂.restrictSucc = 0 :=
    K.obstructionCochain_eq_zero_of_extends R _ g₂.toFun fun _ ↦ rfl
  have hE : g.EqOnBelow g₂.restrictSucc := fun x hx ↦ (hg x hx).symm
  exact ⟨K.differenceCochain R g g₂.restrictSucc hE, by
    rw [← K.obstructionCochain_sub_eq R g g₂.restrictSucc hE, h0, sub_zero]⟩

end RelGCWComplex

namespace RelGCWComplex

section Homotopy

universe v w

variable {G : Type v} [Group G] [TopologicalSpace G] {X : Type w} [TopologicalSpace X]
  [MulAction G X] [ContinuousSMul G X] {C D : Set X}
  {Y : Type*} [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]

omit [TopologicalSpace G] [ContinuousSMul G X] [ContinuousSMul G Y] in
/-- A map with a continuous two-sided inverse has the disk lifting property. -/
theorem _root_.TopComb.hasDiskLifting_of_inverse {Y' Z' : Type*} [TopologicalSpace Y']
    [TopologicalSpace Z'] (f : C(Y', Z')) (s : C(Z', Y')) (h₁ : ∀ z, f (s z) = z)
    (h₂ : ∀ y, s (f y) = y) (q : ℕ) : HasDiskLifting f q := by
  intro a b hab
  refine ⟨s.comp b, fun x ↦ by simp [hab x, h₂], ⟨fun p ↦ b p.2, by fun_prop⟩, fun _ ↦ rfl,
    fun x ↦ by simp [h₁], fun _ _ ↦ rfl⟩

omit [TopologicalSpace G] [ContinuousSMul G X] [ContinuousSMul G Y] in
/-- The map of fixed point sets of the identity has the disk lifting property. -/
theorem hasDiskLifting_fixedRestrict_id (H : Subgroup G) (q : ℕ) :
    HasDiskLifting (fixedRestrict (ContinuousMap.id Y) (fun _ _ ↦ rfl) univ H) q :=
  hasDiskLifting_of_inverse _
    ⟨fun y ↦ ⟨y.1, mem_univ _, y.2⟩, (continuous_subtype_val.subtype_mk _)⟩
    (fun _ ↦ Subtype.ext rfl) (fun _ ↦ Subtype.ext rfl) q

/-- **Equivariant homotopy on the `(n − 1)`-skeleton** (tom Dieck II(3.15)(i)). Let `G` act freely
on `C ∖ D` and let `π_k(Y) = 0` for `k < n`. Two `G`-maps `g₀, g₁` on `Xₙ₋₁` that agree on `D`
are `G`-homotopic relative to `D`: the obstructions to a homotopy on the cylinder
`(Xₙ₋₁ × I, Xₙ₋₁ × ∂I ∪ D × I)`, whose cells have dimension at most `n`, vanish. -/
theorem exists_gHomotopy_skeletonLT_of_free [Nonempty Y] (K : RelGCWComplex G C D)
    (hfree : ∀ x ∈ C, x ∉ D → MulAction.stabilizer G x = ⊥) {n : ℕ}
    (hY : ∀ k < n, ∀ y : Y, Subsingleton (HomotopyGroup (Fin k) Y y))
    (g₀ g₁ : X → Y) (hc₀ : ContinuousOn g₀ (K.skeletonLT n))
    (hc₁ : ContinuousOn g₁ (K.skeletonLT n))
    (hG₀ : ∀ (g : G), ∀ x ∈ K.skeletonLT n, g₀ (g • x) = g • g₀ x)
    (hG₁ : ∀ (g : G), ∀ x ∈ K.skeletonLT n, g₁ (g • x) = g • g₁ x)
    (hD : ∀ a ∈ D, g₀ a = g₁ a) :
    ∃ H : I × X → Y, ContinuousOn H (univ ×ˢ K.skeletonLT n) ∧
      (∀ (g : G) t, ∀ x ∈ K.skeletonLT n, H (t, g • x) = g • H (t, x)) ∧
      (∀ x ∈ K.skeletonLT n, H (0, x) = g₀ x ∧ H (1, x) = g₁ x) ∧
      ∀ t, ∀ a ∈ D, H (t, a) = g₀ a := by
  classical
  have hE := K.isSubcomplex_skeletonLT n
  let K' := hE.toRelGCWComplex
  let KC := K'.cylinder
  have hDE : D ⊆ K.skeletonLT n := K.base_subset_skeletonLT n
  have hEc : IsClosed (K.skeletonLT n) := K.isClosed_skeletonLT n
  have hDc : IsClosed D := K.isClosed_base
  have h01 : (0 : I) ≠ 1 := fun h ↦ by simpa using congrArg Subtype.val h
  have hfreeC : ∀ p ∈ {p : GCyl X | p.2 ∈ K.skeletonLT n},
      p ∉ cylBase (C := K.skeletonLT n) (D := D) → MulAction.stabilizer G p = ⊥ := by
    intro p hp hpB
    rw [GCyl.stabilizer_eq]
    exact hfree _ (K.skeletonLT_subset n hp) fun h ↦ hpB (.inr h)
  let κ : GCyl X → Y := fun p ↦ if p.1 = 1 then g₁ p.2 else g₀ p.2
  have hκ : ContinuousOn κ (cylBase (C := K.skeletonLT n) (D := D)) := by
    have hS₀ : ContinuousOn κ {p : GCyl X | (p.1 = 0 ∧ p.2 ∈ K.skeletonLT n) ∨ p.2 ∈ D} := by
      refine (hc₀.comp (continuous_snd (X := I) (Y := X)).continuousOn ?_).congr ?_
      · rintro p (⟨-, h⟩ | h)
        exacts [h, hDE h]
      · rintro p (⟨h0, -⟩ | h)
        · change (if p.1 = 1 then g₁ p.2 else g₀ p.2) = g₀ p.2
          rw [ite_eq_right (by rw [h0]; exact h01)]
        · change (if p.1 = 1 then g₁ p.2 else g₀ p.2) = g₀ p.2
          split_ifs
          exacts [(hD _ h).symm, rfl]
    have hS₁ : ContinuousOn κ {p : GCyl X | p.1 = 1 ∧ p.2 ∈ K.skeletonLT n} := by
      refine (hc₁.comp (continuous_snd (X := I) (Y := X)).continuousOn ?_).congr ?_
      · intro p hp
        exact hp.2
      intro p hp
      change (if p.1 = 1 then g₁ p.2 else g₀ p.2) = g₁ p.2
      rw [ite_eq_left hp.1]
    refine (hS₀.union_of_isClosed hS₁ ?_ ?_).mono ?_
    · exact ((isClosed_singleton.preimage (continuous_fst (X := I) (Y := X))).inter
        (hEc.preimage (continuous_snd (X := I) (Y := X)))).union
        (hDc.preimage (continuous_snd (X := I) (Y := X)))
    · exact (isClosed_singleton.preimage (continuous_fst (X := I) (Y := X))).inter
        (hEc.preimage (continuous_snd (X := I) (Y := X)))
    · rintro p (⟨h01 | h01, h⟩ | h)
      exacts [.inl (.inl ⟨h01, h⟩), .inr ⟨h01, h⟩, .inl (.inr h)]
  have hκG : ∀ (g : G), ∀ p ∈ cylBase (C := K.skeletonLT n) (D := D), κ (g • p) = g • κ p := by
    intro g p hp
    have hp2 : p.2 ∈ K.skeletonLT n := by
      rcases hp with ⟨-, h⟩ | h
      exacts [h, hDE h]
    change (if p.1 = 1 then g₁ (g • p.2) else g₀ (g • p.2)) =
      g • (if p.1 = 1 then g₁ p.2 else g₀ p.2)
    split_ifs
    exacts [hG₁ g _ hp2, hG₀ g _ hp2]
  obtain ⟨L, hLc, hLG, hLB⟩ := KC.exists_extend_skeletonLT_of_free hfreeC hY κ hκ hκG
  have hsk : ∀ p : GCyl X, p.2 ∈ K.skeletonLT n → p ∈ KC.skeletonLT (n + 1) :=
    fun p hp ↦ .inr ⟨hp, hp⟩
  refine ⟨fun q ↦ L q, ?_, fun g t x hx ↦ hLG g (t, x) (hsk (t, x) hx), fun x hx ↦ ?_,
    fun t a ha ↦ ?_⟩
  · exact hLc.mono fun q hq ↦ hsk q hq.2
  · refine ⟨?_, ?_⟩
    · change L (0, x) = g₀ x
      rw [hLB (0, x) (.inl ⟨.inl rfl, hx⟩)]
      change (if (0 : I) = 1 then g₁ x else g₀ x) = g₀ x
      rw [ite_eq_right h01]
    · change L (1, x) = g₁ x
      rw [hLB (1, x) (.inl ⟨.inr rfl, hx⟩)]
      change (if (1 : I) = 1 then g₁ x else g₀ x) = g₁ x
      rw [ite_eq_left rfl]
  · change L (t, a) = g₀ a
    rw [hLB (t, a) (.inr ha)]
    change (if t = 1 then g₁ a else g₀ a) = g₀ a
    split_ifs
    exacts [(hD a ha).symm, rfl]

/-- **Equivariant homotopy extension from `Xₙ₋₁` to `Xₙ`** (tom Dieck II(2.5) for the identity of
`Y`). Let `g'` be a `G`-map on `Xₙ` and `H'` a `G`-homotopy on `Xₙ₋₁` from `g'` to a `G`-map `g`.
Then `g'` is `G`-homotopic on `Xₙ` to a `G`-map `g''` that agrees with `g` on `Xₙ₋₁`. -/
theorem exists_homotopy_extension_skeletonLT (K : RelGCWComplex G C D) {n : ℕ}
    (g' g : X → Y) (hc' : ContinuousOn g' (K.skeletonLT (n + 1)))
    (hG' : ∀ (γ : G), ∀ x ∈ K.skeletonLT (n + 1), g' (γ • x) = γ • g' x)
    (hc : ContinuousOn g (K.skeletonLT n))
    (hG : ∀ (γ : G), ∀ x ∈ K.skeletonLT n, g (γ • x) = γ • g x)
    (H' : I × X → Y) (hH'c : ContinuousOn H' (univ ×ˢ K.skeletonLT n))
    (hH'G : ∀ (γ : G) t, ∀ x ∈ K.skeletonLT n, H' (t, γ • x) = γ • H' (t, x))
    (hH'0 : ∀ x ∈ K.skeletonLT n, H' (0, x) = g' x)
    (hH'1 : ∀ x ∈ K.skeletonLT n, H' (1, x) = g x) :
    ∃ g'' : X → Y, ContinuousOn g'' (K.skeletonLT (n + 1)) ∧
      (∀ (γ : G), ∀ x ∈ K.skeletonLT (n + 1), g'' (γ • x) = γ • g'' x) ∧
      (∀ x ∈ K.skeletonLT n, g'' x = g x) ∧
      ∃ H₂ : I × X → Y, ContinuousOn H₂ (univ ×ˢ K.skeletonLT (n + 1)) ∧
        (∀ x ∈ K.skeletonLT (n + 1), H₂ (0, x) = g' x) ∧
        ∀ x ∈ K.skeletonLT (n + 1), H₂ (1, x) = g'' x := by
  classical
  have hE := (K.relSkeletonLT n).isSubcomplex_skeletonLT (n + 1)
  let K₂ := hE.toRelGCWComplex
  have hC : (K.relSkeletonLT n).skeletonLT (n + 1) = K.skeletonLT (n + 1) := by
    rw [relSkeletonLT_skeletonLT, Nat.max_eq_left (Nat.le_succ n)]
  have hsub : K.skeletonLT n ⊆ K.skeletonLT (n + 1) := K.skeletonLT_subset_succ n
  let h : I × X → Y := fun q ↦ if q.2 ∈ K.skeletonLT n then H' q else g' q.2
  have hh : ContinuousOn h ({0} ×ˢ (K.relSkeletonLT n).skeletonLT (n + 1) ∪
      univ ×ˢ K.skeletonLT n) := by
    rw [hC]
    refine ContinuousOn.union_of_isClosed ?_ ?_
      (isClosed_singleton.prod (K.isClosed_skeletonLT _)) (isClosed_univ.prod
        (K.isClosed_skeletonLT _))
    · refine (hc'.comp continuous_snd.continuousOn ?_).congr fun q hq ↦ ?_
      · intro q hq
        exact hq.2
      obtain ⟨q1, q2⟩ := q
      obtain ⟨rfl, -⟩ := hq
      change (if q2 ∈ K.skeletonLT n then H' (0, q2) else g' q2) = g' q2
      split_ifs with hq2
      exacts [hH'0 q2 hq2, rfl]
    · exact hH'c.congr fun q hq ↦ ite_eq_left hq.2
  have hhG : ∀ (γ : G) t x, (t, x) ∈ ({0} ×ˢ (K.relSkeletonLT n).skeletonLT (n + 1) ∪
      univ ×ˢ K.skeletonLT n : Set (I × X)) → h (t, γ • x) = γ • h (t, x) := by
    intro γ t x hx
    rw [hC] at hx
    by_cases hxn : x ∈ K.skeletonLT n
    · change (if γ • x ∈ K.skeletonLT n then H' (t, γ • x) else g' (γ • x)) =
        γ • (if x ∈ K.skeletonLT n then H' (t, x) else g' x)
      rw [ite_eq_left (K.smul_mem_skeletonLT γ hxn), ite_eq_left hxn]
      exact hH'G γ t x hxn
    · have hgx : γ • x ∉ K.skeletonLT n := fun h' ↦ hxn (by
        simpa using K.smul_mem_skeletonLT γ⁻¹ h')
      have hx1 : x ∈ K.skeletonLT (n + 1) := by
        rcases hx with ⟨-, h'⟩ | ⟨-, h'⟩
        exacts [h', absurd h' hxn]
      change (if γ • x ∈ K.skeletonLT n then H' (t, γ • x) else g' (γ • x)) =
        γ • (if x ∈ K.skeletonLT n then H' (t, x) else g' x)
      rw [ite_eq_right hgx, ite_eq_right hxn]
      exact hG' γ x hx1
  obtain ⟨H₂, L, hH₂c, -, hH₂h, hLc, hLG, hLD, -, hfL⟩ := K₂.exists_extend_lift
    (ContinuousMap.id Y) (fun _ _ ↦ rfl) (S := fun _ ↦ univ) (fun _ _ _ ↦ le_rfl)
    (fun _ _ _ _ ↦ mem_univ _) (fun m j ↦ hasDiskLifting_fixedRestrict_id _ m) h hh hhG
    g hc hG (fun _ _ ↦ mem_univ _) (fun a ha ↦ by
      change g a = if a ∈ K.skeletonLT n then H' (1, a) else g' a
      rw [ite_eq_left ha, hH'1 a ha])
  rw [hC] at hH₂c hLc hLG hfL
  refine ⟨L, hLc, hLG, hLD, H₂, hH₂c, fun x hx ↦ ?_, fun x hx ↦ (hfL x hx).symm⟩
  rw [hH₂h (0, x) (.inl ⟨rfl, by rw [hC]; exact hx⟩)]
  change (if x ∈ K.skeletonLT n then H' (0, x) else g' x) = g' x
  split_ifs with hxn
  exacts [hH'0 x hxn, rfl]

end Homotopy

section Independence

universe u

variable {G X : Type u} [Group G] [TopologicalSpace G] [DiscreteTopology G] [TopologicalSpace X]
  [T2Space X] [MulAction G X] [ContinuousSMul G X] {C D : Set X}
  (K : RelGCWComplex.{u, u} G C D) (R : Type u) [CommRing R]
  {Y : Type u} [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]

/-- **Independence of the obstruction class** (tom Dieck, p. 119, as used in arXiv:1509.02959,
Section 2.6). Let `G` act freely on `C ∖ D` and let `π_k(Y) = 0` for `k < n`.
For two `G`-maps `g, g' : Xₙ → Y` that agree on `D`, the obstruction cochains are cohomologous:
`c^{n+1}(g) − c^{n+1}(g') = δ c`. The restrictions to `Xₙ₋₁` are `G`-homotopic relative to `D`
(`exists_gHomotopy_skeletonLT_of_free`), so `g'` is homotopic to a `G`-map `g''` agreeing with `g`
on `Xₙ₋₁` (`exists_homotopy_extension_skeletonLT`); then `c^{n+1}(g') = c^{n+1}(g'')`, and
`c^{n+1}(g) − c^{n+1}(g'') = δ d(g, g'')`. -/
theorem obstructionCochain_sub_isCoboundary_of_free [Nonempty Y]
    (hfree : ∀ x ∈ C, x ∉ D → MulAction.stabilizer G x = ⊥) {n : ℕ}
    (hY : ∀ k < n, ∀ y : Y, Subsingleton (HomotopyGroup (Fin k) Y y))
    (g g' : SkeletonGMap K (Y := Y) n)
    (hD : ∀ a (ha : a ∈ D), g.toFun ⟨a, K.base_subset_skeletonLT _ ha⟩ =
      g'.toFun ⟨a, K.base_subset_skeletonLT _ ha⟩) :
    ∃ c : (K.cellularChains R).X n ⟶ homologyRep G R Y n,
      K.obstructionCochain R g - K.obstructionCochain R g' =
        (K.cellularChains R).d (n + 1) n ≫ c := by
  classical
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  let ext : SkeletonGMap K (Y := Y) n → X → Y := fun f x ↦
    if hx : x ∈ K.skeletonLT (n + 1) then f.toFun ⟨x, hx⟩ else y₀
  have hext : ∀ (f : SkeletonGMap K (Y := Y) n) x (hx : x ∈ K.skeletonLT (n + 1)),
      ext f x = f.toFun ⟨x, hx⟩ := fun f x hx ↦ dite_eq_left hx
  have hextc : ∀ f : SkeletonGMap K (Y := Y) n, ContinuousOn (ext f) (K.skeletonLT (n + 1)) :=
    fun f ↦ continuousOn_iff_continuous_domRestrict.2 ((f.toFun.continuous).congr fun x ↦
      (hext f x x.2).symm)
  have hextG : ∀ (f : SkeletonGMap K (Y := Y) n) (γ : G), ∀ x ∈ K.skeletonLT (n + 1),
      ext f (γ • x) = γ • ext f x := fun f γ x hx ↦ by
    rw [hext f _ (K.smul_mem_skeletonLT γ hx), hext f x hx]
    exact f.map_smul γ ⟨x, hx⟩
  have hsub := K.skeletonLT_subset_succ n
  obtain ⟨H', hH'c, hH'G, hH'01, -⟩ := K.exists_gHomotopy_skeletonLT_of_free hfree hY
    (ext g') (ext g) ((hextc g').mono hsub) ((hextc g).mono hsub)
    (fun γ x hx ↦ hextG g' γ x (hsub hx)) (fun γ x hx ↦ hextG g γ x (hsub hx))
    (fun a ha ↦ by
      rw [hext g' a (K.base_subset_skeletonLT _ ha), hext g a (K.base_subset_skeletonLT _ ha)]
      exact (hD a ha).symm)
  obtain ⟨g'', hc'', hG'', hg'', H₂, hH₂c, hH₂0, hH₂1⟩ :=
    K.exists_homotopy_extension_skeletonLT (ext g') (ext g) (hextc g') (hextG g')
      ((hextc g).mono hsub) (fun γ x hx ↦ hextG g γ x (hsub hx)) H' hH'c hH'G
      (fun x hx ↦ (hH'01 x hx).1) (fun x hx ↦ (hH'01 x hx).2)
  let G'' : SkeletonGMap K (Y := Y) n :=
    ⟨⟨fun x ↦ g'' x, continuousOn_iff_continuous_domRestrict.1 hc''⟩,
      fun γ x ↦ hG'' γ x x.2⟩
  have hE : g.EqOnBelow G'' := fun x hx ↦ by
    change g.toFun _ = g'' x
    rw [hg'' x hx, hext g x (hsub hx)]
  have hhom : g'.toFun.Homotopic G''.toFun := ⟨{
    toFun := fun q ↦ H₂ (q.1, q.2.1)
    continuous_toFun := (continuousOn_iff_continuous_domRestrict.1 hH₂c).comp
      (f := fun q : I × K.skeletonLT (n + 1) ↦ (⟨(q.1, q.2.1), mem_univ _, q.2.2⟩ :
        ↥(univ ×ˢ K.skeletonLT (n + 1))))
      ((continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).subtype_mk _)
    map_zero_left := fun x ↦ by
      change H₂ (0, x.1) = g'.toFun x
      rw [hH₂0 x.1 x.2, hext g' x.1 x.2]
    map_one_left := fun x ↦ hH₂1 x.1 x.2 }⟩
  refine ⟨K.differenceCochain R g G'' hE, ?_⟩
  rw [K.obstructionCochain_eq_of_homotopic R hhom, K.obstructionCochain_sub_eq R g G'' hE]

end Independence

end RelGCWComplex

namespace RelGCWComplex

section HomotopyBase

universe v w

variable {G : Type v} [Group G] [TopologicalSpace G] {X : Type w} [TopologicalSpace X]
  [MulAction G X] [ContinuousSMul G X] {C D : Set X}
  {Y : Type*} [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]

/-- **Equivariant homotopy extension from the base** (tom Dieck II(2.5) for the identity of `Y`).
If a `G`-map `L` on `C` is `G`-homotopic on `D` to a `G`-map `κ`, then there is a `G`-map on `C`
that agrees with `κ` on `D`. -/
theorem exists_eq_on_base_of_gHomotopy (K : RelGCWComplex G C D) (L : X → Y)
    (hLc : ContinuousOn L C) (hLG : ∀ (γ : G), ∀ x ∈ C, L (γ • x) = γ • L x)
    (κ : X → Y) (hκc : ContinuousOn κ D) (hκG : ∀ (γ : G), ∀ a ∈ D, κ (γ • a) = γ • κ a)
    (H : I × X → Y) (hHc : ContinuousOn H (univ ×ˢ D))
    (hHG : ∀ (γ : G) t, ∀ a ∈ D, H (t, γ • a) = γ • H (t, a))
    (hH0 : ∀ a ∈ D, H (0, a) = L a) (hH1 : ∀ a ∈ D, H (1, a) = κ a) :
    ∃ L' : X → Y, ContinuousOn L' C ∧ (∀ (γ : G), ∀ x ∈ C, L' (γ • x) = γ • L' x) ∧
      ∀ a ∈ D, L' a = κ a := by
  classical
  let h : I × X → Y := fun q ↦ if q.2 ∈ D then H q else L q.2
  have hh : ContinuousOn h ({0} ×ˢ C ∪ univ ×ˢ D) := by
    refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_singleton.prod K.isClosed)
      (isClosed_univ.prod K.isClosed_base)
    · refine (hLc.comp continuous_snd.continuousOn ?_).congr fun q hq ↦ ?_
      · intro q hq
        exact hq.2
      obtain ⟨q1, q2⟩ := q
      obtain ⟨rfl, -⟩ := hq
      change (if q2 ∈ D then H (0, q2) else L q2) = L q2
      split_ifs with hq2
      exacts [hH0 q2 hq2, rfl]
    · exact hHc.congr fun q hq ↦ ite_eq_left hq.2
  have hhG : ∀ (γ : G) t x, (t, x) ∈ ({0} ×ˢ C ∪ univ ×ˢ D : Set (I × X)) →
      h (t, γ • x) = γ • h (t, x) := by
    intro γ t x hx
    by_cases hxD : x ∈ D
    · change (if γ • x ∈ D then H (t, γ • x) else L (γ • x)) =
        γ • (if x ∈ D then H (t, x) else L x)
      rw [ite_eq_left (K.smul_mem_base γ hxD), ite_eq_left hxD]
      exact hHG γ t x hxD
    · have hgx : γ • x ∉ D := fun h' ↦ hxD (by simpa using K.smul_mem_base γ⁻¹ h')
      have hxC : x ∈ C := by
        rcases hx with ⟨-, h'⟩ | ⟨-, h'⟩
        exacts [h', absurd h' hxD]
      change (if γ • x ∈ D then H (t, γ • x) else L (γ • x)) =
        γ • (if x ∈ D then H (t, x) else L x)
      rw [ite_eq_right hgx, ite_eq_right hxD]
      exact hLG γ x hxC
  obtain ⟨-, L', -, -, -, hL'c, hL'G, hL'D, -, -⟩ := K.exists_extend_lift
    (ContinuousMap.id Y) (fun _ _ ↦ rfl) (S := fun _ ↦ univ) (fun _ _ _ ↦ le_rfl)
    (fun _ _ _ _ ↦ mem_univ _) (fun m j ↦ hasDiskLifting_fixedRestrict_id _ m) h hh hhG
    κ hκc hκG (fun _ _ ↦ mem_univ _) (fun a ha ↦ by
      change κ a = if a ∈ D then H (1, a) else L a
      rw [ite_eq_left ha, hH1 a ha])
  exact ⟨L', hL'c, hL'G, hL'D⟩

end HomotopyBase

section NoExtension

universe u

variable {G X : Type u} [Group G] [TopologicalSpace G] [DiscreteTopology G] [TopologicalSpace X]
  [T2Space X] [MulAction G X] [ContinuousSMul G X] {C D : Set X}
  (K : RelGCWComplex.{u, u} G C D) (R : Type u) [CommRing R]
  {Y : Type u} [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]

/-- **A nonzero obstruction class excludes an extension** (tom Dieck, p. 119, the direction used
in arXiv:1509.02959, Section 2.6). Let `G` act freely on `C ∖ D`, let `π_k(Y) = 0` for `k < n`,
and let `g : Xₙ → Y` be a `G`-map whose obstruction cocycle `c^{n+1}(g)` is not a coboundary.
Then no `G`-map on `Xₙ₊₁` agrees with `g` on `D`. -/
theorem not_exists_extend_of_not_isCoboundary [Nonempty Y]
    (hfree : ∀ x ∈ C, x ∉ D → MulAction.stabilizer G x = ⊥) {n : ℕ}
    (hY : ∀ k < n, ∀ y : Y, Subsingleton (HomotopyGroup (Fin k) Y y))
    (g : SkeletonGMap K (Y := Y) n)
    (hnot : ¬ ∃ c : (K.cellularChains R).X n ⟶ homologyRep G R Y n,
      K.obstructionCochain R g = (K.cellularChains R).d (n + 1) n ≫ c)
    (L : X → Y) (hLc : ContinuousOn L (K.skeletonLT (n + 2)))
    (hLG : ∀ (γ : G), ∀ x ∈ K.skeletonLT (n + 2), L (γ • x) = γ • L x)
    (hLD : ∀ a (ha : a ∈ D), L a = g.toFun ⟨a, K.base_subset_skeletonLT _ ha⟩) : False := by
  have hsub : K.skeletonLT (n + 1) ⊆ K.skeletonLT (n + 2) := K.skeletonLT_subset_succ (n + 1)
  let g' : SkeletonGMap K (Y := Y) n :=
    ⟨⟨fun x ↦ L x, (continuousOn_iff_continuous_domRestrict.1 (hLc.mono hsub))⟩,
      fun γ x ↦ hLG γ x (hsub x.2)⟩
  have h0 : K.obstructionCochain R g' = 0 :=
    K.obstructionCochain_eq_zero_of_extends R g'
      ⟨fun x ↦ L x, continuousOn_iff_continuous_domRestrict.1 hLc⟩ fun _ ↦ rfl
  obtain ⟨c, hc⟩ := K.obstructionCochain_sub_isCoboundary_of_free R hfree hY g g'
    fun a ha ↦ (hLD a ha).symm
  rw [h0, sub_zero] at hc
  exact hnot ⟨c, hc⟩

end NoExtension

end RelGCWComplex

end TopComb

module

public import TopComb.GCW.RealizationClass

/-!
# Naturality of the difference and its class

The difference of two maps that agree below the top dimension is natural on
relative chains. Transporting a prescribed lower homotopy commutes with
precomposition by a cellular map and postcomposition by an equivariant map.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Set Topology

namespace TopComb.RelGCWComplex

open PairDifference

variable {G X : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G] [TopologicalSpace X]
  [T2Space X] [MulAction G X] [ContinuousSMul G X] {C D : Set X}
  {K : RelGCWComplex.{0, 0} G C D} {Y : Type} [TopologicalSpace Y]
  [MulAction G Y] [ContinuousSMul G Y] {n : ℕ}
  {a b : SkeletonGMap K (Y := Y) n}

section Precomp

variable {X' : Type} [TopologicalSpace X'] [T2Space X'] [MulAction G X'] [ContinuousSMul G X']
  {C' D' : Set X'} {K' : RelGCWComplex.{0, 0} G C' D'} (f : CellularGMap K' K)

/-- The map on a chosen skeleton, including the base in degree zero. -/
def CellularGMap.onSkeletonLT (n : ℕ) : C(K'.skeletonLT n, K.skeletonLT n) :=
  ⟨fun x ↦ ⟨(f.toFun ⟨x.1, K'.skeletonLT_subset n x.2⟩ : X), f.mapsTo_skeletonLT n _ x.2⟩,
    (continuous_subtype_val.comp (f.toFun.continuous.comp
      (continuous_subtype_val.subtype_mk _))).subtype_mk _⟩

namespace SkeletonGMap

omit [ContinuousSMul G Y] in
theorem precomp_top (a : SkeletonGMap K (Y := Y) n) (f : CellularGMap K' K) :
    letI := K.toRelCWComplex
    letI := K'.toRelCWComplex
    TopPair.Hom.fst (TauCeti.skeletonPairMap C' C f.isCellular n) ≫ a.top =
      (a.precomp f).top := by
  let := K.toRelCWComplex
  let := K'.toRelCWComplex
  rw [TauCeti.skeletonPairMap_fst]
  ext x
  change a.top ((TauCeti.skeletonMap C' C f.isCellular (n + 1)).hom.toFun x) = _
  erw [TauCeti.skeletonMap_apply]
  rfl

omit [ContinuousSMul G Y] [DiscreteTopology G] [T2Space X] [ContinuousSMul G X] [T2Space X'] in
theorem EqOnBelow.precomp (e : a.EqOnBelow b) (f : CellularGMap K' K) :
    (a.precomp f).EqOnBelow (b.precomp f) :=
  fun x hx ↦ e _ (f.onSkeletonLT n ⟨x, hx⟩).2

theorem differenceCochain_precomp (e : a.EqOnBelow b) (f : CellularGMap K' K) :
    K'.differenceCochain ℤ (a.precomp f) (b.precomp f) (e.precomp f) =
      (cellularChainsMap ℤ f).f n ≫ K.differenceCochain ℤ a b e := by
  let := K.toRelCWComplex
  let := K'.toRelCWComplex
  have h := precomp_homology ℤ (TauCeti.skeletonPairMap C' C f.isCellular n)
    a.top b.top (map_comp_top_eq e) (a.precomp f).top (b.precomp f).top
    (map_comp_top_eq (e.precomp f)) (a.precomp_top f) (b.precomp_top f) n
  refine Rep.hom_ext (Representation.IntertwiningMap.toLinearMap_injective _ _ ?_)
  dsimp only
  rw [Rep.hom_comp_toLinearMap, differenceCochain_hom, differenceCochain_hom]
  change _ = _ ∘ₗ
    (TauCeti.cellularChainGroupMap C' C f.isCellular (ModuleCat.of ℤ ℤ) n).hom
  rw [← ModuleCat.hom_comp, TauCeti.cellularChainGroupMap_def]
  exact congrArg ModuleCat.Hom.hom h.symm

namespace BelowHomotopy

/-- Pull back a homotopy along a cellular map. -/
def precomp (k : a.BelowHomotopy b) (f : CellularGMap K' K) :
    (a.precomp f).BelowHomotopy (b.precomp f) where
  homotopy := k.homotopy.compContinuousMap (f.onSkeletonLT n)
  map_smul γ t x := (congrArg (fun y ↦ k.homotopy (t, y)) (Subtype.ext
    (f.map_smul γ ⟨x.1, K'.skeletonLT_subset n x.2⟩))).trans
      (k.map_smul γ t (f.onSkeletonLT n x))

/-- Naturality in the source on cochains. -/
theorem difference_precomp (k : a.BelowHomotopy b) (f : CellularGMap K' K) :
    (k.precomp f).difference ℤ = (cellularChainsMap ℤ f).f n ≫ k.difference ℤ := by
  obtain ⟨g, e, H, hH, -⟩ := k.exists_lift (c := a) (fun _ _ ↦ rfl)
  let F := H.compContinuousMap (f.onSkeletonLT (n + 1))
  have he : (k.precomp f).Extends F := fun t x ↦ hH t (f.onSkeletonLT n x)
  rw [(k.precomp f).difference_eq ℤ (e.precomp f) F he, k.difference_eq ℤ e H hH,
    differenceCochain_precomp]

/-- **II(3.16), naturality in the source.** -/
theorem gamma_precomp (k : a.BelowHomotopy b) (f : CellularGMap K' K)
    (hX : C ⊆ K.skeletonLT (n + 1)) (hX' : C' ⊆ K'.skeletonLT (n + 1)) :
    cellularCohomologyMap ℤ f (homologyRep G ℤ Y n) n (k.gamma hX) =
      (k.precomp f).gamma hX' := by
  unfold cellularCohomologyMap gamma
  erw [← ModuleCat.comp_apply, HomologicalComplex.homologyπ_naturality, ModuleCat.comp_apply]
  congr 1
  apply HomologicalComplex.moduleCat_iCycles_injective
  erw [HomologicalComplex.moduleCat_iCycles_cyclesMap_apply, iCycles_cycle, iCycles_cycle]
  exact (k.difference_precomp f).symm

end BelowHomotopy

end SkeletonGMap

end Precomp

section Postcomp

variable {Y' : Type} [TopologicalSpace Y'] [MulAction G Y'] [ContinuousSMul G Y']
  (f : C(Y, Y')) (hf : ∀ (γ : G) y, f (γ • y) = γ • f y)

namespace SkeletonGMap

omit [ContinuousSMul G Y] [ContinuousSMul G Y'] [DiscreteTopology G] [T2Space X]
  [ContinuousSMul G X] in
theorem EqOnBelow.postcomp (e : a.EqOnBelow b) :
    (SkeletonGMap.postcomp K a f hf).EqOnBelow (SkeletonGMap.postcomp K b f hf) :=
  fun x hx ↦ congrArg f (e x hx)

theorem differenceCochain_postcomp (e : a.EqOnBelow b) :
    K.differenceCochain ℤ (postcomp K a f hf) (postcomp K b f hf) (e.postcomp f hf) =
      K.differenceCochain ℤ a b e ≫ homologyRepMap ℤ f hf n := by
  let := K.toRelCWComplex
  have he : K.diffRelChains ℤ (postcomp K a f hf) (postcomp K b f hf) (e.postcomp f hf) =
      K.diffRelChains ℤ a b e ≫
        SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom f)) (ModuleCat.of ℤ ℤ) := by
    erw [← cancel_epi ((TauCeti.skeletonPair C n).singularChainComplexπ (ModuleCat.of ℤ ℤ)),
      ← Category.assoc, singularChainComplexπ_diffRelChains, singularChainComplexπ_diffRelChains]
    unfold diffChains
    erw [Preadditive.sub_comp, chainComplexMap_comp_chainComplexMap,
      chainComplexMap_comp_chainComplexMap]
    rfl
  refine Rep.hom_ext (Representation.IntertwiningMap.toLinearMap_injective _ _ ?_)
  dsimp only
  rw [Rep.hom_comp_toLinearMap, differenceCochain_hom, differenceCochain_hom, he,
    HomologicalComplex.homologyMap_comp]
  rfl

namespace BelowHomotopy

/-- Push a homotopy forward along an equivariant map. -/
def postcomp (k : a.BelowHomotopy b) :
    (SkeletonGMap.postcomp K a f hf).BelowHomotopy (SkeletonGMap.postcomp K b f hf) where
  homotopy := (ContinuousMap.Homotopy.refl f).comp k.homotopy
  map_smul γ t x := (congrArg f (k.map_smul γ t x)).trans (hf γ _)

/-- Naturality in the target on cochains. -/
theorem difference_postcomp (k : a.BelowHomotopy b) :
    (k.postcomp f hf).difference ℤ = k.difference ℤ ≫ homologyRepMap ℤ f hf n := by
  obtain ⟨g, e, H, hH, -⟩ := k.exists_lift (c := a) (fun _ _ ↦ rfl)
  let F := (ContinuousMap.Homotopy.refl f).comp H
  have he : (k.postcomp f hf).Extends F := fun t x ↦ congrArg f (hH t x)
  rw [(k.postcomp f hf).difference_eq ℤ (e.postcomp f hf) F he, k.difference_eq ℤ e H hH,
    differenceCochain_postcomp]

/-- The coefficient map on degree-n cohomology induced by a map of targets. -/
def coefficientMap (R : Type) [CommRing R] (K : RelGCWComplex.{0, 0} G C D) (n : ℕ) :
    K.cellularCohomology R (homologyRep G R Y n) n ⟶
      K.cellularCohomology R (homologyRep G R Y' n) n :=
  HomologicalComplex.homologyMap
    ((K.cellularChains R).linearYonedaObjMap R (homologyRepMap R f hf n)) n

/-- **II(3.16), naturality in the target.** -/
theorem gamma_postcomp (k : a.BelowHomotopy b) (hX : C ⊆ K.skeletonLT (n + 1)) :
    coefficientMap f hf ℤ K n (k.gamma hX) = (k.postcomp f hf).gamma hX := by
  unfold coefficientMap gamma
  erw [← ModuleCat.comp_apply, HomologicalComplex.homologyπ_naturality, ModuleCat.comp_apply]
  congr 1
  apply HomologicalComplex.moduleCat_iCycles_injective
  erw [HomologicalComplex.moduleCat_iCycles_cyclesMap_apply, iCycles_cycle, iCycles_cycle,
    ChainComplex.linearYonedaObjMap_f_hom_apply]
  exact (k.difference_postcomp f hf).symm

end BelowHomotopy

end SkeletonGMap

end Postcomp

end TopComb.RelGCWComplex

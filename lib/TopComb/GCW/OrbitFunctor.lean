module

public import TopComb.GCW.OrbitCohomology

/-!
# Functoriality on cellular chains with a component group action

Tom Dieck II(3.5). An equivariant map preserving skeleta gives a chain
map on the original pairs before taking the quotient. Equivariance holds
for the action of every component group used in the construction.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits TauCeti

namespace TopComb.RelGCWComplex.CellularGMap

variable {G X Y : Type} [Group G] [TopologicalSpace G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]
  {C D : Set X} {E F : Set Y}
  {K : RelGCWComplex.{0, 0} G C D} {L : RelGCWComplex.{0, 0} G E F}
  (f : CellularGMap K L)

/-- Restriction of a cellular map to a stage of the filtration. -/
def stage (n : ℕ) : TopCat.of (K.skeletonLT n) ⟶ TopCat.of (L.skeletonLT n) :=
  TopCat.ofHom ⟨fun x ↦
    ⟨(f.toFun ⟨x.val, K.skeletonLT_subset _ x.property⟩).val, f.mapsTo_skeletonLT n _ x.property⟩,
    (continuous_subtype_val.comp (f.toFun.continuous.comp
      (continuous_inclusion (K.skeletonLT_subset n)))).subtype_mk _⟩

/-- A map of consecutive pairs. -/
def onFiltration (n : ℕ) : K.filteredPair n ⟶ L.filteredPair n :=
  TopPair.ofHom (f.stage (n + 1)) (f.stage n) rfl

theorem shift_onFiltration (n : ℕ) (g : G) :
    K.shiftPair n g ≫ f.onFiltration n = f.onFiltration n ≫ L.shiftPair n g := by
  apply TopPair.hom_ext_of_fst
  rw [TopPair.Hom.fst_comp, TopPair.Hom.fst_comp, shiftPair_fst, shiftPair_fst]
  apply TopCat.ext
  intro x
  exact Subtype.ext (f.map_smul g ⟨x.1, K.skeletonLT_subset _ x.2⟩)

variable (R : Type) [CommRing R]

omit [ContinuousSMul G Y] in
theorem onFiltration_boundary (n : ℕ) :
    TopPair.singularHomologyMap (f.onFiltration (n + 1)) (ModuleCat.of R R) (n + 1) ≫
      L.skeletalBoundary R n =
    K.skeletalBoundary R n ≫ TopPair.singularHomologyMap (f.onFiltration n)
      (ModuleCat.of R R) n := by
  have he : TopPair.Hom.snd (f.onFiltration (n + 1)) =
      TopPair.Hom.fst (f.onFiltration n) := rfl
  unfold skeletalBoundary
  erw [← Category.assoc, ← TopPair.singularHomologyδ_naturality (R := ModuleCat.of R R)
    (f.onFiltration (n + 1)) (n + 1) n, he, Category.assoc,
    TopPair.singularHomologyπ_naturality, Category.assoc]

variable (N : Subgroup G) [N.Normal] [PathConnectedSpace N]

/-- The equivariant map of chain groups. -/
def componentMapApp (n : ℕ) :
    (K.componentChains R N).X n ⟶ (L.componentChains R N).X n :=
  Rep.ofHom
    { toLinearMap := (TopPair.singularHomologyMap (f.onFiltration n) (ModuleCat.of R R) n).hom
      isIntertwining' q := by
        obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
        have he := congrArg (fun e ↦ TopPair.singularHomologyMap e (ModuleCat.of R R) n)
          (f.shift_onFiltration n g)
        rw [TopPair.singularHomologyMap_comp, TopPair.singularHomologyMap_comp] at he
        exact congrArg ModuleCat.Hom.hom he }

/-- The induced chain map. -/
def componentChainsMap : K.componentChains R N ⟶ L.componentChains R N where
  f := f.componentMapApp R N
  comm' i j h := by
    obtain rfl : i = j + 1 := h.symm
    rw [K.componentChains_d_eq, L.componentChains_d_eq]
    refine Rep.hom_ext (Representation.IntertwiningMap.toLinearMap_injective _ _ ?_)
    exact congrArg ModuleCat.Hom.hom (f.onFiltration_boundary R j)

variable (M : Rep R (G ⧸ N))

/-- The contravariant map on component group cochains. -/
def componentCochainsMap : L.componentCochains R N M ⟶ K.componentCochains R N M :=
  (TauCeti.ChainComplex.linearYonedaFunctor R M).map (f.componentChainsMap R N).op

theorem componentCochainsMap_apply (n : ℕ) (a : (L.componentChains R N).X n ⟶ M) :
    (f.componentCochainsMap R N M).f n a = (f.componentChainsMap R N).f n ≫ a := rfl

/-- The map of equivariant cohomology groups induced by the cellular map. -/
def componentCohomologyMap (n : ℕ) :
    L.componentCohomology R N M n ⟶ K.componentCohomology R N M n :=
  HomologicalComplex.homologyMap (f.componentCochainsMap R N M) n

end TopComb.RelGCWComplex.CellularGMap

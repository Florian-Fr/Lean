module

public import TopComb.GCW.OrbitChains

/-!
# Comparing the two cellular boundary operators

For a discrete group the topological pairs of the given filtration identify
with the pairs of the associated ordinary CW complex. Compose the projection
with this identification on the quotient. The resulting map respects both
the actions and the boundary operators.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits TauCeti Set Topology

namespace TopComb.RelGCWComplex

open OrbitProjection

attribute [local instance] OrbitProjection.continuousSMul

variable {G X : Type} [Group G] [TopologicalSpace G] [TopologicalSpace X]
  [MulAction G X] [ContinuousSMul G X] {C D : Set X} (K : RelGCWComplex.{0, 0} G C D)

section Discrete

variable [DiscreteTopology G] [T2Space X]

/-- Identification of the given skeleton and the classical skeleton. -/
def stageIso (n : ℕ) :
    letI := K.toRelCWComplex
    TopCat.of (K.skeletonLT n) ≅ skeletonObj C n :=
  letI := K.toRelCWComplex
  TopCat.isoOfHomeo (Homeomorph.setCongr (K.coe_skeletonLT_toRelCWComplex n).symm)

/-- Identification of the consecutive skeletal pairs. -/
def stagePairIso (n : ℕ) :
    letI := K.toRelCWComplex
    K.filteredPair n ≅ skeletonPair C n :=
  letI := K.toRelCWComplex
  { hom := TopPair.ofHom (K.stageIso (n + 1)).hom (K.stageIso n).hom rfl
    inv := TopPair.ofHom (K.stageIso (n + 1)).inv (K.stageIso n).inv rfl
    hom_inv_id := TopPair.hom_ext_of_fst _ rfl
    inv_hom_id := TopPair.hom_ext_of_fst _ rfl }

theorem stagePairIso_fst (n : ℕ) :
    letI := K.toRelCWComplex
    TopPair.Hom.fst (K.stagePairIso n).hom = (K.stageIso (n + 1)).hom := rfl

end Discrete

variable [IsTopologicalGroup G] (N : Subgroup G) [N.Normal] [DiscreteTopology (G ⧸ N)]
  [T2Space (MulAction.orbitRel.Quotient N X)]

/-- Skeletal pair map underlying the comparison in II(3.4). -/
def componentProjection (n : ℕ) :
    letI := (K.orbitComplex N).toRelCWComplex
    K.filteredPair n ⟶ skeletonPair (proj N '' C) n :=
  letI := (K.orbitComplex N).toRelCWComplex
  onPair N (K.skeletonLT_subset_succ n) ≫ ((K.orbitComplex N).stagePairIso n).hom

theorem componentProjection_fst (n : ℕ) :
    letI := (K.orbitComplex N).toRelCWComplex
    TopPair.Hom.fst (K.componentProjection N n) =
      TopCat.ofHom (projectSet (K.skeletonLT (n + 1)) N) ≫
        ((K.orbitComplex N).stageIso (n + 1)).hom := by
  let := (K.orbitComplex N).toRelCWComplex
  erw [componentProjection, TopPair.Hom.fst_comp, onPair, TopPair.ofInclusionMap_fst,
    stagePairIso_fst]
  rfl

theorem componentProjection_snd (n : ℕ) :
    letI := (K.orbitComplex N).toRelCWComplex
    TopPair.Hom.snd (K.componentProjection N (n + 1)) =
      TopPair.Hom.fst (K.componentProjection N n) := by
  let := (K.orbitComplex N).toRelCWComplex
  erw [K.componentProjection_fst N]
  apply TopCat.ext
  intro x
  exact Subtype.ext (TopPair.ofInclusionMap_snd_apply _ _ _)

/-- The comparison carries a translate to the translate by its coset. -/
theorem componentProjection_shift (n : ℕ) (g : G) :
    letI := (K.orbitComplex N).toRelCWComplex
    K.shiftPair n g ≫ K.componentProjection N n = K.componentProjection N n ≫
      skeletonPairMap (proj N '' C) (proj N '' C)
        ((K.orbitComplex N).isCellular_smulHom (g : G ⧸ N)) n := by
  let := (K.orbitComplex N).toRelCWComplex
  apply TopPair.hom_ext_of_fst
  rw [TopPair.Hom.fst_comp, TopPair.Hom.fst_comp]
  erw [K.shiftPair_fst, K.componentProjection_fst N,
    skeletonPairMap_fst]
  apply TopCat.ext
  intro x
  let y := (K.orbitComplex N).stageIso (n + 1) |>.hom
  let z := y ((projectSet (K.skeletonLT (n + 1)) N) x)
  apply Subtype.ext
  exact (congrArg Subtype.val (skeletonMap_apply (proj N '' C) (proj N '' C)
    ((K.orbitComplex N).isCellular_smulHom (g : G ⧸ N)) (n + 1) z)).symm

variable (R : Type) [CommRing R]

/-- The map in degree n before bundling the equivariance. -/
def componentMap (n : ℕ) :
    letI := (K.orbitComplex N).toRelCWComplex
    K.skeletalModule R n ⟶ cellularChainGroup (proj N '' C) (ModuleCat.of R R) n :=
  letI := (K.orbitComplex N).toRelCWComplex
  TopPair.singularHomologyMap (K.componentProjection N n) (ModuleCat.of R R) n

theorem componentMap_shift (n : ℕ) (g : G) :
    letI := (K.orbitComplex N).toRelCWComplex
    TopPair.singularHomologyMap (K.shiftPair n g) (ModuleCat.of R R) n ≫ K.componentMap N R n =
      K.componentMap N R n ≫ cellularChainGroupMap (proj N '' C) (proj N '' C)
        ((K.orbitComplex N).isCellular_smulHom (g : G ⧸ N)) (ModuleCat.of R R) n := by
  let := (K.orbitComplex N).toRelCWComplex
  erw [cellularChainGroupMap_def]
  unfold componentMap
  erw [← TopPair.singularHomologyMap_comp, K.componentProjection_shift N,
    TopPair.singularHomologyMap_comp]

theorem componentMap_boundary (n : ℕ) :
    letI := (K.orbitComplex N).toRelCWComplex
    K.componentMap N R (n + 1) ≫ cellularDifferential (proj N '' C) (ModuleCat.of R R) n =
      K.skeletalBoundary R n ≫ K.componentMap N R n := by
  let := (K.orbitComplex N).toRelCWComplex
  erw [cellularDifferential_eq_skeletonPairδ_comp_skeletonPairπ]
  unfold componentMap skeletalBoundary skeletonPairδ skeletonPairπ
  erw [← Category.assoc, ← TopPair.singularHomologyδ_naturality (R := ModuleCat.of R R)
    (K.componentProjection N (n + 1)) (n + 1) n, K.componentProjection_snd N,
    Category.assoc, TopPair.singularHomologyπ_naturality, Category.assoc]

/-- Projection induces an isomorphism on cellular chain groups. -/
theorem componentMap_isIso [PathConnectedSpace N] (n : ℕ) :
    IsIso (K.componentMap N R n) := by
  let := (K.orbitComplex N).toRelCWComplex
  unfold componentMap componentProjection
  erw [TopPair.singularHomologyMap_comp]
  exact IsIso.comp_isIso' ((K.cells n).orbit_isIso N (ModuleCat.of R R) (K.isClosed_skeletonLT n))
    (TopPair.singularHomologyMapIso (ModuleCat.of R R)
      ((K.orbitComplex N).stagePairIso n) n).isIso_hom

end TopComb.RelGCWComplex

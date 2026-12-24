module

public import TopComb.GCW.OrbitCohomology

/-!
# The component complex of a discrete group

For a discrete group `G` the cellular chain complex over the group ring of `G/N`, where `N` is a
path-connected normal subgroup (hence trivial), agrees with the cellular chain complex over the
group ring of `G`, because the two filtrations of `X` have the same members. The resulting
isomorphism of the cochain complexes `C_G(X, A; M)` is used to compare the obstruction theory of
T. tom Dieck, *Transformation Groups*, II.3 for topological groups with the one for discrete groups.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits TauCeti Set Topology

namespace TopComb

/-- A representation of `G/N`, considered as a representation of `G`. -/
def inflateComponentRep {R G : Type} [CommRing R] [Group G] {N : Subgroup G} [N.Normal]
    (M : Rep.{0} R (G ⧸ N)) : Rep.{0} R G :=
  Rep.of (M.ρ.comp (QuotientGroup.mk' N))

/-- A map of cochain complexes of modules on the class of a cocycle. -/
theorem homologyMap_class {R : Type} [CommRing R] {L L' : CochainComplex (ModuleCat.{0} R) ℕ}
    (φ : L ⟶ L') {n : ℕ} (x : L.X n) (x' : L'.X n) (e : φ.f n x = x') (j : ℕ)
    (hj : (ComplexShape.up ℕ).next n = j) (hx : L.d n j x = 0) (hx' : L'.d n j x' = 0) :
    HomologicalComplex.homologyMap φ n (L.homologyπ n (L.moduleCatCyclesMk x j hj hx)) =
      L'.homologyπ n (L'.moduleCatCyclesMk x' j hj hx') := by
  erw [← ModuleCat.comp_apply, HomologicalComplex.homologyπ_naturality, ModuleCat.comp_apply]
  congr 1
  apply L'.moduleCat_iCycles_injective
  erw [HomologicalComplex.moduleCat_iCycles_cyclesMap_apply,
    L.iCycles_moduleCatCyclesMk, L'.iCycles_moduleCatCyclesMk]
  exact e

namespace RelGCWComplex

variable {G X : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G] [TopologicalSpace X]
  [T2Space X] [MulAction G X] [ContinuousSMul G X] {C D : Set X}
  (K : RelGCWComplex.{0, 0} G C D) (R : Type) [CommRing R]

/-- The identification of the cellular chain groups. -/
def stageMap (n : ℕ) :
    letI := K.toRelCWComplex
    K.skeletalModule R n ≅ cellularChainGroup C (ModuleCat.of R R) n :=
  letI := K.toRelCWComplex
  TopPair.singularHomologyMapIso (ModuleCat.of R R) (K.stagePairIso n) n

/-- The identifications of two consecutive pairs of skeleta agree on the common skeleton. -/
theorem stagePairIso_snd (n : ℕ) :
    letI := K.toRelCWComplex
    TopPair.Hom.snd (K.stagePairIso (n + 1)).hom = TopPair.Hom.fst (K.stagePairIso n).hom := rfl

/-- The identification of the pairs of skeleta commutes with the translations. -/
theorem stagePairIso_shift (n : ℕ) (g : G) :
    letI := K.toRelCWComplex
    K.shiftPair n g ≫ (K.stagePairIso n).hom =
      (K.stagePairIso n).hom ≫ skeletonPairMap C C (K.isCellular_smulHom g) n := by
  let := K.toRelCWComplex
  apply TopPair.hom_ext_of_fst
  rw [TopPair.Hom.fst_comp, TopPair.Hom.fst_comp]
  erw [K.shiftPair_fst, skeletonPairMap_fst]
  apply TopCat.ext
  intro x
  apply Subtype.ext
  exact (congrArg Subtype.val (skeletonMap_apply C C (K.isCellular_smulHom g) (n + 1)
    ((K.stageIso (n + 1)).hom x))).symm

/-- The identification of the chain groups is equivariant. -/
theorem stageMap_shift (n : ℕ) (g : G) :
    letI := K.toRelCWComplex
    TopPair.singularHomologyMap (K.shiftPair n g) (ModuleCat.of R R) n ≫ (K.stageMap R n).hom =
      (K.stageMap R n).hom ≫
        cellularChainGroupMap C C (K.isCellular_smulHom g) (ModuleCat.of R R) n := by
  let := K.toRelCWComplex
  erw [cellularChainGroupMap_def, ← TopPair.singularHomologyMap_comp, K.stagePairIso_shift,
    TopPair.singularHomologyMap_comp]
  rfl

/-- The identification of the chain groups commutes with the boundaries. -/
theorem stageMap_boundary (n : ℕ) :
    letI := K.toRelCWComplex
    (K.stageMap R (n + 1)).hom ≫ cellularDifferential C (ModuleCat.of R R) n =
      K.skeletalBoundary R n ≫ (K.stageMap R n).hom := by
  let := K.toRelCWComplex
  erw [cellularDifferential_eq_skeletonPairδ_comp_skeletonPairπ]
  unfold stageMap skeletalBoundary skeletonPairδ skeletonPairπ
  erw [← Category.assoc, ← TopPair.singularHomologyδ_naturality (R := ModuleCat.of R R)
    (K.stagePairIso (n + 1)).hom (n + 1) n, K.stagePairIso_snd,
    Category.assoc, TopPair.singularHomologyπ_naturality, Category.assoc]

/-- The identification of the chain groups as a linear equivalence. -/
def stageEquiv (n : ℕ) : K.skeletalModule R n ≃ₗ[R] (K.cellularChains R).X n :=
  (K.stageMap R n).toLinearEquiv

/-- The identification of the chain groups is equivariant, on elements. -/
theorem stageEquiv_shift (n : ℕ) (g : G) (x : K.skeletalModule R n) :
    K.stageEquiv R n (TopPair.singularHomologyMap (K.shiftPair n g) (ModuleCat.of R R) n x) =
      ((K.cellularChains R).X n).ρ g (K.stageEquiv R n x) :=
  ConcreteCategory.congr_hom (K.stageMap_shift R n g) x

/-- The identification of the chain groups commutes with the boundaries, on elements. -/
theorem stageEquiv_boundary (n : ℕ) (x : K.skeletalModule R (n + 1)) :
    K.stageEquiv R n (K.skeletalBoundary R n x) =
      ((K.cellularChains R).d (n + 1) n).hom.toLinearMap (K.stageEquiv R (n + 1) x) :=
  (ConcreteCategory.congr_hom (K.stageMap_boundary R n) x).symm.trans
    (LinearMap.congr_fun (K.cellularChains_d_hom R n) _).symm

variable (N : Subgroup G) [N.Normal] [PathConnectedSpace N]

variable {N} (M : Rep.{0} R (G ⧸ N))

/-- **Cochains for a discrete group.** The identification of the equivariant cochain groups. -/
def discreteCochains (n : ℕ) :
    ((K.componentChains R N).X n ⟶ M) ≃ₗ[R] ((K.cellularChains R).X n ⟶ inflateComponentRep M) where
  toFun f := Rep.ofHom {
    toLinearMap := f.hom.toLinearMap ∘ₗ (K.stageEquiv R n).symm.toLinearMap
    isIntertwining' := fun g ↦ LinearMap.ext fun x ↦ by
      obtain ⟨x, rfl⟩ := (K.stageEquiv R n).surjective x
      have h := LinearMap.congr_fun (f.hom.isIntertwining' (g : G ⧸ N)) x
      refine (congrArg (fun y ↦ f.hom.toLinearMap ((K.stageEquiv R n).symm y))
        (K.stageEquiv_shift R n g x).symm).trans ?_
      refine (congrArg f.hom.toLinearMap ((K.stageEquiv R n).symm_apply_apply _)).trans
        (h.trans ?_)
      exact congrArg (fun y ↦ M.ρ (g : G ⧸ N) (f.hom.toLinearMap y))
        ((K.stageEquiv R n).symm_apply_apply x).symm }
  invFun f := Rep.ofHom {
    toLinearMap := f.hom.toLinearMap ∘ₗ (K.stageEquiv R n).toLinearMap
    isIntertwining' := fun q ↦ by
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      refine LinearMap.ext fun x ↦ ?_
      exact (congrArg f.hom.toLinearMap (K.stageEquiv_shift R n g x)).trans
        (LinearMap.congr_fun (f.hom.isIntertwining' g) _) }
  left_inv f := Rep.hom_ext (Representation.IntertwiningMap.toLinearMap_injective _ _
    (LinearMap.ext fun x ↦ congrArg f.hom.toLinearMap ((K.stageEquiv R n).symm_apply_apply x)))
  right_inv f := Rep.hom_ext (Representation.IntertwiningMap.toLinearMap_injective _ _
    (LinearMap.ext fun x ↦ congrArg f.hom.toLinearMap ((K.stageEquiv R n).apply_symm_apply x)))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The cochain corresponding to `f` takes the value of `f` on corresponding chains. -/
theorem discreteCochains_apply (n : ℕ) (f : (K.componentChains R N).X n ⟶ M)
    (x : K.skeletalModule R n) :
    (K.discreteCochains R M n f).hom.toLinearMap (K.stageEquiv R n x) = f.hom.toLinearMap x :=
  congrArg f.hom.toLinearMap ((K.stageEquiv R n).symm_apply_apply x)

/-- A cochain on the complex of the discrete group corresponds to `f` if the two agree under the
identification of the chain groups. -/
theorem discreteCochains_eq {n : ℕ} {f : (K.componentChains R N).X n ⟶ M}
    {f' : (K.cellularChains R).X n ⟶ inflateComponentRep M}
    (h : ∀ x, f'.hom.toLinearMap (K.stageEquiv R n x) = f.hom.toLinearMap x) :
    K.discreteCochains R M n f = f' := by
  refine Rep.hom_ext (Representation.IntertwiningMap.toLinearMap_injective _ _
    (LinearMap.ext fun x ↦ ?_))
  obtain ⟨x, rfl⟩ := (K.stageEquiv R n).surjective x
  exact (K.discreteCochains_apply R M n f x).trans (h x).symm

/-- The identification of the cochain groups commutes with the coboundaries. -/
theorem discreteCochains_d (n : ℕ) (f : (K.componentChains R N).X n ⟶ M) :
    (K.cellularChains R).d (n + 1) n ≫ K.discreteCochains R M n f =
      K.discreteCochains R M (n + 1) ((K.componentChains R N).d (n + 1) n ≫ f) := by
  refine (K.discreteCochains_eq R M fun x ↦ ?_).symm
  rw [K.componentChains_d_eq]
  exact (congrArg (K.discreteCochains R M n f).hom.toLinearMap
    (K.stageEquiv_boundary R n x)).symm.trans (K.discreteCochains_apply R M n f _)

/-- The isomorphism of the cochain complexes. -/
def discreteCochainsIso :
    K.componentCochains R N M ≅ K.cellularCochains R (inflateComponentRep M) :=
  HomologicalComplex.Hom.isoOfComponents (fun n ↦ (K.discreteCochains R M n).toModuleIso)
    fun i j h ↦ by
      obtain rfl : i + 1 = j := h
      refine ModuleCat.hom_ext (LinearMap.ext fun f ↦ ?_)
      exact K.discreteCochains_d R M i f

/-- **Equivariant cohomology of a discrete group.** The theory over the component group agrees with
the theory over the group. -/
def discreteCohomologyIso (n : ℕ) :
    K.componentCohomology R N M n ≅ K.cellularCohomology R (inflateComponentRep M) n :=
  (HomologicalComplex.homologyFunctor _ _ n).mapIso (K.discreteCochainsIso R M)

variable {R M}

/-- The class of a cocycle on the complex over the component group. -/
def componentClass {n : ℕ} (f : (K.componentChains R N).X n ⟶ M)
    (hf : (K.componentChains R N).d (n + 1) n ≫ f = 0) : K.componentCohomology R N M n :=
  let L := K.componentCochains R N M
  L.homologyπ n (L.moduleCatCyclesMk (n := n) f (n + 1) (by simp) hf)

/-- The class of a cocycle on the complex of a discrete group. -/
def cellularClass {M' : Rep.{0} R G} {n : ℕ} (f : (K.cellularChains R).X n ⟶ M')
    (hf : (K.cellularChains R).d (n + 1) n ≫ f = 0) : K.cellularCohomology R M' n :=
  let L := K.cellularCochains R M'
  L.homologyπ n (L.moduleCatCyclesMk (n := n) f (n + 1) (by simp) hf)

/-- The isomorphism in cohomology on the class of a cocycle. -/
theorem discreteCohomologyIso_class {n : ℕ} (f : (K.componentChains R N).X n ⟶ M)
    (f' : (K.cellularChains R).X n ⟶ inflateComponentRep M) (e : K.discreteCochains R M n f = f')
    (hf : (K.componentChains R N).d (n + 1) n ≫ f = 0)
    (hf' : (K.cellularChains R).d (n + 1) n ≫ f' = 0) :
    (K.discreteCohomologyIso R M n).hom (K.componentClass f hf) = K.cellularClass f' hf' := by
  exact homologyMap_class (K.discreteCochainsIso R M).hom f f' e (n + 1) (by simp) hf hf'

end RelGCWComplex

end TopComb

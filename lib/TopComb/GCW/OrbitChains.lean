module

public import TopComb.GCW.OrbitPair

/-!
# Cellular chains before passage to the component group

For an arbitrary topological group the singular homology of consecutive
skeleta carries a representation by translation. A path from a group element
to the identity gives a homotopy of pairs. Hence the representation factors
through every quotient by a path-connected normal subgroup. The cellular
differential is defined directly using the long exact sequence.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits TauCeti Set Topology

namespace TopComb.RelGCWComplex

variable {G X : Type} [Group G] [TopologicalSpace G] [TopologicalSpace X]
  [MulAction G X] {C D : Set X} (K : RelGCWComplex.{0, 0} G C D)

/-- Consecutive skeleta, defined without a discrete group hypothesis. -/
abbrev filteredPair (n : ℕ) : TopPair :=
  TopPair.ofInclusion (X := TopCat.of X) (K.skeletonLT_subset_succ n)

/-- The three consecutive skeleta giving the differential. -/
abbrev filteredTriple (n : ℕ) : TopTriple :=
  TopTriple.ofInclusions (X := TopCat.of X) (K.skeletonLT_subset_succ n)
    (K.skeletonLT_subset_succ (n + 1))

variable (R : Type) [CommRing R]

/-- The cellular chain group from the given filtration. -/
abbrev skeletalModule (n : ℕ) : ModuleCat.{0} R :=
  (K.filteredPair n).singularHomology (ModuleCat.of R R) n

/-- Boundary of the pair followed by projection to the next relative group. -/
def skeletalBoundary (n : ℕ) : K.skeletalModule R (n + 1) ⟶ K.skeletalModule R n :=
  (K.filteredPair (n + 1)).singularHomologyδ (ModuleCat.of R R) (n + 1) n ≫
    (K.filteredPair n).singularHomologyπ (ModuleCat.of R R) n

theorem skeletalBoundary_eq (n : ℕ) : K.skeletalBoundary R n =
    (K.filteredTriple n).singularHomologyδ (ModuleCat.of R R) (n + 1) n :=
  ((K.filteredTriple n).singularHomologyδ_eq_comp_singularHomologyπ
    (ModuleCat.of R R) (n + 1) n).symm

theorem skeletalBoundary_sq (n : ℕ) :
    K.skeletalBoundary R (n + 1) ≫ K.skeletalBoundary R n = 0 := by
  have h := (K.filteredPair (n + 1)).singularHomologyπ_comp_singularHomologyδ
    (ModuleCat.of R R) (n + 1) n
  unfold skeletalBoundary
  erw [Category.assoc, ← Category.assoc ((K.filteredPair (n + 1)).singularHomologyπ _ _),
    h, zero_comp, comp_zero]

variable [ContinuousSMul G X]

/-- Translation on a single skeleton. -/
def shift (n : ℕ) (g : G) : C(K.skeletonLT n, K.skeletonLT n) :=
  ⟨fun x ↦ ⟨g • x.1, K.smul_mem_skeletonLT g x.2⟩,
    ((continuous_const_smul g).comp continuous_subtype_val).subtype_mk _⟩

/-- Translation on a consecutive pair of skeleta. -/
def shiftPair (n : ℕ) (g : G) : K.filteredPair n ⟶ K.filteredPair n :=
  TopPair.ofInclusionMap _ _ (K.shift (n + 1) g) fun _ h ↦ K.smul_mem_skeletonLT g h

theorem shiftPair_fst (n : ℕ) (g : G) :
    TopPair.Hom.fst (K.shiftPair n g) = TopCat.ofHom (K.shift (n + 1) g) :=
  TopPair.ofInclusionMap_fst _ _

theorem shiftPair_one (n : ℕ) : K.shiftPair n 1 = 𝟙 _ := by
  apply TopPair.hom_ext_of_fst
  rw [shiftPair_fst, TopPair.Hom.fst_id]
  apply TopCat.ext
  intro x
  exact Subtype.ext (one_smul G x.val)

theorem shiftPair_mul (n : ℕ) (g h : G) :
    K.shiftPair n (g * h) = K.shiftPair n h ≫ K.shiftPair n g := by
  apply TopPair.hom_ext_of_fst
  simp only [shiftPair_fst, TopPair.Hom.fst_comp]
  apply TopCat.ext
  intro x
  exact Subtype.ext (mul_smul g h x.val)

theorem shiftPair_snd (n : ℕ) (g : G) :
    TopPair.Hom.snd (K.shiftPair (n + 1) g) = TopPair.Hom.fst (K.shiftPair n g) := by
  apply TopCat.ext
  intro x
  rw [shiftPair_fst]
  exact Subtype.ext (TopPair.ofInclusionMap_snd_apply _ _ _)

/-- Translation on the cellular chain group. -/
def skeletalAction (n : ℕ) : Representation R G (K.skeletalModule R n) where
  toFun g := (TopPair.singularHomologyMap (K.shiftPair n g) (ModuleCat.of R R) n).hom
  map_one' := by rw [K.shiftPair_one, TopPair.singularHomologyMap_id]; rfl
  map_mul' g h := by rw [K.shiftPair_mul, TopPair.singularHomologyMap_comp]; rfl

/-- A path in the acting group gives a homotopy on the skeletal pair. -/
theorem shiftPair_homotopy (n : ℕ) {g h : G} (p : Path g h) :
    Nonempty (TopPair.Homotopy (K.shiftPair n g) (K.shiftPair n h)) := by
  let F : (K.shift (n + 1) g).Homotopy (K.shift (n + 1) h) :=
    { toFun u := ⟨p u.1 • u.2.1, K.smul_mem_skeletonLT _ u.2.2⟩
      continuous_toFun := ((p.continuous.comp continuous_fst).smul
        (continuous_subtype_val.comp continuous_snd)).subtype_mk _
      map_zero_left x := Subtype.ext (congrArg (fun a : G ↦ a • x.1) p.source)
      map_one_left x := Subtype.ext (congrArg (fun a : G ↦ a • x.1) p.target) }
  exact ⟨TopPair.ofInclusionHomotopy (X := TopCat.of X) (Y := TopCat.of X)
    (hst := K.skeletonLT_subset_succ n) (hst' := K.skeletonLT_subset_succ n) F
    (fun t _ hx ↦ K.smul_mem_skeletonLT (p t) hx)⟩

theorem skeletalAction_eq (n : ℕ) {g h : G} (p : Joined g h) :
    K.skeletalAction R n g = K.skeletalAction R n h := by
  obtain ⟨H⟩ := K.shiftPair_homotopy n p.somePath
  exact congrArg ModuleCat.Hom.hom (H.congr_singularHomologyMap (ModuleCat.of R R) n)

theorem shiftPair_boundary (n : ℕ) (g : G) :
    TopPair.singularHomologyMap (K.shiftPair (n + 1) g) (ModuleCat.of R R) (n + 1) ≫
        K.skeletalBoundary R n =
      K.skeletalBoundary R n ≫
        TopPair.singularHomologyMap (K.shiftPair n g) (ModuleCat.of R R) n := by
  unfold skeletalBoundary
  erw [← Category.assoc, ← TopPair.singularHomologyδ_naturality (R := ModuleCat.of R R) (K.shiftPair (n + 1) g) (n + 1) n,
    K.shiftPair_snd, Category.assoc, TopPair.singularHomologyπ_naturality, Category.assoc]

variable (N : Subgroup G) [N.Normal] [PathConnectedSpace N]

omit [N.Normal] in
/-- Translation factors through the quotient by a path-connected normal subgroup. -/
theorem le_ker_skeletalAction (n : ℕ) : N ≤ (K.skeletalAction R n).ker := by
  intro g hg
  change K.skeletalAction R n g = 1
  rw [← map_one (K.skeletalAction R n)]
  exact K.skeletalAction_eq R n ((PathConnectedSpace.joined (⟨g, hg⟩ : N) 1).map
    continuous_subtype_val)

def componentAction (n : ℕ) : Representation R (G ⧸ N) (K.skeletalModule R n) :=
  QuotientGroup.lift N (K.skeletalAction R n) (K.le_ker_skeletalAction R N n)

theorem componentAction_mk (n : ℕ) (g : G) :
    K.componentAction R N n (g : G ⧸ N) =
      (TopPair.singularHomologyMap (K.shiftPair n g) (ModuleCat.of R R) n).hom := rfl

/-- The differential as a morphism of representations of the quotient. -/
def componentDifferential (n : ℕ) :
    Rep.of (K.componentAction R N (n + 1)) ⟶ Rep.of (K.componentAction R N n) :=
  Rep.ofHom
    { toLinearMap := (K.skeletalBoundary R n).hom
      isIntertwining' q := by
        obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
        exact congrArg ModuleCat.Hom.hom (K.shiftPair_boundary R n g) }

/-- **II(3.1).** The equivariant cellular complex of the original space,
with the component group acting by translations. -/
def componentChains : ChainComplex (Rep R (G ⧸ N)) ℕ :=
  ChainComplex.of (fun n ↦ Rep.of (K.componentAction R N n)) (K.componentDifferential R N)
    fun n ↦ by
      refine Rep.hom_ext (Representation.IntertwiningMap.toLinearMap_injective _ _ ?_)
      exact congrArg ModuleCat.Hom.hom (K.skeletalBoundary_sq R n)

theorem componentChains_d_eq (n : ℕ) :
    (K.componentChains R N).d (n + 1) n = K.componentDifferential R N n :=
  ChainComplex.of_d (V := Rep R (G ⧸ N)) (fun n ↦ Rep.of (K.componentAction R N n))
    (K.componentDifferential R N) n

theorem componentChains_d (n : ℕ) :
    ((K.componentChains R N).d (n + 1) n).hom.toLinearMap =
      ((K.filteredTriple n).singularHomologyδ (ModuleCat.of R R) (n + 1) n).hom := by
  rw [K.componentChains_d_eq]
  exact congrArg ModuleCat.Hom.hom (K.skeletalBoundary_eq R n)

/-- **II(3.2).** Equivariant cochains on the original skeletal filtration. -/
def componentCochains (M : Rep R (G ⧸ N)) : CochainComplex (ModuleCat R) ℕ :=
  (K.componentChains R N).linearYonedaObj R M

/-- **II(3.3).** Equivariant cellular cohomology of the original space. -/
def componentCohomology (M : Rep R (G ⧸ N)) (n : ℕ) : ModuleCat R :=
  (K.componentCochains R N M).homology n

end TopComb.RelGCWComplex

module

public import TopComb.GCW.OrbitFree
public import TopComb.GCW.SuspensionIso

/-!
# Suspension of cellular chains over the component group

T. tom Dieck, *Transformation Groups*, II(3.8) and (3.9), for a topological group `G` and a
path-connected normal subgroup `N` with discrete quotient, for example the identity component of a
compact Lie group. The product of the skeletal pair `(Xₙ, Xₙ₋₁)` with `(I, ∂I)` is contained in the
pair of skeleta of dimensions `n + 1` and `n` of the relative cylinder, and this inclusion is an
excision isomorphism, because the interval can be stretched near its ends. No cells are used, hence
the group may have positive dimension. The suspension isomorphism commutes with the action of `G/N`
and anticommutes with the differentials. The sign `(-1)ⁿ` makes it a chain isomorphism
`Cₙ(X, A) ≅ Cₙ₊₁(X*, A*)` and gives `𝔥ⁿ_G(X, A; M) ≅ 𝔥ⁿ⁺¹_G(X*, A*; M)` for every module `M` over
the group ring of `G/N`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Set Topology

namespace TopComb.RelGCWComplex

open RelativeSuspension

variable {G X : Type} [Group G] [TopologicalSpace G] [TopologicalSpace X]
  [MulAction G X] {C D : Set X} (K : RelGCWComplex.{0, 0} G C D)

/-- The skeleton `Xₙ₋₁` as a subset of `Xₙ`. -/
def lowerStage (n : ℕ) : Set (TopCat.of (K.skeletonLT (n + 1))) :=
  Subtype.val ⁻¹' K.skeletonLT n

/-- The pair `(Xₙ, Xₙ₋₁)` as a space with a subset. -/
def lowerStageIso (n : ℕ) : TopPair.ofSubset (K.lowerStage n) ≅ K.filteredPair n :=
  TopPair.ofSubsetPreimageValIso (X := TopCat.of X) (K.skeletonLT_subset_succ n)

/-- The comparison of the two forms of the pair `(Xₙ, Xₙ₋₁)` is the identity on `Xₙ`. -/
theorem lowerStageIso_hom_fst (n : ℕ) : TopPair.Hom.fst (K.lowerStageIso n).hom = 𝟙 _ :=
  TopPair.ofSubsetPreimageValIso_hom_fst

/-- The inverse comparison of the two forms of the pair `(Xₙ, Xₙ₋₁)` is the identity on `Xₙ`. -/
theorem lowerStageIso_inv_fst (n : ℕ) : TopPair.Hom.fst (K.lowerStageIso n).inv = 𝟙 _ :=
  TopPair.ofSubsetPreimageValIso_inv_fst

section Stretch

open unitInterval

variable [ContinuousSMul G X]

/-- A point of the skeleton of dimension `n` of the cylinder lies on one of the two ends or over
`Xₙ₋₁`. -/
theorem mem_cylinder_skeletonLT_iff (n : ℕ) (p : GCyl X) :
    p ∈ K.cylinder.skeletonLT (n + 1) ↔
      ((p.1 = 0 ∨ p.1 = 1) ∧ p.2 ∈ C) ∨ p.2 ∈ K.skeletonLT n := by
  constructor
  · rintro ((h | h) | h)
    exacts [.inl h, .inr (K.base_subset_skeletonLT _ h), .inr h]
  · exact fun h ↦ h.imp_left .inl

/-- Stretching the interval preserves the skeleta of the cylinder. -/
theorem stretch_mem_cylinder_skeletonLT (n : ℕ) (s : I) (p : GCyl X)
    (hp : p ∈ K.cylinder.skeletonLT (n + 1)) :
    GCyl.homeomorphProd.symm (stretch s p.1, p.2) ∈ K.cylinder.skeletonLT (n + 1) := by
  rw [mem_cylinder_skeletonLT_iff] at hp ⊢
  rcases hp with ⟨h | h, hp⟩ | h
  · exact .inl ⟨.inl (by change stretch s p.1 = 0; rw [h, stretch_zero_right]), hp⟩
  · exact .inl ⟨.inr (by change stretch s p.1 = 1; rw [h, stretch_one_right]), hp⟩
  · exact .inr h

/-- The stretching of the interval on two consecutive skeleta of the cylinder. -/
def cylinderStageStretching (n : ℕ) : Stretching (K.cylinder.lowerStage (n + 1)) where
  time := ⟨fun p ↦ p.1.1, continuous_fst.comp
    (GCyl.homeomorphProd.continuous.comp continuous_subtype_val)⟩
  ends p h := (K.mem_cylinder_skeletonLT_iff n _).2 (.inl ⟨h, K.cylinder.skeletonLT_subset _ p.2⟩)
  move := ⟨fun p ↦ ⟨GCyl.homeomorphProd.symm (stretch p.1 p.2.1.1, p.2.1.2),
      K.stretch_mem_cylinder_skeletonLT (n + 1) p.1 _ p.2.2⟩, by
    have h : Continuous fun p : I × K.cylinder.skeletonLT (n + 1 + 1) ↦
        GCyl.homeomorphProd p.2.1 :=
      GCyl.homeomorphProd.continuous.comp (continuous_subtype_val.comp continuous_snd)
    exact (GCyl.homeomorphProd.symm.continuous.comp ((continuous_stretch.comp
      (continuous_fst.prodMk h.fst)).prodMk h.snd)).subtype_mk _⟩
  start p := Subtype.ext (Prod.ext (stretch_zero_left _) rfl)
  proj _ _ := rfl
  mem s p hp := K.stretch_mem_cylinder_skeletonLT n s _ hp

/-- The inclusion `(I × Xₙ, ∂I × Xₙ ∪ I × Xₙ₋₁) ⊆ (X*ₙ₊₁, X*ₙ)` into the skeleta of the relative
cylinder. -/
def cylinderInclusion (n : ℕ) :
    RelativeSuspension.pair (K.lowerStage n) ⟶ K.cylinder.filteredPair (n + 1) :=
  TopPair.ofHom
    (TopCat.ofHom ⟨fun p ↦ ⟨GCyl.homeomorphProd.symm (p.1, p.2.1), .inr p.2.2⟩,
      (GCyl.homeomorphProd.symm.continuous.comp (continuous_fst.prodMk
        (continuous_subtype_val.comp continuous_snd))).subtype_mk _⟩)
    (TopCat.ofHom ⟨fun p ↦ ⟨GCyl.homeomorphProd.symm (p.1.1, p.1.2.1),
      (K.mem_cylinder_skeletonLT_iff n _).2 (by
        rcases p.2 with h | h | h
        · exact .inl ⟨.inl h, K.skeletonLT_subset _ p.1.2.2⟩
        · exact .inl ⟨.inr h, K.skeletonLT_subset _ p.1.2.2⟩
        · exact .inr h)⟩, (GCyl.homeomorphProd.symm.continuous.comp
      ((continuous_fst.comp continuous_subtype_val).prodMk (continuous_subtype_val.comp
        (continuous_snd.comp continuous_subtype_val)))).subtype_mk _⟩) rfl

variable (R : Type) [CommRing R]

/-- **Excision.** The inclusion of the product pair into the skeleta of the cylinder induces
isomorphisms in relative homology. -/
theorem isIso_cylinderInclusion (n p : ℕ) :
    IsIso (TopPair.singularHomologyMap (K.cylinderInclusion n) (ModuleCat.of R R) p) := by
  let Y := TopCat.of (K.skeletonLT (n + 1))
  let Z := TopCat.of (K.cylinder.skeletonLT (n + 1 + 1))
  let f : TopCat.of (I × Y) ⟶ Z := TopPair.Hom.fst (K.cylinderInclusion n)
  have hf : IsEmbedding f := by
    have h₀ : IsEmbedding fun y : I × K.skeletonLT (n + 1) ↦
        GCyl.homeomorphProd.symm (y.1, y.2.1) :=
      GCyl.homeomorphProd.symm.isEmbedding.comp (IsEmbedding.id.prodMap IsEmbedding.subtypeVal)
    exact h₀.codRestrict (K.cylinder.skeletonLT (n + 1 + 1)) fun y ↦ .inr y.2.2
  have hq (y : I × Y) : f y ∈ K.cylinder.lowerStage (n + 1) ↔ y ∈ base (K.lowerStage n) := by
    refine (K.mem_cylinder_skeletonLT_iff n _).trans ?_
    change (((y.1 = 0 ∨ y.1 = 1) ∧ y.2.1 ∈ C) ∨ y.2.1 ∈ K.skeletonLT n) ↔
      y.1 = 0 ∨ y.1 = 1 ∨ y.2.1 ∈ K.skeletonLT n
    rw [and_iff_left (K.skeletonLT_subset _ y.2.2), or_assoc]
  have hcov : ∀ z : Z, (K.cylinderStageStretching n).time z ≠ 0 →
      (K.cylinderStageStretching n).time z ≠ 1 → z ∈ range f := by
    intro z h₀ h₁
    rcases (K.mem_cylinder_skeletonLT_iff (n + 1) _).1 z.2 with ⟨h | h, -⟩ | h
    · exact (h₀ h).elim
    · exact (h₁ h).elim
    · exact ⟨(z.1.1, ⟨z.1.2, h⟩), rfl⟩
  have h := (productStretching (K.lowerStage n)).isIso_of_cover (K.cylinderStageStretching n)
    (ModuleCat.of R R) p f hf (fun _ ↦ rfl) hq hcov
  have he : K.cylinderInclusion n =
      subsetMap f (fun y hy ↦ (hq y).2 hy) ≫ (K.cylinder.lowerStageIso (n + 1)).hom := by
    apply TopPair.hom_ext_of_fst
    rw [TopPair.Hom.fst_comp, K.cylinder.lowerStageIso_hom_fst]
    exact (Category.comp_id f).symm
  rw [he, TopPair.singularHomologyMap_comp, ← TopPair.singularHomologyMapIso_hom]
  infer_instance

/-- **The suspension of cellular chains** `Cₙ(X, A) → Cₙ₊₁(X*, A*)`, the product with the class of
`(I, ∂I)`. -/
def skeletalSuspension (n : ℕ) :
    K.skeletalModule R n ⟶ K.cylinder.skeletalModule R (n + 1) :=
  TopPair.singularHomologyMap (K.lowerStageIso n).inv (ModuleCat.of R R) n ≫
    suspension (K.lowerStage n) (ModuleCat.of R R) n ≫
      TopPair.singularHomologyMap (K.cylinderInclusion n) (ModuleCat.of R R) (n + 1)

/-- The suspension of cellular chains is an isomorphism. -/
theorem isIso_skeletalSuspension (n : ℕ) : IsIso (K.skeletalSuspension R n) := by
  have := K.isIso_cylinderInclusion R n (n + 1)
  rw [skeletalSuspension, ← TopPair.singularHomologyMapIso_inv]
  infer_instance

end Stretch

/-! ### The differentials -/

section Differential

/-- The skeleton `Xₙ₋₁` as a subset of `Xₙ₊₁`. -/
def secondStage (n : ℕ) : Set (TopCat.of (K.skeletonLT (n + 1 + 1))) :=
  Subtype.val ⁻¹' K.skeletonLT n

/-- The skeleton `Xₙ₋₁` is contained in `Xₙ`, as subsets of `Xₙ₊₁`. -/
theorem secondStage_subset (n : ℕ) : K.secondStage n ⊆ K.lowerStage (n + 1) :=
  fun _ hx ↦ K.skeletonLT_subset_succ n hx

/-- The subset `Xₙ` of `Xₙ₊₁` as a space. -/
def stageRestrict (n : ℕ) :
    TopCat.of (K.lowerStage (n + 1)) ⟶ TopCat.of (K.skeletonLT (n + 1)) :=
  TopCat.ofHom ⟨fun q ↦ ⟨q.1.1, q.2⟩,
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩

/-- The inclusion of skeleta preserves the lower skeleta. -/
theorem mapsTo_stageRestrict (n : ℕ) : MapsTo (K.stageRestrict n)
    (subQ (K.lowerStage (n + 1)) (K.secondStage n)) (K.lowerStage n) := fun _ h ↦ h

/-- The triple of subsets of `Xₙ₊₁` compared with the triple `(Xₙ₊₁, Xₙ, Xₙ₋₁)`. -/
def stageTriple (n : ℕ) : innerTriple (K.secondStage_subset n) ⟶ K.filteredTriple n :=
  TauCeti.TopTriple.homMk (TopCat.ofHom ⟨fun s ↦ ⟨s.1.1, s.2⟩,
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩) (K.stageRestrict n)
    (𝟙 _) rfl rfl

/-- The comparison of triples of skeleta, on the outer pair. -/
theorem outerPair_map_stageTriple (n : ℕ) :
    TauCeti.TopTriple.outerPair.map (K.stageTriple n) = (K.lowerStageIso (n + 1)).hom :=
  TopPair.hom_ext_of_fst _ (K.lowerStageIso_hom_fst (n + 1)).symm

/-- The comparison of triples of skeleta, on the inner pair. -/
theorem innerPair_map_stageTriple (n : ℕ) :
    TauCeti.TopTriple.innerPair.map (K.stageTriple n) ≫ (K.lowerStageIso n).inv =
      innerIso (K.secondStage_subset n) ≫
        subsetMap (K.stageRestrict n) (K.mapsTo_stageRestrict n) := by
  refine TopPair.hom_ext_of_fst _ ?_
  erw [TopPair.Hom.fst_comp, TopPair.Hom.fst_comp, K.lowerStageIso_inv_fst]
  rfl

variable [ContinuousSMul G X]

/-- The product of the triple `(Xₙ₊₁, Xₙ, Xₙ₋₁)` with the interval inside the skeleta of the
cylinder. -/
def cylinderTriple (n : ℕ) :
    outerTriple (K.secondStage_subset n) ⟶ K.cylinder.filteredTriple (n + 1) :=
  TauCeti.TopTriple.homMk
    (TopCat.ofHom ⟨fun p ↦ ⟨GCyl.homeomorphProd.symm (p.1.1, p.1.2.1),
      (K.mem_cylinder_skeletonLT_iff n _).2 (by
        rcases p.2 with h | h | h
        · exact .inl ⟨.inl h, K.skeletonLT_subset _ p.1.2.2⟩
        · exact .inl ⟨.inr h, K.skeletonLT_subset _ p.1.2.2⟩
        · exact .inr h)⟩, (GCyl.homeomorphProd.symm.continuous.comp
      ((continuous_fst.comp continuous_subtype_val).prodMk (continuous_subtype_val.comp
        (continuous_snd.comp continuous_subtype_val)))).subtype_mk _⟩)
    (TopPair.Hom.snd (K.cylinderInclusion (n + 1)))
    (TopPair.Hom.fst (K.cylinderInclusion (n + 1))) rfl rfl

/-- The map of triples into the skeleta of the cylinder, on the outer pair. -/
theorem outerPair_map_cylinderTriple (n : ℕ) :
    TauCeti.TopTriple.outerPair.map (K.cylinderTriple n) = K.cylinderInclusion (n + 1) :=
  TopPair.hom_ext_of_fst _ rfl

/-- The map of triples into the skeleta of the cylinder, on the inner pair. -/
theorem innerPair_map_cylinderTriple (n : ℕ) :
    innerIncl (K.secondStage_subset n) ≫ TauCeti.TopTriple.innerPair.map (K.cylinderTriple n) =
      pairMap (K.stageRestrict n) (K.mapsTo_stageRestrict n) ≫ K.cylinderInclusion n :=
  TopPair.hom_ext_of_fst _ rfl

variable (R : Type) [CommRing R]

/-- **II(3.8).** The suspension of cellular chains anticommutes with the differentials. -/
theorem skeletalSuspension_boundary (n : ℕ) :
    K.skeletalSuspension R (n + 1) ≫ K.cylinder.skeletalBoundary R (n + 1) =
      -(K.skeletalBoundary R n ≫ K.skeletalSuspension R n) := by
  rw [skeletalBoundary_eq, skeletalBoundary_eq, skeletalSuspension, skeletalSuspension]
  refine aux_chain_eq _ _ _ _ _ _ _ _
    ((outerTriple (K.secondStage_subset n)).singularHomologyδ _ (n + 2) (n + 1) rfl)
    (TopPair.singularHomologyMap (TauCeti.TopTriple.innerPair.map (K.cylinderTriple n)) _ (n + 1))
    ((innerTriple (K.secondStage_subset n)).singularHomologyδ _ (n + 1) n rfl)
    (TopPair.singularHomologyMap (innerIso (K.secondStage_subset n)) _ n)
    (suspension (subQ (K.lowerStage (n + 1)) (K.secondStage n)) _ n)
    (TopPair.singularHomologyMap (innerIncl (K.secondStage_subset n)) _ (n + 1))
    (TopPair.singularHomologyMap (TauCeti.TopTriple.innerPair.map (K.stageTriple n)) _ n)
    (TopPair.singularHomologyMap
      (subsetMap (K.stageRestrict n) (K.mapsTo_stageRestrict n)) _ n)
    (TopPair.singularHomologyMap
      (pairMap (K.stageRestrict n) (K.mapsTo_stageRestrict n)) _ (n + 1))
    ?_ ?_ ?_ ?_ ?_ ?_
  · have h := TauCeti.TopTriple.singularHomologyδ_naturality (K.cylinderTriple n)
      (ModuleCat.of R R) (n + 2) (n + 1) rfl
    rw [outerPair_map_cylinderTriple] at h
    exact h.symm
  · exact suspension_comp_outerTriple_δ _ (K.secondStage_subset n) n
  · have h := TauCeti.TopTriple.singularHomologyδ_naturality (K.stageTriple n) (ModuleCat.of R R)
      (n + 1) n rfl
    rw [outerPair_map_stageTriple] at h
    erw [h, ← Category.assoc, ← TopPair.singularHomologyMap_comp, Iso.inv_hom_id,
      TopPair.singularHomologyMap_id, Category.id_comp]
  · erw [← TopPair.singularHomologyMap_comp, ← TopPair.singularHomologyMap_comp,
      innerPair_map_stageTriple]
  · exact suspension_naturality _ (K.stageRestrict n) (K.mapsTo_stageRestrict n) n
  · exact ((TopPair.singularHomologyMap_comp ..).symm.trans
      (congrArg (fun f ↦ TopPair.singularHomologyMap f (ModuleCat.of R R) (n + 1))
        (K.innerPair_map_cylinderTriple n)).symm).trans (TopPair.singularHomologyMap_comp ..)

end Differential

/-! ### Equivariance and cohomology -/

section Equivariance

variable [ContinuousSMul G X] (R : Type) [CommRing R]

/-- Translations preserve `Xₙ₋₁` as a subset of `Xₙ`. -/
theorem mapsTo_lowerStage_shift (n : ℕ) (g : G) :
    MapsTo (TopCat.ofHom (K.shift (n + 1) g)) (K.lowerStage n) (K.lowerStage n) :=
  fun _ hx ↦ K.smul_mem_skeletonLT g hx

/-- The comparison of the two forms of the pair `(Xₙ, Xₙ₋₁)` commutes with translations. -/
theorem shiftPair_lowerStageIso (n : ℕ) (g : G) :
    K.shiftPair n g ≫ (K.lowerStageIso n).inv =
      (K.lowerStageIso n).inv ≫ subsetMap _ (K.mapsTo_lowerStage_shift n g) := by
  apply TopPair.hom_ext_of_fst
  rw [TopPair.Hom.fst_comp, TopPair.Hom.fst_comp, K.lowerStageIso_inv_fst, shiftPair_fst]
  rfl

/-- The inclusion into the skeleta of the cylinder commutes with translations. -/
theorem shift_cylinderInclusion (n : ℕ) (g : G) :
    pairMap _ (K.mapsTo_lowerStage_shift n g) ≫ K.cylinderInclusion n =
      K.cylinderInclusion n ≫ K.cylinder.shiftPair (n + 1) g := by
  apply TopPair.hom_ext_of_fst
  rw [TopPair.Hom.fst_comp, TopPair.Hom.fst_comp, shiftPair_fst]
  rfl

/-- Translation commutes with the suspension of cellular chains. -/
theorem shift_skeletalSuspension (n : ℕ) (g : G) :
    TopPair.singularHomologyMap (K.shiftPair n g) (ModuleCat.of R R) n ≫
        K.skeletalSuspension R n =
      K.skeletalSuspension R n ≫
        TopPair.singularHomologyMap (K.cylinder.shiftPair (n + 1) g)
          (ModuleCat.of R R) (n + 1) := by
  have h₁ := congrArg (fun f ↦ TopPair.singularHomologyMap f (ModuleCat.of R R) n)
    (K.shiftPair_lowerStageIso n g)
  have h₂ := suspension_naturality (ModuleCat.of R R) _ (K.mapsTo_lowerStage_shift n g) n
  have h₃ := congrArg (fun f ↦ TopPair.singularHomologyMap f (ModuleCat.of R R) (n + 1))
    (K.shift_cylinderInclusion n g)
  rw [TopPair.singularHomologyMap_comp, TopPair.singularHomologyMap_comp] at h₁ h₃
  unfold skeletalSuspension
  rw [← Category.assoc, h₁, Category.assoc, ← Category.assoc (TopPair.singularHomologyMap _ _ _)
    (suspension _ _ _), h₂, Category.assoc, h₃]
  simp only [Category.assoc]

variable (N : Subgroup G) [N.Normal] [PathConnectedSpace N]

/-- The suspension as an isomorphism of representations of the component group. -/
def componentSuspensionIso (n : ℕ) :
    (K.componentChains R N).X n ≅ (K.cylinder.componentChains R N).X (n + 1) := by
  have := K.isIso_skeletalSuspension R n
  refine Rep.mkIso (Representation.Equiv.mk (ρ := K.componentAction R N n)
    (σ := K.cylinder.componentAction R N (n + 1))
    (asIso (K.skeletalSuspension R n)).toLinearEquiv ?_)
  intro q
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  exact congrArg ModuleCat.Hom.hom (K.shift_skeletalSuspension R n g)

/-- The linear map underlying the suspension isomorphism. -/
theorem componentSuspensionIso_hom (n : ℕ) :
    (K.componentSuspensionIso R N n).hom.hom.toLinearMap = (K.skeletalSuspension R n).hom := rfl

/-- The unsigned suspension anticommutes with the differentials. -/
theorem componentSuspensionIso_d (n : ℕ) :
    (K.componentSuspensionIso R N (n + 1)).hom ≫
        (K.cylinder.componentChains R N).d (n + 2) (n + 1) =
      -((K.componentChains R N).d (n + 1) n ≫ (K.componentSuspensionIso R N n).hom) := by
  rw [componentChains_d_eq, componentChains_d_eq]
  refine Rep.hom_ext (Representation.IntertwiningMap.toLinearMap_injective _ _ ?_)
  exact congrArg ModuleCat.Hom.hom (K.skeletalSuspension_boundary R n)

/-- **II(3.8).** The product `(-1)ⁿ i_* σ` acting on cellular chains. -/
def signedComponentSuspensionIso (n : ℕ) :
    (K.componentChains R N).X n ≅ (K.cylinder.componentChains R N).X (n + 1) :=
  if n % 2 = 0 then K.componentSuspensionIso R N n else -(K.componentSuspensionIso R N n)

/-- With the sign the suspension commutes with the differentials. -/
theorem signedComponentSuspensionIso_d (n : ℕ) :
    (K.signedComponentSuspensionIso R N (n + 1)).hom ≫
        (K.cylinder.componentChains R N).d (n + 2) (n + 1) =
      (K.componentChains R N).d (n + 1) n ≫ (K.signedComponentSuspensionIso R N n).hom := by
  unfold signedComponentSuspensionIso
  by_cases h : n % 2 = 0
  · rw [ite_eq_right (by omega), ite_eq_left h, Preadditive.neg_iso_hom, Preadditive.neg_comp,
      K.componentSuspensionIso_d, neg_neg]
  · rw [ite_eq_left (by omega), ite_eq_right h, Preadditive.neg_iso_hom, Preadditive.comp_neg,
      K.componentSuspensionIso_d]

variable (M : Rep R (G ⧸ N))

/-- The isomorphism of equivariant cochain groups induced by the suspension. -/
def componentCochainsSuspensionIso (n : ℕ) :
    (K.componentCochains R N M).X n ≅ (K.cylinder.componentCochains R N M).X (n + 1) :=
  (Linear.homCongr R (K.signedComponentSuspensionIso R N n) (Iso.refl M)).toModuleIso

/-- The suspension of cochains is composition with the inverse of the suspension of chains. -/
theorem componentCochainsSuspensionIso_apply (n : ℕ) (f : (K.componentChains R N).X n ⟶ M) :
    (K.componentCochainsSuspensionIso R N M n).hom f =
      (K.signedComponentSuspensionIso R N n).inv ≫ f := by
  change ((K.signedComponentSuspensionIso R N n).inv ≫ f) ≫ 𝟙 M = _
  rw [Category.comp_id]

/-- The suspension of cochains commutes with the coboundaries. -/
theorem componentCochainsSuspensionIso_d (n : ℕ) :
    (K.componentCochainsSuspensionIso R N M n).hom ≫
        (K.cylinder.componentCochains R N M).d (n + 1) (n + 2) =
      (K.componentCochains R N M).d n (n + 1) ≫
        (K.componentCochainsSuspensionIso R N M (n + 1)).hom := by
  ext f
  change (K.componentChains R N).X n ⟶ M at f
  change (K.cylinder.componentChains R N).d (n + 2) (n + 1) ≫
      (K.componentCochainsSuspensionIso R N M n).hom f =
    (K.componentCochainsSuspensionIso R N M (n + 1)).hom ((K.componentChains R N).d (n + 1) n ≫ f)
  rw [componentCochainsSuspensionIso_apply, componentCochainsSuspensionIso_apply,
    Iso.eq_inv_comp, ← Category.assoc, K.signedComponentSuspensionIso_d,
    Category.assoc, Iso.hom_inv_id_assoc]

/-- The relative cylinder has no cells of dimension zero, so its cochains vanish there. -/
theorem isZero_cylinder_componentCochains_zero :
    IsZero ((K.cylinder.componentCochains R N M).X 0) := by
  have h : IsZero (K.cylinder.skeletalModule R 0) := by
    refine IsZero.of_iso ?_ (TopPair.singularHomologyMapIso (ModuleCat.of R R)
      (K.cylinder.lowerStageIso 0) 0).symm
    let i := 𝟙 (TopCat.of (K.cylinder.skeletonLT (0 + 1)))
    let F : (TopCat.Hom.hom i).Homotopy i.hom := .refl _
    refine TopPair.isZero_singularHomology_ofSubset_of_homotopy (ρ := i) F
      (fun _ _ h ↦ h) (fun x ↦ ?_) _ 0
    exact K.cylSkeletonLT_one.subset x.2
  rw [IsZero.iff_id_eq_zero]
  ext f
  change (K.cylinder.componentChains R N).X 0 ⟶ M at f
  have hf : f = 0 := by
    refine Rep.hom_ext (Representation.IntertwiningMap.toLinearMap_injective _ _
      (LinearMap.ext fun x ↦ ?_))
    have hx : x = 0 := (ModuleCat.isZero_iff_subsingleton.1 h).elim x 0
    rw [hx, map_zero, map_zero]
  exact hf

/-- **II(3.9).** The suspension isomorphism
`𝔥ⁿ_G(X, A; M) ≅ 𝔥ⁿ⁺¹_G(X*, A*; M)`, `(X*, A*) = (X, A) × (I, ∂I)`, with coefficients in any module
over the group ring of `G/N`. -/
def componentCohomologySuspensionIso (n : ℕ) :
    K.componentCohomology R N M n ≅ K.cylinder.componentCohomology R N M (n + 1) :=
  CochainSuspension.iso (K.componentCochainsSuspensionIso R N M)
    (K.componentCochainsSuspensionIso_d R N M) (K.isZero_cylinder_componentCochains_zero R N M) n

end Equivariance

end TopComb.RelGCWComplex

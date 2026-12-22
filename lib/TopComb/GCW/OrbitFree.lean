module

public import TopComb.GCW.OrbitBasis
public import TopComb.GCW.FreeExtension

/-!
# Cellular generators and free relative actions

For the action of a topological group, the cellular module is freely generated
over the coefficient ring by one oriented disk per component of each homogeneous
space. Translations permute this basis. If the action is free off the base the
module is free over the group ring of the component group, and equivariant
cochains are arbitrary functions on the original equivariant cells.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Set Topology

namespace TopComb.RelGCWComplex

variable {G X : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] {C D : Set X}
  (K : RelGCWComplex.{0, 0} G C D) (N : Subgroup G) [N.Normal]
  [DiscreteTopology (G ⧸ N)] [PathConnectedSpace N]
  (R : Type) [CommRing R]

/-- A cell of the original complex and a component of its orbit. -/
abbrev componentIndex (n : ℕ) :=
  Σ j : K.cell n, (G ⧸ N) ⧸ (K.isotropy n j).map (QuotientGroup.mk' N)

/-- The cellular basis of the original skeletal pair in degree n. -/
def componentBasis (n : ℕ) :
    Module.Basis (K.componentIndex N n) R ((K.componentChains R N).X n) :=
  (K.cells n).labelBasis N R (K.isClosed_skeletonLT n)

/-- The translated characteristic map as a morphism of pairs. -/
def componentDisk (n : ℕ) (j : K.cell n) (g : G) :
    DiskFamily.pair Unit n ⟶ K.filteredPair n :=
  DiskFamily.atLabel (⟨j, g⟩ : (K.cells n).Labels) n ≫ (K.cells n).characteristic

theorem componentDisk_fst (n : ℕ) (j : K.cell n) (g : G)
    (p : CubeDisk n × Unit) :
    (TopPair.Hom.fst (K.componentDisk n j g) p : K.skeletonLT (n + 1)).val =
      g • K.charMap n j p.1 := by
  unfold componentDisk GCellAttachment.characteristic
  erw [TopPair.Hom.fst_comp, TopPair.Hom.fst_comp, TopPair.ofSubsetPreimageValIso_hom_fst]
  rfl

/-- Each generator is the characteristic image of the iterated suspension of
the unit point class, independently of the choice of lift of the coset. -/
theorem componentBasis_apply (n : ℕ) (j : K.cell n) (g : G) :
    K.componentBasis N R n ⟨j, (g : G ⧸ N)⟩ =
      TopPair.singularHomologyMap (K.componentDisk n j g) (ModuleCat.of R R) n
        (DiskFamily.gen R Unit n ()) :=
  (K.cells n).labelBasis_apply N R _ ⟨j, g⟩

theorem componentDisk_shift (n : ℕ) (j : K.cell n) (g h : G) :
    K.componentDisk n j h ≫ K.shiftPair n g = K.componentDisk n j (g * h) := by
  apply TopPair.hom_ext_of_fst
  rw [TopPair.Hom.fst_comp, K.shiftPair_fst]
  apply TopCat.ext
  intro p
  apply Subtype.ext
  change g • (TopPair.Hom.fst (K.componentDisk n j h) p : K.skeletonLT (n + 1)).val = _
  erw [componentDisk_fst, componentDisk_fst, mul_smul]

/-- The component group permutes the cellular basis. -/
theorem componentBasis_smul (n : ℕ) (q : G ⧸ N) (i : K.componentIndex N n) :
    ((K.componentChains R N).X n).ρ q (K.componentBasis N R n i) =
      K.componentBasis N R n ⟨i.1, q • i.2⟩ := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  obtain ⟨j, u⟩ := i
  obtain ⟨r, rfl⟩ := QuotientGroup.mk_surjective u
  obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective r
  change TopPair.singularHomologyMap (K.shiftPair n g) (ModuleCat.of R R) n
      (K.componentBasis N R n ⟨j, (h : G ⧸ N)⟩) =
    K.componentBasis N R n ⟨j, ((g * h : G) : G ⧸ N)⟩
  erw [K.componentBasis_apply N R n j h, K.componentBasis_apply N R n j (g * h),
    ← ModuleCat.comp_apply, ← TopPair.singularHomologyMap_comp, K.componentDisk_shift]

/-- With trivial cell isotropy the labels are pairs of a cell and a component. -/
def freeComponentIndex (n : ℕ) (hf : ∀ j, K.isotropy n j = ⊥) :
    (Σ _ : K.cell n, G ⧸ N) ≃ K.componentIndex N n :=
  Equiv.sigmaCongrRight fun j ↦ Equiv.ofBijective
    (fun q : G ⧸ N ↦ (q : (G ⧸ N) ⧸ (K.isotropy n j).map (QuotientGroup.mk' N)))
    ⟨fun q r e ↦ by
      have h := QuotientGroup.eq.1 e
      rw [hf j, Subgroup.map_bot, Subgroup.mem_bot, inv_mul_eq_one] at h
      exact h, QuotientGroup.mk_surjective⟩

/-- **II §3, p. 113.** The component group acts freely on the cellular basis
when the action is free on the open n-cells. -/
def componentChainsIsoFree (n : ℕ) (hf : ∀ j, K.isotropy n j = ⊥) :
    Rep.free R (G ⧸ N) (K.cell n) ≅ (K.componentChains R N).X n :=
  Rep.mkIso (((K.componentChains R N).X n).ρ.freeEquivOfBasis (K.componentBasis N R n)
    (K.freeComponentIndex N n hf) fun q r i ↦ by
      rw [K.componentBasis_smul]
      rfl)

/-- Equivariant cochains are functions on equivariant cells. -/
def componentCochainsEquiv (M : Rep R (G ⧸ N)) (n : ℕ) (hf : ∀ j, K.isotropy n j = ⊥) :
    (K.componentCochains R N M).X n ≃ₗ[R] (K.cell n → M) :=
  (Linear.homCongr R (K.componentChainsIsoFree N R n hf).symm (Iso.refl M)).trans
    (Rep.freeLiftLEquiv R (G ⧸ N) (K.cell n) M)

/-- No equivariant cohomology in dimensions without cells. -/
theorem isZero_componentCohomology_of_isEmpty (M : Rep R (G ⧸ N))
    (n : ℕ) [IsEmpty (K.cell n)] : IsZero (K.componentCohomology R N M n) := by
  have h : IsZero ((K.componentCochains R N M).X n) := by
    apply ModuleCat.isZero_iff_subsingleton.2
    exact (K.componentCochainsEquiv N R M n (fun j ↦ isEmptyElim j)).injective.subsingleton
  exact (HomologicalComplex.ExactAt.of_isZero h).isZero_homology

end TopComb.RelGCWComplex

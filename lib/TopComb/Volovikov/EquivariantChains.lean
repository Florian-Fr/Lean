module

public import TauCeti.AlgebraicTopology.Singular.ModuleChains.EquivariantMap
public import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance
public import TauCeti.Topology.Homotopy.HomotopyEquiv

@[expose] public section

/-!
# Equivariant singular chains for the Borel projection

The spaces upstairs in a Borel construction have the form `E × X`, with
`E` contractible. Forgetting the action detects exactness, so the ordinary
homology of `X` controls the degrees in which equivariant lifts can be made.
-/

noncomputable section

open AlgebraicTopology CategoryTheory Limits TauCeti HomologicalComplex

namespace TopComb.Volovikov

variable (k : Type) [CommRing k] (G : Type) [Group G]

/-- Equivariant pushforward preserves the augmentation as a map of complexes. -/
theorem exists_augmented_map_of_equivariant {X Y : TopCat.{0}} [MulAction G X] [MulAction G Y]
    [ContinuousConstSMul G X] [ContinuousConstSMul G Y] (f : X ⟶ Y)
    (hf : ∀ (g : G) (x : X), f (g • x) = g • f x) :
    ∃ u : singularChainsRep k X G ⟶ singularChainsRep k Y G,
      u ≫ singularChainsRepAugmentation k Y G = singularChainsRepAugmentation k X G := by
  refine ⟨singularChainsRepResMap k f (φ := MonoidHom.id G) hf, ?_⟩
  ext : 1
  exact singularChainsRepResMap_f_zero_comp_augmentation k f (φ := MonoidHom.id G) hf

/-- The equivariant augmentation induces an isomorphism in degree zero
for a path-connected space, without any freeness hypothesis. -/
theorem quasiIsoAt_zero_augmentation (X : TopCat.{0}) [MulAction G X] [ContinuousConstSMul G X]
    [PathConnectedSpace X] : QuasiIsoAt (singularChainsRepAugmentation k X G) 0 := by
  rw [ChainComplex.quasiIsoAt₀_iff,
    ShortComplex.quasiIso_iff_of_zeros' _ (by simp) rfl rfl]
  constructor
  · rw [← ShortComplex.exact_map_iff_of_faithful _ (forget₂ _ (ModuleCat k)),
      ShortComplex.moduleCat_exact_iff]
    intro z hz
    change ((singularChainsRepAugmentation k X G).f 0).hom z = 0 at hz
    rw [singularChainsRepAugmentation_f_zero] at hz
    have hz' := (LinearMap.congr_fun (singularAugmentRep_hom_toLinearMap k X G) z).symm.trans hz
    obtain ⟨b, hb⟩ := singularChains_exists_d_eq_of_augment_eq_zero X z hz'
    refine ⟨b, ?_⟩
    change ((singularChainsRep k X G).d (0 + 1) 0).hom b = z
    rw [singularChainsRep_d]
    exact (singularChainsRepDifferential_hom_apply k X G 0 b).trans hb
  · rw [HomologicalComplex.shortComplexFunctor'_map_τ₂, singularChainsRepAugmentation_f_zero]
    obtain ⟨x⟩ := (inferInstance : Nonempty X)
    exact (Rep.epi_iff_surjective _).2 fun (a : k) ↦
      ⟨simplexChain (TopCat.toSSetObj₀Equiv.symm x) a,
        (LinearMap.congr_fun (singularAugmentRep_hom_toLinearMap k X G) _).trans
          (singularAugment_simplexChain X _ a)⟩

/-- On the product with a contractible space, vanishing ordinary homology
of the second factor gives exactness in the category of representations. -/
theorem exactAt_product_of_isZero (E X : Type) [TopologicalSpace E] [TopologicalSpace X]
    [MulAction G E] [MulAction G X] [ContinuousConstSMul G E] [ContinuousConstSMul G X]
    [ContractibleSpace E] (i : ℕ)
    (h : IsZero (((singularChains k).obj (TopCat.of X)).homology i)) :
    (singularChainsRep k (TopCat.of (E × X)) G).ExactAt i := by
  let e := (Homeomorph.prodComm E X).toHomotopyEquiv.trans
    (ContinuousMap.HomotopyEquiv.prodContractible X E)
  let C := singularChainsRep k (TopCat.of (E × X)) G
  let F := forget₂ (Rep.{0} k G) (ModuleCat.{0} k)
  have hF : IsZero (F.obj (C.homology i)) := h.of_iso
    (((C.sc i).mapHomologyIso F).symm ≪≫
      (homologyFunctor _ _ i).mapIso (singularChainsRepForget₂Iso k _ G) ≪≫
      e.singularHomologyIso (ModuleCat.of k k) i)
  apply (C.exactAt_iff_isZero_homology i).mpr
  apply (IsZero.iff_id_eq_zero _).mpr
  apply F.map_injective
  rw [F.map_id, F.map_zero]
  exact hF.eq_of_src _ _

end TopComb.Volovikov

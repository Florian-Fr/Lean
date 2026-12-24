module

public import TauCeti.AlgebraicTopology.Cellular.CellAttachment

public section

/-!
# Homology of a cell attachment along independent classes

Let `Y` be obtained from a Hausdorff space `X` by attaching `(n + 1)`-cells along maps
`φ i : Sⁿ → X`. If `Hₙ₊₁(X; R)` vanishes and the classes `(φ i)_*[Sⁿ]` in `Hₙ(X; R)` are linearly
independent, then `Hₙ₊₁(Y; R)` vanishes
(`TopComb.isZero_singularHomology_cellAttachment_of_linearIndependent`): the boundary map
`Hₙ₊₁(Y, X; R) → Hₙ(X; R)` sends the basis given by the cells to the classes of the attaching
maps, so it is injective.
-/

noncomputable section

open CategoryTheory Limits Topology Topology.RelCWComplex HomotopicalAlgebra Set
  AlgebraicTopology TauCeti

universe w

namespace TopComb

/-- If `Hₙ₊₁(X; R) = 0` and `(n + 1)`-cells are attached to `X` along maps whose classes in
`Hₙ(X; R)` are linearly independent, then the resulting space has `Hₙ₊₁ = 0`. -/
theorem isZero_singularHomology_cellAttachment_of_linearIndependent {X : TopCat.{w}} [T2Space X]
    {ι : Type w} {n : ℕ} (φ : ι → (TopCat.diskBoundary.{w} (n + 1) ⟶ X)) (R : Type w) [Ring R]
    (h₁ : IsZero (((singularHomologyFunctor (ModuleCat.{w} R) (n + 1)).obj
      (ModuleCat.of R R)).obj X))
    (hli : LinearIndependent R fun i ↦
      (((singularHomologyFunctor (ModuleCat.{w} R) n).obj (ModuleCat.of R R)).map (φ i)).hom
        ((reducedSingularHomologyι (ModuleCat.of R R) n).app (TopCat.diskBoundary.{w} (n + 1))
          ((reducedSingularHomologyTopCatSphereIso (ModuleCat.of R R) n).inv 1))) :
    IsZero (((singularHomologyFunctor (ModuleCat.{w} R) (n + 1)).obj
      (ModuleCat.of R R)).obj (cellAttachment φ)) := by
  let _ : RelCWComplex (univ : Set (cellAttachment φ)) (range (cellAttachmentIncl φ)) :=
    (cellAttachmentAttachCells φ).toRelativeCWComplex.toRelCWComplex
  let H := fun k ↦ (singularHomologyFunctor (ModuleCat.{w} R) k).obj (ModuleCat.of R R)
  let σ := (reducedSingularHomologyι (ModuleCat.of R R) n).app (TopCat.diskBoundary.{w} (n + 1))
    ((reducedSingularHomologyTopCatSphereIso (ModuleCat.of R R) n).inv 1)
  let P := skeletonPair (univ : Set (cellAttachment φ)) (n + 1)
  -- The old space is the `n`-skeleton and the new space is the `(n + 1)`-skeleton.
  have hsk : (skeletonLT (univ : Set (cellAttachment φ)) ((n + 1 : ℕ) : ℕ∞) :
      Set (cellAttachment φ)) = range (cellAttachmentIncl φ) :=
    (cellAttachmentAttachCells φ).skeletonLT_toRelCWComplex le_rfl
  have hsk' : (skeletonLT (univ : Set (cellAttachment φ)) ((n + 2 : ℕ) : ℕ∞) :
      Set (cellAttachment φ)) = univ :=
    skeletonLT_eq_complex_of_isEmpty_cell _ (n + 2) fun _ hm ↦
      (cellAttachmentAttachCells φ).isEmpty_cell_toRelCWComplex (by omega)
  let α : X ≅ skeletonObj (univ : Set (cellAttachment φ)) (n + 1) :=
    TopCat.isoOfHomeo ((isClosedEmbedding_cellAttachmentIncl φ).isEmbedding.toHomeomorph.trans
      (Homeomorph.setCongr hsk.symm))
  let β : skeletonObj (univ : Set (cellAttachment φ)) (n + 2) ≅ cellAttachment φ :=
    TopCat.isoOfHomeo ((Homeomorph.setCongr hsk').trans (Homeomorph.Set.univ _))
  let c : cell (univ : Set (cellAttachment φ)) (n + 1) ≃ ι :=
    (cellAttachmentAttachCells φ).cellToRelCWComplexEquiv
  -- The attaching maps of the cells are the prescribed ones.
  have hatt (j : cell (univ : Set (cellAttachment φ)) (n + 1)) :
      cellAttachingMap j = φ (c j) ≫ α.hom := by
    ext z
    obtain ⟨i, rfl⟩ := c.symm.surjective j
    rw [coe_cellAttachingMap_apply, Equiv.apply_symm_apply, ConcreteCategory.comp_apply]
    refine ((cellAttachmentAttachCells φ).map_cellToRelCWComplexEquiv_symm i _).trans ?_
    rw [Homeomorph.symm_apply_apply, cellAttachmentAttachCells_cell]
    exact (ConcreteCategory.congr_hom (cellAttachment_boundary φ i) z).symm
  have h₁' := h₁.of_iso ((H (n + 1)).mapIso α).symm
  have hmono : Mono (P.singularHomologyπ (ModuleCat.of R R) (n + 1)) :=
    (P.singularHomology_exact_space (ModuleCat.of R R) (n + 1)).mono_g (h₁'.eq_of_src _ _)
  -- The boundary map is injective, by the independence of the classes of the attaching maps.
  have hδ : Function.Injective (skeletonPairδ (univ : Set (cellAttachment φ))
      (ModuleCat.of R R) n).hom := by
    let b := cellularChainBasis (univ : Set (cellAttachment φ)) R (n + 1)
    have hli' : LinearIndependent R ((skeletonPairδ (univ : Set (cellAttachment φ))
        (ModuleCat.of R R) n).hom ∘ b) := by
      have h := (hli.comp c c.injective).map' ((H n).map α.hom).hom
        (LinearMap.ker_eq_bot.2 ((H n).mapIso α).toLinearEquiv.injective)
      let f : cell (univ : Set (cellAttachment φ)) (n + 1) →
          (H n).obj (skeletonObj (univ : Set (cellAttachment φ)) (n + 1)) :=
        fun j ↦ (skeletonPairδ (univ : Set (cellAttachment φ)) (ModuleCat.of R R) n).hom (b j)
      have hf : f = fun j ↦ ((H n).map α.hom).hom (((H n).map (φ (c j))).hom σ) := by
        funext j
        refine (skeletonPairδ_cellularChainBasis _ R n j).trans ?_
        rw [hatt]
        exact ConcreteCategory.congr_hom ((H n).map_comp (φ (c j)) α.hom) σ
      have : LinearIndependent R f := by
        rw [hf]
        exact h
      exact this
    rw [← b.constr_self ℕ (skeletonPairδ (univ : Set (cellAttachment φ))
      (ModuleCat.of R R) n).hom]
    exact b.injective_constr_of_linearIndependent hli'
  have hπ : P.singularHomologyπ (ModuleCat.of R R) (n + 1) = 0 := by
    have : Mono (skeletonPairδ (univ : Set (cellAttachment φ)) (ModuleCat.of R R) n) :=
      (ModuleCat.mono_iff_injective _).2 hδ
    exact zero_of_comp_mono _ (skeletonPairπ_comp_skeletonPairδ _ (ModuleCat.of R R) n)
  exact (IsZero.of_mono_eq_zero _ hπ).of_iso ((H (n + 1)).mapIso β).symm

end TopComb

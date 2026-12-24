module

public import TopComb.GCW.CellularChains
public import TauCeti.AlgebraicTopology.Cellular.Augmentation
public import TauCeti.AlgebraicTopology.Cellular.Incidence

/-!
# The cellular chains of a contractible complex as an exact sequence of modules

For a contractible CW complex the cellular chain groups with coefficients in a ring `R` form,
together with the augmentation, an exact sequence `⋯ → C₁ → C₀ → R → 0`
(`TopComb.exists_cellularAugmentation_exact`); the augmentation is `1` on every vertex. We state
this for the maps of modules, in the form in which it is used for the equivariant cellular chains of
a contractible `G`-complex (`TopComb.RelGCWComplex.exists_augmentation_exact`).
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti Topology Set

namespace TopComb

universe u

private theorem exact_of_eqToHom {A : Type*} [Category* A] [Abelian A] {X Y Z X' Y' Z' : A}
    {f : X' ⟶ Y'} {g : Y' ⟶ Z'} (hX : X = X') (hY : Y = Y') (hZ : Z = Z')
    {f' : X ⟶ Y} {g' : Y ⟶ Z} (hf : f' = eqToHom hX ≫ f ≫ eqToHom hY.symm)
    (hg : g' = eqToHom hY ≫ g ≫ eqToHom hZ.symm) (w : f' ≫ g' = 0)
    (h : (ShortComplex.mk f' g' w).Exact) : ∃ w', (ShortComplex.mk f g w').Exact := by
  subst hX hY hZ hf hg
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at w h
  exact ⟨w, h⟩

variable {X : Type u} [TopologicalSpace X] [T2Space X] (C : Set X)

private theorem exact_differential_aux [CWComplex C] [ContractibleSpace C] (R : Type u)
    [CommRing R] (n : ℕ) :
    Function.Exact (cellularDifferential C (ModuleCat.of R R) (n + 1)).hom
      (cellularDifferential C (ModuleCat.of R R) n).hom := by
  have h := exactAt_cellularChainComplex_of_contractibleSpace C (ModuleCat.of R R) n
  rw [HomologicalComplex.exactAt_iff' _ (n + 2) (n + 1) n (by simp) (by simp)] at h
  obtain ⟨w, h'⟩ := exact_of_eqToHom (cellularChainComplex_X C _ _) (cellularChainComplex_X C _ _)
    (cellularChainComplex_X C _ _) (cellularChainComplex_d C _ (n + 1))
    (cellularChainComplex_d C _ n) _ h
  exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1 h'

private theorem exact_augmentation_aux [CWComplex C] [ContractibleSpace C] (R : Type u)
    [CommRing R] :
    Function.Exact (cellularDifferential C (ModuleCat.of R R) 0).hom
      (cellularAugmentation C (ModuleCat.of R R)).hom := by
  have hε : (cellularChainComplex C (ModuleCat.of R R)).d 1 0 ≫
      eqToHom (cellularChainComplex_X C (ModuleCat.of R R) 0) ≫
        cellularAugmentation C (ModuleCat.of R R) = 0 := by simp
  have : IsIso ((cellularChainComplex C (ModuleCat.of R R)).descOpcycles _ 1 (by simp) hε) := by
    rw [descOpcycles_cellularAugmentation]
    infer_instance
  obtain ⟨h, -⟩ := (ChainComplex.isIso_descOpcycles_iff _ _ _).1 this
  obtain ⟨w, h'⟩ := exact_of_eqToHom (cellularChainComplex_X C _ _) (cellularChainComplex_X C _ _)
    rfl (cellularChainComplex_d C _ 0) (g := cellularAugmentation C (ModuleCat.of R R))
    (by simp) _ h
  exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1 h'

private theorem augmentation_basis_aux [CWComplex C] (R : Type u)
    [CommRing R] (j : RelCWComplex.cell C 0) :
    (cellularAugmentation C (ModuleCat.of R R)).hom (cellularChainBasis C R 0 j) = 1 := by
  rw [cellularChainBasis_apply]
  exact ConcreteCategory.congr_hom
    (ι_cellularChainGroupIso_inv_comp_cellularAugmentation C (ModuleCat.of R R) j) (1 : R)

/-- **The augmented cellular chain complex of a contractible complex is exact**, and the
augmentation is `1` on the basis vectors of the vertices. -/
theorem exists_cellularAugmentation_exact [h : RelCWComplex C ∅] [ContractibleSpace C]
    (R : Type u) [CommRing R] :
    (∃ ε : cellularChainGroup C (ModuleCat.of R R) 0 ⟶ ModuleCat.of R R,
      (∀ j, ε.hom (cellularChainBasis C R 0 j) = (1 : R)) ∧
        Function.Exact (cellularDifferential C (ModuleCat.of R R) 0).hom ε.hom) ∧
      ∀ n, Function.Exact (cellularDifferential C (ModuleCat.of R R) (n + 1)).hom
        (cellularDifferential C (ModuleCat.of R R) n).hom := by
  have key : ∀ h' : CWComplex C, h'.instRelCWComplex = h →
      (∃ ε : cellularChainGroup C (ModuleCat.of R R) 0 ⟶ ModuleCat.of R R,
        (∀ j, ε.hom (cellularChainBasis C R 0 j) = (1 : R)) ∧
          Function.Exact (cellularDifferential C (ModuleCat.of R R) 0).hom ε.hom) ∧
        ∀ n, Function.Exact (cellularDifferential C (ModuleCat.of R R) (n + 1)).hom
          (cellularDifferential C (ModuleCat.of R R) n).hom := by
    rintro h' rfl
    exact ⟨⟨_, augmentation_basis_aux C R, exact_augmentation_aux C R⟩,
      exact_differential_aux C R⟩
  exact key (RelCWComplex.toCWComplex C) (RelCWComplex.toCWComplex_eq C)

namespace RelGCWComplex

variable {G : Type u} [Group G] [TopologicalSpace G] [DiscreteTopology G] [MulAction G X]
  [ContinuousSMul G X] {C} (K : RelGCWComplex.{u, u} G C ∅)

/-- **The augmented equivariant cellular chain complex of a contractible `G`-complex is exact**, and
the augmentation is `1` on the basis vectors of the vertices. -/
theorem exists_augmentation_exact [ContractibleSpace C] (R : Type u) [CommRing R] :
    (∃ ε : (K.cellularChains R).X 0 →ₗ[R] R, (∀ j, ε (K.cellularBasis R 0 j) = 1) ∧
      Function.Exact ((K.cellularChains R).d 1 0).hom.toLinearMap ε) ∧
      ∀ n, Function.Exact ((K.cellularChains R).d (n + 2) (n + 1)).hom.toLinearMap
        ((K.cellularChains R).d (n + 1) n).hom.toLinearMap := by
  let := K.toRelCWComplex
  obtain ⟨⟨ε, h₁, h₂⟩, h₃⟩ := exists_cellularAugmentation_exact C R
  refine ⟨⟨ε.hom, h₁, ?_⟩, fun n ↦ ?_⟩
  · rw [cellularChains_d_hom]
    exact h₂
  · rw [cellularChains_d_hom, cellularChains_d_hom]
    exact h₃ n

end RelGCWComplex

end TopComb

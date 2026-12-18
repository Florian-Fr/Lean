module

public import TopComb.Cohomology.PoincareDuality
public import TauCeti.AlgebraicTopology.Singular.Homotopy.ConnectedMap
public import TauCeti.AlgebraicTopology.Cohomology.Excision

@[expose] public section

/-!
# Homology in codimension one of open subsets of simply connected manifolds

Let `M` be an oriented Hausdorff `n`-manifold without boundary (TauCeti's
`HomologicalOrientation`) that is simply connected, and let `U ⊆ M` be open. If every compact
`K ⊆ U` lies in a compact `K' ⊆ U` whose complement `M ∖ K'` is path-connected, then
`H_{n−1}(U; F) = 0` for every abelian group `F`
(`TopComb.CodimOne.subsingleton_singularHomology_of_isOpen`).

Poincaré duality (`TopComb.bijective_dualityMap`) identifies `H_{n−1}(U; F)` with
`H¹_c(U; F) = colim_K H¹(U, U ∖ K; F)`. A class comes from some `H¹(U, U ∖ K')` as above, which is
`H¹(M, M ∖ K')` by excision. The inclusion `M ∖ K' → M` is `1`-connected
(`TopComb.CodimOne.isNConnected_one_subtypeVal`), so the relative homology `H_j(M, M ∖ K')`
vanishes for `j ≤ 1` (`TopComb.CodimOne.isZero_singularHomology_ofSubset`), and with it
`H¹(M, M ∖ K'; F)` (relative chains are projective).

Used for the codimension-one spine of the free configuration space `Z_{d,k} ⊆ (S^d)^k` in
`TopComb.MassPartition` (arXiv:1502.02975, Section 6).
-/

noncomputable section

open CategoryTheory Limits Module Set TauCeti TopCat Topology TopologicalSpace

namespace TopComb.CodimOne

set_option quotPrecheck false in
local notation "ℤ₀" => ModuleCat.of ℤ (ULift.{0} ℤ)

section Connected

variable {X : Type} [TopologicalSpace X]

/-- The homotopy groups `π_0` and `π_1` of a simply connected space are trivial. -/
theorem subsingleton_homotopyGroup_of_le_one [SimplyConnectedSpace X] (x : X) {k : ℕ}
    (hk : k ≤ 1) : Subsingleton (HomotopyGroup (Fin k) X x) := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hk with rfl | rfl
  · exact (pathConnectedSpace_iff_subsingleton_homotopyGroup_zero x).1 inferInstance
  · exact HomotopyGroup.pi1EquivFundamentalGroup.subsingleton

/-- **The inclusion of a path-connected subset of a simply connected space is `1`-connected.** -/
theorem isNConnected_one_subtypeVal [SimplyConnectedSpace X] {A : Set X} (hA : IsPathConnected A) :
    (ContinuousMap.subtypeVal A).IsNConnected 1 where
  exists_joined y := by
    obtain ⟨a, ha⟩ := hA.nonempty
    exact ⟨⟨a, ha⟩, PathConnectedSpace.joined _ _⟩
  injective k hk x := by
    obtain rfl : k = 0 := by omega
    have : PathConnectedSpace A := isPathConnected_iff_pathConnectedSpace.1 hA
    have := (pathConnectedSpace_iff_subsingleton_homotopyGroup_zero x).1 this
    exact fun a b _ => Subsingleton.elim a b
  surjective k hk x := by
    have := subsingleton_homotopyGroup_of_le_one ((ContinuousMap.subtypeVal A) x) hk
    exact fun b => ⟨default, Subsingleton.elim _ _⟩

/-- **Relative homology of a path-connected subset of a simply connected space** vanishes in
degrees `0` and `1`. -/
theorem isZero_singularHomology_ofSubset [SimplyConnectedSpace X] {A : Set X}
    (hA : IsPathConnected A) (R : Type) [Ring R] {j : ℕ} (hj : j ≤ 1) :
    IsZero ((TopPair.ofSubset (X := TopCat.of X) A).singularHomology (ModuleCat.of R R) j) := by
  have hf := isNConnected_one_subtypeVal hA
  have hmap : (TopPair.ofSubset (X := TopCat.of X) A).map =
      TopCat.ofHom (ContinuousMap.subtypeVal A) := TopPair.ofSubset_map (X := TopCat.of X) A
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hj with rfl | rfl
  · refine TopPair.isZero_singularHomology_zero_of_epi _ _ ?_
    rw [hmap]
    exact hf.epi_singularHomologyMap R zero_le_one
  · refine TopPair.isZero_singularHomology_of_epi_of_mono _ _ (zero_add 1) ?_ ?_
    · rw [hmap]
      exact hf.epi_singularHomologyMap R le_rfl
    · rw [hmap]
      have := hf.isIso_singularHomologyMap R (m := 0) one_pos
      exact @IsIso.mono_of_iso _ _ _ _ _ this

/-- The integers as a ring and as `ULift ℤ` give the same relative homology. -/
def singularHomologyIsoULift (P : TopPair.{0}) (j : ℕ) :
    P.singularHomology (ModuleCat.of ℤ ℤ) j ≅ P.singularHomology ℤ₀ j :=
  HomologicalComplex.homologyMapIso
    (((SSetPair.chainComplexFunctor (ModuleCat.{0} ℤ)).mapIso
      (LinearEquiv.toModuleIso (ULift.moduleEquiv (R := ℤ) (M := ℤ)).symm)).app _) j

/-- **`H¹(X, A; F) = 0`** for a path-connected subset `A` of a simply connected space `X`. -/
theorem isZero_singularCohomology_ofSubset_one [SimplyConnectedSpace X] {A : Set X}
    (hA : IsPathConnected A) (F : ModuleCat.{0} ℤ) :
    IsZero ((TopPair.ofSubset (X := TopCat.of X) A).singularCohomology ℤ₀ ℤ F 1) := by
  have : Projective ℤ₀ := ModuleCat.projective_of_free (Module.Free.chooseBasis ℤ (ULift.{0} ℤ))
  exact TopPair.isZero_singularCohomology_of_isZero_singularHomology (R := ℤ₀) (k := ℤ) (M := F)
    _ 1 fun j hj =>
    (isZero_singularHomology_ofSubset hA ℤ hj).of_iso (singularHomologyIsoULift _ j).symm

end Connected

section Coefficients

/-- **Singular homology over a ring `R` vanishes if it vanishes with coefficients in `R` regarded
as an abelian group**: the chains over `ℤ` with coefficients in `R` are the chains over `R`
(`SSet.chainComplexFunctorObjCompMapIso` for the restriction of scalars), and exactness of
complexes of modules does not depend on the scalars. -/
theorem subsingleton_singularHomology_of_restrictScalars (R : Type) [Ring R] (X : TopCat.{0})
    (n : ℕ)
    (h : Subsingleton (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj
      ((ModuleCat.restrictScalars (Int.castRingHom R)).obj (ModuleCat.of R R))).obj X)) :
    Subsingleton (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} R) n).obj
      (ModuleCat.of R R)).obj X) := by
  let Fr := ModuleCat.restrictScalars.{0} (Int.castRingHom R)
  have : ∀ T : Type, PreservesColimitsOfShape (Discrete T) Fr := fun _ => ⟨inferInstance⟩
  let K := ((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} R)).obj
    (ModuleCat.of R R)).obj X
  let e : (Fr.mapHomologicalComplex _).obj K ≅
      ((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
        (Fr.obj (ModuleCat.of R R))).obj X :=
    (SSet.chainComplexFunctorObjCompMapIso Fr (ModuleCat.of R R)).app (TopCat.toSSet.obj X)
  rw [← ModuleCat.isZero_iff_subsingleton] at h ⊢
  change IsZero (K.homology n)
  change IsZero ((((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
    (Fr.obj (ModuleCat.of R R))).obj X).homology n) at h
  rw [← HomologicalComplex.exactAt_iff_isZero_homology] at h ⊢
  have h' := h.of_iso e.symm
  rw [HomologicalComplex.ExactAt, ShortComplex.moduleCat_exact_iff] at h' ⊢
  exact fun x hx => h' x hx

end Coefficients

section Duality

variable {M E : Type} [TopologicalSpace M] [T2Space M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
  {n : ℕ} (o : HomologicalOrientation M E n) (hn : finrank ℝ E = n) (F : ModuleCat.{0} ℤ)
include o hn

/-- **Homology in codimension one of an open subset `U` of a simply connected oriented
`n`-manifold** vanishes if every compact subset of `U` lies in a compact `K' ⊆ U` with `M ∖ K'`
path-connected: `H_{n−1}(U; F) = 0` for every abelian group `F`. -/
theorem subsingleton_singularHomology_of_isOpen [SimplyConnectedSpace M] (U : Opens M)
    (hK : ∀ K : Set M, IsCompact K → K ⊆ U →
      ∃ K' : Set M, IsCompact K' ∧ K ⊆ K' ∧ K' ⊆ U ∧ IsPathConnected K'ᶜ)
    {m : ℕ} (hm : 1 + m = n) :
    Subsingleton (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) m).obj F).obj
      (TopCat.of U)) := by
  have hsurj := (bijective_dualityMap (o.comap U.isOpenEmbedding') hn F 1 m hm).2
  suffices h : Subsingleton ((TopCat.of U).compactSupportCohomology ℤ₀ ℤ F 1) from
    hsurj.subsingleton
  refine ⟨fun x y => ?_⟩
  suffices h0 : ∀ x : (TopCat.of U).compactSupportCohomology ℤ₀ ℤ F 1, x = 0 by
    rw [h0 x, h0 y]
  intro x
  obtain ⟨K, -, z, rfl⟩ := TopCat.exists_compactSupportCohomologyι_eq x ⊥
  obtain ⟨K', hK'c, hKK', hK'U, hpc⟩ := hK (Subtype.val '' (K : Set U))
    (K.isCompact.image continuous_subtype_val) (by rintro _ ⟨y, -, rfl⟩; exact y.2)
  have hLc : IsCompact (Subtype.val ⁻¹' K' : Set U) := by
    rw [Subtype.isCompact_iff]
    convert hK'c using 1
    ext y
    exact ⟨fun ⟨z, hz, h⟩ => h ▸ hz, fun hy => ⟨⟨y, hK'U hy⟩, hy, rfl⟩⟩
  let L : Compacts (TopCat.of U) := ⟨Subtype.val ⁻¹' K', hLc⟩
  have hKL : K ≤ L := fun y hy => hKK' ⟨y, hy, rfl⟩
  rw [← TopCat.singularCohomologyMap_comp_compactSupportCohomologyι_apply 1 hKL]
  have hiso := TopPair.isIso_singularCohomologyMap_excisionMap_of_isClosed_subset ℤ₀ ℤ F
    (X := TopCat.of M) (U := (U : Set M)) (K := K') U.isOpen hK'c.isClosed hK'U 1
  have hz : IsZero ((TopPair.interPair (X := TopCat.of M) (U : Set M) K'ᶜ).singularCohomology
      ℤ₀ ℤ F 1) :=
    (isZero_singularCohomology_ofSubset_one hpc F).of_iso (@asIso _ _ _ _ _ hiso).symm
  have : Subsingleton ((TopPair.ofSubset (L : Set (TopCat.of U))ᶜ).singularCohomology
      ℤ₀ ℤ F 1) := (ModuleCat.isZero_iff_subsingleton).1 hz
  rw [Subsingleton.elim (TopPair.singularCohomologyMap _ 1 z) 0, map_zero]

end Duality

end TopComb.CodimOne

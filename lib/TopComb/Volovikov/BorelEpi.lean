module

public import TopComb.Volovikov.BorelChains
public import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient.Field

@[expose] public section

/-! # Surjectivity of the equivariant chain projection on coinvariant homology -/

noncomputable section

open AlgebraicTopology CategoryTheory MonoidalCategory TauCeti

namespace TopComb.Volovikov

private theorem epi_homologyMap_of_injective_cohomologyMap {X Y : TopCat.{0}} (f : X ⟶ Y)
    (k : Type) [Field k] (n : ℕ)
    (hi : Function.Injective (TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{0} k)) (k := k)
      (M := 𝟙_ (ModuleCat.{0} k)) f n)) :
    Epi (((singularHomologyFunctor (ModuleCat.{0} k) n).obj (ModuleCat.of k k)).map f) := by
  apply (ModuleCat.epi_iff_surjective _).mpr
  apply LinearMap.dualMap_injective_iff.mp
  let eX := X.singularCohomologyDualEquiv (k := k) n
  let eY := Y.singularCohomologyDualEquiv (k := k) n
  intro a b hab
  apply eY.symm.injective
  apply hi
  apply eX.injective
  rw [LinearMap.dualMap_def] at hab
  change X.singularCohomologyDualEquiv n (TopCat.singularCohomologyMap f n (eY.symm a)) =
    X.singularCohomologyDualEquiv n (TopCat.singularCohomologyMap f n (eY.symm b))
  rw [TopCat.singularCohomologyDualEquiv_singularCohomologyMap,
    TopCat.singularCohomologyDualEquiv_singularCohomologyMap]
  simpa only [← show eY = Y.singularCohomologyDualEquiv n from rfl,
    LinearEquiv.apply_symm_apply] using hab

/-- If Borel pullback is injective in degree `n` over a field, the projection
upstairs defines an augmentation-preserving equivariant chain map that is
epic on degree-`n` homology after passing to coinvariants. -/
theorem exists_augmented_chainMap_epi_of_injective_borelBaseProj
    (k : Type) [Field k] (G Y : Type) [Group G] [TopologicalSpace Y]
    [MulAction G Y] [ContinuousConstSMul G Y] (n : ℕ)
    (hi : Function.Injective (TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{0} k)) (k := k)
      (M := 𝟙_ (ModuleCat.{0} k)) (TopCat.ofHom (borelBaseProj G Y)) n)) :
    let E := TopCat.of (universalGSpace G)
    let D := TopCat.of (universalGSpace G × Y)
    let U := Rep.trivial k G k
    let F := ((Rep.coinvariantsTensor k G).obj U).mapHomologicalComplex (ComplexShape.down ℕ)
    ∃ r : singularChainsRep k D G ⟶ singularChainsRep k E G,
      r ≫ singularChainsRepAugmentation k E G = singularChainsRepAugmentation k D G ∧
      Epi (HomologicalComplex.homologyMap (F.map r) n) := by
  refine ⟨borelProjectionChainMap k G Y, borelProjectionChainMap_comp_augmentation k G Y, ?_⟩
  let H := HomologicalComplex.homologyFunctor (ModuleCat.{0} k) (ComplexShape.down ℕ) n
  let e := H.mapArrow.mapIso (borelProjectionCoinvariantsArrowIso k G Y)
  have h := epi_homologyMap_of_injective_cohomologyMap (TopCat.ofHom (borelBaseProj G Y)) k n hi
  exact ((MorphismProperty.epimorphisms (ModuleCat.{0} k)).arrow_iso_iff e).mpr h

end TopComb.Volovikov

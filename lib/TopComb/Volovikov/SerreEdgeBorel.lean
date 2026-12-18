module

public import TopComb.Volovikov.CharacterIndex
public import TopComb.Volovikov.SerreEdge

@[expose] public section

/-! # The low-degree cohomology edge of the Borel projection -/

noncomputable section

open AlgebraicTopology CategoryTheory Limits MonoidalCategory TauCeti

namespace TopComb.Volovikov

/-- A path-connected `G`-space with vanishing homology over `F` in degrees
`1` through `n` has injective Borel pullback through degree `n + 1`. -/
theorem injective_borelBaseProj_singularCohomologyMap_of_isZero_positiveHomology
    {G X : Type} [Group G] [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X]
    [PathConnectedSpace X] (F : Type) [Field F] {n m : ℕ}
    (hX : ∀ q, q ≠ 0 → q ≤ n → IsZero (((singularHomologyFunctor (ModuleCat.{0} F) q).obj
      (ModuleCat.of F F)).obj (TopCat.of X))) (hm : m ≤ n + 1) :
    Function.Injective (TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{0} F)) (k := F)
      (M := 𝟙_ (ModuleCat.{0} F)) (TopCat.ofHom (borelBaseProj G X)) m) := by
  let p := TopCat.ofHom (borelBaseProj G X)
  have hcov := isQuotientCoveringMap_classifyingSpaceProj G
  have hp : TauCeti.TopCat.serreFibrations p := hcov.mem_serreFibrations_balancedProductProj X
  have h (b : classifyingSpace G) : Nonempty (X ≃ₜ p.fiber b) := by
    obtain ⟨e, rfl⟩ := classifyingSpaceProj_surjective G b
    exact ⟨hcov.balancedProductFiberHomeomorph X e⟩
  apply injective_borelBaseProj_singularCohomologyMap_of_epi F m
  refine epi_singularHomologyMap_of_isZero_fiber hp F (fun b => ?_) (fun b q hq hqn => ?_) hm
  · obtain ⟨e⟩ := h b
    exact e.pathConnectedSpace
  · obtain ⟨e⟩ := h b
    let H := (singularHomologyFunctor (ModuleCat.{0} F) q).obj (ModuleCat.of F F)
    exact (hX q hq hqn).of_iso (H.mapIso (TopCat.isoOfHomeo e.symm))

/-- Vanishing positive mod-`p` homology through degree `n` implies that the
Volovikov index is at least `n + 2`. -/
theorem le_volovikovIndex_of_isZero_positiveHomology {p : ℕ} [Fact p.Prime]
    {G X : Type} [Group G] [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X]
    [PathConnectedSpace X] {n : ℕ}
    (hX : ∀ q, q ≠ 0 → q ≤ n → IsZero (((singularHomologyFunctor (ModuleCat.{0} (ZMod p)) q).obj
      (ModuleCat.of (ZMod p) (ZMod p))).obj (TopCat.of X))) :
    ((n + 2 : ℕ) : ℕ∞) ≤ volovikovIndex p G X :=
  le_volovikovIndex_iff.mpr fun _ hm =>
    injective_borelBaseProj_singularCohomologyMap_of_isZero_positiveHomology (ZMod p) hX (by omega)

end TopComb.Volovikov

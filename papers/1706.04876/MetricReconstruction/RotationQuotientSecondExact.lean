module

public import MetricReconstruction.RotationQuotientSecondDetection
public import MetricReconstruction.RotationQuotientThreeSylowMackey

@[expose] public section

/-!
# Second integral homology of the four- and five-sphere rotation quotients
-/

noncomputable section

open AlgebraicTopology CategoryTheory TopComb TauCeti

namespace MetricReconstruction

open RegularFrame

/-- The four- and five-sphere rotation quotients have second integral homology
isomorphic to the cyclic group of order three. -/
theorem rotationQuotientSecondHomology_cyclicThree (n : ℕ) (hn : n = 4 ∨ n = 5) :
    Nonempty (((singularChains ℤ).obj (TopCat.of (SimplexRotationQuotient n))).homology 2
      ≃ₗ[ℤ] ZMod 3) := by
  apply rotationQuotientSecondHomology_cyclicThree_of_nontrivial_alternatingGroupCohomology n hn
  apply nontrivial_groupCohomology_alternating_six_or_seven
  change Fintype.card (Fin (n + 2)) = 6 ∨ Fintype.card (Fin (n + 2)) = 7
  rw [Fintype.card_fin]
  rcases hn with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

end MetricReconstruction

module

public import TopologicalFLM.GeometricPowers

@[expose] public section
noncomputable section

namespace TopologicalFLM.Postnikov

open TauCeti CategoryTheory Topology ContinuousMap
open scoped Topology.Homotopy

variable {X : Type} [TopologicalSpace X] [T2Space X] [CWType X]

/-- Vanishing above the truncation degree lets the Postnikov map remain connected
through the whole vanishing range. -/
theorem section_connected_of_gap {r d : ℕ}
    (gap : ∀ k, r < k → k ≤ d → ∀ x : X, Subsingleton (π_ k X x)) :
    (sectionMap r X).IsNConnected (d+1) := by
  have h := section_connected r X
  refine ⟨h.exists_joined,?_,?_⟩
  · intro k hk x
    by_cases hr : k ≤ r
    · exact h.injective k (by omega) x
    have := gap k (by omega) (by omega) x
    exact Function.injective_of_subsingleton _
  · intro k _ x
    by_cases hr : k ≤ r
    · exact h.surjective k (by omega) x
    have := section_truncated r X k (by omega) (sectionMap r X x)
    exact Function.surjective_to_subsingleton _

private theorem gap_surj {r d : ℕ} (gap : ∀ k, r < k → k ≤ d → ∀ x : X, Subsingleton (π_ k X x))
    {R : Type} [CommRing R] (M : ModuleCat.{0} R) :
    Function.Surjective (pull (sectionMap r X) M d) := by
  have : IsIso (pull (sectionMap r X) M d) :=
    (section_connected_of_gap gap).isIso_singularCohomologyMap R R M (Nat.lt_succ_self d)
  exact (ModuleCat.epi_iff_surjective _).mp inferInstance

/-- A nonzero degree-`d` class gives the degree-`r` triangulation bound when the
homotopy groups vanish in degrees `r < k ≤ d`. -/
theorem homotopy_gap_bound {V : Type} [Fintype V] (K : AbstractSimplicialComplex V)
    {r d : ℕ} (hd : 0 < d) (e : HomotopyEquiv K.Realization X)
    (gap : ∀ k, r < k → k ≤ d → ∀ x : X, Subsingleton (π_ k X x))
    {M : ModuleCat.{0} ℤ} {x : H X M d} (hx : x ≠ 0) : Estimates r d (Fintype.card V) := by
  let f := sectionMap r X
  obtain ⟨a,ha⟩ := gap_surj gap M x
  apply detection_class K (nodes K hd (pull_ne e hx)) (section_truncated r X) (f.comp e.toFun) M a
  rw [pull_comp,ha]
  exact pull_ne e hx

end TopologicalFLM.Postnikov

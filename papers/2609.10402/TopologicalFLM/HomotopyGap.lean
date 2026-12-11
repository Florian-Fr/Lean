module

public import TopologicalFLM.GeometricPowers
public import TopComb.Homotopy.PostnikovSection

@[expose] public section
noncomputable section

namespace TopologicalFLM.Postnikov
open TopComb TopComb.Postnikov

open TauCeti CategoryTheory Topology ContinuousMap
open scoped Topology.Homotopy

variable {X : Type} [TopologicalSpace X] [T2Space X] [CWType X]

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

module

public import TopComb.Polytope.Cells
public import PaperLib.AlgebraicTopology.Duality.HurewiczWhitehead
public import TauCeti.AlgebraicTopology.Homotopy.Relative.Skeleton
public import TauCeti.Topology.Homotopy.HomotopyGroup.HomotopyEquiv
public import Mathlib.Analysis.Convex.Contractible

@[expose] public section

/-!
# Connectivity of polytope skeleta

`isNConnected_skeleton`: the `(k+1)`-skeleton of a nonempty polytope is `k`-connected. The
polytope is a CW complex whose cells are its faces (`cwComplex`), and it is contractible, being
convex. The inclusion of the `(k+1)`-skeleton of a CW complex is injective on `π_j` for `j ≤ k`
(Hatcher, Corollary 4.12; `TauCeti.injective_homotopyGroupMap_skeletonLT`), so these homotopy
groups of the skeleton vanish.
-/

noncomputable section

open Set

namespace TopComb.Polytope

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {P : Set E}

/-- **The `(k+1)`-skeleton of a nonempty polytope is `k`-connected.** -/
theorem isNConnected_skeleton (hP : Convex.IsPolytope P) (hne : P.Nonempty) (k : ℕ) :
    TopologicalSpace.IsNConnected k (skeleton P (k + 1)) := by
  let _ := cwComplex hP
  have hA := skeletonLT_cwComplex hP (k + 1)
  have hAC := skeleton_subset P (k + 1)
  have : ContractibleSpace P := hP.convex.contractibleSpace hne
  obtain ⟨x, hx⟩ := hne
  obtain ⟨a, -⟩ := TauCeti.exists_joined_skeletonLT hA hAC ⟨x, hx⟩
  refine TopologicalSpace.isNConnected_iff.2 ⟨⟨a⟩, fun j hj b => ?_⟩
  exact (TauCeti.injective_homotopyGroupMap_skeletonLT (N := Fin j) (by simpa using hj)
    hA hAC b).subsingleton

end TopComb.Polytope

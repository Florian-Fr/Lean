module

public import Mathlib.Geometry.Manifold.HasGroupoid
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Noncompact

import Mathlib.Analysis.LocallyConvex.WithSeminorms

/-!
# Top homology of an open proper subset of a connected manifold

If `M` is a connected Hausdorff space modelled on a real normed space of finite dimension `n` and
`U ⊊ M` is open, then `Hₖ(U; N) = 0` for every `k ≥ n` and every coefficient module `N`. This is
Lemma 2.5 of arXiv:2309.16648 (H. Adams, F. Frick, S. Majhi, N. McBride), there for closed
manifolds and `k = n`. The proof is the paper's: no connected component `C` of `U` is compact,
since `C` is open in `M` (manifolds are locally connected), so a compact `C` would be clopen in
the connected `M` and hence all of `M`. Hatcher's Proposition 3.29, in TauCeti as
`TauCeti.isZero_singularHomology_of_forall_not_isCompact_connectedComponent`, then applies to `U`
with its charted structure as an open subset.

## Main results

* `TopComb.not_isCompact_connectedComponent_of_isOpen_ne_univ`: no connected component of an open
  proper subset of a connected, locally connected Hausdorff space is compact.
* `TopComb.isZero_singularHomology_opens_of_ne_univ`: the vanishing of `Hₖ(U; N)` for `k ≥ n`.
-/

@[expose] public section

open AlgebraicTopology CategoryTheory Limits Module TopologicalSpace

universe w

namespace TopComb

/-- In a connected, locally connected Hausdorff space, no connected component of an open proper
subset (as a space) is compact (arXiv:2309.16648, proof of Lemma 2.5). -/
theorem not_isCompact_connectedComponent_of_isOpen_ne_univ {M : Type*} [TopologicalSpace M]
    [T2Space M] [ConnectedSpace M] [LocallyConnectedSpace M] (U : Opens M)
    (hU : (U : Set M) ≠ Set.univ) (x : U) : ¬ IsCompact (connectedComponent x) := by
  intro hC
  set C := connectedComponent x
  have : LocallyConnectedSpace U := U.isOpen.locallyConnectedSpace
  -- The image of `C` in `M` is open (components of a locally connected space are open) and
  -- compact, hence clopen and nonempty, hence all of `M`.
  have hopen : IsOpen ((↑) '' C : Set M) :=
    U.isOpen.isOpenMap_subtype_val _ isOpen_connectedComponent
  have hclosed : IsClosed ((↑) '' C : Set M) := (hC.image continuous_subtype_val).isClosed
  have huniv : ((↑) '' C : Set M) = Set.univ :=
    IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨(x : M), x, mem_connectedComponent, rfl⟩
  refine hU (Set.eq_univ_of_univ_subset ?_)
  rw [← huniv]
  rintro _ ⟨y, -, rfl⟩
  exact y.2

variable {Λ : Type*} [Ring Λ] (N : ModuleCat.{w} Λ) {n : ℕ}
  {M : Type w} [TopologicalSpace M] [T2Space M] [ConnectedSpace M]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]

/-- **Homology of an open proper subset of a connected manifold** (Lemma 2.5 of
arXiv:2309.16648, for every degree `k ≥ n`, every coefficient module, and without compactness):
if `M` is a connected Hausdorff space modelled on a real normed space of dimension `n` and
`U ⊊ M` is open, then `Hₖ(U; N) = 0` for all `k ≥ n`. -/
theorem isZero_singularHomology_opens_of_ne_univ (hn : finrank ℝ E = n) (U : Opens M)
    (hU : (U : Set M) ≠ Set.univ) {k : ℕ} (hk : n ≤ k) :
    IsZero (((singularHomologyFunctor (ModuleCat.{w} Λ) k).obj N).obj (TopCat.of U)) := by
  have : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace E M
  exact TauCeti.isZero_singularHomology_of_forall_not_isCompact_connectedComponent (E := E) N hn
    (not_isCompact_connectedComponent_of_isOpen_ne_univ U hU) hk

end TopComb

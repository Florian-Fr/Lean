module

public import TopComb.Manifold.OpenSubset

/-!
# Lemma 2.5: top homology of an open proper subset of a closed manifold

Lemma 2.5 of arXiv:2309.16648 (H. Adams, F. Frick, S. Majhi, N. McBride): if `M` is a connected
closed `n`-manifold and `M' ⊆ M` is open and proper, then `H_n(M') = 0`. A topological
`n`-manifold is a Hausdorff space with a `ChartedSpace` structure over a real normed space of
dimension `n`; the statement holds for homology with coefficients in any module, and is the
library's `TopComb.isZero_singularHomology_opens_of_ne_univ`, which needs neither compactness of
`M` nor `k = n`.
-/

@[expose] public section

open AlgebraicTopology CategoryTheory Limits Module TopologicalSpace

universe w

namespace HausdorffGH

/-- **Lemma 2.5 of arXiv:2309.16648.** Let `M` be a connected closed `n`-manifold, modelled on a
real normed space `E` of dimension `n`. If `M' ⊆ M` is open and proper, then `H_n(M'; N) = 0`
for every coefficient module `N`. -/
theorem lemma_2_5 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {M : Type w} [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [CompactSpace M]
    [ConnectedSpace M] {n : ℕ} (hn : finrank ℝ E = n) (M' : Opens M)
    (hM' : (M' : Set M) ≠ Set.univ) {Λ : Type*} [Ring Λ] (N : ModuleCat.{w} Λ) :
    IsZero (((singularHomologyFunctor (ModuleCat.{w} Λ) n).obj N).obj (TopCat.of M')) :=
  TopComb.isZero_singularHomology_opens_of_ne_univ N hn M' hM' le_rfl

end HausdorffGH

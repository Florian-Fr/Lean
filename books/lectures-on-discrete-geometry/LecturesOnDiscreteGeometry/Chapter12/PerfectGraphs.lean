module

public import TopComb.PerfectGraphs.WeakPerfectGraphTheorem
import Mathlib.Tactic.TFAE

/-!
# Chapter 12: Perfect graphs

J. Matoušek, *Lectures on Discrete Geometry*, Section 12.1, pp. 290–293.

Graphs have a finite set `V` of vertices. `IsPerfectGraph G` means that each induced subgraph of `G`
has the same chromatic number and clique number, `cliquePolytope G` is the polytope `P(G)` of
12.1.1, and `setVec I` is the characteristic vector of a set `I`. The weighted clique number and the
weighted chromatic number are `weightedCliqueNum G w` and `weightedChromaticNumber G w`. -/

public section

open Finset TopComb
open TopComb.MatroidGeometry (setVec)

namespace LecturesOnDiscreteGeometry

variable {V : Type*} [Finite V]

/-- **Perfect graphs** (p. 290). A graph `G` is perfect if `χ(G') = ω(G')` for every induced
subgraph `G'`. Induced subgraphs of perfect graphs are perfect, and perfectness is invariant under
isomorphisms. -/
theorem page_290_perfect_graph (G : SimpleGraph V) :
    (IsPerfectGraph G ↔
      ∀ s : Set V, (G.induce s).chromaticNumber = (G.induce s).cliqueNum) ∧
    (IsPerfectGraph G → ∀ s : Set V, IsPerfectGraph (G.induce s)) ∧
    ∀ (W : Type*) (H : SimpleGraph W), Nonempty (G ≃g H) → (IsPerfectGraph G ↔ IsPerfectGraph H) :=
  ⟨Iff.rfl, fun h => h.induce, fun _ _ ⟨e⟩ => isPerfectGraph_congr e⟩

/-- **Large chromatic number** (p. 290): there are graphs with clique number `2` and
arbitrarily large chromatic number. -/
theorem page_290_large_chromatic_number (n : ℕ) : ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
    G.cliqueNum = 2 ∧ n < G.chromaticNumber :=
  exists_cliqueNum_eq_two_lt_chromaticNumber n

/-- **Odd cycles** (p. 291): for `k ≥ 2` the cycle with `2k + 1` vertices has clique number `2` and
chromatic number `3`. So it is not perfect, and its complement is not perfect. -/
theorem page_291_odd_cycles {k : ℕ} (hk : 2 ≤ k) :
    (SimpleGraph.cycleGraph (2 * k + 1)).cliqueNum = 2 ∧
      (SimpleGraph.cycleGraph (2 * k + 1)).chromaticNumber = 3 ∧
      ¬ IsPerfectGraph (SimpleGraph.cycleGraph (2 * k + 1)) ∧
      ¬ IsPerfectGraph (SimpleGraph.cycleGraph (2 * k + 1))ᶜ :=
  ⟨cliqueNum_cycleGraph (by lia),
    SimpleGraph.chromaticNumber_cycleGraph_of_odd _ (by lia) ⟨k, rfl⟩,
    not_isPerfectGraph_cycleGraph hk, not_isPerfectGraph_compl_cycleGraph hk⟩

/-- **Odd cycles in perfect graphs** (p. 291), one direction of the strong perfect graph theorem:
if `G` is perfect, then neither `G` nor its complement has an induced subgraph that is an odd cycle
with five or more vertices. -/
theorem page_291_odd_cycles_induced {G : SimpleGraph V} (hG : IsPerfectGraph G) {k : ℕ}
    (hk : 2 ≤ k) : ¬ (SimpleGraph.cycleGraph (2 * k + 1)).IsIndContained G ∧
      ¬ (SimpleGraph.cycleGraph (2 * k + 1)).IsIndContained Gᶜ :=
  hG.not_isIndContained_cycleGraph hk

/-- **The weak perfect graph conjecture** (p. 291), a theorem of L. Lovász: a graph is perfect if
and only if its complement is perfect. -/
theorem page_291_weak_perfect_graph (G : SimpleGraph V) :
    IsPerfectGraph G ↔ IsPerfectGraph Gᶜ :=
  isPerfectGraph_compl_iff.symm

/-- **12.1.1 Definition** (p. 291). The polytope `P(G)` consists of the points `x` of `ℝ^V` with
`x_v ≥ 0` for all vertices `v` and `x(K) ≤ 1` for all cliques `K`, where `x(K)` is the sum of the
coordinates `x_v` with `v ∈ K`. It is a convex polytope. -/
theorem definition_12_1_1 (G : SimpleGraph V) :
    cliquePolytope G =
      {x | (∀ v, 0 ≤ x v) ∧ ∀ K : Finset V, G.IsClique K → ∑ v ∈ K, x v ≤ 1} ∧
    Convex.IsPolytope (cliquePolytope G) :=
  ⟨rfl, isPolytope_cliquePolytope G⟩

omit [Finite V] in
/-- **Observations on `P(G)`** (p. 291). The polytope `P(G)` lies in the cube `[0, 1]^V`. It
contains the characteristic vectors of the independent sets, and each integral vector of `P(G)` is
the characteristic vector of an independent set. -/
theorem page_291_observations (G : SimpleGraph V) :
    cliquePolytope G ⊆ Set.Icc 0 1 ∧
    (∀ I : Set V, G.IsIndepSet I → setVec I ∈ cliquePolytope G) ∧
    ∀ x ∈ cliquePolytope G, (∀ v, ∃ z : ℤ, x v = z) → ∃ I : Set V, G.IsIndepSet I ∧ x = setVec I :=
  ⟨cliquePolytope_subset_Icc G, fun _ => setVec_mem_cliquePolytope_iff.2,
    fun _ hx hz => isIntegral_mem_cliquePolytope_iff.1 ⟨hx, hz⟩⟩

/-- **Weights** (pp. 291–292). For weights `w` of the vertices with values in the natural numbers,
`ω(G, w)` is the largest weight of a clique, and `χ(G, w)` is the smallest number of independent
sets that cover every vertex `v` exactly `w v` times. Always `ω(G, w) ≤ χ(G, w)`. For the
characteristic function of a set `s` these are the clique number and the chromatic number of the
subgraph induced on `s`. -/
theorem page_292_weights (G : SimpleGraph V) (w : V → ℕ) :
    IsGreatest {n | ∃ K : Finset V, G.IsClique K ∧ ∑ v ∈ K, w v = n} (weightedCliqueNum G w) ∧
    IsLeast {N | ∃ I : Fin N → Set V, (∀ i, G.IsIndepSet (I i)) ∧ ∀ v, {i | v ∈ I i}.ncard = w v}
      (weightedChromaticNumber G w) ∧
    weightedCliqueNum G w ≤ weightedChromaticNumber G w ∧
    ∀ s : Set V, weightedCliqueNum G (s.indicator 1) = (G.induce s).cliqueNum ∧
      weightedChromaticNumber G (s.indicator 1) = (G.induce s).chromaticNumber := by
  refine ⟨⟨exists_sum_eq_weightedCliqueNum G w, ?_⟩,
    ⟨weightedChromaticNumber_le_iff.1 le_rfl, fun N hN => weightedChromaticNumber_le_iff.2 hN⟩,
    weightedCliqueNum_le_weightedChromaticNumber G w,
    fun s => ⟨weightedCliqueNum_indicator G s, weightedChromaticNumber_indicator G s⟩⟩
  rintro _ ⟨K, hK, rfl⟩
  exact sum_le_weightedCliqueNum hK w

/-- **12.1.2 Theorem** (p. 292). The following conditions are equivalent for a graph `G`:
(i) `G` is perfect;
(ii) `ω(G, w) = χ(G, w)` for all weights `w` of the vertices with values in the natural numbers;
(iii) all vertices of the polytope `P(G)` are integral;
(iv) the complement of `G` is perfect. -/
theorem theorem_12_1_2 (G : SimpleGraph V) : List.TFAE [
    IsPerfectGraph G,
    ∀ w : V → ℕ, weightedCliqueNum G w = weightedChromaticNumber G w,
    ∀ x ∈ (cliquePolytope G).extremePoints ℝ, ∀ v, ∃ z : ℤ, x v = z,
    IsPerfectGraph Gᶜ] := by
  have h := isPerfectGraph_tfae G
  tfae_have 1 ↔ 2 := h.out 1 2
  tfae_have 1 ↔ 3 := h.out 1 3
  tfae_have 1 ↔ 4 := h.out 1 5
  tfae_finish

/-- **The vertices of `P(G)`** (p. 292): the characteristic vectors of the independent sets are
vertices of `P(G)`, and there are no other vertices if and only if `G` is perfect. -/
theorem page_292_vertices (G : SimpleGraph V) :
    setVec '' {I | G.IsIndepSet I} ⊆ (cliquePolytope G).extremePoints ℝ ∧
    ((cliquePolytope G).extremePoints ℝ = setVec '' {I | G.IsIndepSet I} ↔ IsPerfectGraph G) := by
  have hsub : setVec '' {I | G.IsIndepSet I} ⊆ (cliquePolytope G).extremePoints ℝ := by
    rintro _ ⟨I, hI, rfl⟩
    exact setVec_mem_extremePoints_cliquePolytope hI
  have hiff : IsPerfectGraph G ↔ ∀ x ∈ (cliquePolytope G).extremePoints ℝ, ∀ v, ∃ z : ℤ, x v = z :=
    (isPerfectGraph_tfae G).out 1 3
  refine ⟨hsub, fun h => hiff.2 fun x hx => ?_,
    fun h => Set.Subset.antisymm (fun x hx => ?_) hsub⟩
  · rw [h] at hx
    obtain ⟨I, hI, rfl⟩ := hx
    exact (isIntegral_mem_cliquePolytope_iff.2 ⟨I, hI, rfl⟩).2
  · obtain ⟨I, hI, rfl⟩ := isIntegral_mem_cliquePolytope_iff.1
      ⟨hx.1, hiff.1 h x hx⟩
    exact ⟨I, hI, rfl⟩

/-- **A clique that meets all largest independent sets** (p. 293), the main step from (iii) to (iv)
in 12.1.2: if all vertices of `P(G)` are integral and `G` has a vertex, then there is a clique that
intersects every independent set of the size `α(G)`. -/
theorem page_293_clique [Nonempty V] {G : SimpleGraph V}
    (h : ∀ x ∈ (cliquePolytope G).extremePoints ℝ, ∀ v, ∃ z : ℤ, x v = z) :
    ∃ K : Finset V, G.IsClique K ∧
      ∀ I : Finset V, G.IsIndepSet I → #I = G.indepNum → ∃ v ∈ K, v ∈ I :=
  exists_isClique_forall_isIndepSet (independentSetPolytope_eq_cliquePolytope_iff.2 h)

/-- **`STAB(G)` and `QSTAB(G)`** (p. 293): the polytope `P(G)` is the convex hull of the
characteristic vectors of the independent sets of `G` if and only if `G` is perfect. -/
theorem page_293_independent_set_polytope (G : SimpleGraph V) :
    convexHull ℝ (setVec '' {I | G.IsIndepSet I}) = cliquePolytope G ↔ IsPerfectGraph G :=
  (isPerfectGraph_tfae G).out 4 1

end LecturesOnDiscreteGeometry

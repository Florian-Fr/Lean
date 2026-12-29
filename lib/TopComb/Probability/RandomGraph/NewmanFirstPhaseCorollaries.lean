module

public import TopComb.Probability.RandomGraph.NewmanFirstPhaseAssembly

@[expose] public section

/-! # Actual collapse, integral homology and Poisson rank consequences -/

noncomputable section

open MeasureTheory ProbabilityTheory SimpleGraph Filter Topology
open scoped Classical NNReal

namespace TopComb.RandomGraph

/-- The high-collapse conclusion implies ordinary simplicial collapse with
vertex-disjoint crosspolytope boundaries, all original maximal copies
surviving, with high probability. -/
theorem whp_collapse_to_disjoint_crosspolytope_of_almost {a : ℝ} {d : ℕ}
    (ha : 0≤a) (hd : 2≤d)
    (h : WHP (criticalEdgeProb a d) (fun _ G => AlmostHighCollapsible d (allCliqueFaces G))) :
    WHP (criticalEdgeProb a d) (fun n G =>
      ∃ L : PreAbstractSimplicialComplex (Fin n),
        PreAbstractSimplicialComplex.CollapsesTo G.cliqueComplex.toPreAbstractSimplicialComplex L ∧
        VertexDisjointCrosspolytopeTopFamily d L.faces ∧
        (∀ f : CrossVertex d ↪ Fin n, CrossCopy G f → ∀ c, crosspolytopeFacet f c ∈ L)) := by
  apply (h.and (whp_cross_copies_clean_critical ha (by omega))).mono
  intro n G h
  exact graph_collapses_to_disjoint_crosspolytope_of_clean (by omega) G h.1 h.2.1 h.2.2.2

/-- Actual top integral singular homology rank. -/
def flagTopIntegralRank (d : ℕ) {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  Module.finrank ℤ (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) d).obj
    (ModuleCat.of ℤ ℤ)).obj (TopCat.of G.cliqueComplex.Realization))

/-- At the critical scale the top integral singular homology rank has the
Poisson point-mass limit whenever first-phase almost collapse holds WHP.
The limit parameter is the exact unlabelled cross-copy mean. -/
theorem tendsto_flagTopIntegralRank_poisson_of_almost {a : ℝ} {d : ℕ}
    (ha : 0≤a) (hd : 2≤d)
    (h : WHP (criticalEdgeProb a d) (fun _ G => AlmostHighCollapsible d (allCliqueFaces G)))
    (k : ℕ) :
    Tendsto (fun n : ℕ => (G(Fin n,criticalEdgeProb a d n)).real {G | flagTopIntegralRank d G=k})
      atTop (𝓝 ((poissonMeasure (⟨crossPoissonMean a d,crossPoissonMean_nonneg ha d⟩ : ℝ≥0)).real {k})) := by
  let p := criticalEdgeProb a d
  let f := fun n : ℕ => (G(Fin n,p n)).real {G | flagTopIntegralRank d G=k}
  let g := fun n : ℕ => (G(Fin n,p n)).real {G | crossCount d G=k}
  let e := fun n : ℕ => (G(Fin n,p n)).real {G | flagTopIntegralRank d G≠crossCount d G}
  have he : Tendsto e atTop (𝓝 0) := by
    have hh := (whp_singularHomology_rank_of_whp_almostHighCollapsible ha hd h).mono
      (Q := fun _ G => flagTopIntegralRank d G=crossCount d G) (fun _ _ h => h.2)
    exact whp_iff_tendsto_zero.1 hh
  have hg := tendsto_crossCount_poissonMeasure_mass ha (by omega : 0<d) k
  have h1 n : f n ≤ g n+e n := by
    let μ := G(Fin n,p n)
    have hsub : {G : SimpleGraph (Fin n) | flagTopIntegralRank d G=k} ⊆
        {G | crossCount d G=k} ∪ {G | flagTopIntegralRank d G≠crossCount d G} := by
      intro G hG
      by_cases he : flagTopIntegralRank d G=crossCount d G
      · exact Or.inl (show crossCount d G=k from he.symm.trans hG)
      · exact Or.inr he
    exact (measureReal_mono (μ := μ) hsub (measure_ne_top _ _)).trans (measureReal_union_le _ _)
  have h2 n : g n ≤ f n+e n := by
    let μ := G(Fin n,p n)
    have hsub : {G : SimpleGraph (Fin n) | crossCount d G=k} ⊆
        {G | flagTopIntegralRank d G=k} ∪ {G | flagTopIntegralRank d G≠crossCount d G} := by
      intro G hG
      by_cases he : flagTopIntegralRank d G=crossCount d G
      · exact Or.inl (show flagTopIntegralRank d G=k from he.trans hG)
      · exact Or.inr he
    exact (measureReal_mono (μ := μ) hsub (measure_ne_top _ _)).trans (measureReal_union_le _ _)
  have hLo := hg.sub he
  have hHi := hg.add he
  simp only [sub_zero,add_zero] at hLo hHi
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hLo hHi (fun n => by linarith [h2 n]) h1

end TopComb.RandomGraph

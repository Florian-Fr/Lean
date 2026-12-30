module

public import TopComb.Probability.RandomGraph.NewmanOctahedraFree
public import TopComb.Probability.RandomGraph.NewmanFirstPhase

/-!
# Free fundamental groups of random flag complexes

For `0 < a < γ_2` and `p = (a/n)^(1/2)`, with high probability the fundamental group of the flag
complex of `G(n, p)` is free, for every choice of the base point
(`whp_newman_first_phase_isFreeGroup_fundamentalGroup`). In this range the flag complex collapses
to a complex whose triangles are the facets of vertex-disjoint boundaries of octahedra, and
`TrianglesInOctahedra.isFreeGroup_edgePathGroup` applies to it.
-/

@[expose] public section
noncomputable section

open Set Finset SimpleGraph
open scoped Classical

namespace TopComb.RandomGraph

/-- Let the flag complex of a finite graph have an almost `2`-collapse, and let the octahedra in
the graph be induced and pairwise vertex-disjoint. Then the fundamental group of the flag complex
is free at every base point. -/
theorem graph_isFreeGroup_fundamentalGroup {V : Type} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) (h : AlmostHighCollapsible 2 (allCliqueFaces G))
    (hclean : ∀ f g : CrossVertex 2 ↪ V, CrossCopy G f → CrossCopy G g →
      crossEdges f ≠ crossEdges g → Disjoint (crossSupport f) (crossSupport g))
    (hind : ∀ f : CrossVertex 2 ↪ V, CrossCopy G f →
      ∀ e ∈ pairsIn (crossSupport f), e ∈ G.edgeSet → e ∈ crossEdges f)
    (x : G.cliqueComplex.Realization) :
    IsFreeGroup (FundamentalGroup G.cliqueComplex.Realization x) := by
  obtain ⟨T, hT, B, hB, hfaces⟩ :=
    graph_almostVertexDisjointHighCollapsible_of_clean (by omega) G h hclean
  let L := highCollapseTerminalAbstract le_rfl hT
  have hCollapse : PreAbstractSimplicialComplex.CollapsesTo
      G.cliqueComplex.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex := by
    rw [← toNonemptyComplex_allCliqueFaces]
    exact hT.toNonemptyComplex (by omega) (allCliqueFaces_downward G)
  obtain ⟨e⟩ := homotopyEquiv_of_abstract_collapses hCollapse
  have hTB (f : B) (c : Fin (2 + 1) → Bool) : crosspolytopeFacet f.1 c ∈ T :=
    (hfaces _ (by rw [crosspolytopeFacet_card]; omega)).2 ⟨f.1, f.2, c, rfl⟩
  have H : TrianglesInOctahedra L (fun f : B => f.1) := by
    refine ⟨fun f g hne => hB f.2 g.2 fun he => hne (Subtype.ext he), ?_, ?_, ?_⟩
    · intro s hs hcard
      obtain ⟨f, hf, c, rfl⟩ := (hfaces s hcard).1 hs.1
      exact ⟨⟨f, hf⟩, crossFacet_subset_range f c⟩
    · exact fun f c => ⟨hTB f c, Finset.card_pos.1 (by rw [crosspolytopeFacet_card]; omega)⟩
    · intro f y z hyz
      by_contra hn
      rw [not_or, not_not] at hn
      have hfG : CrossCopy G f.1 := crossCopy_of_all_facets f.1 fun c => hT.subset (hTB f c)
      obtain ⟨σ, hσ, hy, hz⟩ := (AbstractSimplicialComplex.isEdge_iff L).1 hyz
      have hσG : G.IsClique (σ : Set V) := hT.subset hσ.1
      have hadj : G.Adj (f.1 y) (f.1 z) := hσG hy hz fun he => hn.1 (f.1.injective he)
      have hE := hind f.1 hfG s(f.1 y, f.1 z) (mk_mem_pairsIn.2
        ⟨by simp [crossSupport], by simp [crossSupport], fun he => hn.1 (f.1.injective he)⟩)
        ((mem_edgeSet G).2 hadj)
      obtain ⟨u, v, huv, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := (mem_crossEdges_iff f.1 _ _).1 hE
      · rw [f.1.injective h1, f.1.injective h2] at huv
        exact huv hn.2
      · rw [f.1.injective h1, f.1.injective h2] at huv
        exact huv hn.2.symm
  exact isFreeGroup_fundamentalGroup_of_homotopyEquiv e.symm
    (isFreeGroup_fundamentalGroup_realization L fun v => H.isFreeGroup_edgePathGroup v) x

/-- **Fundamental groups in the subcritical phase.** For `0 < a < γ_2` and `p = (a/n)^(1/2)`,
with high probability the fundamental group of the flag complex of `G(n, p)` is free, for every
choice of the base point. -/
theorem whp_newman_first_phase_isFreeGroup_fundamentalGroup {a : ℝ}
    (ha : 0 < a) (hsub : a < peelingThreshold 2) :
    WHP (criticalEdgeProb a 2) (fun _ G => ∀ x : G.cliqueComplex.Realization,
      IsFreeGroup (FundamentalGroup G.cliqueComplex.Realization x)) := by
  apply ((whp_newman_first_phase le_rfl ha hsub).and
    (whp_cross_copies_clean_critical ha.le (by omega))).mono
  intro n G h
  exact graph_isFreeGroup_fundamentalGroup G h.1 h.2.1 h.2.2.1

end TopComb.RandomGraph

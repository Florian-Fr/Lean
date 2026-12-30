module

public import TopComb.Probability.RandomGraph.NewmanCrossCycles
public import TopComb.Probability.RandomGraph.NewmanFirstPhase

/-!
# The homology of random flag complexes in the subcritical phase

Let `d ≥ 2`, `0 < a < γ_d` and `p = (a/n)^(1/d)`, and let `X` be the flag complex of `G(n, p)`.
`whp_newman_first_phase_homology` says that with high probability, for every commutative ring `R`,

* `H_i(X; R) = 0` for all `i > d`, and
* `H_d(X; R)` is a free `R`-module, and the classes of the fundamental cycles of the copies of the
  boundary of the `(d+1)`-dimensional cross-polytope in `X` are a basis.

This contains integral homology and homology over every field. Copies are identified by their edge
sets, as in `crossCopies`, whose cardinality is `crossCount`. A copy has a fundamental cycle for
each labelling of its vertices by `(i, ±)`, and two of them differ by a sign; the statement holds
for every choice of labellings. The homology is singular homology of the geometric realization,
and the classes are taken with the isomorphism `simplicialSingularEquiv` from simplicial homology.

`graph_homology_of_almostHighCollapsible` is the deterministic statement for a finite graph.
-/

@[expose] public section
noncomputable section

open Set Finset Function SimpleGraph TopComb.SetChain
open scoped Classical

namespace TopComb.RandomGraph

/-- Simplicial homology of a complex is singular homology of its realization, in positive
degrees. -/
def simplicialSingularEquiv {α : Type} [LinearOrder α] (K : AbstractSimplicialComplex α)
    (R : Type) [CommRing R] : ∀ (d : ℕ), 0 < d → (RedHom R (cxFaces K) d ≃ₗ[R]
      ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} R) d).obj
        (ModuleCat.of R R)).obj (TopCat.of K.Realization))
  | 0, h => absurd h (lt_irrefl 0)
  | m + 1, _ => redHomSingularLinearEquiv K R m

variable {V : Type}

/-- Singular homology of the flag complex of a graph. -/
abbrev FlagHomology (R : Type) [CommRing R] (d : ℕ) (G : SimpleGraph V) : Type :=
  ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} R) d).obj
    (ModuleCat.of R R)).obj (TopCat.of G.cliqueComplex.Realization)

/-- The facets of a copy of the boundary of a cross-polytope are faces of the flag complex. -/
theorem crosspolytopeFacet_mem_cxFaces [DecidableEq V] {d : ℕ} {G : SimpleGraph V}
    {f : CrossVertex d ↪ V} (hf : CrossCopy G f) (c : Fin (d + 1) → Bool) :
    crosspolytopeFacet f c ∈ cxFaces G.cliqueComplex := by
  refine Or.inr (G.mem_cliqueComplex_iff.2 ⟨?_, crossCopy_facet_isClique hf c⟩)
  exact Finset.card_pos.1 (by rw [crosspolytopeFacet_card]; omega)

variable [LinearOrder V]

/-- The class in singular homology of the fundamental cycle of a copy `f` of the boundary of the
cross-polytope in the flag complex of `G`. -/
def crossClass (R : Type) [CommRing R] {d : ℕ} (hd : 0 < d) (G : SimpleGraph V)
    (f : CrossVertex d ↪ V) (hf : CrossCopy G f) : FlagHomology R d G :=
  simplicialSingularEquiv G.cliqueComplex R d hd (homClass R _ d
    ⟨crossCycle R f, crossCycle_mem_cycles R f (crosspolytopeFacet_mem_cxFaces hf)⟩)

omit [LinearOrder V] in
/-- Whether an embedding is a copy depends only on the set of its edges. -/
theorem crossCopy_of_mem_crossCopies [Fintype V] {d : ℕ} {G : SimpleGraph V}
    {f : CrossVertex d ↪ V} (hf : crossEdges f ∈ crossCopies d G) : CrossCopy G f := by
  obtain ⟨g, hg, he⟩ := Finset.mem_image.1 hf
  intro e h
  exact (Finset.mem_filter.1 hg).2 e (he ▸ h)

omit [LinearOrder V] in
theorem crossEdges_mem_crossCopies [Fintype V] {d : ℕ} {G : SimpleGraph V}
    {f : CrossVertex d ↪ V} (hf : CrossCopy G f) : crossEdges f ∈ crossCopies d G :=
  Finset.mem_image.2 ⟨f, Finset.mem_filter.2 ⟨Finset.mem_univ _, hf⟩, rfl⟩

omit [LinearOrder V] in
/-- Every copy, as a set of edges, has a labelling of its vertices. -/
theorem exists_crossEdges_eq [Fintype V] {d : ℕ} {G : SimpleGraph V} (E : crossCopies d G) :
    ∃ f : CrossVertex d ↪ V, crossEdges f = E.1 := by
  obtain ⟨f, _, hf⟩ := Finset.mem_image.1 E.2
  exact ⟨f, hf⟩

variable [Fintype V]

/-- **Homology of a flag complex with an almost collapse.** Let the flag complex `X` of a finite
graph collapse to a complex of dimension `d` whose `d`-faces are covered by boundaries of
cross-polytopes, and let the copies of these boundaries in the graph be pairwise vertex-disjoint
with maximal facets. Then the homology of `X` vanishes in degrees greater than `d`, and the
fundamental cycles of the copies form a basis in degree `d`, over every commutative ring. -/
theorem graph_homology_of_almostHighCollapsible {d : ℕ} (hd : 0 < d) (G : SimpleGraph V)
    (h : AlmostHighCollapsible d (allCliqueFaces G))
    (hclean : ∀ f g : CrossVertex d ↪ V, CrossCopy G f → CrossCopy G g →
      crossEdges f ≠ crossEdges g → Disjoint (crossSupport f) (crossSupport g))
    (hmax : ∀ f : CrossVertex d ↪ V, CrossCopy G f → ∀ c w,
      w ∉ crosspolytopeFacet f c → ¬ ∀ u ∈ crosspolytopeFacet f c, G.Adj w u)
    (R : Type) [CommRing R] :
    (∀ i, d < i → Subsingleton (FlagHomology R i G)) ∧
    ∀ (rep : crossCopies d G → (CrossVertex d ↪ V)) (hrep : ∀ E, crossEdges (rep E) = E.1),
      ∃ b : Module.Basis (crossCopies d G) R (FlagHomology R d G), ∀ E, b E =
        crossClass R hd G (rep E) (crossCopy_of_mem_crossCopies ((hrep E).symm ▸ E.2)) := by
  obtain ⟨L, hL, ⟨B, _, hB⟩, hsurv⟩ :=
    graph_collapses_to_disjoint_crosspolytope_of_clean hd G h hclean hmax
  have hsame : SameHomology R (cxFaces G.cliqueComplex) (augFaces L) :=
    sameHomology_of_collapsesTo hL
  have hcard : ∀ s ∈ L, s.card ≤ d + 1 := by
    intro s hs
    by_contra hn
    obtain ⟨f, _, c, rfl⟩ := (hB s (by omega)).1 hs
    rw [crosspolytopeFacet_card] at hn
    omega
  refine ⟨fun i hi => ?_, fun rep hrep => ?_⟩
  · have : Subsingleton (RedHom R (cxFaces G.cliqueComplex) i) := by
      refine subsingleton_of_forall_eq 0 fun x => ?_
      obtain ⟨z, rfl⟩ := homClass_surjective i x
      exact homClass_eq_zero_iff.2 (mem_boundaries_of_collapsesTo hL hcard hi z.2)
    exact (simplicialSingularEquiv G.cliqueComplex R i (by omega)).symm.injective.subsingleton
  · have hcopy (E : crossCopies d G) : CrossCopy G (rep E) :=
      crossCopy_of_mem_crossCopies ((hrep E).symm ▸ E.2)
    have hdis : Pairwise fun E F => Disjoint (Set.range (rep E)) (Set.range (rep F)) := by
      intro E F hne
      rw [← coe_crossSupport, ← coe_crossSupport, Finset.disjoint_coe]
      refine hclean _ _ (hcopy E) (hcopy F) ?_
      rw [hrep, hrep]
      exact fun he => hne (Subtype.ext he)
    have hT : ∀ s ∈ augFaces L, d < s.card →
        ∃ E c, s = crosspolytopeFacet (rep E) c := by
      rintro s (rfl | hs) hsd
      · simp at hsd
      obtain ⟨f, hf, c, rfl⟩ := (hB s hsd).1 hs
      have hfG : CrossCopy G f := crossCopy_of_all_facets f fun b =>
        (G.mem_cliqueComplex_iff.1 (hL.le ((hB _ (by
          rw [crosspolytopeFacet_card]; omega)).2 ⟨f, hf, b, rfl⟩))).2
      let E : crossCopies d G := ⟨crossEdges f, crossEdges_mem_crossCopies hfG⟩
      obtain ⟨b, hb⟩ := crossFacet_exists_eq_of_crossEdges_eq hd f (rep E) (hrep E).symm c
      exact ⟨E, b, hb⟩
    obtain ⟨b, hb⟩ := exists_basis_crossCycle hd hsame hdis hT
      fun E c => Or.inr (hsurv _ (hcopy E) c)
    refine ⟨b.map (simplicialSingularEquiv G.cliqueComplex R d hd), fun E => ?_⟩
    rw [Module.Basis.map_apply, hb]
    rfl

/-- **Homology in the subcritical phase.** For `d ≥ 2`, `0 < a < γ_d` and `p = (a/n)^(1/d)`, with
high probability the flag complex `X` of `G(n, p)` satisfies, over every commutative ring `R`:
`H_i(X; R) = 0` for all `i > d`, and `H_d(X; R)` is free with the classes of the fundamental
cycles of the copies of the boundary of the `(d+1)`-dimensional cross-polytope as a basis. -/
theorem whp_newman_first_phase_homology {d : ℕ} {a : ℝ}
    (hd : 2 ≤ d) (ha : 0 < a) (hsub : a < peelingThreshold d) :
    WHP (criticalEdgeProb a d) (fun n G => ∀ (R : Type) [CommRing R],
      (∀ i, d < i → Subsingleton (FlagHomology R i G)) ∧
      ∀ (rep : crossCopies d G → (CrossVertex d ↪ Fin n))
        (hrep : ∀ E, crossEdges (rep E) = E.1),
        ∃ b : Module.Basis (crossCopies d G) R (FlagHomology R d G), ∀ E, b E =
          crossClass R (by omega) G (rep E)
            (crossCopy_of_mem_crossCopies ((hrep E).symm ▸ E.2))) := by
  apply ((whp_newman_first_phase hd ha hsub).and
    (whp_cross_copies_clean_critical ha.le (by omega))).mono
  intro n G h R _
  exact graph_homology_of_almostHighCollapsible (by omega) G h.1 h.2.1 h.2.2.2 R

end TopComb.RandomGraph

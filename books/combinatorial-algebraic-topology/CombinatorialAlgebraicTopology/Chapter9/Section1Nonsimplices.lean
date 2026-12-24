module

public import CombinatorialAlgebraicTopology.Chapter9.Section1Graphs
public import CombinatorialAlgebraicTopology.Chapter9.Section1Metric
public import TopComb.Examples.MinimalNonsimplices

/-!
# Chapter 9, Section 1: presentation by minimal nonsimplices

D. N. Kozlov, *Combinatorial Algebraic Topology*, Subsection 9.1.7, pp. 136–138. A minimal
nonsimplex of a complex `K` is a nonempty finite set of points that is not a simplex and all of
whose proper nonempty subsets are simplices, `K.IsMinimalNonFace S`. The minimal nonsimplices of the
complex of a matroid are the circuits; see `definition_9_15_minimalNonsimplices`.
-/

@[expose] public section

open PreAbstractSimplicialComplex AbstractSimplicialComplex TauCeti.AbstractSimplicialComplex
open TopComb

namespace CombinatorialAlgebraicTopology

/-- **Minimal nonsimplices** (Subsection 9.1.7, p. 136): a nonempty finite set is one if it is not a
simplex and all its proper nonempty subsets are simplices. A nonempty finite set is a simplex if and
only if it contains no minimal nonsimplex. -/
theorem minimalNonsimplex_presentation {V : Type*} (K : PreAbstractSimplicialComplex V) :
    (∀ S : Finset V, K.IsMinimalNonFace S ↔
      S.Nonempty ∧ S ∉ K ∧ ∀ T ⊂ S, T.Nonempty → T ∈ K) ∧
    ∀ S : Finset V, S ∈ K ↔ S.Nonempty ∧ ∀ F, K.IsMinimalNonFace F → ¬ F ⊆ S := by
  refine ⟨fun S => ?_, fun S => ?_⟩
  · rw [PreAbstractSimplicialComplex.isMinimalNonFace_iff]
    exact and_congr_right' (and_congr_right' ⟨fun h T hT hne => h hne hT, fun h T hne hT =>
      h T hT hne⟩)
  · conv_lhs => rw [← avoidingComplex_isMinimalNonFace K]
    exact mem_avoidingComplex

/-- **The dual presentation** (Subsection 9.1.7, p. 136): complexes on the set of points `V`
correspond to the families of nonempty finite sets none of which contains another one; a complex
corresponds to the family of its minimal nonsimplices. -/
theorem minimalNonsimplex_equiv (V : Type*) :
    ∃ e : PreAbstractSimplicialComplex V ≃ {𝓕 : Set (Finset V) //
        (∀ F ∈ 𝓕, F.Nonempty) ∧ ∀ F ∈ 𝓕, ∀ F' ∈ 𝓕, F ⊆ F' → F = F'},
      ∀ K S, S ∈ (e K).1 ↔ K.IsMinimalNonFace S :=
  ⟨complexEquivNonsimplices, fun _ _ => mem_complexEquivNonsimplices⟩

/-- **Flag complexes** (Subsection 9.1.7, p. 136): a complex is a flag complex if and only if all
its minimal nonsimplices have two elements, and the minimal nonsimplices of `Cl(G)` are the pairs of
different vertices that are not connected by an edge. -/
theorem minimalNonsimplex_flag {V : Type*} [DecidableEq V] :
    (∀ K : AbstractSimplicialComplex V, K.IsFlag ↔
      ∀ ⦃S : Finset V⦄, K.IsMinimalNonFace S → S.card = 2) ∧
    ∀ (G : SimpleGraph V) (S : Finset V), G.cliqueComplex.IsMinimalNonFace S ↔
      ∃ u v, u ≠ v ∧ ¬ G.Adj u v ∧ S = {u, v} :=
  ⟨fun _ => isFlag_iff_card_eq_two_of_isMinimalNonFace,
    fun _ _ => isMinimalNonFace_cliqueComplex_iff⟩

/-- **Order complexes** (Subsection 9.1.7, p. 136): the minimal nonsimplices of `Δ(P)` are the pairs
of noncomparable elements. -/
theorem minimalNonsimplex_orderComplex {P : Type*} [PartialOrder P] [DecidableEq P]
    (S : Finset P) :
    (orderComplex P).IsMinimalNonFace S ↔ ∃ a b, ¬ a ≤ b ∧ ¬ b ≤ a ∧ S = {a, b} :=
  isMinimalNonFace_orderComplex_iff

/-- **The complex of disconnected graphs** (Subsection 9.1.7, p. 137): for `n ≥ 2` the minimal
nonsimplices of `DG_n` among the sets of edges are the edge sets of the spanning trees, the trees
with the set of vertices `[n]`. -/
theorem minimalNonsimplex_disconnected {n : ℕ} (hn : 2 ≤ n) {S : Finset (Sym2 (Fin n))}
    (hS : ∀ e ∈ S, ¬ e.IsDiag) :
    (DG n).IsMinimalNonFace S ↔ (SimpleGraph.fromEdgeSet (S : Set (Sym2 (Fin n)))).IsTree :=
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn
  isMinimalNonFace_disconnectedGraphComplex_iff hS

/-- **The complex of directed forests** (Subsection 9.1.7, p. 137): the minimal nonsimplices among
the sets of pairs `(i, j)` with `i ≠ j` are the pairs of different edges with the same end vertex
and the directed cycles. The cycle `directedCycle c` consists of the edges from `c i` to
`c (i + 1)`, with the indices modulo the length, which is at least `2`. -/
theorem minimalNonsimplex_directedForests {n : ℕ} {S : Finset (Fin n × Fin n)}
    (hS : ∀ a b, (a, b) ∈ S → a ≠ b) :
    (directedForestComplex (Fin n)).IsMinimalNonFace S ↔
      (∃ a b c, a ≠ b ∧ S = {(a, c), (b, c)}) ∨
        ∃ (m : ℕ) (c : Fin (m + 2) → Fin n), Function.Injective c ∧ S = directedCycle c :=
  isMinimalNonFace_directedForestComplex_iff hS

/-- **Rips complexes** (Subsection 9.1.7, p. 138): the minimal nonsimplices of `R_t(S)` are the
pairs of points with a distance larger than `t`. -/
theorem minimalNonsimplex_rips {M : Type*} [MetricSpace M] (S : Set M) [DecidableEq S] {t : ℝ}
    (ht : 0 ≤ t) (σ : Finset S) :
    (vietorisRipsLe S t).IsMinimalNonFace σ ↔ ∃ x y : S, t < dist (x : M) y ∧ σ = {x, y} := by
  obtain ⟨h, -, hadj⟩ := definition_9_12_flag S ht
  rw [PreAbstractSimplicialComplex.isMinimalNonFace_iff]
  change σ.Nonempty ∧ σ ∉ vietorisRipsLeComplex S ht ∧
    (∀ ⦃τ : Finset S⦄, τ.Nonempty → τ ⊂ σ → τ ∈ vietorisRipsLeComplex S ht) ↔ _
  rw [← AbstractSimplicialComplex.isMinimalNonFace_iff, h, isMinimalNonFace_cliqueComplex_iff]
  refine exists₂_congr fun x y => ?_
  rw [hadj, ← and_assoc]
  refine and_congr_left' ⟨fun ⟨hxy, hd⟩ => not_le.1 fun hle => hd ⟨hxy, hle⟩, fun hd =>
    ⟨?_, fun h => hd.not_ge h.2⟩⟩
  rintro rfl
  exact (hd.trans_le ((dist_self _).le.trans ht)).false

end CombinatorialAlgebraicTopology

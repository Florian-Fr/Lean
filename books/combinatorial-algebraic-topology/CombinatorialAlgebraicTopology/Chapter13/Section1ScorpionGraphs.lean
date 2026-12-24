module

public import TopComb.Evasive.Scorpion
public import CombinatorialAlgebraicTopology.Chapter13.Section1GraphProperties

/-!
# Chapter 13, Section 1: scorpion graphs

D. N. Kozlov, *Combinatorial Algebraic Topology*, Section 13.1.1, pp. 226–228: a nonevasive graph
property that is not monotone.

The strategy `scorpionTree x` is that of the text, beginning with the vertex `x`; see the module
`TopComb.Evasive.Scorpion`.
-/

@[expose] public section

open TopComb

namespace CombinatorialAlgebraicTopology

variable {n : ℕ} {G : SimpleGraph (Fin n)}

/-- **Scorpion graphs** (p. 226): there are three different vertices `s`, `t` and `b`, the sting,
the tail and the body, such that `s` is adjacent only to `t`, `t` is adjacent only to `s` and `b`,
and `b` is adjacent to all vertices except `s`.
-/
theorem section_13_1_1_scorpion : IsScorpion G ↔ ∃ s t b : Fin n, (s ≠ t ∧ t ≠ b ∧ s ≠ b) ∧
    (∀ v, G.Adj s v ↔ v = t) ∧ (∀ v, G.Adj t v ↔ v = s ∨ v = b) ∧
      ∀ v, G.Adj b v ↔ v ≠ s ∧ v ≠ b :=
  ⟨fun ⟨s, t, b, h⟩ => ⟨s, t, b, ⟨h.sting_ne_tail, h.tail_ne_body, h.sting_ne_body⟩,
    h.sting_adj, h.tail_adj, h.body_adj⟩,
  fun ⟨s, t, b, h, h₁, h₂, h₃⟩ => ⟨s, t, b, h.2.2, h₁, h₂, h₃⟩⟩

/-- To be a scorpion graph is a graph property (p. 226). -/
theorem section_13_1_1_scorpion_property :
    IsGraphProperty {G : SimpleGraph (Fin n) | IsScorpion G} :=
  isGraphProperty_isScorpion

/-- The special vertices of a scorpion graph with at least five vertices are determined uniquely
(p. 226). -/
theorem section_13_1_1_scorpion_unique (hn : 5 ≤ n) {s t b s' t' b' : Fin n}
    (h : IsScorpionWith G s t b) (h' : IsScorpionWith G s' t' b') :
    s = s' ∧ t = t' ∧ b = b' :=
  h.unique (by simpa using hn) h'

/-- For four vertices the special vertices are not unique: in a path with four vertices, each end
can be the sting. -/
theorem section_13_1_1_scorpion_example :
    ∃ G : SimpleGraph (Fin 4), IsScorpionWith G 0 1 2 ∧ IsScorpionWith G 3 2 1 := by
  refine ⟨SimpleGraph.fromRel fun x y => (x : ℕ) + 1 = y, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩ <;>
    decide

/-- **The strategy for scorpion graphs** (pp. 226–227) gives the right answer for each graph with at
least five vertices, for each vertex `x` with which it begins. -/
theorem section_13_1_1_scorpion_strategy (hn : 5 ≤ n) (x : Fin n) (G : SimpleGraph (Fin n)) :
    (scorpionTree x).run (edgeOracle G) = true ↔ IsScorpion G :=
  run_scorpionTree (by simpa using hn) x G

/-- **The number of questions of the strategy for scorpion graphs** (p. 228) is at most `7 (n - 1)`,
hence linear in the number of vertices. -/
theorem section_13_1_1_scorpion_queries (x : Fin n) (G : SimpleGraph (Fin n)) :
    (scorpionTree x).queries (edgeOracle G) ≤ 7 * (n - 1) := by
  simpa using queries_scorpionTree_le x G

/-- For every `n`, it is decided with at most `7 (n - 1)` questions whether a graph with `n`
vertices is a scorpion graph (p. 228). -/
theorem section_13_1_1_scorpion_linear :
    DecidedWithin edgeOracle {G : SimpleGraph (Fin n) | IsScorpion G} (7 * (n - 1)) := by
  simpa using decidedWithin_isScorpion (V := Fin n)

/-- **To be a scorpion graph is a nonevasive graph property** for sufficiently large `n` (p. 228);
`n ≥ 15` is sufficient. -/
theorem section_13_1_1_scorpion_nonevasive (hn : 15 ≤ n) :
    ¬ IsEvasiveGraphProperty {G : SimpleGraph (Fin n) | IsScorpion G} :=
  not_isEvasiveGraphProperty_isScorpion (by simpa using hn)

/-- To be a scorpion graph is not a monotone graph property, for at least three vertices (p.
228). -/
theorem section_13_1_1_scorpion_not_monotone (hn : 3 ≤ n) :
    ¬ IsMonotoneGraphProperty {G : SimpleGraph (Fin n) | IsScorpion G} := by
  intro h
  obtain ⟨G, hG⟩ := exists_isScorpion (V := Fin n) (s := ⟨0, by omega⟩) (t := ⟨1, by omega⟩)
    (b := ⟨2, by omega⟩) (by simp) (by simp) (by simp)
  exact not_isLowerSet_isScorpion ⟨G, _, _, _, hG⟩ h.isLowerSet

end CombinatorialAlgebraicTopology

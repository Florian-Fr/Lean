module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

/-!
# Chapter 17, Section 1: The chromatic number of a graph

D. N. Kozlov, *Combinatorial Algebraic Topology*, Section 17.1, pp. 293–297: Definitions 17.1 and
17.2. The chromatic number is Mathlib's `SimpleGraph.chromaticNumber`, with values in `ℕ∞`. The
graphs of the book may have loops; the two statements about loops are formulated for a relation `r`.
-/

@[expose] public section

open SimpleGraph

namespace CombinatorialAlgebraicTopology

universe u v

variable {V : Type u}

/-- **Definition 17.1** (p. 294). A vertex-colouring of `G` with colours in `S` is a map `c : V → S`
with `c x ≠ c y` for every edge `(x, y)`; these maps are the colourings `G.Coloring S` of
Mathlib. -/
theorem definition_17_1 (G : SimpleGraph V) {S : Type v} (c : V → S) :
    (∃ C : G.Coloring S, ⇑C = c) ↔ ∀ x y, G.Adj x y → c x ≠ c y :=
  ⟨by rintro ⟨C, rfl⟩ x y h; exact C.valid h, fun h => ⟨Coloring.mk c fun {x y} => h x y, rfl⟩⟩

/-- The text after **Definition 17.1** (p. 294): a graph, possibly with loops, has a
vertex-colouring if and only if it has no loops. The edges are given by the relation `r`. -/
theorem definition_17_1_loops (r : V → V → Prop) :
    (∃ (S : Type u) (c : V → S), ∀ x y, r x y → c x ≠ c y) ↔ ∀ x, ¬ r x x :=
  ⟨fun ⟨_, _, h⟩ x hx => h x x hx rfl, fun h => ⟨V, id, fun x _ hxy e => h x (by
    rw [show x = _ from e] at hxy ⊢; exact hxy)⟩⟩

/-- **Definition 17.2** (p. 294). The chromatic number is the minimal cardinality of a set `S` for
which there is a vertex-colouring `V(G) → S`; for a graph without a colouring by finitely many
colours it is `⊤`. -/
theorem definition_17_2 (G : SimpleGraph V) : G.chromaticNumber =
    ⨅ m ∈ {m : ℕ | ∃ (S : Type) (_ : Fintype S), Fintype.card S = m ∧ Nonempty (G.Coloring S)},
      (m : ℕ∞) := by
  have h : {m : ℕ | ∃ (S : Type) (_ : Fintype S), Fintype.card S = m ∧ Nonempty (G.Coloring S)} =
      {m | G.Colorable m} := by
    ext m
    constructor
    · rintro ⟨S, _, rfl, ⟨c⟩⟩
      exact c.colorable
    · exact fun hc => ⟨Fin m, inferInstance, Fintype.card_fin m, hc⟩
  rw [h]
  rfl

/-- **Definition 17.2** (p. 294) for a finite graph: the minimum is attained. -/
theorem definition_17_2_finite [Finite V] (G : SimpleGraph V) :
    ∃ n : ℕ, G.chromaticNumber = n ∧
      IsLeast {m : ℕ | ∃ (S : Type) (_ : Fintype S), Fintype.card S = m ∧
        Nonempty (G.Coloring S)} n := by
  have := Fintype.ofFinite V
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1
    (chromaticNumber_ne_top_iff_exists.2 ⟨_, G.colorable_of_fintype⟩)
  refine ⟨n, hn.symm, ⟨Fin n, inferInstance, Fintype.card_fin n,
    chromaticNumber_le_iff_colorable.1 hn.symm.le⟩, ?_⟩
  rintro _ ⟨S, _, rfl, ⟨c⟩⟩
  have h := c.colorable.chromaticNumber_le
  rw [← hn] at h
  exact_mod_cast h

/-- The convention after **Definition 17.2** (p. 294): if a graph has a loop, there is no
vertex-colouring, and the minimum over the empty set is `∞`. The edges are given by the relation
`r`. -/
theorem definition_17_2_loops {r : V → V → Prop} {x : V} (hx : r x x) :
    ⨅ m ∈ {m : ℕ | ∃ (S : Type) (_ : Fintype S), Fintype.card S = m ∧
      ∃ c : V → S, ∀ x y, r x y → c x ≠ c y}, (m : ℕ∞) = ⊤ :=
  iInf₂_eq_top.2 fun _ ⟨_, _, _, _, hc⟩ => (hc x x hx rfl).elim

end CombinatorialAlgebraicTopology

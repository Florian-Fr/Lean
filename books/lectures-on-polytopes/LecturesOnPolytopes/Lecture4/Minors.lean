module

public import TopComb.Planar.MinorOperations
public import TopComb.Planar.DeltaWyeReducible

/-!
# Lecture 4: minors and Delta-Wye reducible graphs

G. M. Ziegler, *Lectures on Polytopes*, Sections 4.1 and 4.3, pp. 106 and 110.

All graphs are simple: parallel edges are merged as soon as they arise. A minor is described by
branch sets (`TopComb.IsMinorOf`); `minor_iff` shows that this is the notion of the book. The
elimination of a vertex of degree at most three (`TopComb.eliminateVertex`) is the removal of a
vertex of degree at most one, the series reduction or the Y-to-Δ transformation, and
`TopComb.deltaToWye` is the Δ-to-Y transformation.
-/

public section

open TopComb

namespace LecturesOnPolytopes

universe u

variable {V W : Type u} {G : SimpleGraph V} {H : SimpleGraph W}

/-- **Minors** (p. 106). Let `G` be a finite connected graph and `H` a graph with at least one
vertex. There are disjoint connected branch sets in `G` for the vertices of `H`, joined by edges for
the edges of `H`, if and only if `H` is obtained from `G` by a sequence of deletions and
contractions of edges. -/
theorem minor_iff [Finite V] [Nonempty W] (hG : G.Connected) :
    IsMinorOf H G ↔ IsEdgeMinor H G :=
  isMinorOf_iff_isEdgeMinor hG

/-- **The edges of a minor** (p. 106) can be viewed as edges of the graph: there is an injective map
of the edges of `H` to the edges of `G`. -/
theorem minor_edges (h : IsMinorOf H G) : ∃ f : H.edgeSet → G.edgeSet, Function.Injective f := by
  obtain ⟨-, f, -, -, hf, -⟩ := h.exists_edgeSet_injective
  exact ⟨f, hf⟩

/-- **Lemma 4.4** (p. 110), for a class `𝒞` of simple graphs that is closed under minors: if `G` can
be reduced to a single vertex by eliminations of vertices of degree at most three and Δ-to-Y
transformations within `𝒞`, then so can every minor of `G`. -/
theorem lemma_4_4_class {𝒞 : ∀ ⦃V : Type u⦄, SimpleGraph V → Prop} (h𝒞 : IsMinorClosed 𝒞)
    (hG : IsDeltaWyeReducible 𝒞 G) (hH : IsMinorOf H G) : IsDeltaWyeReducible 𝒞 H :=
  hG.of_isMinorOf h𝒞 hH

/-- **Lemma 4.4** (p. 110). If a planar graph `G` is `ΔY`-reducible, then so is every minor `H` of
`G`. The graphs are simple, and all graphs of the reductions are minors of finite planar graphs;
this takes the place of the condition that a triangle that is transformed bounds a face. The minor
need not be 2-connected. -/
theorem lemma_4_4 (hG : IsDeltaWyeReducible IsPlanarMinor G) (hH : IsMinorOf H G) :
    IsDeltaWyeReducible IsPlanarMinor H :=
  lemma_4_4_class isMinorClosed_isPlanarMinor hG hH

end LecturesOnPolytopes

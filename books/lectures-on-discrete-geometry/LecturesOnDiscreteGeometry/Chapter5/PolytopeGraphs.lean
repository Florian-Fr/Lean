module

public import TopComb.Polytope.BoundaryComplex
public import TopComb.Polytopes.BlindMani
public import TopComb.Polytopes.FaceLattice
public import TopComb.Polytopes.Graph

/-!
# Chapter 5: Graphs of polytopes

J. Matoušek, *Lectures on Discrete Geometry*, Section 5.3, pp. 87–88 and 93.
-/

public section

open Set Convex TopComb.Polytope TopComb.Polytopes

namespace LecturesOnDiscreteGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **The graph of a polytope** (p. 87). Two different vertices of `P` are adjacent in the graph of
`P` if and only if the segment between them is an edge of `P`. -/
theorem page_87_graph (P : Set E) (u v : P.extremePoints ℝ) :
    (graph P).Adj u v ↔ u ≠ v ∧ IsEdge P (segment ℝ (u : E) v) := by
  refine and_congr_right fun huv => ⟨fun h => ⟨h, ⟨u, left_mem_segment ℝ _ _⟩, ?_⟩, fun h => h.1⟩
  have h1 := affineIndependent_of_ne ℝ (Subtype.coe_injective.ne huv)
  rw [affineDim, ← convexHull_pair, vectorSpan_convexHull, ← Matrix.range_cons_cons_empty _ _ ![]]
  exact h1.finrank_vectorSpan (by simp)

variable [FiniteDimensional ℝ E]

/-- **Balinski's theorem** (p. 88). The graph of a polytope of dimension `d` is `d`-connected: it
has at least `d + 1` vertices, and it remains connected if fewer than `d` vertices are removed. -/
theorem page_88_balinski {P : Set E} (hP : IsPolytope P) (hne : P.Nonempty) :
    affineDim P + 1 ≤ (P.extremePoints ℝ).ncard ∧
      ∀ S : Set (P.extremePoints ℝ), S.ncard < affineDim P → ((graph P).induce Sᶜ).Connected := by
  have h := isVertexConnected_graph hP hne
  have hfin : Finite (P.extremePoints ℝ) := hP.extremePoints_finite
  have hcard : affineDim P + 1 ≤ (P.extremePoints ℝ).ncard := by
    rw [← Nat.card_coe_set_eq]
    exact h.add_one_le_natCard
  refine ⟨hcard, fun S hS => ?_⟩
  have hlt : S.encard < (affineDim P : ℕ∞) := by
    rw [← S.toFinite.cast_ncard_eq]
    exact_mod_cast hS
  refine (SimpleGraph.connected_iff _).2 ⟨fun u v => SimpleGraph.isVertexReachable_def.1
    (h.isVertexReachable u.1 v.1) hlt u.2 v.2, ?_⟩
  by_contra hempty
  have hS' : S = univ := by
    rw [← compl_empty_iff]
    exact not_nonempty_iff_eq_empty.1 fun ⟨x, hx⟩ => hempty ⟨⟨x, hx⟩⟩
  rw [hS', ncard_univ, Nat.card_coe_set_eq] at hS
  omega

/-- **The theorem of Blind and Mani** (p. 93). A simple polytope is determined by its graph: every
isomorphism of the graphs of two simple polytopes is induced by an isomorphism of the face
lattices. -/
theorem page_93_blind_mani {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [FiniteDimensional ℝ E'] {P : Set E} {Q : Set E'} (hP : IsPolytope P) (hPs : IsSimple P)
    (hQ : IsPolytope Q) (hQs : IsSimple Q) (e : graph P ≃g graph Q) :
    ∃ φ : FaceLattice P ≃o FaceLattice Q,
      ∀ (F : FaceLattice P) (v : P.extremePoints ℝ), (e v : E') ∈ (φ F).1 ↔ (v : E) ∈ F.1 :=
  exists_orderIso_of_graph_iso hP hPs hQ hQs e

end LecturesOnDiscreteGeometry

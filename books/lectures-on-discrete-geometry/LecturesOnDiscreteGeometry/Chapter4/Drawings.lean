module

public import TopComb.Incidences.Drawing
public import TopComb.Planar.FiveColorPlane

/-!
# Chapter 4: Drawings of graphs and crossings

J. Matoušek, *Lectures on Discrete Geometry*, Section 4.3, pp. 54–55.

A drawing of a graph in the plane is a `CrossingDrawing`: the vertices are different points, and an
edge is a continuous curve between its ends that is injective on the open interval and whose
interior contains no vertex. The plane is any space homeomorphic to `ℂ`.
-/

public section

open Set TopComb TopComb.Incidences TopComb.Incidences.CrossingDrawing

universe u v w

namespace LecturesOnDiscreteGeometry

variable {V : Type u} {E : Type v} {ends : E → Sym2 V} {X : Type w} [TopologicalSpace X]

/-- **Crossings and crossing pairs** (p. 54). A crossing on `k` edges is counted `C(k, 2)` times:
the number of crossings of a drawing is the sum over the pairs of edges of the number of common
points of their interiors. It is at least the number of pairs of edges that cross. -/
theorem page_54_crossings (D : CrossingDrawing ends X) (F : Finset (Sym2 E))
    (hF : (F : Set (Sym2 E)) = {z | ∃ e e', z = s(e, e') ∧ e ≠ e' ∧
      (D.arc e '' Ioo 0 1 ∩ D.arc e' '' Ioo 0 1).Nonempty})
    (h : ∀ e e', e ≠ e' → (D.arc e '' Ioo 0 1 ∩ D.arc e' '' Ioo 0 1).Finite) :
    F.card ≤ ∑ z ∈ F, (Sym2.lift ⟨fun e e' => (D.arc e '' Ioo 0 1 ∩ D.arc e' '' Ioo 0 1).ncard,
      fun e e' => by simp only [inter_comm]⟩ z) := by
  have h1 : (F : Set (Sym2 E)) = D.crossingPairs := by
    rw [hF]
    ext z
    induction z with | _ a b =>
    refine ⟨?_, fun hz => ⟨a, b, rfl, hz.1, hz.2⟩⟩
    rintro ⟨e, e', he, h1, h2⟩
    rw [he]
    exact ⟨h1, h2⟩
  have h2 := D.ncard_crossingPairs_le_sum F h1 h
  rwa [← h1, Set.ncard_coe_finset] at h2

/-- **Planar graphs** (p. 55). A planar simple graph with `n ≥ 3` vertices has at most `3 n - 6`
edges. -/
theorem page_55_planar [Finite V] {G : SimpleGraph V} (hG : IsPlanarGraph G)
    (hV : 3 ≤ Nat.card V) : G.edgeSet.ncard + 6 ≤ 3 * Nat.card V :=
  hG.ncard_edgeSet_add_six_le hV

/-- **Lemma 4.3.2** (p. 55). In every drawing of a simple graph `G` in the plane at least
`|E| - 3 |V|` pairs of edges cross. -/
theorem lemma_4_3_2 [Finite V] (G : SimpleGraph V) (h : X ≃ₜ ℂ)
    (D : CrossingDrawing (Subtype.val : G.edgeSet → Sym2 V) X) :
    G.edgeSet.ncard ≤ 3 * Nat.card V + D.crossingPairs.ncard := by
  have := D.card_le_add_ncard_crossingPairs h Subtype.val_injective
    fun e => G.not_isDiag_of_mem_edgeSet e.2
  rwa [Nat.card_coe_set_eq] at this

end LecturesOnDiscreteGeometry

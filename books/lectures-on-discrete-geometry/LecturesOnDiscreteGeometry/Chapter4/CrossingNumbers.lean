module

public import TopComb.Incidences.CliqueBlocks
public import TopComb.Incidences.StraightLineCrossings

/-!
# Chapter 4: Crossing numbers

J. Matoušek, *Lectures on Discrete Geometry*, Sections 4.3 and 4.4, pp. 55–62.

The crossing number `crossingNumber ends` of a multigraph with the edges `E` and the ends
`ends : E → Sym2 V` is the least number of crossings of a drawing in the plane `ℝ²`, in `ℕ∞`. The
edges are arbitrary curves, and a common point of the interiors of `k` edges counts `C(k, 2)`
times. For a simple graph `G` it is `graphCrossingNumber G`.

In a drawing edges with a common end may cross. The lower bounds are proved for the number of pairs
of edges **without a common end** that cross, which is at most the number of crossings.
-/

public section

open Set TopComb TopComb.Incidences

universe u v w

namespace LecturesOnDiscreteGeometry

variable {V : Type u} {E : Type v} {ends : E → Sym2 V} {X : Type w} [TopologicalSpace X]

/-- **The number of crossings of a drawing** (p. 54): it is the sum of `C(k(x), 2)` over the
crossing points `x`, where `k(x)` is the number of edges with `x` in the interior. The finite set
`P` contains all common points of the interiors of two edges. -/
theorem page_54_multiplicity [Finite E] (D : CrossingDrawing ends X) (P : Finset X)
    (hP : ∀ e e', e ≠ e' → D.interior e ∩ D.interior e' ⊆ P) :
    D.crossingCount = ∑ x ∈ P, ({e | x ∈ D.interior e}.ncard.choose 2 : ℕ) :=
  D.crossingCount_eq_sum P hP

/-- **The crossing number** (p. 55): every finite multigraph without loops has a drawing with a
finite number of crossings, and `cr(G)` is the smallest number of crossings of a drawing. -/
theorem page_55_crossing_number [Finite V] [Finite E] (hloop : ∀ e, ¬ (ends e).IsDiag) :
    crossingNumber ends ≠ ⊤ ∧
      (∃ D : CrossingDrawing ends (EuclideanSpace ℝ (Fin 2)),
        D.crossingCount = crossingNumber ends) ∧
      ∀ D : CrossingDrawing ends (EuclideanSpace ℝ (Fin 2)),
        crossingNumber ends ≤ D.crossingCount :=
  ⟨crossingNumber_ne_top hloop, exists_crossingCount_eq_of_ne_top (crossingNumber_ne_top hloop),
    fun D => iInf_le _ D⟩

/-- **Planar graphs** (p. 55): `cr(G) = 0` if and only if `G` is planar; this holds for
multigraphs. -/
theorem page_55_crossing_number_zero : crossingNumber ends = 0 ↔ IsPlanar ends :=
  crossingNumber_eq_zero_iff

/-- **`cr(K₅) = 1`** (p. 55). -/
theorem page_55_complete_graph_five : graphCrossingNumber (⊤ : SimpleGraph (Fin 5)) = 1 :=
  graphCrossingNumber_completeGraph_five

/-- **Many edges** (p. 55): a simple graph with `n ≥ 3` vertices and at least `3 n - 5` edges has
`cr(G) > 0`. -/
theorem page_55_positive [Finite V] (G : SimpleGraph V) (hV : 3 ≤ Nat.card V)
    (hG : 3 * Nat.card V ≤ G.edgeSet.ncard + 5) : 0 < graphCrossingNumber G := by
  refine pos_iff_ne_zero.2 fun h => ?_
  have := (graphCrossingNumber_eq_zero_iff.1 h).ncard_edgeSet_add_six_le hV
  omega

/-- **Theorem 4.3.1** (p. 55), the crossing number theorem. For every finite simple graph
`G = (V, E)`, `cr(G) ≥ (1/64) |E|³ / |V|² - |V|`. -/
theorem theorem_4_3_1 [Finite V] (G : SimpleGraph V) :
    1 / 64 * ((G.edgeSet.ncard : ℝ) ^ 3 / (Nat.card V : ℝ) ^ 2) - Nat.card V ≤
      (graphCrossingNumber G).toNat := by
  refine le_of_eq_of_le ?_ (div_sub_le_toNat_graphCrossingNumber G)
  rw [one_div_mul_eq_div, div_div, mul_comm (64 : ℝ)]

/-- **Theorem 4.3.1 for a single drawing** (p. 55), without the last term if there are at least
`4 |V|` edges: at least `(1/64) |E|³ / |V|²` pairs of edges *without a common end* cross. -/
theorem theorem_4_3_1_drawing [Finite V] (G : SimpleGraph V) (h : X ≃ₜ ℂ)
    (D : CrossingDrawing (Subtype.val : G.edgeSet → Sym2 V) X)
    (hG : 4 * Nat.card V ≤ G.edgeSet.ncard) :
    1 / 64 * ((G.edgeSet.ncard : ℝ) ^ 3 / (Nat.card V : ℝ) ^ 2) ≤ D.independentPairs.ncard := by
  have h1 := D.toWeakDrawing.div_le_ncard_meetingPairs h Subtype.val_injective
    (fun e => G.not_isDiag_of_mem_edgeSet e.2) (by rwa [Nat.card_coe_set_eq])
  rw [CrossingDrawing.meetingPairs_toWeakDrawing, Nat.card_coe_set_eq] at h1
  refine le_of_eq_of_le ?_ h1
  rw [one_div_mul_eq_div, div_div, mul_comm (64 : ℝ)]

/-- **Theorem 4.3.1 is asymptotically tight** (p. 55 and Exercise 4.3.1, p. 58): for all `n` and `m`
with `5 n ≤ m ≤ C(n, 2)` there is a graph with `n` vertices, `m` edges and crossing number at most
`171 m³ / n²`. -/
theorem exercise_4_3_1 {n m : ℕ} (h5 : 5 * n ≤ m) (hm : m ≤ n.choose 2) :
    ∃ G : SimpleGraph (Fin n), G.edgeSet.ncard = m ∧
      ((graphCrossingNumber G).toNat : ℝ) ≤ 171 * ((m : ℝ) ^ 3 / (n : ℝ) ^ 2) := by
  obtain ⟨G, hG, h⟩ := exists_graphCrossingNumber_le h5 hm
  refine ⟨G, hG, ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : graphCrossingNumber G = 0 := graphCrossingNumber_eq_zero_iff.2 ⟨{
      point := fun v => v.elim0
      arc := fun e => e.1.out.1.elim0
      point_injective := fun v => v.elim0
      arc_ends := fun e => e.1.out.1.elim0
      arc_injOn := fun e => e.1.out.1.elim0
      arc_ne_point := fun e => e.1.out.1.elim0
      arc_ne_arc := fun e => e.1.out.1.elim0 }⟩
    simp [h0]
  · rw [← ENat.natCast_toNat (graphCrossingNumber_ne_top G)] at h
    rw [← mul_div_assoc, le_div_iff₀ (by positivity), mul_comm]
    exact_mod_cast h

/-- **Multiple edges** (pp. 55, 60): two vertices and any number of parallel edges have crossing
number `0`, so that Theorem 4.3.1 does not hold for multigraphs. -/
theorem page_55_parallel_edges (m : ℕ) :
    crossingNumber (fun _ : Fin m => s((0 : Fin 2), 1)) = 0 :=
  crossingNumber_parallel_edges (Fin m)

/-- **The pairwise crossing number** (p. 58): the least number of pairs of edges that cross is at
most `cr(G)`; the least number of crossing pairs without a common end is at most the pairwise
crossing number. -/
theorem page_58_pair_crossing_number (ends : E → Sym2 V) :
    independentCrossingNumber ends ≤ pairCrossingNumber ends ∧
      pairCrossingNumber ends ≤ crossingNumber ends :=
  ⟨independentCrossingNumber_le_pairCrossingNumber ends,
    pairCrossingNumber_le_crossingNumber ends⟩

/-- **Lemma 4.4.2** (p. 60). For a finite multigraph `G = (V, E)` without loops and with at most `k`
edges between any two vertices, `cr(G) ≥ (1/64) |E|³ / (k |V|²) - k² |V|`. -/
theorem lemma_4_4_2 [Finite V] [Finite E] (hloop : ∀ e, ¬ (ends e).IsDiag) {k : ℕ}
    (hk : ∀ z, {e | ends e = z}.ncard ≤ k) :
    1 / 64 * ((Nat.card E : ℝ) ^ 3 / (k * (Nat.card V : ℝ) ^ 2)) - (k : ℝ) ^ 2 * Nat.card V ≤
      (crossingNumber ends).toNat := by
  refine le_of_eq_of_le ?_ (div_sub_le_toNat_crossingNumber hloop hk)
  rw [one_div_mul_eq_div, div_div, mul_comm _ (64 : ℝ), mul_assoc]

/-- **Lemma 4.4.2 with arcs through vertices** (remark on p. 62). The inequality of Lemma 4.4.2 also
holds if the edges are arbitrary continuous curves between their ends, which may pass through other
vertices. The number `c` of pairs of edges without a common end whose curves, with their ends, have
a common point satisfies `c ≥ (1/64) |E|³ / (k |V|²) - k² |V|`. -/
theorem page_62_arcs_through_vertices [Finite V] [Finite E] (h : X ≃ₜ ℂ)
    (D : WeakDrawing ends X) (hloop : ∀ e, ¬ (ends e).IsDiag) {k : ℕ}
    (hk : ∀ z, {e | ends e = z}.ncard ≤ k) :
    1 / 64 * ((Nat.card E : ℝ) ^ 3 / (k * (Nat.card V : ℝ) ^ 2)) - (k : ℝ) ^ 2 * Nat.card V ≤
      D.meetingPairs.ncard := by
  refine le_of_eq_of_le ?_ (D.div_sub_le_ncard_meetingPairs h hloop hk)
  rw [one_div_mul_eq_div, div_div, mul_comm _ (64 : ℝ), mul_assoc]

end LecturesOnDiscreteGeometry

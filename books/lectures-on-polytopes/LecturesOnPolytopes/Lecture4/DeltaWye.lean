module

public import TopComb.Planar.TruncatedGrids

/-!
# Lecture 4: Delta-Wye transformations of 3-connected planar graphs

G. M. Ziegler, *Lectures on Polytopes*, Sections 4.1 and 4.3, pp. 107 and 109-113.

All graphs are simple: parallel edges are merged as soon as they arise. `TopComb.eliminateVertex` is
the Y-to-Δ transformation at a vertex of degree three, followed by the deletion of parallel edges,
and the series reduction at a vertex of degree two. `TopComb.simpleDeltaToWye` is the Δ-to-Y
transformation of a triangle, followed by the series reductions at those vertices of the triangle
that have then degree two.
-/

public section

open TopComb

namespace LecturesOnPolytopes

universe u

variable {V : Type u} {G : SimpleGraph V}

/-- **Lemma 4.2(i)** (p. 107), for simple graphs. If a Y-to-Δ transformation is applied to a vertex
of degree three of a 2-connected graph, then the result is 2-connected. -/
theorem lemma_4_2_i (hG : G.IsVertexConnected 2) {v : V} (hv : (G.neighborSet v).encard = 3) :
    (eliminateVertex G v).IsVertexConnected 2 := by
  refine isVertexConnected_eliminateVertex hG ?_ v
  have h := Set.encard_le_card (s := insert v (G.neighborSet v))
  rw [Set.encard_insert_of_notMem (G.loopless.irrefl v), hv] at h
  exact h.trans' (by decide)

/-- **Lemma 4.2(ii)** (p. 107). Let `G` be a 3-connected graph that is not `K₄`. If a Y-to-Δ
transformation is applied to a vertex of degree three and the parallel edges are deleted, then the
result is 3-connected. -/
theorem lemma_4_2_ii (hG : G.IsVertexConnected 3)
    (h4 : ¬ Nonempty (G ≃g (⊤ : SimpleGraph (Fin 4))))
    {v : V} (_hv : (G.neighborSet v).encard = 3) : (eliminateVertex G v).IsVertexConnected 3 :=
  isVertexConnected_eliminateVertex hG
    ((five_le_card_of_isVertexConnected_three hG h4).trans' (by decide)) v

/-- **Lemma 4.2, dual form** (p. 107). Let `G` be a 3-connected graph that is not `K₄`. If a Δ-to-Y
transformation is applied to a triangle and the series reductions are made that are then possible,
then the result is 3-connected. The triangle can have any number of vertices of degree three, and
`G` need not be planar. -/
theorem lemma_4_2_dual (hG : G.IsVertexConnected 3)
    (h4 : ¬ Nonempty (G ≃g (⊤ : SimpleGraph (Fin 4))))
    {T : Finset V} (hT : G.IsNClique 3 T) : (simpleDeltaToWye G T).IsVertexConnected 3 :=
  isVertexConnected_simpleDeltaToWye hG (five_le_card_of_isVertexConnected_three hG h4) hT

/-- **Lemma 4.2, the exception** (p. 107): for `K₄` the results of the transformations are not
3-connected. -/
theorem lemma_4_2_exception :
    (∀ v, ¬ (eliminateVertex (⊤ : SimpleGraph (Fin 4)) v).IsVertexConnected 3) ∧
      ¬ (simpleDeltaToWye (⊤ : SimpleGraph (Fin 4)) {0, 1, 2}).IsVertexConnected 3 :=
  not_isVertexConnected_completeGraph_four

/-- **Lemma 4.6** (p. 112). For `m, n ≥ 3` the grid graph `G(m,n)` can be reduced to `K₄`: after the
series reductions at the four corners, which have degree two, the graph can be transformed into `K₄`
by a sequence of simple `ΔY` transformations through 3-connected graphs. -/
theorem lemma_4_6 {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) :
    ∃ (v₁ : Fin m × Fin n) (v₂ : {x // x ≠ v₁}) (v₃ : {x // x ≠ v₂}) (v₄ : {x // x ≠ v₃}),
      ((gridGraph m n).neighborSet v₁).encard = 2 ∧
      ((eliminateVertex (gridGraph m n) v₁).neighborSet v₂).encard = 2 ∧
      ((eliminateVertex (eliminateVertex (gridGraph m n) v₁) v₂).neighborSet v₃).encard = 2 ∧
      ((eliminateVertex (eliminateVertex (eliminateVertex (gridGraph m n) v₁) v₂)
        v₃).neighborSet v₄).encard = 2 ∧
      IsSimpleDeltaWyeReducible (eliminateVertex (eliminateVertex (eliminateVertex
        (eliminateVertex (gridGraph m n) v₁) v₂) v₃) v₄) :=
  exists_isSimpleDeltaWyeReducible_gridGraph hm hn

/-- **Lemma 4.6** (p. 112), in the notion of reducibility of Lemma 4.4: all grid graphs `G(m,n)` are
`ΔY`-reducible, for all `m` and `n`. The reduction ends with a single vertex, and all graphs of the
reduction are minors of finite planar graphs. -/
theorem lemma_4_6_reducible (m n : ℕ) : IsDeltaWyeReducible IsPlanarMinor (gridGraph m n) :=
  isDeltaWyeReducible_gridGraph m n

/-- **Planar graphs are `ΔY`-reducible** (Section 4.3, pp. 109-113), the result of Lemmas 4.4 to 4.6
for all finite planar simple graphs. -/
theorem planar_isDeltaWyeReducible [Finite V] (hG : IsPlanarGraph G) :
    IsDeltaWyeReducible IsPlanarMinor G :=
  hG.isDeltaWyeReducible

/-- **Corollary 4.7** (p. 113). Every finite 3-connected planar graph can be reduced to `K₄` by a
sequence of simple `ΔY` transformations. All graphs of the sequence are 3-connected, and the
triangles that are transformed do not separate the graphs. -/
theorem corollary_4_7 [Finite V] (hG : IsPlanarGraph G) (h3 : G.IsVertexConnected 3) :
    IsSimpleDeltaWyeReducible G :=
  hG.isSimpleDeltaWyeReducible h3

end LecturesOnPolytopes

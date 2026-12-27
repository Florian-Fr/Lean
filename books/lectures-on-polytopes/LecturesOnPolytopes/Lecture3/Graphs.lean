module

public import TopComb.Polytopes.CellularStrings
public import TopComb.Polytopes.Graph

/-!
# Lecture 3: graphs of polytopes and linear functions

G. M. Ziegler, *Lectures on Polytopes*, Sections 3.1 and 3.2, pp. 79–82.

`TopComb.Polytopes.graph P` is the graph of the polytope `P` on the set `P.extremePoints ℝ` of its
vertices, and `TopComb.Polytopes.neighbors P v` is the set of the neighbors of the vertex `v`. A
linear functional is in general position with respect to `P` if it is injective on the vertices of
`P`. Such a functional `c` directs the edge between `u` and `v` from `u` to `v` if `c u < c v`.
-/

@[expose] public section

open Set Convex TopComb.Polytopes

namespace LecturesOnPolytopes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Definition 3.3** (p. 79). The linear functional `c` is in general position with respect to
`P`: it has different values on different vertices. -/
def InGeneralPosition (c : E →ₗ[ℝ] ℝ) (P : Set E) : Prop :=
  ∀ v ∈ P.extremePoints ℝ, ∀ w ∈ P.extremePoints ℝ, v ≠ w → c v ≠ c w

/-- The orientation of the graph of `P` induced by the linear functional `c` (Section 3.2, p. 81).
-/
def InducedOrientation (c : E →ₗ[ℝ] ℝ) (P : Set E) (u v : P.extremePoints ℝ) : Prop :=
  (graph P).Adj u v ∧ c u < c v

variable [FiniteDimensional ℝ E] {P F : Set E}

/-- A functional is not constant on an edge if it is in general position. -/
theorem definition_3_3 {c : E →ₗ[ℝ] ℝ} (hP : IsPolytope P) (hc : InGeneralPosition c P) :
    IsGeneric P c :=
  isGeneric_of_injOn hP fun v hv w hw h => by_contra fun hvw => hc v hv w hw hvw h

omit [FiniteDimensional ℝ E] in
/-- **Definition 3.5** (p. 80). Two different vertices are adjacent in the graph of `P` if and only
if the segment between them is a face of `P`. -/
theorem definition_3_5 (u v : P.extremePoints ℝ) :
    (graph P).Adj u v ↔ u ≠ v ∧ IsFace P (segment ℝ (u : E) v) :=
  graph_adj

/-- For a face `F` of `P`, the isomorphism of the graph of `F` with the subgraph of the graph of `P`
that is induced on the vertices in `F`. -/
def faceGraphIso (hP : IsPolytope P) (hF : IsFace P F) :
    graph F ≃g (graph P).induce {v : P.extremePoints ℝ | (v : E) ∈ F} where
  toFun v := ⟨⟨v, ((mem_extremePoints_face hF).1 v.2).1⟩, ((mem_extremePoints_face hF).1 v.2).2⟩
  invFun v := ⟨v.1.1, (mem_extremePoints_face hF).2 ⟨v.1.2, v.2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' {u v} := by
    have hu := (mem_extremePoints_face hF).1 u.2
    have h := Set.ext_iff.1 (neighbors_face hP hF hu.2) v
    change (graph P).Adj ⟨u, hu.1⟩ ⟨v, ((mem_extremePoints_face hF).1 v.2).1⟩ ↔ _
    rw [graph_adj_iff_mem_neighbors, graph_adj_iff_mem_neighbors, h]
    exact ⟨fun h => ⟨h, ((mem_extremePoints_face hF).1 v.2).2⟩, fun h => h.1⟩

/-- **The graph of a face** (Definition 3.5, p. 80). For a face `F` of `P` the graph of the polytope
`F` is the subgraph of the graph of `P` that is induced on the vertices in `F`. -/
theorem definition_3_5_face (hP : IsPolytope P) (hF : IsFace P F) :
    ∃ e : graph F ≃g (graph P).induce {v : P.extremePoints ℝ | (v : E) ∈ F},
      ∀ v, ((e v : P.extremePoints ℝ) : E) = v :=
  ⟨faceGraphIso hP hF, fun _ => rfl⟩

omit [FiniteDimensional ℝ E] in
/-- **Linear programs have optimal vertices** (p. 80). The points of a nonempty polytope at which a
linear functional is maximal form a nonempty face, and some vertex is among them. -/
theorem page_80_maximum (hP : IsPolytope P) (hne : P.Nonempty) (c : StrongDual ℝ E) :
    IsFace P {x ∈ P | ∀ y ∈ P, c y ≤ c x} ∧ ∃ v ∈ P.extremePoints ℝ, ∀ y ∈ P, c y ≤ c v :=
  ⟨fun _ => ⟨c, rfl⟩, exists_vertex_max hP hne c⟩

/-- **Lemma 3.6** (p. 81). A polytope is contained in the cone based at a vertex `v` that is spanned
by the neighbors of `v`. -/
theorem lemma_3_6 (hP : IsPolytope P) {v : E} (hv : v ∈ P.extremePoints ℝ) :
    P ⊆ {x | ∃ y ∈ PointedCone.hull ℝ ((fun u => u - v) '' neighbors P v), x = v + y} :=
  fun x hx => ⟨x - v, sub_mem_hull_neighbors hP hv hx, (add_sub_cancel v x).symm⟩

/-- **Theorem 3.7** (p. 82). Let `c` be in general position with respect to the nonempty polytope
`P`. The orientation of the graph of `P` induced by `c` is acyclic. It has exactly one sink, and
this is the only point of `P` at which `c` is maximal. -/
theorem theorem_3_7 (hP : IsPolytope P) (hne : P.Nonempty) {c : E →ₗ[ℝ] ℝ}
    (hc : InGeneralPosition c P) :
    (∀ v, ¬Relation.TransGen (InducedOrientation c P) v v) ∧
      ∃ m : P.extremePoints ℝ, (∀ v, (∀ w, ¬InducedOrientation c P v w) ↔ v = m) ∧
        ∀ x ∈ P, x ≠ m → c x < c m := by
  refine ⟨fun v hv => ?_, ?_⟩
  · have h : ∀ {u w}, Relation.TransGen (InducedOrientation c P) u w → c u < c w := by
      intro u w h
      induction h with
      | single h => exact h.2
      | tail _ h ih => exact ih.trans h.2
    exact (h hv).false
  · obtain ⟨m, hm, -, hmax⟩ := (definition_3_3 hP hc).exists_max hP (isFace_self P) hne
    refine ⟨⟨m, hm⟩, fun v => ⟨fun h => ?_, ?_⟩, hmax⟩
    · by_contra hvm
      have hlt := hmax v (extremePoints_subset v.2) fun h => hvm (Subtype.ext h)
      obtain ⟨w, hw, hvw⟩ := exists_adj_lt hP v.2 c (extremePoints_subset hm) hlt
      exact h ⟨w, hw.1⟩ ⟨graph_adj_iff_mem_neighbors.2 hw, hvw⟩
    · rintro rfl w hw
      have h := hmax w (extremePoints_subset w.2) fun h => hw.1.ne (Subtype.ext h.symm)
      exact (hw.2.trans h).false

/-- **Increasing edge paths** (p. 82). Let `c` be in general position with respect to `P`, and let
`m` be a vertex at which `c` is maximal on `P`. From every vertex a path of edges on which `c`
increases strictly leads to `m`, and every such path that does not end in `m` can be continued. -/
theorem page_82_increasing_paths (hP : IsPolytope P) {c : E →ₗ[ℝ] ℝ} (hc : InGeneralPosition c P)
    {m : P.extremePoints ℝ} (hm : ∀ x ∈ P, c x ≤ c m) (v : P.extremePoints ℝ) :
    Relation.ReflTransGen (InducedOrientation c P) v m ∧
      (v ≠ m → ∃ w, InducedOrientation c P v w) := by
  have step : ∀ v, v ≠ m → ∃ w, InducedOrientation c P v w := by
    intro v hvm
    have hlt : c v < c m := (hm v (extremePoints_subset v.2)).lt_of_ne
      (hc v v.2 m m.2 fun h => hvm (Subtype.ext h))
    obtain ⟨w, hw, hvw⟩ := exists_adj_lt hP v.2 c (extremePoints_subset m.2) hlt
    exact ⟨⟨w, hw.1⟩, graph_adj_iff_mem_neighbors.2 hw, hvw⟩
  refine ⟨?_, step v⟩
  have : Finite (P.extremePoints ℝ) := hP.extremePoints_finite
  have hwf : WellFounded fun a b : P.extremePoints ℝ => c b < c a :=
    Finite.wellFounded_of_trans_of_irrefl (r := fun a b : P.extremePoints ℝ => c b < c a)
  induction v using hwf.induction with
  | _ v ih =>
    rcases eq_or_ne v m with rfl | hvm
    · exact .refl
    · obtain ⟨w, hw⟩ := step v hvm
      exact .head hw (ih w hw.2)

end LecturesOnPolytopes

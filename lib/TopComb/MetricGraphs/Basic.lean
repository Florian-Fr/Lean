module

public import TopComb.LengthStructures.LocalProperties
public import TopComb.MetricGluing.Bouquet
public import TopComb.MetricGraphs.Walks

/-!
# Metric graphs

Let `Γ : Multigraph V E` be a graph and let `ℓ e ≥ 0` be a length for every edge `e`. The *metric
graph* `MetricGraph Γ ℓ` is obtained from the disjoint union of the points of `V` and of the
segments `[0, ℓ e]` by gluing the ends of the segments to the vertices; it is a metric quotient in
the sense of `TopComb.MetricGluing.MetricQuotient`. So it is an extended metric space and a length
space. `MetricGraph.vertex Γ ℓ v` is the point of a vertex, and `MetricGraph.point Γ ℓ e t` is the
point with the parameter `t ∈ [0, ℓ e]` of an edge.

* `MetricGraph.edist_vertex_vertex`: the distance of two vertices is the infimum of the lengths of
  the walks between them.
* `MetricGraph.edist_point_vertex`, `MetricGraph.edist_point_point`,
  `MetricGraph.edist_point_point_of_ne`: the distances of all points.
* `MetricGraph.edist_point_point_of_le`: the edge `e` is embedded isometrically at distances at most
  `ℓ e / 2`; `MetricGraph.eVariationOn_point`: its length as a curve is `ℓ e`.
* `MetricGraph.lift`: maps from a metric graph.

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, AMS, 2001, Section 3.2.2.
-/

@[expose] public section

noncomputable section

open Set TauCeti Metric TopComb.LengthStructures TopComb.MetricGluing
open scoped ENNReal NNReal Topology

namespace TopComb.MetricGraphs

variable {V E : Type*} {Γ : Multigraph V E} {ℓ : E → ℝ≥0}

/-! ### The space -/

variable (ℓ) in
/-- The lengths of the pieces of a metric graph: one segment of length `0` for each vertex and the
segment `[0, ℓ e]` for each edge. -/
def pieceLength (V : Type*) {E : Type*} (ℓ : E → ℝ≥0) : V ⊕ E → ℝ≥0 := Sum.elim (fun _ => 0) ℓ

@[simp] theorem pieceLength_inl (v : V) : pieceLength V ℓ (.inl v) = 0 := rfl

@[simp] theorem pieceLength_inr (e : E) : pieceLength V ℓ (.inr e) = ℓ e := rfl

variable (V ℓ) in
/-- The point `v` in the disjoint union of points and segments. -/
def vertexPiece (v : V) : Segments (pieceLength V ℓ) := .mk (.inl v) (leftEnd _ _)

variable (V ℓ) in
/-- The point `t` of the segment `[0, ℓ e]` in the disjoint union of points and segments. For
`t < 0` and `t > ℓ e` it is an end of the segment. -/
def edgePiece (e : E) (t : ℝ) : Segments (pieceLength V ℓ) :=
  .mk (.inr e) (projIcc (0 : ℝ) (pieceLength V ℓ (.inr e)) (NNReal.coe_nonneg _) t)

theorem edgePiece_of_mem (e : E) {t : ℝ} (ht : t ∈ Icc 0 (ℓ e : ℝ)) :
    edgePiece V ℓ e t = .mk (.inr e) ⟨t, ht⟩ :=
  congrArg _ (projIcc_of_mem _ ht)

theorem lipschitzWith_edgePiece (e : E) : LipschitzWith 1 (edgePiece V ℓ e) := by
  have h := (DisjointUnion.isometry_mk (X := fun i => Icc (0 : ℝ) (pieceLength V ℓ i))
    (.inr e)).lipschitzWith.comp (LipschitzWith.projIcc (NNReal.coe_nonneg _))
  rwa [mul_one] at h

variable (ℓ) in
/-- The parameter of an end of the segment `[0, ℓ e]`. -/
def endParam (e : E) (b : Bool) : ℝ := if b then ℓ e else 0

@[simp] theorem endParam_false (e : E) : endParam ℓ e false = 0 := rfl

@[simp] theorem endParam_true (e : E) : endParam ℓ e true = ℓ e := rfl

theorem endParam_mem (e : E) (b : Bool) : endParam ℓ e b ∈ Icc 0 (ℓ e : ℝ) := by
  cases b <;> simp

variable (Γ ℓ) in
/-- The relation that identifies the ends of the segments with the vertices. -/
inductive endRel : Segments (pieceLength V ℓ) → Segments (pieceLength V ℓ) → Prop
  | mk (e : E) (b : Bool) :
      endRel (edgePiece V ℓ e (endParam ℓ e b)) (vertexPiece V ℓ (Γ.ends e b))

variable (Γ ℓ) in
/-- The **metric graph** of a graph `Γ` with the edge lengths `ℓ` (D. Burago, Y. Burago, S. Ivanov,
*A Course in Metric Geometry*, 2001, Definition 3.2.9): the disjoint union of the points of `V` and
of the segments `[0, ℓ e]`, glued along the ends of the segments. It is an extended metric space;
two points have distance `∞` if and only if they lie in different components. -/
abbrev MetricGraph : Type _ := MetricQuotient (endRel Γ ℓ)

namespace MetricGraph

variable (Γ ℓ) in
/-- The point of the metric graph that belongs to a vertex. -/
def vertex (v : V) : MetricGraph Γ ℓ := MetricQuotient.mk _ (vertexPiece V ℓ v)

variable (Γ ℓ) in
/-- The point of the edge `e` with the parameter `t`. For `t < 0` and `t > ℓ e` it is an end of the
edge. -/
def point (e : E) (t : ℝ) : MetricGraph Γ ℓ := MetricQuotient.mk _ (edgePiece V ℓ e t)

theorem point_endParam (e : E) (b : Bool) :
    point Γ ℓ e (endParam ℓ e b) = vertex Γ ℓ (Γ.ends e b) :=
  MetricQuotient.mk_eq_of_rel (.mk e b)

@[simp] theorem point_zero (e : E) : point Γ ℓ e 0 = vertex Γ ℓ (Γ.ends e false) :=
  point_endParam e false

@[simp] theorem point_length (e : E) : point Γ ℓ e (ℓ e) = vertex Γ ℓ (Γ.ends e true) :=
  point_endParam e true

/-- Every point is a vertex or a point of an edge. -/
@[elab_as_elim]
theorem ind {P : MetricGraph Γ ℓ → Prop} (hV : ∀ v, P (vertex Γ ℓ v))
    (hE : ∀ e, ∀ t ∈ Icc 0 (ℓ e : ℝ), P (point Γ ℓ e t)) (x : MetricGraph Γ ℓ) : P x := by
  obtain ⟨⟨i, t⟩, rfl⟩ := MetricQuotient.mk_surjective x
  rcases i with v | e
  · have h : t = leftEnd (pieceLength V ℓ) (.inl v) := Subsingleton.elim (α := Icc (0 : ℝ) 0) _ _
    subst h
    exact hV v
  · have h := hE e t t.2
    rwa [point, edgePiece_of_mem e t.2] at h

/-- Every point is a vertex or lies in the interior of an edge. -/
theorem eq_vertex_or_eq_point (x : MetricGraph Γ ℓ) :
    (∃ v, x = vertex Γ ℓ v) ∨ ∃ e, ∃ t ∈ Ioo 0 (ℓ e : ℝ), x = point Γ ℓ e t := by
  induction x using ind with
  | hV v => exact .inl ⟨v, rfl⟩
  | hE e t ht =>
    rcases ht.1.eq_or_lt with rfl | h0
    · exact .inl ⟨_, point_zero e⟩
    rcases ht.2.eq_or_lt with rfl | h1
    · exact .inl ⟨_, point_length e⟩
    · exact .inr ⟨e, t, ⟨h0, h1⟩, rfl⟩

end MetricGraph

/-! ### The distance -/

variable (Γ) in
/-- The distance of a point of a piece from the vertex `w`. -/
private def vertexCost : Segments (pieceLength V ℓ) → V → ℝ≥0∞
  | ⟨.inl v, _⟩, w => vertexEDist Γ ℓ v w
  | ⟨.inr e, t⟩, w => min (ENNReal.ofReal t.1 + vertexEDist Γ ℓ (Γ.ends e false) w)
      (ENNReal.ofReal (ℓ e - t.1) + vertexEDist Γ ℓ (Γ.ends e true) w)

private theorem edist_piece (i : V ⊕ E) (s t : Icc (0 : ℝ) (pieceLength V ℓ i)) :
    edist (DisjointUnion.mk (X := fun i => Icc (0 : ℝ) (pieceLength V ℓ i)) i s) (.mk i t) =
      ENNReal.ofReal |s.1 - t.1| := by
  rw [DisjointUnion.edist_mk, Subtype.edist_eq, edist_dist, Real.dist_eq]

private theorem vertexCost_le_add_edist (z z' : Segments (pieceLength V ℓ)) (w : V) :
    vertexCost Γ z' w ≤ vertexCost Γ z w + edist z z' := by
  obtain ⟨i, s⟩ := z
  obtain ⟨j, t⟩ := z'
  by_cases hij : i = j
  · subst hij
    have h1 := edist_piece i s t
    rw [show edist (α := Segments (pieceLength V ℓ)) ⟨i, s⟩ ⟨i, t⟩ = _ from h1]
    rcases i with v | e
    · exact le_self_add
    · have hs : (s.1 : ℝ) ≤ ℓ e := s.2.2
      have h2 : ENNReal.ofReal t.1 ≤ ENNReal.ofReal s.1 + ENNReal.ofReal |s.1 - t.1| := by
        rw [← ENNReal.ofReal_add s.2.1 (abs_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (by linarith [neg_abs_le (s.1 - t.1)])
      have h3 : ENNReal.ofReal (ℓ e - t.1) ≤
          ENNReal.ofReal (ℓ e - s.1) + ENNReal.ofReal |s.1 - t.1| := by
        rw [← ENNReal.ofReal_add (sub_nonneg.2 hs) (abs_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (by linarith [le_abs_self (s.1 - t.1)])
      simp only [vertexCost]
      rw [min_add, add_right_comm, add_right_comm (ENNReal.ofReal (ℓ e - s.1))]
      exact min_le_min (add_le_add h2 le_rfl) (add_le_add h3 le_rfl)
  · rw [show edist (α := Segments (pieceLength V ℓ)) ⟨i, s⟩ ⟨j, t⟩ = ∞ from
      DisjointUnion.edist_mk_of_ne (X := fun i => Icc (0 : ℝ) (pieceLength V ℓ i)) hij s t,
      add_top]
    exact le_top

private theorem vertexCost_edgePiece (e : E) {t : ℝ} (ht : t ∈ Icc 0 (ℓ e : ℝ)) (w : V) :
    vertexCost Γ (edgePiece V ℓ e t) w = min (ENNReal.ofReal t + vertexEDist Γ ℓ (Γ.ends e false) w)
      (ENNReal.ofReal (ℓ e - t) + vertexEDist Γ ℓ (Γ.ends e true) w) := by
  rw [edgePiece_of_mem e ht]
  rfl

private theorem vertexCost_endParam (e : E) (b : Bool) (w : V) :
    vertexCost Γ (edgePiece V ℓ e (endParam ℓ e b)) w = vertexEDist Γ ℓ (Γ.ends e b) w := by
  rw [vertexCost_edgePiece e (endParam_mem e b)]
  have h (b : Bool) : vertexEDist Γ ℓ (Γ.ends e b) w ≤
      ℓ e + vertexEDist Γ ℓ (Γ.ends e !b) w :=
    (vertexEDist_triangle _ (Γ.ends e !b) _).trans (add_le_add (vertexEDist_ends_le e b) le_rfl)
  cases b
  · simpa using h false
  · simpa using h true

private theorem vertexCost_triangle (z : Segments (pieceLength V ℓ)) (v w : V) :
    vertexCost Γ z w ≤ vertexCost Γ z v + vertexEDist Γ ℓ v w := by
  obtain ⟨v' | e, t⟩ := z
  · exact vertexEDist_triangle _ _ _
  · simp only [vertexCost]
    rw [min_add, add_assoc, add_assoc]
    exact min_le_min (add_le_add le_rfl (vertexEDist_triangle _ _ _))
      (add_le_add le_rfl (vertexEDist_triangle _ _ _))

variable (Γ) in
/-- The length of a shortest connection of two points of pieces that passes through a vertex. -/
private def through (z z' : Segments (pieceLength V ℓ)) : ℝ≥0∞ :=
  ⨅ w, vertexCost Γ z w + vertexCost Γ z' w

private theorem through_vertexPiece (z : Segments (pieceLength V ℓ)) (v : V) :
    through Γ z (vertexPiece V ℓ v) = vertexCost Γ z v := by
  refine le_antisymm (iInf_le_of_le v ?_) (le_iInf fun w => ?_)
  · exact (congrArg _ (vertexEDist_self v)).trans_le (add_zero _).le
  · refine (vertexCost_triangle z w v).trans ?_
    rw [vertexEDist_comm]
    rfl

private theorem through_edgePiece_left (e : E) {t : ℝ} (ht : t ∈ Icc 0 (ℓ e : ℝ))
    (z : Segments (pieceLength V ℓ)) : through Γ (edgePiece V ℓ e t) z =
      min (ENNReal.ofReal t + vertexCost Γ z (Γ.ends e false))
        (ENNReal.ofReal (ℓ e - t) + vertexCost Γ z (Γ.ends e true)) := by
  simp only [through, vertexCost_edgePiece e ht]
  refine le_antisymm (le_min ?_ ?_) (le_iInf fun w => ?_)
  · refine (iInf_le _ (Γ.ends e false)).trans (add_le_add ((min_le_left _ _).trans_eq ?_) le_rfl)
    rw [vertexEDist_self, add_zero]
  · refine (iInf_le _ (Γ.ends e true)).trans (add_le_add ((min_le_right _ _).trans_eq ?_) le_rfl)
    rw [vertexEDist_self, add_zero]
  · rw [min_add, add_assoc, add_assoc]
    refine min_le_min (add_le_add le_rfl ?_) (add_le_add le_rfl ?_) <;>
    · refine (vertexCost_triangle z w _).trans ?_
      rw [vertexEDist_comm, add_comm]

private theorem through_comm (z z' : Segments (pieceLength V ℓ)) :
    through Γ z z' = through Γ z' z := by
  simp only [through, add_comm]

private theorem edist_vertexPiece_le (u v : V) :
    edist (MetricGraph.vertex Γ ℓ u) (MetricGraph.vertex Γ ℓ v) ≤ vertexEDist Γ ℓ u v := by
  refine edist_le_vertexEDist (fun e => ?_) u v
  rw [← MetricGraph.point_zero, ← MetricGraph.point_length]
  refine (gluingEDist_le_edist _ _ _).trans ?_
  refine (congrArg₂ edist (edgePiece_of_mem e (endParam_mem (ℓ := ℓ) e false))
    (edgePiece_of_mem e (endParam_mem (ℓ := ℓ) e true))).trans_le ?_
  rw [edist_piece]
  simp

private theorem edist_mk_vertex_le (z : Segments (pieceLength V ℓ)) (w : V) :
    edist (MetricQuotient.mk (endRel Γ ℓ) z) (MetricGraph.vertex Γ ℓ w) ≤ vertexCost Γ z w := by
  obtain ⟨v | e, t⟩ := z
  · have h : t = leftEnd (pieceLength V ℓ) (.inl v) := Subsingleton.elim (α := Icc (0 : ℝ) 0) _ _
    subst h
    exact edist_vertexPiece_le v w
  · have key (b : Bool) : edist (MetricQuotient.mk (endRel Γ ℓ) ⟨.inr e, t⟩)
        (MetricGraph.vertex Γ ℓ w) ≤ ENNReal.ofReal |t.1 - endParam ℓ e b| +
          vertexEDist Γ ℓ (Γ.ends e b) w := by
      refine (edist_triangle _ (MetricGraph.vertex Γ ℓ (Γ.ends e b)) _).trans
        (add_le_add ?_ (edist_vertexPiece_le _ _))
      rw [← MetricGraph.point_endParam]
      refine (gluingEDist_le_edist _ _ _).trans ?_
      rw [edgePiece_of_mem e (endParam_mem e b)]
      exact (edist_piece (.inr e) t ⟨_, endParam_mem (ℓ := ℓ) e b⟩).le
    refine le_min ?_ ?_
    · simpa [abs_of_nonneg t.2.1] using key false
    · have h := key true
      have h5 : (t.1 : ℝ) ≤ ℓ e := t.2.2
      rwa [endParam_true, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h5)] at h

private theorem through_le_edist_of_endRel {z z' : Segments (pieceLength V ℓ)}
    (x : Segments (pieceLength V ℓ)) (h : endRel Γ ℓ z z') :
    through Γ x z = through Γ x z' ∧ through Γ x z ≤ edist x z ∧ through Γ x z' ≤ edist x z' := by
  obtain ⟨e, b⟩ := h
  have h0 : through Γ x (edgePiece V ℓ e (endParam ℓ e b)) =
      through Γ x (vertexPiece V ℓ (Γ.ends e b)) :=
    iInf_congr fun w => congrArg _ (vertexCost_endParam e b w)
  refine ⟨h0, ?_, ?_⟩
  · rw [h0, through_vertexPiece, edist_comm]
    have h1 := vertexCost_le_add_edist (Γ := Γ) (edgePiece V ℓ e (endParam ℓ e b)) x (Γ.ends e b)
    rwa [vertexCost_endParam, vertexEDist_self, zero_add] at h1
  · rw [through_vertexPiece, edist_comm]
    have h1 := vertexCost_le_add_edist (Γ := Γ) (vertexPiece V ℓ (Γ.ends e b)) x (Γ.ends e b)
    rwa [show vertexCost Γ (vertexPiece V ℓ (Γ.ends e b)) (Γ.ends e b) = 0 from
      vertexEDist_self _, zero_add] at h1

/-- The gluing distance: either inside a piece or through a vertex. -/
private theorem gluingEDist_endRel (x y : Segments (pieceLength V ℓ)) :
    gluingEDist (endRel Γ ℓ) x y = min (edist x y) (through Γ x y) := by
  refine le_antisymm (le_min (gluingEDist_le_edist _ _ _) (le_iInf fun w => ?_)) ?_
  · refine (gluingEDist_triangle _ x (vertexPiece V ℓ w) y).trans
      (add_le_add (edist_mk_vertex_le x w) ?_)
    rw [gluingEDist_comm]
    exact edist_mk_vertex_le y w
  · by_contra! hlt
    let P (z : Segments (pieceLength V ℓ)) (c : ℝ≥0∞) : Prop :=
      min (edist x z) (through Γ x z) ≤ c
    have h0 : P x 0 := by simp [P]
    have hr (z z' : Segments (pieceLength V ℓ)) (c : ℝ≥0∞) (h : endRel Γ ℓ z z') (hP : P z c) :
        P z' c := by
      obtain ⟨h1, h2, h3⟩ := through_le_edist_of_endRel x h
      change min _ _ ≤ _
      rwa [min_eq_right h3, ← h1, ← min_eq_right h2]
    have hr' (z z' : Segments (pieceLength V ℓ)) (c : ℝ≥0∞) (h : endRel Γ ℓ z' z) (hP : P z c) :
        P z' c := by
      obtain ⟨h1, h2, h3⟩ := through_le_edist_of_endRel x h
      change min _ _ ≤ _
      rwa [min_eq_right h2, h1, ← min_eq_right h3]
    have hd (z z' : Segments (pieceLength V ℓ)) (c : ℝ≥0∞) (hP : P z c) :
        P z' (c + edist z z') := by
      refine le_trans ?_ (add_le_add hP le_rfl)
      rw [← min_add_add_right]
      refine min_le_min (edist_triangle _ _ _) ?_
      rw [through, through, ENNReal.iInf_add]
      refine iInf_mono fun w => ?_
      rw [add_assoc]
      exact add_le_add le_rfl (vertexCost_le_add_edist z z' w)
    obtain ⟨c, hc, hP⟩ := exists_lt_of_gluingEDist_lt h0 hr hr' hd hlt
    exact hc.not_ge hP

namespace MetricGraph

/-- **The distance of two vertices** is the infimum of the lengths of the walks between them
(D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Exercise 3.2.10). -/
@[simp] theorem edist_vertex_vertex (u v : V) :
    edist (vertex Γ ℓ u) (vertex Γ ℓ v) = vertexEDist Γ ℓ u v := by
  refine (edist_vertexPiece_le u v).antisymm ?_
  rw [vertex, vertex, MetricQuotient.edist_mk, gluingEDist_endRel, through_vertexPiece]
  refine le_min ?_ le_rfl
  by_cases h : u = v
  · simp [h]
  · rw [vertexPiece, vertexPiece, DisjointUnion.edist_mk_of_ne (by simpa using h)]
    exact le_top

private theorem edist_mk_vertex (z : Segments (pieceLength V ℓ)) (w : V) :
    edist (MetricQuotient.mk (endRel Γ ℓ) z) (vertex Γ ℓ w) = vertexCost Γ z w := by
  refine (edist_mk_vertex_le z w).antisymm ?_
  rw [vertex, MetricQuotient.edist_mk, gluingEDist_endRel, through_vertexPiece]
  refine le_min ?_ le_rfl
  have h := vertexCost_le_add_edist (Γ := Γ) (vertexPiece V ℓ w) z w
  rwa [show vertexCost Γ (vertexPiece V ℓ w) w = 0 from vertexEDist_self _, zero_add,
    edist_comm] at h

/-- **The distance of a point of an edge from a vertex**: a shortest connection goes through one of
the two ends of the edge. -/
theorem edist_point_vertex (e : E) {t : ℝ} (ht : t ∈ Icc 0 (ℓ e : ℝ)) (w : V) :
    edist (point Γ ℓ e t) (vertex Γ ℓ w) =
      min (ENNReal.ofReal t + vertexEDist Γ ℓ (Γ.ends e false) w)
        (ENNReal.ofReal (ℓ e - t) + vertexEDist Γ ℓ (Γ.ends e true) w) := by
  rw [point, edist_mk_vertex, vertexCost_edgePiece e ht]

private theorem through_edgePiece (e e' : E) {s t : ℝ} (hs : s ∈ Icc 0 (ℓ e : ℝ)) :
    through Γ (edgePiece V ℓ e s) (edgePiece V ℓ e' t) =
      min (ENNReal.ofReal s + edist (vertex Γ ℓ (Γ.ends e false)) (point Γ ℓ e' t))
        (ENNReal.ofReal (ℓ e - s) + edist (vertex Γ ℓ (Γ.ends e true)) (point Γ ℓ e' t)) := by
  rw [through_edgePiece_left e hs, edist_comm, edist_comm (vertex Γ ℓ (Γ.ends e true)), point,
    edist_mk_vertex, edist_mk_vertex]

/-- **The distance of two points of the same edge**: a shortest connection stays in the edge or goes
through one of its ends. -/
theorem edist_point_point (e : E) {s t : ℝ} (hs : s ∈ Icc 0 (ℓ e : ℝ)) (ht : t ∈ Icc 0 (ℓ e : ℝ)) :
    edist (point Γ ℓ e s) (point Γ ℓ e t) = min (ENNReal.ofReal |s - t|)
      (min (ENNReal.ofReal s + edist (vertex Γ ℓ (Γ.ends e false)) (point Γ ℓ e t))
        (ENNReal.ofReal (ℓ e - s) + edist (vertex Γ ℓ (Γ.ends e true)) (point Γ ℓ e t))) := by
  rw [point, point, MetricQuotient.edist_mk, gluingEDist_endRel, through_edgePiece e e hs]
  congr 1
  rw [edgePiece_of_mem e hs, edgePiece_of_mem e ht, edist_piece]

/-- **The distance of points of different edges**: a shortest connection goes through one of the
ends of the first edge. -/
theorem edist_point_point_of_ne {e e' : E} (h : e ≠ e') {s : ℝ} (hs : s ∈ Icc 0 (ℓ e : ℝ)) (t : ℝ) :
    edist (point Γ ℓ e s) (point Γ ℓ e' t) =
      min (ENNReal.ofReal s + edist (vertex Γ ℓ (Γ.ends e false)) (point Γ ℓ e' t))
        (ENNReal.ofReal (ℓ e - s) + edist (vertex Γ ℓ (Γ.ends e true)) (point Γ ℓ e' t)) := by
  rw [point, point, MetricQuotient.edist_mk, gluingEDist_endRel, through_edgePiece e e' hs]
  refine min_eq_right (le_top.trans_eq ?_)
  rw [edgePiece, edgePiece, DisjointUnion.edist_mk_of_ne (by simpa using h)]

/-! ### The edges as curves -/

theorem edist_point_point_le (e : E) (s t : ℝ) :
    edist (point Γ ℓ e s) (point Γ ℓ e t) ≤ edist s t := by
  refine (gluingEDist_le_edist _ _ _).trans ?_
  refine (DisjointUnion.edist_mk (X := fun i => Icc (0 : ℝ) (pieceLength V ℓ i)) _ _ _).trans_le ?_
  simpa using LipschitzWith.projIcc (NNReal.coe_nonneg (pieceLength V ℓ (.inr e))) s t

theorem lipschitzWith_point (e : E) : LipschitzWith 1 (point Γ ℓ e) := fun s t => by
  simpa using edist_point_point_le e s t

@[fun_prop]
theorem continuous_point (e : E) : Continuous (point Γ ℓ e) := (lipschitzWith_point e).continuous

theorem edist_vertex_point_le (e : E) (t : ℝ) (b : Bool) :
    edist (vertex Γ ℓ (Γ.ends e b)) (point Γ ℓ e t) ≤ ENNReal.ofReal |t - endParam ℓ e b| := by
  rw [← point_endParam, abs_sub_comm, ← Real.dist_eq, ← edist_dist]
  exact edist_point_point_le e _ _

/-- **Edges are embedded isometrically at small distances**: two points of the edge `e` whose
parameters differ by at most `ℓ e / 2` have the distance `|s - t|`. -/
theorem edist_point_point_of_le (e : E) {s t : ℝ} (hs : s ∈ Icc 0 (ℓ e : ℝ))
    (ht : t ∈ Icc 0 (ℓ e : ℝ)) (h : 2 * |s - t| ≤ ℓ e) :
    edist (point Γ ℓ e s) (point Γ ℓ e t) = ENNReal.ofReal |s - t| := by
  rw [edist_point_point e hs ht, min_eq_left]
  rw [edist_comm, edist_point_vertex e ht, edist_comm (vertex Γ ℓ (Γ.ends e true)),
    edist_point_vertex e ht]
  have h0 := abs_le.1 (le_refl |s - t|)
  have key {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (c : ℝ≥0∞) (hab : |s - t| ≤ a + b) :
      ENNReal.ofReal |s - t| ≤ ENNReal.ofReal a + (ENNReal.ofReal b + c) := by
    rw [← add_assoc, ← ENNReal.ofReal_add ha hb]
    exact (ENNReal.ofReal_le_ofReal hab).trans le_self_add
  have h1 : |s - t| ≤ s + t := abs_le.2 ⟨by linarith [hs.1, ht.1], by linarith [hs.1, ht.1]⟩
  have h2 : |s - t| ≤ (ℓ e - s) + (ℓ e - t) :=
    abs_le.2 ⟨by linarith [hs.2, ht.2], by linarith [hs.2, ht.2]⟩
  refine le_min ?_ ?_ <;> rw [← min_add_add_left] <;> refine le_min ?_ ?_
  · exact key hs.1 ht.1 _ h1
  · exact key hs.1 (sub_nonneg.2 ht.2) _ (by linarith)
  · exact key (sub_nonneg.2 hs.2) ht.1 _ (by linarith)
  · exact key (sub_nonneg.2 hs.2) (sub_nonneg.2 ht.2) _ h2

/-- An edge has length `t - s` between the parameters `s ≤ t`. -/
theorem eVariationOn_point_Icc (e : E) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ ℓ e) :
    eVariationOn (point Γ ℓ e) (Icc s t) = ENNReal.ofReal (t - s) := by
  have key {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ ℓ e) (h : 2 * (b - a) ≤ ℓ e) :
      eVariationOn (point Γ ℓ e) (Icc a b) = ENNReal.ofReal (b - a) := by
    refine le_antisymm ?_ ?_
    · have h1 := ((lipschitzWith_point (Γ := Γ) (ℓ := ℓ) e).lipschitzOnWith
        (s := Icc a b)).comp_eVariationOn_le (mapsTo_id _)
      rw [eVariationOn_id_Icc] at h1
      simpa using h1
    · have h1 := eVariationOn.edist_le (point Γ ℓ e) (left_mem_Icc.2 hab) (right_mem_Icc.2 hab)
      have h2 : |a - b| = b - a := by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hab)]
      rwa [edist_point_point_of_le e ⟨ha, hab.trans hb⟩ ⟨ha.trans hab, hb⟩ (by rwa [h2]),
        h2] at h1
  set m := (s + t) / 2 with hm
  have hsm : s ≤ m := by linarith
  have hmt : m ≤ t := by linarith
  have h := eVariationOn.Icc_add_Icc (point Γ ℓ e) (s := univ) hsm hmt (mem_univ _)
  simp only [univ_inter] at h
  rw [← h, key hs hsm (by linarith) (by linarith), key (by linarith) hmt ht (by linarith),
    ← ENNReal.ofReal_add (by linarith) (by linarith)]
  congr 1
  ring

/-- **The length of an edge as a curve** is the length of its segment (D. Burago, Y. Burago,
S. Ivanov, *A Course in Metric Geometry*, 2001, Exercise 3.2.14). -/
theorem eVariationOn_point (e : E) :
    eVariationOn (point Γ ℓ e) (Icc 0 (ℓ e)) = ℓ e := by
  have h := eVariationOn_point_Icc (Γ := Γ) (ℓ := ℓ) e le_rfl (NNReal.coe_nonneg _) le_rfl
  rwa [sub_zero, ENNReal.ofReal_coe_nnreal] at h

/-! ### Maps from a metric graph -/

section Lift

variable {X : Type*}

/-- The map on the disjoint union of the pieces that is given by maps on the pieces. -/
def pieceMap (f : V → X) (g : E → ℝ → X) : Segments (pieceLength V ℓ) → X
  | ⟨.inl v, _⟩ => f v
  | ⟨.inr e, t⟩ => g e t.1

theorem pieceMap_edgePiece (f : V → X) (g : E → ℝ → X) (e : E) {t : ℝ}
    (ht : t ∈ Icc 0 (ℓ e : ℝ)) : pieceMap (ℓ := ℓ) f g (edgePiece V ℓ e t) = g e t := by
  rw [edgePiece_of_mem e ht]
  rfl

variable [EMetricSpace X]

theorem lipschitzWith_pieceMap {f : V → X} {g : E → ℝ → X}
    (hg : ∀ e, LipschitzOnWith 1 (g e) (Icc 0 (ℓ e))) :
    LipschitzWith 1 (pieceMap (ℓ := ℓ) f g) := by
  refine DisjointUnion.lipschitzWith_one_iff.2 fun i => ?_
  rcases i with v | e
  · exact LipschitzWith.of_edist_le fun _ _ => (edist_self (f v)).trans_le zero_le
  · exact fun s t => hg e s.2 t.2

variable (Γ ℓ) in
/-- **Maps from a metric graph.** Images `f v` of the vertices and curves `g e` that do not increase
distances, with the ends `f (ends e false)` and `f (ends e true)`, define a map that does not
increase distances. -/
def lift (f : V → X) (g : E → ℝ → X) (hg : ∀ e, LipschitzOnWith 1 (g e) (Icc 0 (ℓ e)))
    (h0 : ∀ e, g e 0 = f (Γ.ends e false)) (h1 : ∀ e, g e (ℓ e) = f (Γ.ends e true)) :
    MetricGraph Γ ℓ → X :=
  MetricQuotient.lift (pieceMap f g) (lipschitzWith_pieceMap hg) (by
    rintro _ _ ⟨e, b⟩
    rw [pieceMap_edgePiece f g e (endParam_mem e b)]
    cases b
    · exact h0 e
    · exact h1 e)

variable {f : V → X} {g : E → ℝ → X} {hg : ∀ e, LipschitzOnWith 1 (g e) (Icc 0 (ℓ e))}
  {h0 : ∀ e, g e 0 = f (Γ.ends e false)} {h1 : ∀ e, g e (ℓ e) = f (Γ.ends e true)}

@[simp] theorem lift_vertex (v : V) : lift Γ ℓ f g hg h0 h1 (vertex Γ ℓ v) = f v := rfl

theorem lift_point (e : E) {t : ℝ} (ht : t ∈ Icc 0 (ℓ e : ℝ)) :
    lift Γ ℓ f g hg h0 h1 (point Γ ℓ e t) = g e t :=
  pieceMap_edgePiece f g e ht

theorem lipschitzWith_lift : LipschitzWith 1 (lift Γ ℓ f g hg h0 h1) :=
  MetricQuotient.lipschitzWith_lift _ _

end Lift

/-! ### Finite distances, and points near the vertices -/

/-- Every point of an edge has distance at most `ℓ e / 2` from one of the ends of the edge. -/
theorem exists_edist_point_vertex_le (e : E) {t : ℝ} (ht : t ∈ Icc 0 (ℓ e : ℝ)) :
    ∃ b, edist (vertex Γ ℓ (Γ.ends e b)) (point Γ ℓ e t) ≤ (ℓ e / 2 : ℝ≥0) := by
  have h (b : Bool) (hb : |t - endParam ℓ e b| ≤ ℓ e / 2) :
      edist (vertex Γ ℓ (Γ.ends e b)) (point Γ ℓ e t) ≤ (ℓ e / 2 : ℝ≥0) := by
    refine (edist_vertex_point_le e t b).trans ?_
    rw [← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal (by simpa using hb)
  rcases le_total t (ℓ e / 2) with h' | h'
  · exact ⟨false, h false (by rw [endParam_false, sub_zero, abs_of_nonneg ht.1]; exact h')⟩
  · exact ⟨true, h true (by
      rw [endParam_true, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 ht.2)]; linarith)⟩

/-- If all edges have length at most `L`, then every point has distance at most `L / 2` from a
vertex. -/
theorem exists_edist_vertex_le {L : ℝ≥0} (hL : ∀ e, ℓ e ≤ L) (x : MetricGraph Γ ℓ) :
    ∃ v, edist (vertex Γ ℓ v) x ≤ (L / 2 : ℝ≥0) := by
  induction x using ind with
  | hV v => exact ⟨v, by simp⟩
  | hE e t ht =>
    obtain ⟨b, hb⟩ := exists_edist_point_vertex_le (Γ := Γ) e ht
    refine ⟨_, hb.trans (ENNReal.coe_le_coe.2 ?_)⟩
    gcongr
    exact hL e

/-- Every point has finite distance from a vertex. -/
theorem exists_edist_vertex_ne_top (x : MetricGraph Γ ℓ) : ∃ v, edist (vertex Γ ℓ v) x ≠ ∞ := by
  induction x using ind with
  | hV v => exact ⟨v, by simp⟩
  | hE e t ht =>
    obtain ⟨b, hb⟩ := exists_edist_point_vertex_le (Γ := Γ) e ht
    exact ⟨_, ne_top_of_le_ne_top ENNReal.coe_ne_top hb⟩

/-- **All distances are finite** if any two vertices are joined by a walk. -/
theorem edist_ne_top (h : ∀ u v, ∃ L, IsWalk Γ u L v) (x y : MetricGraph Γ ℓ) :
    edist x y ≠ ∞ := by
  obtain ⟨u, hu⟩ := exists_edist_vertex_ne_top x
  obtain ⟨v, hv⟩ := exists_edist_vertex_ne_top y
  have huv : edist (vertex Γ ℓ u) (vertex Γ ℓ v) ≠ ∞ := by
    rw [edist_vertex_vertex]
    exact vertexEDist_ne_top_iff.2 (h u v)
  refine ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2
    ⟨edist_comm x _ ▸ hu, huv⟩, hv⟩) (edist_triangle4 x (vertex Γ ℓ u) (vertex Γ ℓ v) y)

/-- **The distances are finite if and only if the graph is connected**: any two vertices are joined
by a walk. -/
theorem forall_edist_ne_top_iff : (∀ x y : MetricGraph Γ ℓ, edist x y ≠ ∞) ↔
    ∀ u v, ∃ L, IsWalk Γ u L v := by
  refine ⟨fun h u v => ?_, edist_ne_top⟩
  have := h (vertex Γ ℓ u) (vertex Γ ℓ v)
  rwa [edist_vertex_vertex, vertexEDist_ne_top_iff] at this

variable (Γ ℓ) in
/-- A connected metric graph as a metric space, with the topology and the extended distance that it
has as a metric quotient. -/
@[instance_reducible]
def metricSpace (h : IsConnected Γ) : MetricSpace (MetricGraph Γ ℓ) :=
  EMetricSpace.toMetricSpace (edist_ne_top h.exists_isWalk)

/-- **A metric graph is a length space.** -/
instance instIsLengthSpace : IsLengthSpace (MetricGraph Γ ℓ) := by
  have (i : V ⊕ E) : IsGeodesicSpace (Icc (0 : ℝ) (pieceLength V ℓ i)) :=
    isGeodesicSpace_of_convex (convex_Icc _ _)
  exact MetricQuotient.instIsLengthSpace

instance [Nonempty V] : Nonempty (MetricGraph Γ ℓ) := .map (vertex Γ ℓ) ‹_›

end MetricGraph

end TopComb.MetricGraphs

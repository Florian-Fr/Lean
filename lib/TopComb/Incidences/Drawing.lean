module

public import TopComb.Planar.FiveColorPlane

@[expose] public section

/-!
# Drawings of graphs with crossings

* `TopComb.Incidences.CrossingDrawing ends X`: a **drawing** in a space `X`, in which edges may
  cross, of the multigraph with the edges `E` and the ends `ends : E → Sym2 V`. The vertices are
  different points; an edge is an arbitrary continuous curve that joins the points of its ends, is
  injective on the open interval, and whose interior avoids the points of the vertices. This is
  `TopComb.GraphDrawing` without the condition that the interiors of the edges are disjoint.
* `TopComb.Incidences.CrossingDrawing.Crosses`: two different edges *cross* if their interiors have
  a common point. `TopComb.Incidences.CrossingDrawing.crossingPairs`: the set of unordered pairs of
  edges that cross. A pair counts once, for any number of common points, so the number of these
  pairs is at most the number of crossings (`ncard_crossingPairs_le_sum`).
* `TopComb.Incidences.CrossingDrawing.toGraphDrawing`: a drawing without crossing pairs is a
  `GraphDrawing`.
* `TopComb.Incidences.CrossingDrawing.card_le_add_ncard_crossingPairs`: a drawing in the plane of a
  simple graph with `v` vertices and `e` edges has at least **`e - 3 v` crossing pairs**; for `v ≥
  3` at least `e - (3 v - 6)`.

Two edges with a common end may cross. The property `TopComb.Incidences.CrossingDrawing.IsProper`
excludes this.
-/

noncomputable section

open Set Topology unitInterval

namespace TopComb.Incidences

universe u v w

variable {V : Type u} {E : Type v}

/-- **A drawing with crossings** of the multigraph `ends : E → Sym2 V` in a space `X`. -/
structure CrossingDrawing (ends : E → Sym2 V) (X : Type w) [TopologicalSpace X] where
  /-- The point of a vertex. -/
  point : V → X
  /-- The curve of an edge. -/
  arc : E → C(I, X)
  /-- Different vertices have different points. -/
  point_injective : Function.Injective point
  /-- The curve of an edge joins the points of its ends. -/
  arc_ends : ∀ e, s(arc e 0, arc e 1) = (ends e).map point
  /-- The curve of an edge is injective on the open interval. -/
  arc_injOn : ∀ e, InjOn (arc e) (Ioo 0 1)
  /-- The interior of an edge contains no vertex. -/
  arc_ne_point : ∀ e, ∀ t ∈ Ioo (0 : I) 1, ∀ v, arc e t ≠ point v

/-- A drawing without self-intersections is a drawing. -/
@[simps]
def ofGraphDrawing {ends : E → Sym2 V} {X : Type w} [TopologicalSpace X] (D : GraphDrawing ends X) :
    CrossingDrawing ends X where
  point := D.point
  arc := D.arc
  point_injective := D.point_injective
  arc_ends := D.arc_ends
  arc_injOn := D.arc_injOn
  arc_ne_point := D.arc_ne_point

namespace CrossingDrawing

variable {ends : E → Sym2 V} {X : Type w} [TopologicalSpace X] (D : CrossingDrawing ends X)

/-- The interior of an edge in the drawing. -/
def interior (e : E) : Set X :=
  D.arc e '' Ioo 0 1

/-- Two different edges *cross* if their interiors have a common point. -/
def Crosses (e e' : E) : Prop :=
  e ≠ e' ∧ (D.interior e ∩ D.interior e').Nonempty

variable {D} in
theorem Crosses.symm {e e' : E} (h : D.Crosses e e') : D.Crosses e' e :=
  ⟨h.1.symm, inter_comm (D.interior e) _ ▸ h.2⟩

/-- **The crossing pairs** of a drawing: the unordered pairs of different edges whose interiors have
a common point. -/
def crossingPairs : Set (Sym2 E) :=
  {z | Sym2.lift ⟨D.Crosses, fun _ _ => propext ⟨Crosses.symm, Crosses.symm⟩⟩ z}

variable {D}

@[simp]
theorem mk_mem_crossingPairs {e e' : E} : s(e, e') ∈ D.crossingPairs ↔ D.Crosses e e' :=
  Iff.rfl

variable (D) in
/-- A drawing is *proper* if edges with a common end do not cross. -/
def IsProper : Prop :=
  ∀ e e', D.Crosses e e' → ∀ v ∈ ends e, v ∉ ends e'

/-- The number of crossing pairs is at most the number of crossings: the sum over the pairs of
different edges of the number of common points of their interiors, if these numbers are finite. -/
theorem ncard_crossingPairs_le_sum (F : Finset (Sym2 E)) (hF : ↑F = D.crossingPairs)
    (h : ∀ e e', e ≠ e' → (D.interior e ∩ D.interior e').Finite) :
    D.crossingPairs.ncard ≤ ∑ z ∈ F, (Sym2.lift ⟨fun e e' => (D.interior e ∩ D.interior e').ncard,
      fun e e' => by simp only [inter_comm]⟩ z) := by
  rw [← hF, ncard_coe_finset, Finset.card_eq_sum_ones]
  refine Finset.sum_le_sum fun z hz => ?_
  have hz' : z ∈ D.crossingPairs := hF ▸ hz
  induction z using Sym2.ind with | _ e e' => ?_
  exact (ncard_pos (h e e' hz'.1)).2 hz'.2

/-- A drawing without crossing pairs is a drawing without self-intersections. -/
@[simps]
def toGraphDrawing (D : CrossingDrawing ends X) (h : D.crossingPairs = ∅) :
    GraphDrawing ends X where
  point := D.point
  arc := D.arc
  point_injective := D.point_injective
  arc_ends := D.arc_ends
  arc_injOn := D.arc_injOn
  arc_ne_point := D.arc_ne_point
  arc_ne_arc e e' he t ht t' ht' hc := by
    have : s(e, e') ∈ D.crossingPairs :=
      mk_mem_crossingPairs.2 ⟨he, _, mem_image_of_mem _ ht, hc ▸ mem_image_of_mem _ ht'⟩
    rw [h] at this
    exact this

theorem crossingPairs_ofGraphDrawing (D : GraphDrawing ends X) :
    (ofGraphDrawing D).crossingPairs = ∅ := by
  refine eq_empty_of_forall_notMem fun z hz => ?_
  induction z using Sym2.ind with | _ e e' => ?_
  obtain ⟨he, x, ⟨t, ht, rfl⟩, t', ht', h⟩ := hz
  exact D.arc_ne_arc e e' he t ht t' ht' h.symm

/-! ### Subgraphs -/

/-- **The drawing of a subgraph**: a multigraph `ends'` with injective maps of the vertices and of
the edges to those of `ends`, compatible with the ends. -/
@[simps]
def restrict (D : CrossingDrawing ends X) {V' E' : Type*} {ends' : E' → Sym2 V'} (i : V' → V)
    (j : E' → E) (hi : Function.Injective i) (h : ∀ e, ends (j e) = (ends' e).map i) :
    CrossingDrawing ends' X where
  point v := D.point (i v)
  arc e := D.arc (j e)
  point_injective := D.point_injective.comp hi
  arc_ends e := by rw [D.arc_ends, h, Sym2.map_map]; rfl
  arc_injOn e := D.arc_injOn (j e)
  arc_ne_point e t ht v := D.arc_ne_point (j e) t ht (i v)

section Restrict

variable {V' E' : Type*} {ends' : E' → Sym2 V'} {i : V' → V} {j : E' → E}
  (hi : Function.Injective i) (hj : Function.Injective j) (h : ∀ e, ends (j e) = (ends' e).map i)

include hj in
theorem crosses_restrict {e e' : E'} :
    (D.restrict i j hi h).Crosses e e' ↔ D.Crosses (j e) (j e') :=
  and_congr hj.ne_iff.symm Iff.rfl

include hj in
theorem crossingPairs_restrict :
    (D.restrict i j hi h).crossingPairs = Sym2.map j ⁻¹' D.crossingPairs := by
  ext z
  induction z using Sym2.ind with | _ e e' => ?_
  exact crosses_restrict hi hj h

include hj in
theorem IsProper.restrict (hD : D.IsProper) : (D.restrict i j hi h).IsProper :=
  fun e e' he v hv hv' => hD _ _ ((crosses_restrict hi hj h).1 he) (i v)
    (by rw [h]; exact Sym2.mem_map.2 ⟨v, hv, rfl⟩) (by rw [h]; exact Sym2.mem_map.2 ⟨v, hv', rfl⟩)

end Restrict

/-! ### Deletion of one edge from each crossing pair -/

/-- Deletion of one edge from each crossing pair of a finite multigraph leaves a set `S` of edges
without crossing pairs. -/
theorem exists_card_le_add [Finite E] (D : CrossingDrawing ends X) :
    ∃ S : Set E, Nat.card E ≤ S.ncard + D.crossingPairs.ncard ∧
      ∀ e ∈ S, ∀ e' ∈ S, ¬ D.Crosses e e' := by
  refine ⟨((fun z => (Quot.out z).1) '' D.crossingPairs)ᶜ, ?_, fun e he e' he' h => ?_⟩
  · have h1 := ncard_add_ncard_compl ((fun z => (Quot.out z).1) '' D.crossingPairs)
    have h2 := ncard_image_le (f := fun z : Sym2 E => (Quot.out z).1) (toFinite D.crossingPairs)
    omega
  · have h1 : (Quot.out s(e, e')).1 ∈ s(e, e') := by
      generalize hq : Quot.out s(e, e') = q
      have : s(q.1, q.2) = s(e, e') := hq ▸ Quot.out_eq _
      exact this ▸ Sym2.mem_mk_left _ _
    rcases Sym2.mem_iff.1 h1 with h2 | h2
    · exact he ⟨s(e, e'), h, h2⟩
    · exact he' ⟨s(e, e'), h, h2⟩

variable [Finite V] [Finite E]

omit [Finite E] in
/-- The number of edges of a multigraph without loops and parallel edges, as the number of edges of
a simple graph. -/
theorem _root_.TopComb.Incidences.card_le_ncard_edgeSet (hinj : Function.Injective ends)
    (hloop : ∀ e, ¬ (ends e).IsDiag) : Nat.card E ≤ (edgeGraph ends univ).edgeSet.ncard := by
  rw [← Nat.card_coe_set_eq]
  refine Nat.card_le_card_of_injective (fun e => ⟨ends e, ?_⟩) fun e e' h =>
    hinj (congrArg Subtype.val h)
  rw [edgeGraph, SimpleGraph.edgeSet_fromEdgeSet]
  exact ⟨⟨e, mem_univ e, rfl⟩, hloop e⟩

/-- **A drawing in the plane of a simple graph with `v ≥ 3` vertices and `e` edges has at least
`e - (3 v - 6)` crossing pairs.** The plane is any space homeomorphic to `ℂ`. -/
theorem card_add_six_le_add_ncard_crossingPairs (h : X ≃ₜ ℂ) (D : CrossingDrawing ends X)
    (hinj : Function.Injective ends) (hloop : ∀ e, ¬ (ends e).IsDiag) (hV : 3 ≤ Nat.card V) :
    Nat.card E + 6 ≤ 3 * Nat.card V + D.crossingPairs.ncard := by
  obtain ⟨S, hS, hSc⟩ := D.exists_card_le_add
  let D' := D.restrict (ends' := fun e : S => ends e) id Subtype.val Function.injective_id
    fun e => by rw [Sym2.map_id]; rfl
  have hD' : D'.crossingPairs = ∅ := by
    refine eq_empty_of_forall_notMem fun z hz => ?_
    induction z using Sym2.ind with | _ e e' => ?_
    exact hSc e e.2 e' e'.2 ((crosses_restrict _ Subtype.val_injective _).1 hz)
  have h1 := (D'.toGraphDrawing hD').ncard_edgeSet_add_six_le h (isMinorOf_refl _) hV
  have h2 := card_le_ncard_edgeSet (ends := fun e : S => ends e)
    (hinj.comp Subtype.val_injective) fun e => hloop e
  rw [Nat.card_coe_set_eq] at h2
  omega

/-- **A drawing in the plane of a simple graph with `v` vertices and `e` edges has at least
`e - 3 v` crossing pairs.** The plane is any space homeomorphic to `ℂ`. -/
theorem card_le_add_ncard_crossingPairs (h : X ≃ₜ ℂ) (D : CrossingDrawing ends X)
    (hinj : Function.Injective ends) (hloop : ∀ e, ¬ (ends e).IsDiag) :
    Nat.card E ≤ 3 * Nat.card V + D.crossingPairs.ncard := by
  classical
  rcases le_or_gt 3 (Nat.card V) with hV | hV
  · have := D.card_add_six_le_add_ncard_crossingPairs h hinj hloop hV
    omega
  · have : Fintype V := Fintype.ofFinite V
    refine le_add_right ((card_le_ncard_edgeSet hinj hloop).trans ?_)
    rw [← SimpleGraph.coe_edgeFinset, ncard_coe_finset]
    refine SimpleGraph.card_edgeFinset_le_card_choose_two.trans ?_
    rw [Nat.card_eq_fintype_card] at hV ⊢
    interval_cases Fintype.card V <;> simp [Nat.choose]

end CrossingDrawing

end TopComb.Incidences

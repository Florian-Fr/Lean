module

public import TopComb.Incidences.Drawing
public import TopComb.Planar.CompleteMinorFree
public import TopComb.Planar.FivePointCurves

@[expose] public section

/-!
# Weak drawings of graphs, and pairs of edges without a common end that meet

* `TopComb.Incidences.WeakDrawing ends X`: a **weak drawing** in a space `X` of the multigraph with
  the edges `E` and the ends `ends : E → Sym2 V`. A vertex is a point and an edge is a continuous
  curve that joins the points of its ends. Nothing else is assumed: a curve may have
  self-intersections and may pass through points of other vertices, and two curves may have any
  number of common points. `TopComb.Incidences.WeakDrawing.ofParam` is the weak drawing given by
  curves with real parameters, as for segments or arcs of circles.
* `TopComb.Incidences.WeakDrawing.meetingPairs`: the unordered pairs of edges without a common end
  whose curves have a common point.
* `TopComb.Incidences.CrossingDrawing.independentPairs`: the crossing pairs of edges without a
  common end of a drawing. These are the meeting pairs of the weak drawing
  `TopComb.Incidences.CrossingDrawing.toWeakDrawing`
  (`TopComb.Incidences.CrossingDrawing.meetingPairs_toWeakDrawing`).
* `TopComb.Incidences.WeakDrawing.meetingPairs_nonempty_of_isMinorOf`: if `K₅` is a minor of a
  graph, then every weak drawing in the plane has a meeting pair.
* `TopComb.Incidences.WeakDrawing.card_le_add_ncard_meetingPairs`: a weak drawing in the plane of a
  simple graph with `v` vertices and `e` edges has at least `e - 3 v` meeting pairs, and for `v ≥ 3`
  at least `e - (3 v - 6)` (`card_add_six_le_add_ncard_meetingPairs`).

In `TopComb.Incidences.CrossingDrawing.card_le_add_ncard_crossingPairs` edges with a common end
that cross are counted as well, so that the bounds here are stronger. The proof does not use planar
drawings: the branch sets of a minor `K₅` give five points and ten curves between them
(`TopComb.exists_disjoint_pairs_joinedIn`), and a graph without this minor has at most `3 v - 6`
edges (`TopComb.ncard_edgeSet_add_six_le_of_not_isMinorOf`).
-/

noncomputable section

open Set Topology unitInterval

namespace TopComb.Incidences

universe u v w

variable {V : Type u} {E : Type v}

/-- Two edges have no common end. -/
theorem forall_not_forall_mem_ends_iff {ends : E → Sym2 V} {e e' : E} :
    (∀ v, ¬ ∀ f ∈ s(e, e'), v ∈ ends f) ↔ ∀ v ∈ ends e, v ∉ ends e' := by
  simp only [Sym2.mem_iff, forall_eq_or_imp, forall_eq, not_and]

/-- **A weak drawing** of the multigraph `ends : E → Sym2 V` in a space `X`: points for the vertices
and arbitrary continuous curves between them for the edges. -/
structure WeakDrawing (ends : E → Sym2 V) (X : Type w) [TopologicalSpace X] where
  /-- The point of a vertex. -/
  point : V → X
  /-- The curve of an edge. -/
  arc : E → C(I, X)
  /-- The curve of an edge joins the points of its ends. -/
  arc_ends : ∀ e, s(arc e 0, arc e 1) = (ends e).map point

namespace WeakDrawing

variable {ends : E → Sym2 V} {X : Type w} [TopologicalSpace X]

/-- The curve of an edge, with its ends, as a set. -/
def curve (D : WeakDrawing ends X) (e : E) : Set X :=
  range (D.arc e)

/-- **The meeting pairs**: the unordered pairs of edges without a common end whose curves have a
common point. -/
def meetingPairs (D : WeakDrawing ends X) : Set (Sym2 E) :=
  {z | (∀ v, ¬ ∀ e ∈ z, v ∈ ends e) ∧ ∃ x, ∀ e ∈ z, x ∈ D.curve e}

variable {D : WeakDrawing ends X}

theorem mk_mem_meetingPairs {e e' : E} : s(e, e') ∈ D.meetingPairs ↔
    (∀ v ∈ ends e, v ∉ ends e') ∧ (D.curve e ∩ D.curve e').Nonempty :=
  and_congr forall_not_forall_mem_ends_iff (exists_congr fun x => by
    simp only [Sym2.mem_iff, forall_eq_or_imp, forall_eq, mem_inter_iff])

/-- The points of the ends of an edge lie on its curve. -/
theorem point_mem_curve {e : E} {v : V} (hv : v ∈ ends e) : D.point v ∈ D.curve e := by
  have h : D.point v ∈ s(D.arc e 0, D.arc e 1) := D.arc_ends e ▸ Sym2.mem_map.2 ⟨v, hv, rfl⟩
  rcases Sym2.mem_iff.1 h with h | h <;> exact ⟨_, h.symm⟩

/-- **A weak drawing given by curves with real parameters**: the edge `e` with the ends `a e` and
`b e` is the curve `γ e` on the interval `[s e, t e]`. -/
@[simps point]
def ofParam (p : V → X) (a b : E → V) (hab : ∀ e, ends e = s(a e, b e)) (γ : E → ℝ → X)
    (s t : E → ℝ) (hst : ∀ e, s e ≤ t e) (hγ : ∀ e, ContinuousOn (γ e) (Icc (s e) (t e)))
    (hs : ∀ e, γ e (s e) = p (a e)) (ht : ∀ e, γ e (t e) = p (b e)) : WeakDrawing ends X where
  point := p
  arc e := ⟨fun x => γ e (AffineMap.lineMap (s e) (t e) (x : ℝ)), by
    refine (hγ e).comp_continuous (by simp only [AffineMap.lineMap_apply_ring']; fun_prop)
      fun x => ?_
    rw [← segment_eq_Icc (hst e), segment_eq_image_lineMap]
    exact mem_image_of_mem _ x.2⟩
  arc_ends e := by simp [hab, hs, ht]

theorem curve_ofParam {p : V → X} {a b : E → V} {hab : ∀ e, ends e = s(a e, b e)}
    {γ : E → ℝ → X} {s t : E → ℝ} {hst : ∀ e, s e ≤ t e}
    {hγ : ∀ e, ContinuousOn (γ e) (Icc (s e) (t e))} {hs : ∀ e, γ e (s e) = p (a e)}
    {ht : ∀ e, γ e (t e) = p (b e)} (e : E) :
    (ofParam p a b hab γ s t hst hγ hs ht).curve e = γ e '' Icc (s e) (t e) := by
  rw [← segment_eq_Icc (hst e), segment_eq_image_lineMap, image_image]
  ext x
  constructor
  · rintro ⟨r, rfl⟩
    exact ⟨r, r.2, rfl⟩
  · rintro ⟨r, hr, rfl⟩
    exact ⟨⟨r, hr⟩, rfl⟩

/-! ### Subgraphs -/

/-- **The weak drawing of a subgraph**: a multigraph `ends'` with maps of the vertices and of the
edges to those of `ends`, compatible with the ends. -/
@[simps]
def restrict (D : WeakDrawing ends X) {V' E' : Type*} {ends' : E' → Sym2 V'} (i : V' → V)
    (j : E' → E) (h : ∀ e, ends (j e) = (ends' e).map i) : WeakDrawing ends' X where
  point v := D.point (i v)
  arc e := D.arc (j e)
  arc_ends e := by rw [D.arc_ends, h, Sym2.map_map]; rfl

theorem meetingPairs_restrict {V' E' : Type*} {ends' : E' → Sym2 V'} {i : V' → V} {j : E' → E}
    (hi : Function.Injective i) (h : ∀ e, ends (j e) = (ends' e).map i) :
    (D.restrict i j h).meetingPairs = Sym2.map j ⁻¹' D.meetingPairs := by
  ext z
  induction z using Sym2.ind with | _ e e' => ?_
  rw [mem_preimage, Sym2.map_mk, mk_mem_meetingPairs, mk_mem_meetingPairs]
  refine and_congr ⟨fun h1 v hv hv' => ?_, fun h1 v hv hv' => ?_⟩ Iff.rfl
  · rw [h] at hv hv'
    obtain ⟨w, hw, rfl⟩ := Sym2.mem_map.1 hv
    obtain ⟨w', hw', hww⟩ := Sym2.mem_map.1 hv'
    exact h1 w hw (hi hww ▸ hw')
  · refine h1 (i v) ?_ ?_ <;> rw [h]
    exacts [Sym2.mem_map.2 ⟨v, hv, rfl⟩, Sym2.mem_map.2 ⟨v, hv', rfl⟩]

/-! ### The minor `K₅` -/

theorem joinedIn_curve {e : E} {x y : V} (h : ends e = s(x, y)) :
    JoinedIn (D.curve e) (D.point x) (D.point y) := by
  have h1 : s(D.arc e 0, D.arc e 1) = s(D.point x, D.point y) := by rw [D.arc_ends, h]; rfl
  have h2 : JoinedIn (D.curve e) (D.arc e 0) (D.arc e 1) :=
    ⟨⟨D.arc e, rfl, rfl⟩, fun t => ⟨t, rfl⟩⟩
  rcases Sym2.eq_iff.1 h1 with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · rwa [h3, h4] at h2
  · rw [h3, h4] at h2
    exact h2.symm

/-- The points of a connected set `B` of at least two vertices are joined on the curves of the edges
with both ends in `B`. -/
theorem joinedIn_iUnion_curve {B : Set V} (hB : ((edgeGraph ends univ).induce B).Connected)
    (hB2 : B.Nontrivial) {x y : V} (hx : x ∈ B) (hy : y ∈ B) :
    JoinedIn (⋃ e, ⋃ _ : ∀ v ∈ ends e, v ∈ B, D.curve e) (D.point x) (D.point y) := by
  set Z : Set X := ⋃ e, ⋃ _ : ∀ v ∈ ends e, v ∈ B, D.curve e with hZ
  obtain ⟨-, hB⟩ := connected_induce_iff.1 hB
  have hadj {u v : V} (hu : u ∈ B) (hv : v ∈ B) (h : (edgeGraph ends univ).Adj u v) :
      JoinedIn Z (D.point u) (D.point v) := by
    obtain ⟨⟨e, -, he⟩, -⟩ := edgeGraph_adj.1 h
    refine (joinedIn_curve he).mono fun z hz => mem_iUnion₂.2 ⟨e, fun w hw => ?_, hz⟩
    rw [he] at hw
    rcases Sym2.mem_iff.1 hw with rfl | rfl <;> assumption
  -- the vertex `x` has a neighbour in `B`
  have hxx : JoinedIn Z (D.point x) (D.point x) := by
    by_contra hx'
    obtain ⟨z, hz, hzx⟩ := hB2.exists_ne x
    refine hzx (hB x hx {x} rfl ?_ hz)
    rintro u hu rfl v hv huv
    exact (hx' ((hadj hu hv huv).trans (hadj hu hv huv).symm)).elim
  exact hB x hx {y | JoinedIn Z (D.point x) (D.point y)} hxx
    (fun u hu hu' v hv huv => JoinedIn.trans hu' (hadj hu hv huv)) hy

/-- **Every weak drawing in the plane of a graph with the minor `K₅` has a meeting pair**: two edges
without a common end whose curves have a common point. The plane is any space homeomorphic to
`ℂ`. -/
theorem meetingPairs_nonempty_of_isMinorOf (h : X ≃ₜ ℂ) (D : WeakDrawing ends X)
    (hK : IsMinorOf (⊤ : SimpleGraph (Fin 5)) (edgeGraph ends univ)) : D.meetingPairs.Nonempty := by
  obtain ⟨B, hBc, hBd, hBe⟩ := hK
  choose b hb using fun i => (connected_induce_iff.1 (hBc i)).1
  have hb' {i j : Fin 5} (hij : i ≠ j) : b i ≠ b j := fun h' =>
    disjoint_left.1 (hBd hij) (hb i) (h' ▸ hb j)
  obtain ⟨i, j, k, l, hij, hkl, h1, h2, h3, h4, x, hx, hx'⟩ := exists_disjoint_pairs_joinedIn h
    (fun i => D.point (b i))
    (fun i j => ⋃ e, ⋃ _ : ∀ v ∈ ends e, v ∈ B i ∪ B j, D.curve e) fun i j hij => by
      obtain ⟨v, hv, v', hv', hvv⟩ := hBe i j hij.ne
      exact joinedIn_iUnion_curve (induce_union_connected_of_adj (hBc i) (hBc j) hv hv' hvv)
        ⟨b i, Or.inl (hb i), b j, Or.inr (hb j), hb' hij.ne⟩ (Or.inl (hb i)) (Or.inr (hb j))
  obtain ⟨e, he, hxe⟩ := mem_iUnion₂.1 hx
  obtain ⟨e', he', hxe'⟩ := mem_iUnion₂.1 hx'
  refine ⟨s(e, e'), mk_mem_meetingPairs.2 ⟨fun v hv hv' => ?_, x, hxe, hxe'⟩⟩
  rcases he v hv with hv | hv <;> rcases he' v hv' with hv' | hv'
  · exact disjoint_left.1 (hBd h1) hv hv'
  · exact disjoint_left.1 (hBd h2) hv hv'
  · exact disjoint_left.1 (hBd h3) hv hv'
  · exact disjoint_left.1 (hBd h4) hv hv'

/-! ### Deletion of one edge from each meeting pair -/

/-- Deletion of one edge from each meeting pair of a finite multigraph leaves a set `S` of edges
without meeting pairs. -/
theorem exists_card_le_add [Finite E] (D : WeakDrawing ends X) :
    ∃ S : Set E, Nat.card E ≤ S.ncard + D.meetingPairs.ncard ∧
      ∀ e ∈ S, ∀ e' ∈ S, s(e, e') ∉ D.meetingPairs := by
  refine ⟨((fun z => (Quot.out z).1) '' D.meetingPairs)ᶜ, ?_, fun e he e' he' h => ?_⟩
  · have h1 := ncard_add_ncard_compl ((fun z => (Quot.out z).1) '' D.meetingPairs)
    have h2 := ncard_image_le (f := fun z : Sym2 E => (Quot.out z).1) (toFinite D.meetingPairs)
    omega
  · rcases Sym2.mem_iff.1 (Sym2.out_fst_mem s(e, e')) with h2 | h2
    · exact he ⟨s(e, e'), h, h2⟩
    · exact he' ⟨s(e, e'), h, h2⟩

variable [Finite V] [Finite E]

/-- **A weak drawing in the plane of a simple graph with `v ≥ 3` vertices and `e` edges has at least
`e - (3 v - 6)` meeting pairs**, pairs of edges without a common end whose curves have a common
point. -/
theorem card_add_six_le_add_ncard_meetingPairs (h : X ≃ₜ ℂ) (D : WeakDrawing ends X)
    (hinj : Function.Injective ends) (hloop : ∀ e, ¬ (ends e).IsDiag) (hV : 3 ≤ Nat.card V) :
    Nat.card E + 6 ≤ 3 * Nat.card V + D.meetingPairs.ncard := by
  obtain ⟨S, hS, hSc⟩ := D.exists_card_le_add
  have hres : ∀ e : S, ends e = Sym2.map id (ends e) := fun e => by rw [Sym2.map_id]; rfl
  have h1 : ¬ IsMinorOf (⊤ : SimpleGraph (Fin 5)) (edgeGraph (fun e : S => ends e) univ) := by
    intro hK
    obtain ⟨z, hz⟩ := (D.restrict (ends' := fun e : S => ends e) id Subtype.val
      hres).meetingPairs_nonempty_of_isMinorOf h hK
    rw [meetingPairs_restrict Function.injective_id] at hz
    induction z using Sym2.ind with | _ e e' => ?_
    exact hSc e e.2 e' e'.2 hz
  have h2 := ncard_edgeSet_add_six_le_of_not_isMinorOf h1 hV
  have h3 := card_le_ncard_edgeSet (ends := fun e : S => ends e)
    (hinj.comp Subtype.val_injective) fun e => hloop e
  rw [Nat.card_coe_set_eq] at h3
  omega

/-- **A weak drawing in the plane of a simple graph with `v` vertices and `e` edges has at least
`e - 3 v` meeting pairs.** -/
theorem card_le_add_ncard_meetingPairs (h : X ≃ₜ ℂ) (D : WeakDrawing ends X)
    (hinj : Function.Injective ends) (hloop : ∀ e, ¬ (ends e).IsDiag) :
    Nat.card E ≤ 3 * Nat.card V + D.meetingPairs.ncard := by
  classical
  rcases le_or_gt 3 (Nat.card V) with hV | hV
  · have := D.card_add_six_le_add_ncard_meetingPairs h hinj hloop hV
    omega
  · have : Fintype V := Fintype.ofFinite V
    refine le_add_right ((card_le_ncard_edgeSet hinj hloop).trans ?_)
    rw [← SimpleGraph.coe_edgeFinset, ncard_coe_finset]
    refine SimpleGraph.card_edgeFinset_le_card_choose_two.trans ?_
    rw [Nat.card_eq_fintype_card] at hV ⊢
    interval_cases Fintype.card V <;> simp [Nat.choose]

end WeakDrawing

/-! ### Drawings -/

namespace CrossingDrawing

variable {ends : E → Sym2 V} {X : Type w} [TopologicalSpace X]

/-- A drawing as a weak drawing. -/
@[simps]
def toWeakDrawing (D : CrossingDrawing ends X) : WeakDrawing ends X where
  point := D.point
  arc := D.arc
  arc_ends := D.arc_ends

/-- **The crossing pairs of edges without a common end.** -/
def independentPairs (D : CrossingDrawing ends X) : Set (Sym2 E) :=
  {z ∈ D.crossingPairs | ∀ v, ¬ ∀ e ∈ z, v ∈ ends e}

variable {D : CrossingDrawing ends X}

theorem mk_mem_independentPairs {e e' : E} :
    s(e, e') ∈ D.independentPairs ↔ D.Crosses e e' ∧ ∀ v ∈ ends e, v ∉ ends e' :=
  and_congr Iff.rfl forall_not_forall_mem_ends_iff

theorem independentPairs_subset : D.independentPairs ⊆ D.crossingPairs :=
  sep_subset _ _

/-- In a proper drawing all crossing pairs consist of edges without a common end. -/
theorem IsProper.independentPairs_eq (hD : D.IsProper) : D.independentPairs = D.crossingPairs := by
  refine independentPairs_subset.antisymm fun z hz => ?_
  induction z using Sym2.ind with | _ e e' => ?_
  exact mk_mem_independentPairs.2 ⟨hz, hD e e' hz⟩

/-- A point on the curve of an edge is the point of an end or lies in the interior. -/
theorem mem_curve_iff {e : E} {x : X} :
    x ∈ D.toWeakDrawing.curve e ↔ (∃ v ∈ ends e, D.point v = x) ∨ x ∈ D.interior e := by
  constructor
  · rintro ⟨t, rfl⟩
    have h (h1 : D.arc e t ∈ s(D.arc e 0, D.arc e 1)) : ∃ v ∈ ends e, D.point v = D.arc e t := by
      rw [D.arc_ends] at h1
      exact Sym2.mem_map.1 h1
    rcases eq_or_lt_of_le (unitInterval.nonneg' : 0 ≤ t) with rfl | h0
    · exact Or.inl (h (Sym2.mem_mk_left _ _))
    · rcases eq_or_lt_of_le (unitInterval.le_one' : t ≤ 1) with rfl | h1
      · exact Or.inl (h (Sym2.mem_mk_right _ _))
      · exact Or.inr ⟨t, ⟨h0, h1⟩, rfl⟩
  · rintro (⟨v, hv, rfl⟩ | ⟨t, -, rfl⟩)
    · exact WeakDrawing.point_mem_curve (D := D.toWeakDrawing) hv
    · exact ⟨t, rfl⟩

/-- **The meeting pairs of a drawing are the crossing pairs of edges without a common end.** -/
theorem meetingPairs_toWeakDrawing : D.toWeakDrawing.meetingPairs = D.independentPairs := by
  ext z
  induction z using Sym2.ind with | _ e e' => ?_
  rw [WeakDrawing.mk_mem_meetingPairs, mk_mem_independentPairs, and_comm]
  refine and_congr_left fun h => ⟨?_, ?_⟩
  · rintro ⟨x, hx, hx'⟩
    refine ⟨fun hee => h _ (Sym2.out_fst_mem (ends e)) (hee ▸ Sym2.out_fst_mem _), x, ?_⟩
    rcases mem_curve_iff.1 hx with ⟨v, hv, rfl⟩ | ⟨t, ht, rfl⟩
    · rcases mem_curve_iff.1 hx' with ⟨v', hv', h'⟩ | ⟨t', ht', h'⟩
      · exact (h v hv (D.point_injective h' ▸ hv')).elim
      · exact (D.arc_ne_point e' t' ht' v h').elim
    · rcases mem_curve_iff.1 hx' with ⟨v', hv', h'⟩ | hx'
      · exact (D.arc_ne_point e t ht v' h'.symm).elim
      · exact ⟨⟨t, ht, rfl⟩, hx'⟩
  · rintro ⟨-, x, hx, hx'⟩
    exact ⟨x, mem_curve_iff.2 (Or.inr hx), mem_curve_iff.2 (Or.inr hx')⟩

end CrossingDrawing

end TopComb.Incidences

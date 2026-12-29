module

public import TopComb.GraphBraid.ExplodeMonotone

/-!
# The decomposition of a graph into stars

Every edge of a graph `Γ` is divided at its midpoint. The edges of the subdivision are the
half-edges of `Γ`: the half-edge `(e, b)` leads from the vertex `Γ.ends e b` to the midpoint of `e`.
If the graph is cut at all midpoints, then the components are the stars of the vertices of `Γ`. Each
of them contains one vertex of `Γ`, so at most one vertex of degree at least three.

If the graph `Γ` has no vertices of degree two, then the components of the graph exploded at a set
`S` that contain no vertex of degree at least three are single edges: the edges whose vertices
belong to `S` or have degree one. This gives a formula for `Λ^S`, and for a set `S` with the maximal
value of `Λ^S` and a vertex `w` in `S`, two edges at `w` in different components of the exploded
graph, one of which is such an edge.

## Main definitions

* `TopComb.Multigraph.starSubdivision`: the subdivision, with the half-edges as edges.
* `TopComb.Multigraph.IsIntervalEdge`: the edges that are components of their own.

## Main results

* `TopComb.Multigraph.starSubdivisionHomeomorph`: the realization does not change.
* `TopComb.Multigraph.num_starSubdivision_eq`, `TopComb.Multigraph.maxInessential_starSubdivision`:
  the numbers of components of exploded graphs do not change.
* `TopComb.Multigraph.reachable_starSubdivision_iff`: **the components of the subdivision that is
  cut at all midpoints are the stars of the vertices.**
* `TopComb.Multigraph.numInessential_eq_card_isIntervalEdge`: **the formula for `Λ^S`** in a graph
  without vertices of degree two.
* `TopComb.Multigraph.exists_isIntervalEdge`: the choice of the two edges.

## References

* L. Hainaut, B. Knudsen, N. Wawrykow, *Representation asymptotics in the homology of pure graph
  braid groups*, arXiv:2510.00201, Section 6.
-/

@[expose] public section

noncomputable section

open Set Topology

namespace TopComb.Multigraph

universe u v

variable {V : Type u} {E : Type v}

/-! ### The subdivision -/

/-- **The subdivision of all edges at their midpoints.** The vertices are the vertices of `Γ` and
the midpoints of the edges. The edges are the half-edges of `Γ`; the half-edge `(e, b)` leads from
the vertex `Γ.ends e b` to the midpoint of `e`. -/
def starSubdivision (Γ : Multigraph V E) : Multigraph (V ⊕ E) (E × Bool) where
  ends h b := bif b then .inr h.1 else .inl (Γ.ends h.1 h.2)

variable (Γ : Multigraph V E)

@[simp] theorem starSubdivision_ends_false (h : E × Bool) :
    Γ.starSubdivision.ends h false = .inl (Γ.ends h.1 h.2) := rfl

@[simp] theorem starSubdivision_ends_true (h : E × Bool) :
    Γ.starSubdivision.ends h true = .inr h.1 := rfl

theorem hasNoLoops_starSubdivision : Γ.starSubdivision.HasNoLoops := fun _ => Sum.inl_ne_inr

/-- The edges of the subdivision of all edges are the half-edges of the graph. -/
def subdivideUnivEdgeEquiv (E : Type v) :
    ((univᶜ : Set E) : Type v) ⊕ ((univ : Set E) : Type v) × Bool ≃ E × Bool where
  toFun := Sum.elim (fun e => absurd (mem_univ e.1) e.2) fun x => (x.1, x.2)
  invFun h := .inr (⟨h.1, mem_univ _⟩, h.2)
  left_inv := by
    rintro (e | x)
    · exact absurd (mem_univ e.1) e.2
    · rfl
  right_inv _ := rfl

theorem subdivide_univ_ends (h : ((univᶜ : Set E) : Type v) ⊕ ((univ : Set E) : Type v) × Bool)
    (b : Bool) :
    (Equiv.sumCongr (.refl V) (Equiv.Set.univ E)) ((Γ.subdivide univ).ends h b) =
      Γ.starSubdivision.ends (subdivideUnivEdgeEquiv E h)
        (xor b (Sum.elim (fun _ => false) Prod.snd h)) := by
  rcases h with ⟨e, he⟩ | ⟨e, _ | _⟩
  · exact absurd (mem_univ e) he
  all_goals cases b <;> rfl

/-- **The realization of the subdivision** is homeomorphic to the realization of the graph. -/
def starSubdivisionHomeomorph : Γ.starSubdivision.Realization ≃ₜ Γ.Realization :=
  (congrHomeomorph _ _ _ Γ.subdivide_univ_ends).symm.trans (subdivideHomeomorph Γ univ)

/-- The midpoints of the edges have degree two. -/
@[simp] theorem degree_starSubdivision_inr (e : E) : Γ.starSubdivision.degree (.inr e) = 2 := by
  refine (Nat.card_congr (β := Bool)
    { toFun := fun h => h.1.1.2
      invFun := fun b => ⟨((e, b), true), rfl⟩
      left_inv := ?_
      right_inv := fun _ => rfl }).trans (by simp)
  rintro ⟨⟨⟨e', b⟩, _ | _⟩, h⟩
  · cases h
  · obtain rfl : e' = e := Sum.inr_injective h
    rfl

/-- The subdivision is a refinement of the graph. -/
theorem isRefinement_starSubdivision :
    Γ.starSubdivision.IsRefinement Γ Sum.inl Prod.fst fun h => (h, false) where
  injective_vertex := Sum.inl_injective
  injective_halfEdge _ _ h := congrArg Prod.fst h
  ends_halfEdge _ := rfl
  edge_halfEdge _ := rfl
  mem_range := by
    rintro h (_ | _) ⟨v, hv⟩
    · exact ⟨h, rfl⟩
    · cases hv
  edge_eq := by
    rintro h (_ | _) h' (_ | _) h1 h2
    · exact absurd ⟨_, rfl⟩ h2
    · cases h1
    · cases h1
    · exact Sum.inr_injective h1
  eq_or_exists h h' he := Or.inr ⟨true, true, congrArg Sum.inr he, by rintro ⟨v, hv⟩; cases hv⟩
  degree_lt := by
    rintro (v | e) h
    · exact absurd ⟨v, rfl⟩ h
    · rw [degree_starSubdivision_inr]
      omega

/-- The vertices of the graph keep their degrees. -/
@[simp] theorem degree_starSubdivision_inl (v : V) :
    Γ.starSubdivision.degree (.inl v) = Γ.degree v :=
  Γ.isRefinement_starSubdivision.degree_eq v

variable {Γ}

theorem exists_starSubdivision_ends (hV : ∀ v, ∃ e b, Γ.ends e b = v) (x : V ⊕ E) :
    ∃ h b, Γ.starSubdivision.ends h b = x := by
  rcases x with v | e
  · obtain ⟨e, b, rfl⟩ := hV v
    exact ⟨(e, b), false, rfl⟩
  · exact ⟨(e, false), true, rfl⟩

/-- **The numbers of components of exploded graphs** do not change under the subdivision. -/
theorem num_starSubdivision_eq (hV : ∀ v, ∃ e b, Γ.ends e b = v) (S : Set V) :
    Γ.starSubdivision.numComponents (Sum.inl '' S) = Γ.numComponents S ∧
      Γ.starSubdivision.numEssential (Sum.inl '' S) = Γ.numEssential S ∧
      Γ.starSubdivision.numInessential (Sum.inl '' S) = Γ.numInessential S :=
  Γ.isRefinement_starSubdivision.num_eq S (exists_starSubdivision_ends hV)

section Fintype

variable [Fintype V] [Fintype E]

/-- The vertices of degree at least three are the same for the graph and for the subdivision. -/
theorem essentialVertices_starSubdivision :
    Γ.starSubdivision.essentialVertices = Γ.essentialVertices.map .inl := by
  ext (v | e) <;> simp

theorem essentialSets_starSubdivision (i : ℕ) : Γ.starSubdivision.essentialSets i =
    (Γ.essentialSets i).map (Finset.mapEmbedding .inl).toEmbedding := by
  rw [essentialSets, essentialVertices_starSubdivision, Finset.powersetCard_map, essentialSets]

/-- The number `Λ^i` does not change under the subdivision. -/
theorem maxInessential_starSubdivision (hV : ∀ v, ∃ e b, Γ.ends e b = v) (i : ℕ) :
    Γ.starSubdivision.maxInessential i = Γ.maxInessential i := by
  rw [maxInessential, essentialSets_starSubdivision, Finset.sup_map]
  exact Finset.sup_congr rfl fun S _ => (congrArg _ (Finset.coe_map .inl S)).trans
    (num_starSubdivision_eq hV S).2.2

end Fintype

/-! ### The stars -/

/-- **The components of the subdivision that is cut at all midpoints are the stars** of the vertices
of the graph: two half-edges are in the same component if and only if they have the same vertex. In
particular each component contains at most one vertex of degree at least three. -/
theorem reachable_starSubdivision_iff (h h' : E × Bool) :
    (Γ.starSubdivision.explode (range Sum.inr)).edgeGraph.Reachable h h' ↔
      Γ.ends h.1 h.2 = Γ.ends h'.1 h'.2 := by
  constructor
  · rintro ⟨w⟩
    induction w with
    | nil => rfl
    | cons hadj _ ih =>
      obtain ⟨-, b, b', h1, h2⟩ := edgeGraph_explode_adj.1 hadj
      rcases b with _ | _
      · rcases b' with _ | _
        · exact (Sum.inl_injective h1).trans ih
        · cases h1
      · exact absurd ⟨_, rfl⟩ h2
  · intro h1
    exact reachable_explode (b := false) (b' := false) (congrArg Sum.inl h1) (by simp)

/-! ### Edges that are components of their own -/

variable (Γ) in
/-- An edge is a component without a vertex of degree at least three of the graph exploded at `S`,
if each of its vertices belongs to `S` or has degree one. -/
def IsIntervalEdge (S : Set V) (e : E) : Prop :=
  ∀ b, Γ.ends e b ∈ S ∨ Γ.degree (Γ.ends e b) = 1

theorem IsIntervalEdge.mono {S T : Set V} (h : S ⊆ T) {e : E} (he : Γ.IsIntervalEdge S e) :
    Γ.IsIntervalEdge T e := fun b => (he b).imp_left fun h1 => h h1

variable [Finite E] {S : Set V}

theorem degree_ends_pos (e : E) (b : Bool) : 0 < Γ.degree (Γ.ends e b) := by
  have : Nonempty {h : E × Bool // Γ.ends h.1 h.2 = Γ.ends e b} := ⟨⟨(e, b), rfl⟩⟩
  exact Nat.card_pos

theorem IsIntervalEdge.eq_of_reachable {e e' : E} (he : Γ.IsIntervalEdge S e)
    (h : (Γ.explode S).edgeGraph.Reachable e e') : e' = e := by
  obtain ⟨w⟩ := h
  cases w with
  | nil => rfl
  | cons hadj _ =>
    obtain ⟨h1, b, b', h2, h3⟩ := edgeGraph_explode_adj.1 hadj
    have h4 := two_le_degree h1 h2
    have h5 := (he b).resolve_left h3
    omega

theorem isIntervalEdge_iff (h2 : ∀ v, Γ.degree v ≠ 2) (e : E) :
    Γ.IsIntervalEdge S e ↔ ¬Γ.IsEssentialEdge S e := by
  simp only [IsIntervalEdge, IsEssentialEdge, not_exists, not_and, not_le]
  refine forall_congr' fun b => ?_
  have h3 := h2 (Γ.ends e b)
  have h4 := degree_ends_pos (Γ := Γ) e b
  constructor
  · intro h h5
    have := h.resolve_left h5
    omega
  · intro h
    by_cases h5 : Γ.ends e b ∈ S
    · exact Or.inl h5
    · have := h h5
      exact Or.inr (by omega)

/-- **The formula for `Λ^S`** in a graph without vertices of degree two: it is the number of edges
whose vertices belong to `S` or have degree one. -/
theorem numInessential_eq_card_isIntervalEdge (hV : ∀ v, ∃ e b, Γ.ends e b = v)
    (h2 : ∀ v, Γ.degree v ≠ 2) (S : Set V) :
    Γ.numInessential S = Nat.card {e // Γ.IsIntervalEdge S e} := by
  rw [numInessential_eq hV]
  refine (Nat.card_congr (.ofBijective (fun e : {e // Γ.IsIntervalEdge S e} =>
    (⟨(Γ.explode S).edgeGraph.connectedComponentMk e, fun ⟨e', h, h'⟩ => ?_⟩ :
      {c // ¬Γ.IsEssentialClass S c})) ⟨fun e e' h => ?_, ?_⟩)).symm
  · have h3 := e.2.eq_of_reachable (SimpleGraph.ConnectedComponent.eq.1 h').symm
    exact (isIntervalEdge_iff h2 _).1 e.2 (h3 ▸ h)
  · exact Subtype.ext (e'.2.eq_of_reachable
      (SimpleGraph.ConnectedComponent.eq.1 (congrArg Subtype.val h)).symm)
  · rintro ⟨⟨e⟩, he⟩
    exact ⟨⟨e, (isIntervalEdge_iff h2 e).2 fun h => he ⟨e, h, rfl⟩⟩, rfl⟩

/-- **Two edges in different components.** Let `S` be a set of vertices of degree at least three of
a connected graph without vertices of degree two, such that `Λ^S` is positive and maximal for the
sets with `|S|` elements, and let `w` be a vertex in `S`. Then there are half-edges `h` and `h'` at
`w` that belong to different edges, such that the edge of `h` is a component of the graph exploded
at `S`. This is used in the proof of Lemma 6.8 of arXiv:2510.00201. -/
theorem exists_isIntervalEdge [Fintype V] [ConnectedSpace Γ.Realization]
    (h2 : ∀ v, Γ.degree v ≠ 2) {S : Finset V} (hS : ∀ v ∈ S, 3 ≤ Γ.degree v)
    (hmax : Γ.numInessential S = Γ.maxInessential S.card) (hpos : 0 < Γ.numInessential S) {w : V}
    (hw : w ∈ S) : ∃ h h' : E × Bool, Γ.ends h.1 h.2 = w ∧ Γ.ends h'.1 h'.2 = w ∧ h'.1 ≠ h.1 ∧
      Γ.IsIntervalEdge S h.1 := by
  classical
  have : Nonempty E := nonempty_edges_of_degree ((Nat.zero_lt_succ 2).trans_le (hS w hw))
  have hV := exists_ends_eq (Γ := Γ)
  by_cases h1 : ∃ h : E × Bool, Γ.ends h.1 h.2 = w ∧ Γ.IsIntervalEdge S h.1
  · obtain ⟨h, h3, h4⟩ := h1
    by_contra! H
    have h5 : Γ.degree w ≤ Nat.card Bool :=
      Nat.card_le_card_of_injective (fun x => x.1.2) fun x y hxy =>
        Subtype.ext (Prod.ext (by
          by_contra h6
          have h7 : ∀ z : {z : E × Bool // Γ.ends z.1 z.2 = w}, z.1.1 = h.1 := fun z => by
            by_contra h8
            exact H h z.1 h3 z.2 h8 h4
          exact h6 ((h7 x).trans (h7 y).symm)) hxy)
    have h6 := hS w hw
    rw [Nat.card_eq_fintype_card, Fintype.card_bool] at h5
    omega
  · push Not at h1
    exfalso
    have h3 : S.erase w ∈ Γ.essentialSets (S.card - 1) := mem_essentialSets.2
      ⟨fun v hv => hS v (Finset.mem_of_mem_erase hv), Finset.card_erase_of_mem hw⟩
    have h4 : Γ.numInessential S ≤ Γ.numInessential (S.erase w : Finset V) := by
      rw [numInessential_eq_card_isIntervalEdge hV h2, numInessential_eq_card_isIntervalEdge hV h2]
      refine Nat.card_le_card_of_injective (fun e : {e // Γ.IsIntervalEdge S e} =>
        (⟨e.1, fun b => ?_⟩ : {e // Γ.IsIntervalEdge (S.erase w : Finset V) e})) fun e e' h =>
          Subtype.ext (Subtype.ext_iff.1 h :)
      refine (e.2 b).imp_left fun h5 => ?_
      rw [Finset.coe_erase]
      exact ⟨h5, fun h6 => h1 (e.1, b) h6 e.2⟩
    have h5 := h4.trans (numInessential_le_maxInessential h3)
    have h6 : S.card ≤ Γ.essentialVertices.card :=
      Finset.card_le_card fun v hv => mem_essentialVertices.2 (hS v hv)
    have h7 : 0 < S.card := Finset.card_pos.2 ⟨w, hw⟩
    by_cases h8 : S.card = 1
    · rw [h8, Nat.sub_self, maxInessential_zero (hS w hw)] at h5
      omega
    · have h9 := maxInessential_lt (Γ := Γ) (i := S.card - 1) (by omega) (by omega)
      rw [Nat.sub_add_cancel h7] at h9
      omega

end TopComb.Multigraph

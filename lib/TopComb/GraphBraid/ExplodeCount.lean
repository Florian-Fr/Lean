module

public import TopComb.GraphBraid.DegreeTwo
public import TopComb.GraphBraid.Explode

/-!
# Components of exploded graphs and vertices of degree two

The numbers of components of exploded graphs do not change if the edges of the graph are divided or
if vertices of degree two are removed. Hence the numbers `Λ^i`, `E^i` and `Δ^i` of a connected graph
with a vertex of degree at least three can be computed for a graph without vertices of degree two.
In particular, for the set `W` of all vertices of degree at least three, `E^W` is zero, and `Λ^W` is
the number of edges of the graph without vertices of degree two.

## Main definitions

* `TopComb.Multigraph.IsRefinement`: the relation between a graph and a graph that arises from it by
  the subdivision of edges, in terms of maps of vertices, edges and half-edges.
* `TopComb.Multigraph.IsSmoothing`: the relation between a graph and the graph without its vertices
  of degree two.

## Main results

* `TopComb.Multigraph.IsRefinement.num_eq`: **the numbers of components of exploded graphs do not
  change under a refinement.** This holds for isomorphisms (`isRefinement_congr`) and for
  subdivisions (`isRefinement_subdivide`).
* `TopComb.Multigraph.exists_isSmoothing`: **every connected finite graph with a vertex of degree at
  least three has a model without vertices of degree two, with the same realization, the same
  vertices of degree at least three, and the same numbers of components of exploded graphs.**
* `TopComb.Multigraph.IsSmoothing.maxInessential_eq`,
  `TopComb.Multigraph.IsSmoothing.sum_filter_essentialSets`: the numbers `Λ^i`, and sums over the
  sets `S` with `Λ^S = Λ^i`, agree for a graph and its model.
* `TopComb.Multigraph.IsSmoothing.numInessential_setOf_degree`: the value `Λ^W`.

## References

* L. Hainaut, B. Knudsen, N. Wawrykow, *Representation asymptotics in the homology of pure graph
  braid groups*, arXiv:2510.00201, Section 3.
-/

@[expose] public section

noncomputable section

open Set Topology

namespace TopComb.Multigraph

universe u v u' v'

variable {V : Type u} {E : Type v} {V' : Type u'} {E' : Type v'}
  {Γ : Multigraph V E} {Γ' : Multigraph V' E'}

/-! ### Refinements -/

/-- **A refinement.** The graph `Γ` arises from the graph `Γ'` by the subdivision of edges. The map
`φ` sends the vertices of `Γ'` to vertices of `Γ`, the map `f` sends an edge of `Γ` to the edge of
`Γ'` of which it is a part, and the map `g` sends a half-edge of `Γ'` to the half-edge of `Γ` at the
same vertex. -/
structure IsRefinement (Γ : Multigraph V E) (Γ' : Multigraph V' E') (φ : V' → V) (f : E → E')
    (g : E' × Bool → E × Bool) : Prop where
  injective_vertex : Function.Injective φ
  injective_halfEdge : Function.Injective g
  ends_halfEdge : ∀ h, Γ.ends (g h).1 (g h).2 = φ (Γ'.ends h.1 h.2)
  edge_halfEdge : ∀ h, f (g h).1 = h.1
  /-- Every half-edge at a vertex of `Γ'` comes from a half-edge of `Γ'`. -/
  mem_range : ∀ e b, Γ.ends e b ∈ range φ → (e, b) ∈ range g
  /-- Edges with a common vertex that does not belong to `Γ'` are parts of the same edge. -/
  edge_eq : ∀ e b e' b', Γ.ends e b = Γ.ends e' b' → Γ.ends e b ∉ range φ → f e = f e'
  /-- Different parts of an edge have a common vertex that does not belong to `Γ'`. -/
  eq_or_exists : ∀ e e', f e = f e' →
    e = e' ∨ ∃ b b', Γ.ends e b = Γ.ends e' b' ∧ Γ.ends e b ∉ range φ
  degree_lt : ∀ v ∉ range φ, Γ.degree v < 3

namespace IsRefinement

variable {φ : V' → V} {f : E → E'} {g : E' × Bool → E × Bool}

/-- The vertices of the coarser graph keep their degrees. -/
theorem degree_eq (h : Γ.IsRefinement Γ' φ f g) (v : V') : Γ.degree (φ v) = Γ'.degree v := by
  refine (Nat.card_congr (Equiv.ofBijective (fun x : {x : E' × Bool // Γ'.ends x.1 x.2 = v} =>
    (⟨g x.1, (h.ends_halfEdge x.1).trans (congrArg φ x.2)⟩ :
      {x : E × Bool // Γ.ends x.1 x.2 = φ v})) ⟨fun x y hxy => ?_, fun ⟨⟨e, b⟩, hx⟩ => ?_⟩)).symm
  · exact Subtype.ext (h.injective_halfEdge (congrArg Subtype.val hxy))
  · obtain ⟨y, hy⟩ := h.mem_range e b ⟨v, hx.symm⟩
    refine ⟨⟨y, h.injective_vertex ?_⟩, Subtype.ext hy⟩
    rw [← h.ends_halfEdge, hy, hx]

variable (h : Γ.IsRefinement Γ' φ f g) (S : Set V')
include h

theorem exists_ends_eq (hV : ∀ v, ∃ e b, Γ.ends e b = v) (v : V') :
    ∃ e b, Γ'.ends e b = v := by
  obtain ⟨e, b, he⟩ := hV (φ v)
  obtain ⟨y, hy⟩ := h.mem_range e b ⟨v, he.symm⟩
  refine ⟨y.1, y.2, h.injective_vertex ?_⟩
  rw [← h.ends_halfEdge, hy, he]

/-- Edges of the finer graph are in the same component of the exploded graph if and only if the
edges of the coarser graph are. -/
theorem reachable_iff (e e' : E) : (Γ.explode (φ '' S)).edgeGraph.Reachable e e' ↔
    (Γ'.explode S).edgeGraph.Reachable (f e) (f e') := by
  constructor
  · rintro ⟨w⟩
    induction w with
    | nil => rfl
    | @cons a _ _ hadj _ ih =>
      refine .trans ?_ ih
      obtain ⟨-, b, b', h1, h2⟩ := edgeGraph_explode_adj.1 hadj
      by_cases h3 : Γ.ends a b ∈ range φ
      · obtain ⟨x, hx⟩ := h.mem_range _ _ h3
        obtain ⟨y, hy⟩ := h.mem_range _ _ (h1 ▸ h3)
        have h4 := h.edge_halfEdge x
        have h5 := h.edge_halfEdge y
        have h6 := h.ends_halfEdge x
        have h7 := h.ends_halfEdge y
        rw [hx] at h4 h6
        rw [hy] at h5 h7
        rw [h4, h5]
        refine reachable_explode (b := x.2) (b' := y.2) (h.injective_vertex ?_) fun h8 => ?_
        · rw [← h6, ← h7, h1]
        · exact h2 (h6 ▸ mem_image_of_mem φ h8)
      · rw [h.edge_eq _ _ _ _ h1 h3]
  · have key : ∀ e e', f e = f e' → (Γ.explode (φ '' S)).edgeGraph.Reachable e e' :=
      fun e e' he => by
        rcases h.eq_or_exists e e' he with rfl | ⟨b, b', h1, h2⟩
        · rfl
        · exact reachable_explode h1 fun h3 => h2 (image_subset_range _ _ h3)
    rintro ⟨w⟩
    obtain ⟨a, ha⟩ : ∃ a, a = f e := ⟨_, rfl⟩
    obtain ⟨a', ha'⟩ : ∃ a', a' = f e' := ⟨_, rfl⟩
    rw [← ha, ← ha'] at w
    induction w generalizing e with
    | nil => exact key _ _ (ha.symm.trans ha')
    | @cons x y _ hadj _ ih =>
      obtain ⟨-, b, b', h1, h2⟩ := edgeGraph_explode_adj.1 hadj
      refine ((key _ _ (ha.symm.trans (h.edge_halfEdge (x, b)).symm)).trans
        (reachable_explode (b := (g (x, b)).2) (b' := (g (y, b')).2) ?_ ?_)).trans
        (ih _ (h.edge_halfEdge (y, b')).symm ha')
      · rw [h.ends_halfEdge, h.ends_halfEdge, h1]
      · rw [h.ends_halfEdge, h.injective_vertex.mem_set_image]
        exact h2

/-- The components of the two exploded graphs correspond to each other. -/
def componentEquiv : (Γ.explode (φ '' S)).edgeGraph.ConnectedComponent ≃
    (Γ'.explode S).edgeGraph.ConnectedComponent :=
  .ofBijective (Quot.map f fun e e' => (h.reachable_iff S e e').1) <| by
    refine ⟨?_, ?_⟩
    · rintro ⟨e⟩ ⟨e'⟩ he
      exact Quot.sound ((h.reachable_iff S e e').2 (SimpleGraph.ConnectedComponent.eq.1 he))
    · rintro ⟨e⟩
      exact ⟨Quot.mk _ (g (e, false)).1, congrArg (Quot.mk _) (h.edge_halfEdge (e, false))⟩

theorem componentEquiv_mk (e : E) :
    h.componentEquiv S ((Γ.explode (φ '' S)).edgeGraph.connectedComponentMk e) =
      (Γ'.explode S).edgeGraph.connectedComponentMk (f e) := rfl

theorem isEssentialClass_iff (c : (Γ.explode (φ '' S)).edgeGraph.ConnectedComponent) :
    Γ.IsEssentialClass (φ '' S) c ↔ Γ'.IsEssentialClass S (h.componentEquiv S c) := by
  constructor
  · rintro ⟨e, ⟨b, h1, h2⟩, rfl⟩
    have h3 : Γ.ends e b ∈ range φ := by
      by_contra h3
      exact (h.degree_lt _ h3).not_ge h2
    obtain ⟨x, hx⟩ := h.mem_range e b h3
    have h4 := h.edge_halfEdge x
    have h5 := h.ends_halfEdge x
    rw [hx] at h4 h5
    refine ⟨f e, ⟨x.2, ?_, ?_⟩, rfl⟩
    · rw [h4]
      exact fun h6 => h1 (h5 ▸ mem_image_of_mem φ h6)
    · rwa [h4, ← h.degree_eq, ← h5]
  · rintro ⟨e, ⟨b, h1, h2⟩, he⟩
    refine ⟨(g (e, b)).1, ⟨(g (e, b)).2, ?_, ?_⟩, (h.componentEquiv S).injective ?_⟩
    · rwa [h.ends_halfEdge, h.injective_vertex.mem_set_image]
    · rwa [h.ends_halfEdge, h.degree_eq]
    · rw [componentEquiv_mk, h.edge_halfEdge, he]

/-- **The numbers of components of exploded graphs do not change under a refinement.** -/
theorem num_eq (hV : ∀ v, ∃ e b, Γ.ends e b = v) :
    Γ.numComponents (φ '' S) = Γ'.numComponents S ∧ Γ.numEssential (φ '' S) = Γ'.numEssential S ∧
      Γ.numInessential (φ '' S) = Γ'.numInessential S := by
  have hV' := h.exists_ends_eq hV
  rw [numComponents_eq hV, numComponents_eq hV', numEssential_eq hV, numEssential_eq hV',
    numInessential_eq hV, numInessential_eq hV']
  exact ⟨Nat.card_congr (h.componentEquiv S),
    Nat.card_congr ((h.componentEquiv S).subtypeEquiv (h.isEssentialClass_iff S)),
    Nat.card_congr ((h.componentEquiv S).subtypeEquiv
      fun c => not_congr (h.isEssentialClass_iff S c))⟩

end IsRefinement

/-- An isomorphism of graphs that can reverse edges is a refinement. -/
theorem isRefinement_congr (φV : V ≃ V') (φE : E ≃ E') (c : E → Bool)
    (h : ∀ e b, φV (Γ.ends e b) = Γ'.ends (φE e) (xor b (c e))) :
    Γ.IsRefinement Γ' φV.symm φE fun x => (φE.symm x.1, xor x.2 (c (φE.symm x.1))) where
  injective_vertex := φV.symm.injective
  injective_halfEdge := by
    rintro ⟨e, b⟩ ⟨e', b'⟩ h1
    obtain ⟨h2, h3⟩ := Prod.ext_iff.1 h1
    obtain rfl := φE.symm.injective h2
    exact Prod.ext rfl (by simpa using h3)
  ends_halfEdge x := by
    rw [Equiv.eq_symm_apply, h, Equiv.apply_symm_apply, Bool.xor_assoc, Bool.xor_self,
      Bool.xor_false]
  edge_halfEdge x := φE.apply_symm_apply x.1
  mem_range e b _ := ⟨(φE e, xor b (c e)), by simp⟩
  edge_eq e b e' b' _ h1 := absurd ⟨_, φV.symm_apply_apply _⟩ h1
  eq_or_exists e e' h1 := Or.inl (φE.injective h1)
  degree_lt v h1 := absurd ⟨_, φV.symm_apply_apply _⟩ h1

open scoped Classical in
/-- A subdivision is a refinement. -/
theorem isRefinement_subdivide (Γ : Multigraph V E) (T : Set E) :
    (Γ.subdivide T).IsRefinement Γ Sum.inl (Sum.elim Subtype.val fun x => x.1)
      fun x => if h : x.1 ∈ T then (.inr (⟨x.1, h⟩, x.2), x.2) else (.inl ⟨x.1, h⟩, x.2) where
  injective_vertex := Sum.inl_injective
  injective_halfEdge := by
    rintro ⟨e, b⟩ ⟨e', b'⟩ h
    by_cases h1 : e ∈ T <;> by_cases h2 : e' ∈ T <;> simp_all
  ends_halfEdge := by
    rintro ⟨e, _ | _⟩ <;> by_cases h : e ∈ T <;> simp [h, subdivide]
  edge_halfEdge := by
    rintro ⟨e, b⟩
    by_cases h : e ∈ T <;> simp [h]
  mem_range := by
    rintro (e | ⟨e, _ | _⟩) b ⟨v, hv⟩
    · exact ⟨(e, b), dite_eq_right e.2⟩
    · cases b
      · exact ⟨(e, false), dite_eq_left e.2⟩
      · cases hv
    · cases b
      · cases hv
      · exact ⟨(e, true), dite_eq_left e.2⟩
  edge_eq := by
    rintro (e | ⟨e, _ | _⟩) (_ | _) (e' | ⟨e', _ | _⟩) (_ | _) h1 h2 <;>
      first
      | exact absurd ⟨_, rfl⟩ h2
      | (cases h1; done)
      | (cases h1; rfl)
  eq_or_exists := by
    rintro (e | ⟨e, b⟩) (e' | ⟨e', b'⟩) h
    · exact Or.inl (congrArg Sum.inl (Subtype.ext h))
    · exact absurd (show (e : E) = e' from h) fun h1 => e.2 (h1 ▸ e'.2)
    · exact absurd (show (e : E) = e' from h) fun h1 => e'.2 (h1 ▸ e.2)
    · obtain rfl : e = e' := Subtype.ext h
      by_cases hb : b = b'
      · exact Or.inl (by rw [hb])
      · refine Or.inr ⟨!b, !b', ?_, ?_⟩ <;> cases b <;> cases b' <;> simp_all [subdivide]
  degree_lt := by
    rintro (v | e) h
    · exact absurd ⟨v, rfl⟩ h
    · rw [degree_subdivide_inr]
      omega

/-- **The numbers of components of exploded graphs do not change under a subdivision.** -/
theorem num_subdivide_eq (hV : ∀ v, ∃ e b, Γ.ends e b = v) (T : Set E) (S : Set V) :
    (Γ.subdivide T).numComponents (Sum.inl '' S) = Γ.numComponents S ∧
      (Γ.subdivide T).numEssential (Sum.inl '' S) = Γ.numEssential S ∧
      (Γ.subdivide T).numInessential (Sum.inl '' S) = Γ.numInessential S := by
  refine (isRefinement_subdivide Γ T).num_eq S ?_
  rintro (v | e)
  · obtain ⟨e, b, rfl⟩ := hV v
    obtain ⟨x, hx⟩ : ∃ x : E × Bool, x = (e, b) := ⟨_, rfl⟩
    have := (isRefinement_subdivide Γ T).ends_halfEdge (e, b)
    exact ⟨_, _, this⟩
  · exact ⟨.inr (e, false), true, rfl⟩

/-! ### The removal of vertices of degree two -/

/-- **The model without vertices of degree two.** The graph `Γ'` has no vertices of degree two, its
vertices are the vertices of `Γ` of degree different from two, with the same degrees, and the
numbers of components of the exploded graphs agree. -/
structure IsSmoothing (Γ : Multigraph V E) (Γ' : Multigraph V' E') (φ : V' ↪ V) : Prop where
  degree_ne_two : ∀ v, Γ'.degree v ≠ 2
  range_eq : range φ = {v | Γ.degree v ≠ 2}
  degree_eq : ∀ v, Γ.degree (φ v) = Γ'.degree v
  numComponents_image : ∀ S : Set V', Γ.numComponents (φ '' S) = Γ'.numComponents S
  numEssential_image : ∀ S : Set V', Γ.numEssential (φ '' S) = Γ'.numEssential S
  numInessential_image : ∀ S : Set V', Γ.numInessential (φ '' S) = Γ'.numInessential S

/-- The removal of a vertex of degree two: the realizations are homeomorphic, with corresponding
vertices, and the numbers of components of the exploded graphs agree. -/
theorem removeVertex_num_eq {v : V} {e e' : E} {b b' : Bool} (h : Γ.IsPassage v e b e' b')
    (hV : ∀ v, ∃ e b, Γ.ends e b = v) :
    (∃ F : Γ.Realization ≃ₜ (Γ.removeVertex v e b e' b' h).Realization,
      ∀ u : {u // u ≠ v}, F.symm (.vertex u) = .vertex u.1) ∧
    ∀ S : Set {u // u ≠ v},
      Γ.numComponents (Subtype.val '' S) = (Γ.removeVertex v e b e' b' h).numComponents S ∧
      Γ.numEssential (Subtype.val '' S) = (Γ.removeVertex v e b e' b' h).numEssential S ∧
      Γ.numInessential (Subtype.val '' S) = (Γ.removeVertex v e b e' b' h).numInessential S := by
  obtain ⟨φV, φE, c, hφ, hc⟩ := exists_congr_removeVertex h
  have h1 : ∀ u : {u // u ≠ v}, φV.symm (.inl u) = u.1 := fun u => by
    rw [Equiv.symm_apply_eq, hφ]
  refine ⟨⟨(congrHomeomorph φV φE c hc).trans (subdivideHomeomorph _ _), fun u => ?_⟩,
    fun S => ?_⟩
  · exact congrArg Realization.vertex (h1 u)
  · have h2 := (isRefinement_congr φV φE c hc).num_eq (Sum.inl '' S) hV
    have h3 := (isRefinement_subdivide (Γ.removeVertex v e b e' b' h) {⟨e, h.ne⟩}).num_eq S
      ((isRefinement_congr φV φE c hc).exists_ends_eq hV)
    rw [image_image, image_congr fun u _ => h1 u] at h2
    exact ⟨h2.1.trans h3.1, h2.2.1.trans h3.2.1, h2.2.2.trans h3.2.2⟩

/-- **The model without vertices of degree two.** Every connected finite graph `Γ` with a vertex of
degree at least three has the same realization, up to homeomorphism, as a finite graph `Γ'` without
vertices of degree two. The vertices of `Γ'` are the vertices of `Γ` of degree different from two;
they have the same degrees, and the numbers of components of the graphs exploded at corresponding
sets of vertices agree. -/
theorem exists_isSmoothing [Finite V] [Finite E] (Γ : Multigraph V E)
    [ConnectedSpace Γ.Realization] (hw : ∃ w, 3 ≤ Γ.degree w) :
    ∃ (V' : Type u) (E' : Type v) (_ : Finite V') (_ : Finite E') (Γ' : Multigraph V' E')
      (φ : V' ↪ V), Γ.IsSmoothing Γ' φ ∧
        ∃ F : Γ.Realization ≃ₜ Γ'.Realization, ∀ v, F.symm (.vertex v) = .vertex (φ v) := by
  obtain ⟨m, hm⟩ : ∃ m, Nat.card V = m := ⟨_, rfl⟩
  induction m using Nat.strong_induction_on generalizing V E with
  | ind m ih =>
    by_cases hv : ∀ v, Γ.degree v ≠ 2
    · refine ⟨V, E, inferInstance, inferInstance, Γ, .refl V, ⟨hv, ?_, fun _ => rfl, ?_, ?_, ?_⟩,
        .refl _, fun _ => rfl⟩
      · rw [Function.Embedding.coe_refl, range_id]
        exact (eq_univ_of_forall hv).symm
      all_goals
        intro S
        rw [Function.Embedding.coe_refl, image_id]
    · push Not at hv
      obtain ⟨v, hv⟩ := hv
      obtain ⟨e, b, e', b', h⟩ := exists_isPassage hw hv
      have : Nonempty E := ⟨e⟩
      obtain ⟨⟨F, hF⟩, hnum⟩ := removeVertex_num_eq h exists_ends_eq
      have : ConnectedSpace (Γ.removeVertex v e b e' b' h).Realization :=
        F.surjective.connectedSpace F.continuous
      obtain ⟨w, hw⟩ := hw
      have hwv : w ≠ v := fun h1 => by
        rw [h1, hv] at hw
        omega
      obtain ⟨V', E', i, i', Γ', φ, hφ, G, hG⟩ := ih _ (by
        rw [← hm]
        exact Finite.card_subtype_lt (x := v) fun h1 => h1 rfl)
        (Γ.removeVertex v e b e' b' h) ⟨⟨w, hwv⟩, by rwa [degree_removeVertex]⟩ rfl
      have h1 : ∀ S : Set V', φ.trans (.subtype _) '' S = Subtype.val '' (φ '' S) := fun S => by
        rw [image_image]
        rfl
      refine ⟨V', E', i, i', Γ', φ.trans (.subtype _), ⟨hφ.degree_ne_two, ?_, fun u => ?_,
        fun S => ?_, fun S => ?_, fun S => ?_⟩, F.trans G, fun u => ?_⟩
      · rw [← image_univ, h1, image_univ, hφ.range_eq]
        ext u
        constructor
        · rintro ⟨u, hu, rfl⟩
          rwa [mem_ofPred_eq, degree_removeVertex] at hu
        · intro hu
          have huv : u ≠ v := fun h2 => hu (h2 ▸ hv)
          exact ⟨⟨u, huv⟩, by rwa [mem_ofPred_eq, degree_removeVertex], rfl⟩
      · rw [← hφ.degree_eq, degree_removeVertex]
        rfl
      · rw [h1, (hnum _).1, hφ.numComponents_image]
      · rw [h1, (hnum _).2.1, hφ.numEssential_image]
      · rw [h1, (hnum _).2.2, hφ.numInessential_image]
      · change F.symm (G.symm _) = _
        rw [hG, hF]
        rfl

namespace IsSmoothing

variable {φ : V' ↪ V} (h : Γ.IsSmoothing Γ' φ)
include h

/-- The vertices of degree at least three correspond to each other. -/
theorem image_setOf_degree : φ '' {v | 3 ≤ Γ'.degree v} = {v | 3 ≤ Γ.degree v} := by
  ext v
  constructor
  · rintro ⟨u, hu, rfl⟩
    rwa [mem_ofPred_eq, h.degree_eq]
  · intro hv
    obtain ⟨u, rfl⟩ : v ∈ range φ := by
      rw [h.range_eq]
      intro h1
      rw [mem_ofPred_eq, h1] at hv
      omega
    exact ⟨u, by rwa [mem_ofPred_eq, ← h.degree_eq], rfl⟩

/-- **The value `Λ^W`** for the set `W` of all vertices of degree at least three is the number of
edges of the model without vertices of degree two. -/
theorem numInessential_setOf_degree [Finite E'] [Nonempty E'] [ConnectedSpace Γ'.Realization] :
    Γ.numInessential {v | 3 ≤ Γ.degree v} = Nat.card E' := by
  rw [← h.image_setOf_degree, h.numInessential_image,
    Multigraph.numInessential_setOf_degree Γ' h.degree_ne_two]

variable [Fintype V] [Fintype V']

theorem essentialVertices_eq : Γ.essentialVertices = Γ'.essentialVertices.map φ := by
  rw [← Finset.coe_inj, Finset.coe_map, coe_essentialVertices, coe_essentialVertices,
    h.image_setOf_degree]

/-- The numbers of vertices of degree at least three agree. -/
theorem card_essentialVertices_eq : Γ.essentialVertices.card = Γ'.essentialVertices.card := by
  rw [h.essentialVertices_eq, Finset.card_map]

theorem essentialSets_eq (i : ℕ) :
    Γ.essentialSets i = (Γ'.essentialSets i).map (Finset.mapEmbedding φ).toEmbedding := by
  rw [essentialSets, h.essentialVertices_eq, Finset.powersetCard_map, essentialSets]

/-- Sums over the sets of `i` vertices of degree at least three. -/
theorem sum_essentialSets {M : Type*} [AddCommMonoid M] (i : ℕ) (F : Finset V → M) :
    ∑ S ∈ Γ.essentialSets i, F S = ∑ S ∈ Γ'.essentialSets i, F (S.map φ) := by
  rw [h.essentialSets_eq, Finset.sum_map]
  rfl

theorem maxComponents_eq (i : ℕ) : Γ.maxComponents i = Γ'.maxComponents i := by
  rw [maxComponents, h.essentialSets_eq, Finset.sup_map]
  exact Finset.sup_congr rfl fun S _ => (congrArg _ (Finset.coe_map φ S)).trans
    (h.numComponents_image S)

theorem maxEssential_eq (i : ℕ) : Γ.maxEssential i = Γ'.maxEssential i := by
  rw [maxEssential, h.essentialSets_eq, Finset.sup_map]
  exact Finset.sup_congr rfl fun S _ => (congrArg _ (Finset.coe_map φ S)).trans
    (h.numEssential_image S)

/-- **The numbers `Λ^i` of a graph and of its model without vertices of degree two agree.** -/
theorem maxInessential_eq (i : ℕ) : Γ.maxInessential i = Γ'.maxInessential i := by
  rw [maxInessential, h.essentialSets_eq, Finset.sup_map]
  exact Finset.sup_congr rfl fun S _ => (congrArg _ (Finset.coe_map φ S)).trans
    (h.numInessential_image S)

/-- **Sums over the sets `S` with `Λ^S = Λ^i`** agree for a graph and its model without vertices of
degree two, if the summands depend only on `E^S` and on the degrees of the vertices in `S`. The sum
in Theorem 1.2 of arXiv:2510.00201 has this form. -/
theorem sum_filter_essentialSets {M : Type*} [CommSemiring M] (i : ℕ) (a b : ℕ → M) :
    ∑ S ∈ (Γ.essentialSets i).filter fun S : Finset V =>
        Γ.numInessential S = Γ.maxInessential i,
      a (Γ.numEssential S) * ∏ w ∈ S, b (Γ.degree w) =
    ∑ S ∈ (Γ'.essentialSets i).filter fun S : Finset V' =>
        Γ'.numInessential S = Γ'.maxInessential i,
      a (Γ'.numEssential S) * ∏ w ∈ S, b (Γ'.degree w) := by
  rw [Finset.sum_filter, Finset.sum_filter, h.sum_essentialSets, h.maxInessential_eq]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Finset.coe_map, h.numInessential_image, h.numEssential_image, Finset.prod_map]
  simp only [h.degree_eq]

end IsSmoothing

end TopComb.Multigraph

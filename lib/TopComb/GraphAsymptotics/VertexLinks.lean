module

public import TopComb.GraphAsymptotics.LinkedWords
public import TopComb.GraphBraid.Explode

/-!
# Families of words up to moves of letters at the vertices of a graph

Let `Γ` be a graph. For a family of words of labels, one word for every edge, a letter at an end of
a word can be moved to every end of a word at the same vertex. At a vertex of degree at least three
the letters can also be interchanged. Therefore the classes of families of words are the classes for
a system of links: there is a multiset for every vertex of degree at least three, a link from this
multiset to every end at the vertex, and a link between the two ends at every vertex of degree two.

## Main definitions

* `TopComb.Multigraph.vertexLinks`: the system of links of a graph.
* `TopComb.Multigraph.VertexMove`: a letter is moved from an end of a word to an end at the same
  vertex.
* `TopComb.Multigraph.vertexClassEquiv`: the classes of linked components are the components of the
  graph.

## Main results

* `TopComb.Multigraph.eqvGen_vertexMove_iff`: for tuples without letters in the multisets, the moves
  at the vertices and the moves along the links generate the same equivalence relation.
* `TopComb.Multigraph.exists_eqvGen_anyMove`: every tuple is equivalent to a tuple without letters
  in the multisets.
* `TopComb.Multigraph.isOpen_vertexLinks`: if every component contains a vertex of degree different
  from two, then no class of linked components is a circle.

## References

* L. Hainaut, B. Knudsen, N. Wawrykow, *Representation asymptotics in the homology of pure graph
  braid groups*, arXiv:2510.00201, Proposition 3.10.
-/

@[expose] public section

noncomputable section

open Relation

namespace TopComb.Multigraph

open GraphAsymptotics GraphAsymptotics.WordsAndSets

universe u v w

variable {V : Type u} {E : Type v} (Γ : Multigraph V E)

/-! ### The links -/

/-- **The index set of the multisets**: the vertices of degree at least three. -/
abbrev EssentialVertex : Type u := {v : V // 3 ≤ Γ.degree v}

/-- The two ends at a vertex of degree two. -/
def passageEnds (v : {v // Γ.degree v = 2}) : Bool ≃ {h : E × Bool // Γ.ends h.1 h.2 = v.1} :=
  (finTwoEquiv.symm.trans (finCongr v.2.symm)).trans
    (Nat.equivFinOfCardPos (v.2.trans_ne two_ne_zero)).symm

/-- **The links of a graph**: every end at a vertex of degree at least three is linked to the
multiset of this vertex, and the two ends at a vertex of degree two are linked. -/
def vertexLinks : ComponentLinks E Γ.EssentialVertex
    ({h : E × Bool // 3 ≤ Γ.degree (Γ.ends h.1 h.2)} ⊕ {v // Γ.degree v = 2}) where
  ends x b := match x with
    | .inl h => bif b then .inr ⟨_, h.2⟩ else .inl h.1
    | .inr v => .inl (Γ.passageEnds v b).1
  eq_of_ends_eq {x b x' b' y} h h' := by
    rcases x with ⟨x, hx⟩ | v <;> rcases x' with ⟨x', hx'⟩ | v'
    · cases b <;> cases b' <;> cases h <;> cases h'
      exact ⟨rfl, rfl⟩
    · cases b <;> cases h
      have h1 := (Γ.passageEnds v' b').2
      rw [Sum.inl_injective h'] at h1
      rw [show Γ.ends x.1 x.2 = v'.1 from h1, v'.2] at hx
      omega
    · cases b' <;> cases h'
      have h1 := (Γ.passageEnds v b).2
      rw [Sum.inl_injective h] at h1
      rw [show Γ.ends x'.1 x'.2 = v.1 from h1, v.2] at hx'
      omega
    · have h1 := (Γ.passageEnds v b).2
      have h2 := (Γ.passageEnds v' b').2
      rw [Sum.inl_injective h] at h1
      rw [Sum.inl_injective h'] at h2
      obtain rfl : v = v' := Subtype.ext (h1.symm.trans h2)
      exact ⟨rfl, (Γ.passageEnds v).injective
        (Subtype.ext (Sum.inl_injective (h.trans h'.symm)))⟩

variable {Γ}

theorem vertexLinks_ends_inl_false (h : {h : E × Bool // 3 ≤ Γ.degree (Γ.ends h.1 h.2)}) :
    Γ.vertexLinks.ends (.inl h) false = .inl h.1 := rfl

theorem vertexLinks_ends_inl_true (h : {h : E × Bool // 3 ≤ Γ.degree (Γ.ends h.1 h.2)}) :
    Γ.vertexLinks.ends (.inl h) true = .inr ⟨_, h.2⟩ := rfl

theorem vertexLinks_ends_inr (v : {v // Γ.degree v = 2}) (b : Bool) :
    Γ.vertexLinks.ends (.inr v) b = .inl (Γ.passageEnds v b).1 := rfl

/-- At a vertex of degree at least three there is an end that is different from two given ends. -/
theorem exists_end_ne {v : V} (hv : 3 ≤ Γ.degree v) (a b : E × Bool) :
    ∃ h : E × Bool, Γ.ends h.1 h.2 = v ∧ h ≠ a ∧ h ≠ b := by
  by_contra! h1
  have h2 : {h : E × Bool | Γ.ends h.1 h.2 = v} ⊆ {a, b} := fun h hh => by
    by_cases ha : h = a
    · exact Or.inl ha
    · exact Or.inr (h1 h hh ha)
  have h3 := (Set.ncard_le_ncard h2).trans (Set.ncard_insert_le a {b})
  rw [Set.ncard_singleton] at h3
  exact absurd (hv.trans h3) (by norm_num)

/-- Two different ends at a vertex of degree two are the two ends of the link of this vertex. -/
theorem exists_passageEnds_eq {h h' : E × Bool} (hv : Γ.degree (Γ.ends h.1 h.2) = 2)
    (hh : Γ.ends h'.1 h'.2 = Γ.ends h.1 h.2) (hne : h ≠ h') : ∃ b,
      Γ.vertexLinks.ends (.inr ⟨_, hv⟩) b = .inl h ∧
        Γ.vertexLinks.ends (.inr ⟨_, hv⟩) (!b) = .inl h' := by
  obtain ⟨b, hb⟩ := (Γ.passageEnds ⟨_, hv⟩).surjective ⟨h, rfl⟩
  obtain ⟨b', hb'⟩ := (Γ.passageEnds ⟨_, hv⟩).surjective ⟨h', hh⟩
  have h1 : b' ≠ b := fun h1 => hne (congrArg Subtype.val (hb.symm.trans (h1 ▸ hb')))
  rw [Bool.eq_not_of_ne h1] at hb'
  exact ⟨b, congrArg Sum.inl (congrArg Subtype.val hb), congrArg Sum.inl (congrArg Subtype.val hb')⟩

/-- Two different ends at a vertex show that its degree is at least two. -/
theorem two_le_degree_of_ne [Finite E] {h h' : E × Bool} (hh : Γ.ends h'.1 h'.2 = Γ.ends h.1 h.2)
    (hne : h ≠ h') : 2 ≤ Γ.degree (Γ.ends h.1 h.2) := by
  have : Nontrivial {x : E × Bool // Γ.ends x.1 x.2 = Γ.ends h.1 h.2} :=
    ⟨⟨h, rfl⟩, ⟨h', hh⟩, fun h1 => hne (congrArg Subtype.val h1)⟩
  exact Finite.one_lt_card

/-! ### Moves of letters at the vertices -/

variable {I : Type w}

variable (Γ I) in
/-- **A letter is moved at a vertex**, from the end `h` to the end `h'` at the same vertex. -/
def VertexMove (p p' : WordsAndSets E Γ.EssentialVertex I) : Prop :=
  ∃ (h h' : E × Bool) (l : I) (q : WordsAndSets E Γ.EssentialVertex I),
    Γ.ends h.1 h.2 = Γ.ends h'.1 h'.2 ∧ addLetter (.inl h) l q = p ∧ addLetter (.inl h') l q = p'

theorem addLetter_inl_comm {h h' : E × Bool} (hh : h ≠ h') (l l' : I)
    (p : WordsAndSets E Γ.EssentialVertex I) :
    addLetter (.inl h) l (addLetter (.inl h') l' p) =
      addLetter (.inl h') l' (addLetter (.inl h) l p) :=
  addLetter_comm (fun h1 => absurd (Sum.inl_injective h1) hh) _ _ _

variable (Γ I) in
/-- The classes of tuples for the moves of letters at the vertices. -/
abbrev VertexMoveClass : Type max u v w := Quot (Γ.VertexMove I)

/-- The addition of a letter at a vertex of degree at least three is compatible with the moves. -/
theorem vertexMove_addLetter {h : E × Bool} (hh : 3 ≤ Γ.degree (Γ.ends h.1 h.2)) (l : I)
    {p p' : WordsAndSets E Γ.EssentialVertex I} (hp : Γ.VertexMove I p p') :
    (Quot.mk _ (addLetter (.inl h) l p) : Γ.VertexMoveClass I) =
      Quot.mk _ (addLetter (.inl h) l p') := by
  obtain ⟨a, b, l', q, hab, rfl, rfl⟩ := hp
  by_cases hv : Γ.ends a.1 a.2 = Γ.ends h.1 h.2
  · obtain ⟨c, hc, hca, hcb⟩ := exists_end_ne hh a b
    calc (Quot.mk _ (addLetter (.inl h) l (addLetter (.inl a) l' q)) : Γ.VertexMoveClass I)
      _ = Quot.mk _ (addLetter (.inl c) l (addLetter (.inl a) l' q)) :=
        Quot.sound ⟨h, c, l, _, hc.symm, rfl, rfl⟩
      _ = Quot.mk _ (addLetter (.inl c) l (addLetter (.inl b) l' q)) := by
        rw [addLetter_inl_comm hca, addLetter_inl_comm hcb]
        exact Quot.sound ⟨a, b, l', _, hab, rfl, rfl⟩
      _ = _ := Quot.sound ⟨c, h, l, _, hc, rfl, rfl⟩
  · rw [addLetter_inl_comm (h' := a) fun h1 => hv (by rw [h1]),
      addLetter_inl_comm (h' := b) fun h1 => hv (by rw [h1, hab])]
    exact Quot.sound ⟨a, b, l', _, hab, rfl, rfl⟩

/-- The addition of a letter at a vertex of degree at least three, for classes of tuples. -/
def addAtVertex (z : Γ.EssentialVertex × I) : Γ.VertexMoveClass I → Γ.VertexMoveClass I :=
  Quot.lift (fun p => Quot.mk _ (addLetter (.inl (exists_end_ne z.1.2
      (Classical.choice (nonempty_edges_of_degree (zero_lt_three.trans_le z.1.2)), false)
      (Classical.choice (nonempty_edges_of_degree (zero_lt_three.trans_le z.1.2)), false)).choose)
        z.2 p))
    fun _ _ hp => vertexMove_addLetter (by
      rw [(exists_end_ne z.1.2 _ _).choose_spec.1]
      exact z.1.2) _ hp

theorem addAtVertex_mk {v : Γ.EssentialVertex} {h : E × Bool} (hh : Γ.ends h.1 h.2 = v) (l : I)
    (p : WordsAndSets E Γ.EssentialVertex I) :
    addAtVertex (v, l) (Quot.mk _ p) = Quot.mk _ (addLetter (.inl h) l p) :=
  Quot.sound ⟨_, h, l, p, (exists_end_ne v.2 _ _).choose_spec.1.trans hh.symm, rfl, rfl⟩

/-- **At the vertices of degree at least three the order of the letters is irrelevant.** -/
instance : LeftCommutative (addAtVertex (Γ := Γ) (I := I)) := ⟨by
  rintro ⟨v, l⟩ ⟨v', l'⟩ ⟨p⟩
  have hv := nonempty_edges_of_degree (zero_lt_three.trans_le v.2)
  obtain ⟨h, hh, -⟩ := exists_end_ne v.2 (Classical.choice hv, false) (Classical.choice hv, false)
  obtain ⟨h', hh', hne, -⟩ := exists_end_ne v'.2 h h
  rw [addAtVertex_mk hh', addAtVertex_mk hh, addAtVertex_mk hh, addAtVertex_mk hh',
    addLetter_inl_comm hne.symm]⟩

section Fold

variable [Finite Γ.EssentialVertex]

/-- The class of a tuple if the letters of the multisets are added at the vertices. -/
def vertexFold (p : WordsAndSets E Γ.EssentialVertex I) : Γ.VertexMoveClass I :=
  (∑ᶠ v, (p.set v).map (Prod.mk v)).foldr addAtVertex (Quot.mk _ ⟨p.word, fun _ => 0⟩)

omit [Finite Γ.EssentialVertex] in
theorem vertexFold_of_set_eq_zero (u : E → List I) :
    vertexFold (Γ := Γ) ⟨u, fun _ => 0⟩ = Quot.mk _ ⟨u, fun _ => 0⟩ := by
  simp [vertexFold]

theorem vertexFold_addLetter_inr (v : Γ.EssentialVertex) (l : I)
    (p : WordsAndSets E Γ.EssentialVertex I) :
    vertexFold (addLetter (.inr v) l p) = addAtVertex (v, l) (vertexFold p) := by
  classical
  cases nonempty_fintype Γ.EssentialVertex
  simp only [vertexFold, finsum_eq_sum_of_fintype]
  rw [sum_eq_cons (l := (v, l)) (f := fun v => (p.set v).map (Prod.mk v)) v (by simp [addLetter])
    fun v' h => by simp [addLetter, h], Multiset.foldr_cons]
  rfl

omit [Finite Γ.EssentialVertex] in
theorem vertexFold_addLetter_inl (h : E × Bool) (l : I)
    (p : WordsAndSets E Γ.EssentialVertex I) : vertexFold (addLetter (.inl h) l p) =
      (∑ᶠ v, (p.set v).map (Prod.mk v)).foldr addAtVertex
        (Quot.mk _ (addLetter (.inl h) l ⟨p.word, fun _ => 0⟩)) := by
  rcases h with ⟨e, _ | _⟩ <;> rfl

theorem vertexFold_eq_of_anyMove {p p' : WordsAndSets E Γ.EssentialVertex I}
    (hp : EqvGen Γ.vertexLinks.AnyMove p p') : vertexFold p = vertexFold p' := by
  induction hp with
  | rel p p' h =>
    obtain ⟨h | v, l, q, rfl, rfl⟩ := h
    · rw [vertexLinks_ends_inl_false, vertexLinks_ends_inl_true, vertexFold_addLetter_inr,
        vertexFold_addLetter_inl, ← addAtVertex_mk (v := ⟨_, h.2⟩) rfl, vertexFold,
        ← Multiset.foldr_cons addAtVertex, ← Multiset.foldr_singleton addAtVertex _ (_, l),
        ← Multiset.foldr_add, add_comm, Multiset.singleton_add]
    · rw [vertexLinks_ends_inr, vertexLinks_ends_inr, vertexFold_addLetter_inl,
        vertexFold_addLetter_inl]
      exact congrArg (fun x => Multiset.foldr _ x _) (Quot.sound ⟨_, _, l, _,
        (Γ.passageEnds v false).2.trans (Γ.passageEnds v true).2.symm, rfl, rfl⟩)
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

end Fold

theorem anyMove_of_vertexMove [Finite E] {p p' : WordsAndSets E Γ.EssentialVertex I}
    (hp : EqvGen (Γ.VertexMove I) p p') : EqvGen Γ.vertexLinks.AnyMove p p' := by
  induction hp with
  | refl => exact .refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans _ _ _ ih'
  | rel _ _ hp =>
    obtain ⟨h, h', l, q, hh, rfl, rfl⟩ := hp
    by_cases hne : h = h'
    · subst hne
      exact .refl _
    by_cases h3 : 3 ≤ Γ.degree (Γ.ends h.1 h.2)
    · have h4 : ∀ k : E × Bool, Γ.ends k.1 k.2 = Γ.ends h.1 h.2 → EqvGen Γ.vertexLinks.AnyMove
          (addLetter (.inl k) l q) (addLetter (.inr ⟨_, h3⟩) l q) := fun k hk =>
        .rel _ _ ⟨.inl ⟨k, hk ▸ h3⟩, l, q, rfl, by
          rw [vertexLinks_ends_inl_true]
          simp only [hk]⟩
      exact (h4 h rfl).trans _ _ _ ((h4 h' hh.symm).symm _ _)
    · have h2 := two_le_degree_of_ne hh.symm hne
      obtain ⟨b, h5, h6⟩ := exists_passageEnds_eq (by omega) hh.symm hne
      cases b
      · exact .rel _ _ ⟨_, l, q, by rw [h5], by rw [← h6]; rfl⟩
      · exact .symm _ _ (.rel _ _ ⟨_, l, q, by rw [← h6]; rfl, by rw [h5]⟩)

/-- **The moves at the vertices and the moves along the links** generate the same equivalence
relation on the families of words. -/
theorem eqvGen_vertexMove_iff [Finite E] [Finite Γ.EssentialVertex] (u u' : E → List I) :
    EqvGen (Γ.VertexMove I) ⟨u, fun _ => 0⟩ ⟨u', fun _ => 0⟩ ↔
      EqvGen Γ.vertexLinks.AnyMove ⟨u, fun _ => 0⟩ ⟨u', fun _ => 0⟩ := by
  refine ⟨anyMove_of_vertexMove, fun h => ?_⟩
  have h1 := vertexFold_eq_of_anyMove h
  rw [vertexFold_of_set_eq_zero, vertexFold_of_set_eq_zero] at h1
  exact Quot.eqvGen_exact h1

/-- **Every tuple is equivalent to a family of words**: the letters of the multisets are moved to
the words. -/
theorem exists_eqvGen_anyMove [Finite Γ.EssentialVertex] (p : WordsAndSets E Γ.EssentialVertex I) :
    ∃ u : E → List I, EqvGen Γ.vertexLinks.AnyMove p ⟨u, fun _ => 0⟩ := by
  have h1 : ∀ (v : Γ.EssentialVertex) (l : I) (p p' : WordsAndSets E Γ.EssentialVertex I),
      EqvGen Γ.vertexLinks.AnyMove p p' → EqvGen Γ.vertexLinks.AnyMove (addLetter (.inr v) l p)
        (addLetter (.inr v) l p') := by
    intro v l p p' h
    have h2 : ∀ (x : ComponentEnd E Γ.EssentialVertex) (l' : I) q, addLetter (.inr v) l
        (addLetter x l' q) = addLetter x l' (addLetter (.inr v) l q) := fun x l' q =>
      addLetter_comm (fun _ => ⟨v, rfl⟩) _ _ _
    induction h with
    | rel p p' h =>
      obtain ⟨e, l', q, rfl, rfl⟩ := h
      exact .rel _ _ ⟨e, l', addLetter (.inr v) l q, (h2 _ _ _).symm, (h2 _ _ _).symm⟩
    | refl => exact .refl _
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans _ _ _ ih'
  induction p using induction_addLetter with
  | h0 u => exact ⟨u, .refl _⟩
  | h v l p ih =>
    obtain ⟨u, hu⟩ := ih
    have hv := nonempty_edges_of_degree (zero_lt_three.trans_le v.2)
    obtain ⟨h, hh, -⟩ := exists_end_ne v.2 (Classical.choice hv, false) (Classical.choice hv, false)
    refine ⟨(addLetter (.inl h) l (⟨u, fun _ => 0⟩ : WordsAndSets E Γ.EssentialVertex I)).word,
      (h1 v l _ _ hu).trans _ _ _ (.symm _ _ (.rel _ _ ⟨.inl ⟨h, hh ▸ v.2⟩, l, ⟨u, fun _ => 0⟩,
        ?_, ?_⟩))⟩
    · rcases h with ⟨e, _ | _⟩ <;> rfl
    · rw [vertexLinks_ends_inl_true]
      simp only [hh]

/-! ### The classes of linked components -/

theorem classOf_eq_of_ends_eq [Finite E] {h h' : E × Bool}
    (hh : Γ.ends h.1 h.2 = Γ.ends h'.1 h'.2) :
    Γ.vertexLinks.classOf (.inl h.1) = Γ.vertexLinks.classOf (.inl h'.1) := by
  by_cases hne : h = h'
  · rw [hne]
  by_cases h3 : 3 ≤ Γ.degree (Γ.ends h.1 h.2)
  · have h4 : ∀ k : E × Bool, Γ.ends k.1 k.2 = Γ.ends h.1 h.2 →
        Γ.vertexLinks.classOf (.inl k.1) = Γ.vertexLinks.classOf (.inr ⟨_, h3⟩) := fun k hk =>
      Quot.sound ⟨.inl ⟨k, hk ▸ h3⟩, rfl, by
        rw [vertexLinks_ends_inl_true]
        simp only [hk]
        rfl⟩
    exact (h4 h rfl).trans (h4 h' hh.symm).symm
  · have h2 := two_le_degree_of_ne hh.symm hne
    have h4 : Γ.degree (Γ.ends h.1 h.2) = 2 := by omega
    obtain ⟨b, h5, h6⟩ := exists_passageEnds_eq h4 hh.symm hne
    have h7 := ComponentLinks.classOf_component_eq (A := Γ.vertexLinks) (.inr ⟨_, h4⟩) b (!b)
    rwa [h5, h6] at h7

theorem classOf_inr_eq {v : Γ.EssentialVertex} {h : E × Bool} (hh : Γ.ends h.1 h.2 = v) :
    Γ.vertexLinks.classOf (.inr v) = Γ.vertexLinks.classOf (.inl h.1) :=
  .symm (Quot.sound ⟨.inl ⟨h, hh ▸ v.2⟩, rfl, by
    rw [vertexLinks_ends_inl_true]
    simp only [hh]
    rfl⟩)

/-- **The classes of linked components are the components of the graph.** -/
def vertexClassEquiv [Finite E] (hV : ∀ v, ∃ e b, Γ.ends e b = v) :
    ConnectedComponents Γ.Realization ≃ Quot Γ.vertexLinks.Rel := by
  let f : E ⊕ Γ.EssentialVertex → Γ.edgeGraph.ConnectedComponent :=
    Sum.elim Γ.edgeGraph.connectedComponentMk
      fun v => Γ.edgeGraph.connectedComponentMk (hV v).choose
  have hf : ∀ k k', Γ.vertexLinks.Rel k k' → f k = f k' := by
    rintro _ _ ⟨h | v, rfl, rfl⟩
    · obtain ⟨b, hb⟩ := (hV (Γ.ends h.1.1 h.1.2)).choose_spec
      exact SimpleGraph.ConnectedComponent.eq.2 (reachable_edgeGraph_of_ends_eq hb.symm)
    · exact SimpleGraph.ConnectedComponent.eq.2 (reachable_edgeGraph_of_ends_eq
        ((Γ.passageEnds v false).2.trans (Γ.passageEnds v true).2.symm))
  have hg : ∀ e e', Γ.edgeGraph.Reachable e e' →
      Γ.vertexLinks.classOf (.inl e) = Γ.vertexLinks.classOf (.inl e') := by
    rintro e e' ⟨w⟩
    induction w with
    | nil => rfl
    | cons h _ ih =>
      obtain ⟨-, b, b', h⟩ := h
      exact (classOf_eq_of_ends_eq (h := (_, b)) (h' := (_, b')) h).trans ih
  exact (componentsEquiv hV).trans
    { toFun := SimpleGraph.ConnectedComponent.lift
        (fun e => Γ.vertexLinks.classOf (.inl e)) fun e e' w _ => hg e e' ⟨w⟩
      invFun := Quot.lift f hf
      left_inv := by rintro ⟨e⟩; rfl
      right_inv := by
        rintro ⟨e | v⟩
        · rfl
        · obtain ⟨b, hb⟩ := (hV v).choose_spec
          exact (classOf_inr_eq (h := (_, b)) hb).symm }

theorem vertexClassEquiv_vertex [Finite E] (hV : ∀ v, ∃ e b, Γ.ends e b = v) (h : E × Bool) :
    vertexClassEquiv hV (ConnectedComponents.mk (.vertex (Γ.ends h.1 h.2))) =
      Γ.vertexLinks.classOf (.inl h.1) := by
  rw [vertexClassEquiv, Equiv.trans_apply, componentsEquiv_vertex]
  rfl

theorem isEssential_vertexClassEquiv [Finite E] (hV : ∀ v, ∃ e b, Γ.ends e b = v)
    (c : ConnectedComponents Γ.Realization) :
    Γ.IsEssentialComponent c ↔ Γ.vertexLinks.IsEssential (vertexClassEquiv hV c) := by
  have h1 : ∀ v : Γ.EssentialVertex, vertexClassEquiv hV (ConnectedComponents.mk (.vertex v.1)) =
      Γ.vertexLinks.classOf (.inr v) := fun v => by
    obtain ⟨e, b, hb⟩ := hV v
    rw [classOf_inr_eq (h := (e, b)) hb, ← vertexClassEquiv_vertex hV, hb]
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact ⟨⟨v, hv⟩, (h1 ⟨v, hv⟩).symm⟩
  · rintro ⟨v, hv⟩
    exact ⟨v, v.2, (vertexClassEquiv hV).injective ((h1 v).trans hv)⟩

/-- The number of classes with a multiset is the number of components with a vertex of degree at
least three. -/
theorem numSets_vertexLinks [Finite E] (hV : ∀ v, ∃ e b, Γ.ends e b = v) :
    Γ.vertexLinks.numSets = Nat.card {c // Γ.IsEssentialComponent c} :=
  (Nat.card_congr ((vertexClassEquiv hV).subtypeEquiv (isEssential_vertexClassEquiv hV))).symm

/-- The number of classes without a multiset is the number of the other components. -/
theorem numWords_vertexLinks [Finite E] (hV : ∀ v, ∃ e b, Γ.ends e b = v) :
    Γ.vertexLinks.numWords = Nat.card {c // ¬Γ.IsEssentialComponent c} :=
  (Nat.card_congr ((vertexClassEquiv hV).subtypeEquiv
    fun c => not_congr (isEssential_vertexClassEquiv hV c))).symm

/-- If every component of the graph contains a vertex of degree different from two, then no class of
linked components is a circle. -/
theorem isOpen_vertexLinks [Finite E] (hV : ∀ v, ∃ e b, Γ.ends e b = v)
    (hc : ∀ c : ConnectedComponents Γ.Realization, ∃ v, Γ.degree v ≠ 2 ∧
      ConnectedComponents.mk (.vertex v) = c) : Γ.vertexLinks.IsOpen := by
  intro e
  obtain ⟨v, hv, h⟩ := hc ((vertexClassEquiv hV).symm (Γ.vertexLinks.classOf (.inl e)))
  obtain ⟨e', b, rfl⟩ := hV v
  rw [Equiv.eq_symm_apply, vertexClassEquiv_vertex hV (e', b)] at h
  by_cases h3 : 3 ≤ Γ.degree (Γ.ends e' b)
  · exact Or.inl ⟨⟨_, h3⟩, (classOf_inr_eq (h := (e', b)) rfl).trans h⟩
  · refine Or.inr ⟨(e', b), h, ?_⟩
    rintro (⟨x, hx⟩ | v) c h4
    · cases c <;> cases h4
      exact h3 hx
    · have h5 := (Γ.passageEnds v c).2
      rw [Sum.inl_injective h4] at h5
      exact hv (h5 ▸ v.2)

end TopComb.Multigraph

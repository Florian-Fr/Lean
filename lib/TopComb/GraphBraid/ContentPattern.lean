module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Set.Finite.List
public import TopComb.GraphConfiguration.Realization

/-!
# Patterns of labelled points on a graph

The combinatorial type of a configuration of points with labels in a set `I` on a graph is described
by the state of every vertex and by a word for every edge. A vertex is empty, or it is occupied by a
point at rest, or a point moves away from it on one of the ends of edges at the vertex. The word of
an edge lists the labels of the points in the middle of the edge, from the first end to the second
one. Labels can be repeated. The patterns form a poset: a moving point can be put back to its vertex
or into the middle of its edge, where its label becomes the first or the last letter of the word.

The *content* of a pattern is the multiset of the labels of all points. For the poset of all
patterns with a given content there are variants in which only some ends of edges are *allowed*:
points move only on allowed ends, and only the vertices with an allowed end can be occupied. If no
end is allowed, then all points are in the middle of edges.

An end of an edge is a pair `(e, b)`. The two ends of a loop are different, and so loops and
multiple edges need no special treatment.

## Main definitions

* `TopComb.Multigraph.ContentPattern Γ I`: the patterns, with the partial order.
* `TopComb.Multigraph.ContentPattern.content`: the content of a pattern.
* `TopComb.Multigraph.ContentPattern.setState`, `TopComb.Multigraph.ContentPattern.addLetter`: the
  change of the state of a vertex, and the addition of a letter to a word at an end of an edge.
* `TopComb.Multigraph.contentPart Γ A c`: the patterns with content `c` for the set `A` of allowed
  ends of edges.

## Main results

* `TopComb.Multigraph.ContentPattern.le_setState_iff`: the patterns below a pattern with a moving
  point in which the vertex of this point is empty.
* `TopComb.Multigraph.finite_contentPart`: there are finitely many patterns with a given content.

## References

* L. Hainaut, B. Knudsen, N. Wawrykow, *Representation asymptotics in the homology of pure graph
  braid groups*, arXiv:2510.00201.
* J. Świątkowski, *Estimates for homological dimension of configuration spaces of graphs*, Colloq.
  Math. 89 (2001), 69–79.
-/

@[expose] public section

noncomputable section

open Set
open scoped Classical

universe u v w

namespace TopComb.Multigraph

variable {V : Type u} {E : Type v} {I : Type w}

/-! ### States of a vertex -/

/-- **The state of a vertex**: `none` if the vertex is empty, `some (l, none)` if a point with the
label `l` rests there, and `some (l, some h)` if a point with the label `l` moves on the end `h` of
an edge. -/
abbrev VertexState (E : Type v) (I : Type w) : Type (max v w) := Option (I × Option (E × Bool))

namespace VertexState

variable {o o' o'' : VertexState E I} {l l' : I} {h h' : E × Bool}

/-- The state `o` arises from `o'` by putting a moving point at the vertex or into the edge. -/
def IsFace (o o' : VertexState E I) : Prop :=
  o = o' ∨ ∃ l h, o' = some (l, some h) ∧ (o = none ∨ o = some (l, none))

/-- The label of a point that moves on the end `h`, as a word with at most one letter. -/
def moving (o : VertexState E I) (h : E × Bool) : List I :=
  match o with
  | some (l, some k) => if k = h then [l] else []
  | _ => []

/-- The label of a point that is put from the end `h` into the middle of the edge if the state `o'`
is replaced by `o`, as a word with at most one letter. -/
def pushed (o o' : VertexState E I) (h : E × Bool) : List I := if o = none then o'.moving h else []

/-- The label of the point at the vertex, as a multiset with at most one element. -/
def label : VertexState E I → Multiset I
  | none => 0
  | some (l, _) => {l}

@[simp] theorem label_none : label (none : VertexState E I) = 0 := rfl

@[simp] theorem label_some (l : I) (k : Option (E × Bool)) :
    label (some (l, k) : VertexState E I) = {l} := rfl

@[simp] theorem moving_none (h : E × Bool) : moving (none : VertexState E I) h = [] := rfl

@[simp] theorem moving_rest (l : I) (h : E × Bool) :
    moving (some (l, none) : VertexState E I) h = [] := rfl

@[simp] theorem moving_move (l : I) (k h : E × Bool) :
    moving (some (l, some k) : VertexState E I) h = if k = h then [l] else [] := rfl

@[simp] theorem pushed_none (o : VertexState E I) (h : E × Bool) :
    pushed none o h = o.moving h := ite_eq_left rfl

@[simp] theorem pushed_some (x : I × Option (E × Bool)) (o : VertexState E I) (h : E × Bool) :
    pushed (some x) o h = [] := ite_eq_right (by simp)

@[simp] theorem pushed_self (o : VertexState E I) (h : E × Bool) : pushed o o h = [] := by
  cases o <;> simp

theorem mem_moving {i : I} : i ∈ o.moving h ↔ o = some (i, some h) := by
  rcases o with _ | ⟨l, _ | k⟩
  · simp
  · simp
  · by_cases hk : k = h
    · simp [hk, eq_comm]
    · simp [hk]

namespace IsFace

theorem refl (o : VertexState E I) : IsFace o o := Or.inl rfl

theorem trans (h : IsFace o o') (h' : IsFace o' o'') : IsFace o o'' := by
  rcases h with rfl | ⟨l, k, rfl, h⟩
  · exact h'
  · rcases h' with rfl | ⟨l', k', rfl, h' | h'⟩
    · exact Or.inr ⟨l, k, rfl, h⟩
    all_goals simp at h'

theorem antisymm (h : IsFace o o') (h' : IsFace o' o) : o = o' := by
  rcases h with rfl | ⟨l, k, rfl, rfl | rfl⟩
  · rfl
  all_goals rcases h' with h' | ⟨l', k', h', -⟩ <;> simp at h'

theorem eq_of_none (h : IsFace o none) : o = none := by
  rcases h with rfl | ⟨l, k, h, -⟩
  · rfl
  · cases h

theorem eq_of_rest (h : IsFace o (some (l, none))) : o = some (l, none) := by
  rcases h with rfl | ⟨l, k, h, -⟩
  · rfl
  · cases h

theorem eq_of_move {k : E × Bool} (h : IsFace (some (l, some k)) o) : o = some (l, some k) := by
  rcases h with rfl | ⟨l, k, -, h | h⟩
  · rfl
  all_goals cases h

/-- The labels that are put into the edge in two steps. At most one of the two words on the right is
not empty. -/
theorem pushed_trans (h : IsFace o o') (h' : IsFace o' o'') (k : E × Bool) :
    pushed o o'' k = pushed o o' k ++ pushed o' o'' k ∧
      pushed o o'' k = pushed o' o'' k ++ pushed o o' k := by
  rcases h with rfl | ⟨l, m, rfl, h⟩
  · simp
  · rw [h'.eq_of_move]
    simp

end IsFace

end VertexState

open VertexState

/-! ### Patterns -/

/-- **A pattern of labelled points** on a graph: the state of every vertex, and the word of the
labels in the middle of every edge. -/
structure ContentPattern (Γ : Multigraph V E) (I : Type w) where
  /-- The state of a vertex. -/
  state : V → VertexState E I
  /-- The labels of the points in the middle of an edge. -/
  word : E → List I
  /-- A point moves away from a vertex on an end of an edge at this vertex. -/
  ends_eq : ∀ v l h, state v = some (l, some h) → Γ.ends h.1 h.2 = v

namespace ContentPattern

variable {Γ : Multigraph V E} {p q r : Γ.ContentPattern I} {v x : V} {l : I} {h : E × Bool}

@[ext] theorem ext (h : p.state = q.state) (h' : p.word = q.word) : p = q := by
  cases p
  cases q
  congr

/-- The word that is added at the end `h` of an edge if the pattern `q` is replaced by `p`. -/
def pushed (p q : Γ.ContentPattern I) (h : E × Bool) : List I :=
  VertexState.pushed (p.state (Γ.ends h.1 h.2)) (q.state (Γ.ends h.1 h.2)) h

/-- **The order of the patterns**: `p ≤ q` if `p` arises from `q` by putting some of the moving
points at their vertices, and others into the middle of their edges. -/
instance : LE (Γ.ContentPattern I) where
  le p q := (∀ v, IsFace (p.state v) (q.state v)) ∧
    ∀ e, p.word e = pushed p q (e, false) ++ (q.word e ++ pushed p q (e, true))

theorem le_def : p ≤ q ↔ (∀ v, IsFace (p.state v) (q.state v)) ∧
    ∀ e, p.word e = pushed p q (e, false) ++ (q.word e ++ pushed p q (e, true)) := Iff.rfl

theorem pushed_eq_nil (hv : p.state (Γ.ends h.1 h.2) = q.state (Γ.ends h.1 h.2)) :
    pushed p q h = [] := by
  rw [pushed, hv, pushed_self]

/-- The states of the vertices determine the words of the patterns below a pattern. -/
theorem eq_of_le_of_le (h : p ≤ r) (h' : q ≤ r) (hs : p.state = q.state) : p = q := by
  refine ContentPattern.ext hs (funext fun e => ?_)
  rw [h.2, h'.2]
  simp only [pushed, hs]

instance : PartialOrder (Γ.ContentPattern I) where
  le_refl p := ⟨fun v => .refl _, fun e => by simp [pushed]⟩
  le_trans p q r h h' := by
    refine ⟨fun v => (h.1 v).trans (h'.1 v), fun e => ?_⟩
    have h1 : pushed p r (e, false) = _ := ((h.1 _).pushed_trans (h'.1 _) (e, false)).1
    have h2 : pushed p r (e, true) = _ := ((h.1 _).pushed_trans (h'.1 _) (e, true)).2
    rw [h.2, h'.2, h1, h2]
    simp [pushed]
  le_antisymm p q h h' := by
    have h1 : p.state = q.state := funext fun v => (h.1 v).antisymm (h'.1 v)
    exact eq_of_le_of_le h ⟨fun v => .refl _, fun e => by simp [pushed]⟩ h1

/-- If no point moves, then only the pattern itself is below a pattern. -/
theorem eq_of_le_of_state (h : p ≤ q) (hq : ∀ v, q.state v = none) : p = q :=
  eq_of_le_of_le h le_rfl (funext fun v => by
    have h1 := h.1 v
    rw [hq] at h1
    rw [h1.eq_of_none, hq])

/-! ### The change of a state -/

/-- The state of the vertex `v` is replaced by `o`. -/
def setState (p : Γ.ContentPattern I) (v : V) (o : VertexState E I)
    (ho : ∀ l h, o = some (l, some h) → Γ.ends h.1 h.2 = v) : Γ.ContentPattern I where
  state := Function.update p.state v o
  word := p.word
  ends_eq x l h hx := by
    by_cases hxv : x = v
    · subst hxv
      rw [Function.update_self] at hx
      exact ho l h hx
    · rw [Function.update_of_ne hxv] at hx
      exact p.ends_eq x l h hx

section SetState

variable {o o' : VertexState E I} {ho : ∀ l h, o = some (l, some h) → Γ.ends h.1 h.2 = v}
  {ho' : ∀ l h, o' = some (l, some h) → Γ.ends h.1 h.2 = v}

@[simp] theorem setState_state_self : (p.setState v o ho).state v = o := Function.update_self _ _ _

theorem setState_state_of_ne (hx : x ≠ v) : (p.setState v o ho).state x = p.state x :=
  Function.update_of_ne hx _ _

theorem setState_setState : (p.setState v o ho).setState v o' ho' = p.setState v o' ho' :=
  ContentPattern.ext (Function.update_idem _ _ _) rfl

theorem setState_eq_self (h : p.state v = o) : p.setState v o ho = p := by
  subst h
  exact ContentPattern.ext (Function.update_eq_self _ _) rfl

/-- The order in terms of the state of one vertex and of the states of the other vertices. -/
theorem le_iff_at (v : V) : p ≤ q ↔ IsFace (p.state v) (q.state v) ∧
    (∀ x ≠ v, IsFace (p.state x) (q.state x)) ∧
      ∀ e, p.word e = pushed p q (e, false) ++ (q.word e ++ pushed p q (e, true)) := by
  rw [le_def, ← and_assoc]
  refine and_congr_left fun _ => ⟨fun h => ⟨h v, fun x _ => h x⟩, fun h x => ?_⟩
  by_cases hx : x = v
  · exact hx ▸ h.1
  · exact h.2 x hx

theorem pushed_setState_of_ne (hv : Γ.ends h.1 h.2 ≠ v) :
    pushed (p.setState v o ho) (q.setState v o' ho') h = pushed p q h := by
  rw [pushed, setState_state_of_ne hv, setState_state_of_ne hv, pushed]

/-- The order after a change of the states of a vertex, if no letter is put into an edge at this
vertex. -/
theorem setState_le_setState_iff (hp : p.state v = none) (hq : q.state v = none)
    (h : ∀ k, VertexState.pushed o o' k = []) :
    p.setState v o ho ≤ q.setState v o' ho' ↔ IsFace o o' ∧ p ≤ q := by
  rw [le_iff_at v, le_iff_at v (p := p), setState_state_self, setState_state_self, hp, hq]
  refine and_congr_right fun _ => ?_
  rw [and_iff_right (IsFace.refl _)]
  have key : ∀ k, pushed (p.setState v o ho) (q.setState v o' ho') k = pushed p q k := fun k => by
    by_cases hk : Γ.ends k.1 k.2 = v
    · rw [pushed_eq_nil (p := p) (q := q) (by rw [hk, hp, hq]), pushed, hk, setState_state_self,
        setState_state_self, h]
    · exact pushed_setState_of_ne hk
  simp only [key]
  exact and_congr (forall₂_congr fun x hx => by
    rw [setState_state_of_ne hx, setState_state_of_ne hx]) Iff.rfl

end SetState

/-! ### The addition of a letter -/

/-- The word with the letter `l` if `h = k`, and the empty word otherwise. -/
def single (l : I) (h k : E × Bool) : List I := if h = k then [l] else []

/-- **The addition of a letter** at the end `h` of an edge: at the beginning of the word for the
first end of the edge, at the end of the word for the second end. -/
def addLetter (p : Γ.ContentPattern I) (l : I) (h : E × Bool) : Γ.ContentPattern I :=
  ⟨p.state, fun e => single l h (e, false) ++ (p.word e ++ single l h (e, true)), p.ends_eq⟩

@[simp] theorem addLetter_state : (p.addLetter l h).state = p.state := rfl

theorem addLetter_word (e : E) :
    (p.addLetter l h).word e = single l h (e, false) ++ (p.word e ++ single l h (e, true)) := rfl

theorem addLetter_word_of_ne {e : E} (he : h.1 ≠ e) : (p.addLetter l h).word e = p.word e := by
  have : ∀ b, single l h (e, b) = [] := fun b => ite_eq_right fun h1 => he (by rw [h1])
  rw [addLetter_word, this, this, List.nil_append, List.append_nil]

theorem addLetter_word_false (e : E) : (p.addLetter l (e, false)).word e = l :: p.word e := by
  simp [addLetter_word, single]

theorem addLetter_word_true (e : E) : (p.addLetter l (e, true)).word e = p.word e ++ [l] := by
  simp [addLetter_word, single]

theorem length_addLetter_word (e : E) :
    ((p.addLetter l h).word e).length = (p.word e).length + if h.1 = e then 1 else 0 := by
  obtain ⟨e', b⟩ := h
  by_cases he : e' = e
  · subst he
    cases b
    · rw [addLetter_word_false]
      simp
    · rw [addLetter_word_true]
      simp
  · rw [addLetter_word_of_ne he]
    simp [he]

/-- The letter and the pattern are determined by the result. -/
theorem eq_and_eq_of_addLetter_eq {l' : I} (h1 : p.addLetter l h = q.addLetter l' h) :
    l = l' ∧ p = q := by
  have h2 := fun e => congrFun (congrArg word h1) e
  have h3 : ∀ e, h.1 ≠ e → p.word e = q.word e := fun e he => by
    have := h2 e
    rwa [addLetter_word_of_ne he, addLetter_word_of_ne he] at this
  have h4 : l = l' ∧ p.word h.1 = q.word h.1 := by
    have h4 := h2 h.1
    obtain ⟨e, _ | _⟩ := h
    · rw [addLetter_word_false, addLetter_word_false] at h4
      exact List.cons_eq_cons.1 h4
    · rw [addLetter_word_true, addLetter_word_true] at h4
      obtain ⟨h5, h6⟩ := List.append_inj' h4 rfl
      exact ⟨List.head_eq_of_cons_eq h6, h5⟩
  refine ⟨h4.1, ContentPattern.ext (show (p.addLetter l h).state = (q.addLetter l' h).state by
    rw [h1]) (funext fun e => ?_)⟩
  by_cases he : h.1 = e
  · exact he ▸ h4.2
  · exact h3 e he

theorem addLetter_le_addLetter (hpq : p ≤ q) (l : I) (h : E × Bool)
    (hv : q.state (Γ.ends h.1 h.2) = none) : p.addLetter l h ≤ q.addLetter l h := by
  refine ⟨hpq.1, fun e => ?_⟩
  change _ = pushed p q (e, false) ++ (_ ++ pushed p q (e, true))
  rw [addLetter_word, addLetter_word, hpq.2]
  have key : ∀ b, single l h (e, b) = [] ∨ pushed p q (e, b) = [] := fun b => by
    by_cases hb : h = (e, b)
    · subst hb
      have h1 := hpq.1 (Γ.ends e b)
      rw [hv] at h1
      exact Or.inr (pushed_eq_nil (h1.eq_of_none.trans hv.symm))
    · exact Or.inl (ite_eq_right hb)
  rcases key false with h1 | h1 <;> rcases key true with h2 | h2 <;> simp [h1, h2]

/-- **The patterns below a pattern with a moving point** in which the vertex of this point is empty:
the letter of the moving point is added to the word of the edge. -/
theorem le_setState_iff (hp : p.state v = none) (hq : q.state v = none) (hh : Γ.ends h.1 h.2 = v)
    {ho : ∀ l' h', some (l, some h) = some (l', some h') → Γ.ends h'.1 h'.2 = v} :
    p ≤ q.setState v (some (l, some h)) ho ↔ p ≤ q.addLetter l h := by
  rw [le_iff_at v, le_iff_at v (q := q.addLetter l h), setState_state_self, addLetter_state, hp, hq]
  refine and_congr (iff_of_true (Or.inr ⟨l, h, rfl, Or.inl rfl⟩) (.refl _))
    (and_congr (forall₂_congr fun x hx => by rw [setState_state_of_ne hx]) ?_)
  have key : ∀ k, pushed p (q.setState v (some (l, some h)) ho) k = single l h k ++ pushed p q k ∧
      pushed p (q.setState v (some (l, some h)) ho) k = pushed p q k ++ single l h k := fun k => by
    by_cases hk : Γ.ends k.1 k.2 = v
    · rw [pushed_eq_nil (p := p) (q := q) (by rw [hk, hp, hq]), pushed, hk, hp, setState_state_self]
      simp [single]
    · have h1 : single l h k = [] := ite_eq_right fun h1 => hk (by rw [← h1, hh])
      rw [h1, pushed, setState_state_of_ne hk]
      simp [pushed]
  refine forall_congr' fun e => ?_
  rw [(key (e, false)).2, (key (e, true)).1, addLetter_word]
  change _ ↔ _ = pushed p q (e, false) ++ (_ ++ pushed p q (e, true))
  simp only [List.append_assoc]
  exact Iff.rfl

/-! ### The content -/

section Content

variable [Fintype V] [Fintype E]

/-- **The content** of a pattern: the multiset of the labels of all points. -/
def content (p : Γ.ContentPattern I) : Multiset I :=
  ∑ v, (p.state v).label + ∑ e, (p.word e : Multiset I)

theorem content_setState (hp : p.state v = none) (l : I) (k : Option (E × Bool))
    (ho : ∀ l' h, some (l, k) = some (l', some h) → Γ.ends h.1 h.2 = v) :
    (p.setState v (some (l, k)) ho).content = l ::ₘ p.content := by
  rw [content, content, ← Finset.add_sum_erase _ _ (Finset.mem_univ v),
    ← Finset.add_sum_erase _ (fun v => (p.state v).label) (Finset.mem_univ v), hp,
    setState_state_self, Finset.sum_congr rfl fun x hx => by
      rw [setState_state_of_ne (Finset.ne_of_mem_erase hx)], label_some, label_none, zero_add,
    ← Multiset.singleton_add, add_assoc]
  rfl

theorem content_addLetter (l : I) (h : E × Bool) :
    (p.addLetter l h).content = l ::ₘ p.content := by
  have h1 : ∀ e, ((p.addLetter l h).word e : Multiset I) =
      (p.word e : Multiset I) + if h.1 = e then {l} else 0 := fun e => by
    obtain ⟨e', b⟩ := h
    by_cases he : e' = e
    · subst he
      rw [ite_eq_left rfl, ← Multiset.coe_singleton, Multiset.coe_add, Multiset.coe_eq_coe]
      cases b
      · rw [addLetter_word_false]
        exact (List.perm_append_singleton _ _).symm
      · rw [addLetter_word_true]
    · rw [addLetter_word_of_ne he, ite_eq_right he, add_zero]
  rw [content, content, Finset.sum_congr rfl fun e _ => h1 e, Finset.sum_add_distrib,
    Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _), ← Multiset.singleton_add, addLetter_state,
    ← add_assoc, add_comm]

theorem word_le_content (p : Γ.ContentPattern I) (e : E) : (p.word e : Multiset I) ≤ p.content :=
  (Finset.single_le_sum (f := fun e => (p.word e : Multiset I)) (fun _ _ => Multiset.zero_le _)
    (Finset.mem_univ e)).trans (Multiset.le_add_left _ _)

end Content

end ContentPattern

/-! ### Allowed ends of edges -/

variable (Γ : Multigraph V E)

/-- The points move only on the ends of edges in `A`, and only the vertices with an end in `A` can
be occupied. -/
def ContentPattern.IsAllowed {Γ : Multigraph V E} (A : Set (E × Bool)) (p : Γ.ContentPattern I) :
    Prop :=
  ∀ v l k, p.state v = some (l, k) → (∃ h ∈ A, Γ.ends h.1 h.2 = v) ∧ ∀ h, k = some h → h ∈ A

/-- **The patterns with content `c` for the set `A` of allowed ends of edges.** -/
def contentPart [Fintype V] [Fintype E] (A : Set (E × Bool)) (c : Multiset I) :
    Set (Γ.ContentPattern I) := {p | p.content = c ∧ p.IsAllowed A}

variable {Γ} {A : Set (E × Bool)} {c : Multiset I}

theorem ContentPattern.IsAllowed.state_eq_none {p : Γ.ContentPattern I} (hp : p.IsAllowed A) {v : V}
    (hv : ∀ h ∈ A, Γ.ends h.1 h.2 ≠ v) : p.state v = none := by
  rcases h : p.state v with _ | ⟨l, k⟩
  · rfl
  · obtain ⟨k, hk, hk'⟩ := (hp v l k h).1
    exact (hv k hk hk').elim

/-- If no end is allowed, then all vertices are empty. -/
theorem ContentPattern.isAllowed_empty_iff {p : Γ.ContentPattern I} :
    p.IsAllowed ∅ ↔ ∀ v, p.state v = none :=
  ⟨fun h v => h.state_eq_none (by simp), fun h v l k hv => by rw [h] at hv; cases hv⟩

/-- **There are finitely many patterns with a given content.** -/
instance finite_contentPart [Fintype V] [Fintype E] [Finite I] : Finite (Γ.contentPart A c) := by
  have h1 : Finite {w : List I // w.length ≤ c.card} := List.finite_length_le I c.card
  let f : Γ.contentPart A c → (V → VertexState E I) × (E → {w : List I // w.length ≤ c.card}) :=
    fun p => (p.1.state, fun e => ⟨p.1.word e, by
      have := Multiset.card_le_card (p.1.word_le_content e)
      rwa [p.2.1] at this⟩)
  refine Finite.of_injective f fun p q h => Subtype.ext (ContentPattern.ext (congrArg Prod.fst h)
    (funext fun e => congrArg Subtype.val (congrFun (congrArg Prod.snd h) e)))

end TopComb.Multigraph

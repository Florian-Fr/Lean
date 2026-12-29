module

public import Mathlib.Data.Finset.Sort
public import TopComb.GraphBraid.ContentPattern
public import TopComb.GraphConfiguration.Pattern

/-!
# Patterns of numbered points as patterns of labelled points

The patterns of `n` numbered points on a finite graph (`TopComb.Multigraph.Pattern`) are the
patterns of labelled points whose content is the set of all numbers. This module contains the
relation between the two kinds of patterns and shows that it is compatible with the partial orders,
and that every pattern of numbered points is a pattern of labelled points.

## Main definitions

* `TopComb.Multigraph.Pattern.IsLabelling`: the relation between a pattern of numbered points and a
  pattern of labelled points.

## Main results

* `TopComb.Multigraph.Pattern.IsLabelling.mono`, `TopComb.Multigraph.Pattern.IsLabelling.le_of_le`:
  the relation is compatible with the orders.
* `TopComb.Multigraph.Pattern.exists_isLabelling`: the labels of a pattern of numbered points.

## References

* J. Świątkowski, *Estimates for homological dimension of configuration spaces of graphs*, Colloq.
  Math. 89 (2001), 69–79.
-/

@[expose] public section

noncomputable section

open Set
open scoped Classical

universe u v

namespace TopComb.Multigraph

open VertexState ContentPattern

variable {V : Type u} {E : Type v} {Γ : Multigraph V E} {n : ℕ}

/-! ### The places of the labels -/

section Places

variable {s t : Γ.ContentPattern (Fin n)} {i j : Fin n} {a b : Place V E} {e : E}

/-- The point with the label `i` has the place `a`. -/
def ContentPattern.IsAt (s : Γ.ContentPattern (Fin n)) (i : Fin n) : Place V E → Prop
  | .rest v => s.state v = some (i, none)
  | .move e b => s.state (Γ.ends e b) = some (i, some (e, b))
  | .mid e => i ∈ s.word e

variable (Γ) in
/-- The vertex or the edge that contains a point with a given place. -/
def Place.cell : Place V E → V ⊕ E
  | .rest v => .inl v
  | .move e b => .inl (Γ.ends e b)
  | .mid e => .inr e

/-- The labels at a vertex or in the middle of an edge. -/
def ContentPattern.cellContent (s : Γ.ContentPattern (Fin n)) : V ⊕ E → Multiset (Fin n) :=
  Sum.elim (fun v => (s.state v).label) fun e => s.word e

theorem VertexState.mem_label {o : VertexState E (Fin n)} :
    i ∈ o.label ↔ ∃ k, o = some (i, k) := by
  rcases o with _ | ⟨l, k⟩
  · simp
  · simp [eq_comm]

theorem ContentPattern.IsAt.mem_cellContent (h : s.IsAt i a) : i ∈ s.cellContent (a.cell Γ) := by
  cases a with
  | rest v => exact mem_label.2 ⟨_, h⟩
  | move e b => exact mem_label.2 ⟨_, h⟩
  | mid e => exact h

theorem ContentPattern.exists_isAt {x : V ⊕ E} (h : i ∈ s.cellContent x) :
    ∃ a, s.IsAt i a ∧ a.cell Γ = x := by
  rcases x with v | e
  · obtain ⟨_ | ⟨e, b⟩, hk⟩ := mem_label.1 h
    · exact ⟨.rest v, hk, rfl⟩
    · obtain rfl := s.ends_eq v i _ hk
      exact ⟨.move e b, hk, rfl⟩
  · exact ⟨.mid e, h, rfl⟩

theorem ContentPattern.IsAt.eq_of_cell (h : s.IsAt i a) (h' : s.IsAt i b)
    (hab : a.cell Γ = b.cell Γ) : a = b := by
  cases a <;> cases b <;> simp only [Place.cell, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at hab
  · rw [hab]
  · subst hab
    have := h.symm.trans h'
    simp at this
  · subst hab
    have := h.symm.trans h'
    simp at this
  · rw [IsAt, hab] at h
    have := h.symm.trans h'
    simp only [Option.some.injEq, Prod.mk.injEq, true_and] at this
    rw [this.1, this.2]
  · rw [hab]

variable [Fintype V] [Fintype E]

theorem ContentPattern.content_eq_sum_cellContent (s : Γ.ContentPattern (Fin n)) :
    s.content = ∑ x, s.cellContent x := by
  rw [Fintype.sum_sum_type]
  rfl

theorem ContentPattern.existsUnique_isAt
    (h : s.content = (Finset.univ : Finset (Fin n)).val) (i : Fin n) : ∃! a, s.IsAt i a := by
  rw [content_eq_sum_cellContent] at h
  have h1 : i ∈ ∑ x, s.cellContent x := h ▸ Finset.mem_univ i
  obtain ⟨x, -, hx⟩ := Multiset.mem_sum.1 h1
  obtain ⟨a, ha, rfl⟩ := exists_isAt hx
  refine ⟨a, ha, fun b hb => hb.eq_of_cell ha ?_⟩
  by_contra hab
  have h2 := congrArg (Multiset.count i) h
  rw [Multiset.count_sum', Multiset.count_eq_one_of_mem (Finset.nodup _) (Finset.mem_univ i)] at h2
  have h3 := Finset.sum_le_univ_sum_of_nonneg (s := {b.cell Γ, a.cell Γ})
    (f := fun x => (s.cellContent x).count i) fun _ => Nat.zero_le _
  rw [Finset.sum_pair hab, h2] at h3
  have h4 := Multiset.one_le_count_iff_mem.2 ha.mem_cellContent
  have h5 := Multiset.one_le_count_iff_mem.2 hb.mem_cellContent
  omega

theorem ContentPattern.content_eq_univ (h : ∀ i, ∃! a, s.IsAt i a)
    (hs : ∀ e, (s.word e).Nodup) : s.content = (Finset.univ : Finset (Fin n)).val := by
  ext i
  obtain ⟨a, ha, h1⟩ := h i
  rw [Multiset.count_eq_one_of_mem (Finset.nodup _) (Finset.mem_univ i),
    content_eq_sum_cellContent, Multiset.count_sum', Finset.sum_eq_single (a.cell Γ)]
  · refine Multiset.count_eq_one_of_mem ?_ ha.mem_cellContent
    rcases a.cell Γ with v | e
    · change (s.state v).label.Nodup
      rcases s.state v with _ | ⟨l, k⟩ <;> simp
    · exact Multiset.coe_nodup.2 (hs e)
  · refine fun x _ hx => Multiset.count_eq_zero.2 fun hi => ?_
    obtain ⟨b, hb, rfl⟩ := exists_isAt hi
    exact hx (by rw [h1 b hb])
  · exact fun h => absurd (Finset.mem_univ _) h

end Places

/-! ### The word of all points on an edge -/

/-- The word of the labels of all points on an edge, including the moving points. -/
def ContentPattern.fullWord (s : Γ.ContentPattern (Fin n)) (e : E) : List (Fin n) :=
  (s.state (Γ.ends e false)).moving (e, false) ++
    (s.word e ++ (s.state (Γ.ends e true)).moving (e, true))

theorem ContentPattern.mem_fullWord {s : Γ.ContentPattern (Fin n)} {e : E} {i : Fin n} :
    i ∈ s.fullWord e ↔ ∃ a : Place V E, s.IsAt i a ∧ a.edge? = some e := by
  simp only [fullWord, List.mem_append, mem_moving]
  constructor
  · rintro (h | h | h)
    · exact ⟨.move e false, h, rfl⟩
    · exact ⟨.mid e, h, rfl⟩
    · exact ⟨.move e true, h, rfl⟩
  · rintro ⟨_ | ⟨e, _ | _⟩ | _, h, h'⟩ <;> cases h'
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)

namespace Pattern

/-- **The pattern `s` of labelled points belongs to the pattern `p` of numbered points.** -/
structure IsLabelling (p : Γ.Pattern n) (s : Γ.ContentPattern (Fin n)) : Prop where
  /-- The places of the points. -/
  isAt_iff : ∀ i a, s.IsAt i a ↔ p.place i = a
  /-- The order of the points on the edges. -/
  pairwise : ∀ e, (s.fullWord e).Pairwise p.lt

/-- Two sorted lists of points with the same elements are equal. -/
theorem eq_of_pairwise_lt (p : Γ.Pattern n) {l l' : List (Fin n)} (h : l.Pairwise p.lt)
    (h' : l'.Pairwise p.lt) (hl : ∀ i, i ∈ l ↔ i ∈ l') : l = l' := by
  have : Std.Irrefl p.lt := ⟨p.irrefl⟩
  have : Std.Antisymm p.lt := ⟨fun _ _ h1 h2 => (p.asymm h1 h2).elim⟩
  exact List.Subset.antisymm_of_pairwise h h' (fun i hi => (hl i).1 hi) fun i hi => (hl i).2 hi

private theorem exists_list_pairwise {α : Type*} [Fintype α] (r : α → α → Prop)
    [IsStrictTotalOrder α r] : ∃ l : List α, (∀ x, x ∈ l) ∧ l.Pairwise r := by
  let : LinearOrder α := linearOrderOfSTO r
  exact ⟨(Finset.univ : Finset α).sort (· ≤ ·), by simp, (Finset.sortedLT_sort _).pairwise⟩

/-- The points with places in the middle of an edge can be sorted. -/
theorem exists_sorted (p : Γ.Pattern n) (e : E) :
    ∃ l : List (Fin n), (∀ i, i ∈ l ↔ p.place i = .mid e) ∧ l.Pairwise p.lt := by
  let S := {i // p.place i = .mid e}
  have hS : ∀ i : S, (p.place i).edge? = some e := fun i => by rw [i.2]; rfl
  have : IsStrictTotalOrder S fun i j => p.lt i j :=
    { irrefl := fun i => p.irrefl i
      trans := fun i j k => p.trans i j k
      trichotomous := fun i j h h' => by
        by_contra hij
        exact (p.total i j e (hS i) (hS j) fun h => hij (Subtype.ext h)).elim h h' }
  obtain ⟨l, hl, hl'⟩ := exists_list_pairwise fun i j : S => p.lt i j
  exact ⟨l.map Subtype.val, fun i => by simp [S, hl], List.pairwise_map.2 hl'⟩

namespace IsLabelling

variable {p q : Γ.Pattern n} {s t : Γ.ContentPattern (Fin n)}

theorem mem_fullWord (h : p.IsLabelling s) {i : Fin n} {e : E} :
    i ∈ s.fullWord e ↔ (p.place i).edge? = some e := by
  rw [ContentPattern.mem_fullWord]
  constructor
  · rintro ⟨a, ha, he⟩
    rwa [(h.isAt_iff i a).1 ha]
  · exact fun he => ⟨_, (h.isAt_iff i _).2 rfl, he⟩

theorem mem_word (h : p.IsLabelling s) {i : Fin n} {e : E} :
    i ∈ s.word e ↔ p.place i = .mid e := h.isAt_iff i (.mid e)

theorem occ_iff (h : p.IsLabelling s) {i : Fin n} {v : V} :
    (p.place i).occ Γ = some v ↔ ∃ k, s.state v = some (i, k) := by
  constructor
  · intro hv
    have h1 := (h.isAt_iff i _).2 rfl
    cases ha : p.place i with
    | rest u =>
      rw [ha] at hv h1
      cases hv
      exact ⟨_, h1⟩
    | move e b =>
      rw [ha] at hv h1
      cases hv
      exact ⟨_, h1⟩
    | mid e =>
      rw [ha] at hv
      cases hv
  · rintro ⟨_ | ⟨e, b⟩, hk⟩
    · rw [(h.isAt_iff i (.rest v)).1 hk]
      rfl
    · obtain rfl := s.ends_eq v i _ hk
      rw [(h.isAt_iff i (.move e b)).1 hk]
      rfl

theorem state_eq_none_iff (h : p.IsLabelling s) {v : V} :
    s.state v = none ↔ ∀ i, (p.place i).occ Γ ≠ some v := by
  constructor
  · intro hv i hi
    obtain ⟨k, hk⟩ := h.occ_iff.1 hi
    rw [hv] at hk
    cases hk
  · intro h1
    rcases hv : s.state v with _ | ⟨i, k⟩
    · rfl
    · exact (h1 i (h.occ_iff.2 ⟨k, hv⟩)).elim

/-- If a point that occupied `v` is put into the middle of its edge, then `v` is empty. -/
theorem state_of_mid (h : p.IsLabelling s) (hpq : p ≤ q) {i : Fin n} {v : V}
    (hq : (q.place i).occ Γ = some v) {e : E} (hi : p.place i = .mid e) : s.state v = none := by
  refine h.state_eq_none_iff.2 fun j hj => ?_
  obtain rfl := q.occ_inj i j v hq ((hpq.1 j).occ_eq hj)
  rw [hi] at hj
  cases hj

theorem lt_of_le (hpq : p ≤ q) {i j : Fin n} (h : p.lt i j) : q.lt i j := ((hpq.2 i j).1 h).1

theorem isFace_state (hp : p.IsLabelling s) (hq : q.IsLabelling t) (h : p ≤ q) (v : V) :
    IsFace (s.state v) (t.state v) := by
  rcases ht : t.state v with _ | ⟨i, _ | ⟨e, b⟩⟩
  · exact Or.inl (hp.state_eq_none_iff.2 fun i hi =>
      hq.state_eq_none_iff.1 ht i ((h.1 i).occ_eq hi))
  · have h1 := h.1 i
    rw [(hq.isAt_iff i (.rest v)).1 ht] at h1
    rcases h1 with h1 | ⟨_, _, h1, -⟩
    · exact Or.inl ((hp.isAt_iff i (.rest v)).2 h1)
    · cases h1
  · obtain rfl := t.ends_eq v i _ ht
    have h2 := (hq.isAt_iff i (.move e b)).1 ht
    have h1 := h.1 i
    rw [h2] at h1
    rcases h1 with h1 | ⟨_, _, h1, h3 | h3⟩
    · exact Or.inl ((hp.isAt_iff i (.move e b)).2 h1)
    · cases h1
      exact Or.inr ⟨i, _, rfl, Or.inr ((hp.isAt_iff i (.rest _)).2 h3)⟩
    · cases h1
      exact Or.inr ⟨i, _, rfl, Or.inl (hp.state_of_mid h (by rw [h2]; rfl) h3)⟩

private theorem pushed_sublist (s t : Γ.ContentPattern (Fin n)) (h : E × Bool) :
    (pushed s t h).Sublist ((t.state (Γ.ends h.1 h.2)).moving h) := by
  rw [ContentPattern.pushed, VertexState.pushed]
  split_ifs
  · exact .refl _
  · exact List.nil_sublist _

private theorem mem_pushed {h : E × Bool} {i : Fin n} :
    i ∈ pushed s t h ↔ s.state (Γ.ends h.1 h.2) = none ∧ t.IsAt i (.move h.1 h.2) := by
  rw [ContentPattern.pushed, VertexState.pushed]
  split_ifs with h1
  · rw [mem_moving, and_iff_right h1]
    rfl
  · simp [h1]

/-- The patterns of labelled points depend monotonically on the patterns of numbered points. -/
theorem mono (hp : p.IsLabelling s) (hq : q.IsLabelling t) (h : p ≤ q) : s ≤ t := by
  refine ⟨hp.isFace_state hq h, fun e => q.eq_of_pairwise_lt ?_ ?_ fun i => ?_⟩
  · exact ((hp.pairwise e).sublist ((List.sublist_append_left _ _).trans
      (List.sublist_append_right _ _))).imp fun h1 => lt_of_le h h1
  · exact (hq.pairwise e).sublist ((pushed_sublist s t _).append ((List.Sublist.refl _).append
      (pushed_sublist s t _)))
  · rw [List.mem_append, List.mem_append, mem_pushed, mem_pushed, hp.mem_word, hq.mem_word,
      hq.isAt_iff, hq.isAt_iff]
    have key : ∀ b, s.state (Γ.ends e b) = none ∧ q.place i = .move e b → p.place i = .mid e := by
      rintro b ⟨h1, h2⟩
      have h3 := h.1 i
      rw [h2] at h3
      rcases h3 with h3 | ⟨_, _, h3, h4 | h4⟩
      · exact (hp.state_eq_none_iff.1 h1 i (by rw [h3]; rfl)).elim
      · cases h3
        exact (hp.state_eq_none_iff.1 h1 i (by rw [h4]; rfl)).elim
      · cases h3
        exact h4
    constructor
    · intro h1
      rcases h.1 i with h2 | ⟨e', b, h2, h3⟩
      · exact Or.inr (Or.inl (h2.symm.trans h1))
      · rw [h1] at h3
        rcases h3 with h3 | h3 <;> cases h3
        have h4 := hp.state_of_mid h (by rw [h2]; rfl) h1
        cases b
        · exact Or.inl ⟨h4, h2⟩
        · exact Or.inr (Or.inr ⟨h4, h2⟩)
    · rintro (h1 | h1 | h1)
      · exact key _ h1
      · have h2 := h.1 i
        rw [h1] at h2
        rcases h2 with h2 | ⟨_, _, h2, -⟩
        · exact h2
        · cases h2
      · exact key _ h1

private theorem pushed_sublist_fullWord (h : s ≤ t) (e : E) :
    (s.fullWord e).Sublist (t.fullWord e) := by
  have key : ∀ b, (s.state (Γ.ends e b)).moving (e, b) ++ pushed s t (e, b) =
      pushed s t (e, b) ++ (s.state (Γ.ends e b)).moving (e, b) ∧
        ((s.state (Γ.ends e b)).moving (e, b) ++ pushed s t (e, b)).Sublist
          ((t.state (Γ.ends e b)).moving (e, b)) := fun b => by
    rw [ContentPattern.pushed]
    rcases h.1 (Γ.ends e b) with h1 | ⟨l, k, h1, h2 | h2⟩
    · rw [h1]
      simp
    · rw [h2]
      simp
    · rw [h2]
      simp
  rw [fullWord, fullWord, h.2]
  have h1 := (key false).2.append
    ((List.Sublist.refl (t.word e)).append ((key true).1 ▸ (key true).2))
  simpa only [List.append_assoc] using h1

/-- The patterns of labelled points determine the order of the patterns of numbered points. -/
theorem le_of_le (hp : p.IsLabelling s) (hq : q.IsLabelling t) (h : s ≤ t) : p ≤ q := by
  have hface : ∀ i, (p.place i).IsFace Γ (q.place i) := fun i => by
    have h1 := (hp.isAt_iff i _).2 rfl
    cases ha : p.place i with
    | rest v =>
      rw [ha] at h1
      have h2 := h.1 v
      rw [show s.state v = some (i, none) from h1] at h2
      rcases h2 with h2 | ⟨l, ⟨e, b⟩, h2, h3 | h3⟩
      · exact Or.inl ((hq.isAt_iff i (.rest v)).1 h2.symm).symm
      · cases h3
      · cases h3
        obtain rfl := t.ends_eq v i _ h2
        exact Or.inr ⟨e, b, (hq.isAt_iff i (.move e b)).1 h2, Or.inl rfl⟩
    | move e b =>
      rw [ha] at h1
      have h2 := h.1 (Γ.ends e b)
      rw [show s.state _ = some (i, some (e, b)) from h1] at h2
      exact Or.inl ((hq.isAt_iff i (.move e b)).1 h2.eq_of_move).symm
    | mid e =>
      rw [ha] at h1
      have h2 : i ∈ s.word e := h1
      rw [h.2, List.mem_append, List.mem_append, mem_pushed, mem_pushed] at h2
      rcases h2 with h2 | h2 | h2
      · exact Or.inr ⟨e, false, (hq.isAt_iff i _).1 h2.2, Or.inr rfl⟩
      · exact Or.inl ((hq.isAt_iff i (.mid e)).1 h2).symm
      · exact Or.inr ⟨e, true, (hq.isAt_iff i _).1 h2.2, Or.inr rfl⟩
  have key : ∀ i j, p.lt i j → q.lt i j := fun i j hij => by
    obtain ⟨e, hi, hj⟩ := p.exists_edge i j hij
    have h1 := (hp.pairwise e).and ((hq.pairwise e).sublist (pushed_sublist_fullWord h e))
    let T : Fin n → Fin n → Prop := fun i j => (p.lt i j ∧ q.lt i j) ∨ (p.lt j i ∧ q.lt j i)
    have : Std.Symm T := ⟨fun _ _ => Or.symm⟩
    have h2 : (s.fullWord e).Pairwise T := h1.imp Or.inl
    rcases h2.forall (hp.mem_fullWord.2 hi) (hp.mem_fullWord.2 hj)
      (fun h => p.irrefl i (h ▸ hij)) with h2 | h2
    · exact h2.2
    · exact (p.asymm hij h2.1).elim
  refine ⟨hface, fun i j => ⟨fun hij => ⟨key i j hij, ?_⟩, ?_⟩⟩
  · obtain ⟨e, hi, hj⟩ := p.exists_edge i j hij
    simp [hi, hj]
  · rintro ⟨hij, hi, hj⟩
    obtain ⟨e, hi⟩ := Option.ne_none_iff_exists'.1 hi
    obtain ⟨e', hj⟩ := Option.ne_none_iff_exists'.1 hj
    obtain ⟨e₀, hi', hj'⟩ := q.exists_edge i j hij
    obtain rfl := Option.some_injective _ (((hface i).edge?_eq hi).symm.trans hi')
    obtain rfl := Option.some_injective _ (((hface j).edge?_eq hj).symm.trans hj')
    exact (p.total i j _ hi hj fun h => q.irrefl i (h ▸ hij)).resolve_right fun h1 =>
      q.asymm hij (key j i h1)

end IsLabelling

/-! ### Existence -/

/-- Every pattern of numbered points is a pattern of labelled points. -/
theorem exists_isLabelling (p : Γ.Pattern n) : ∃ s, p.IsLabelling s := by
  choose w hw hw' using p.exists_sorted
  let k : Place V E → Option (E × Bool) := fun
    | .move e b => some (e, b)
    | _ => none
  let σ : V → VertexState E (Fin n) := fun v =>
    if h : ∃ i, (p.place i).occ Γ = some v then some (h.choose, k (p.place h.choose)) else none
  have hσ : ∀ i v, (p.place i).occ Γ = some v → σ v = some (i, k (p.place i)) := fun i v hi => by
    have h : ∃ i, (p.place i).occ Γ = some v := ⟨i, hi⟩
    have h1 : h.choose = i := p.occ_inj _ _ v h.choose_spec hi
    change dite _ _ _ = _
    rw [dite_eq_left h, h1]
  have hσ' : ∀ i v m, σ v = some (i, m) → (p.place i).occ Γ = some v ∧ m = k (p.place i) :=
    fun i v m h => by
      by_cases h1 : ∃ i, (p.place i).occ Γ = some v
      · obtain ⟨j, hj⟩ := h1
        rw [hσ j v hj] at h
        cases h
        exact ⟨hj, rfl⟩
      · change dite _ _ _ = _ at h
        rw [dite_eq_right h1] at h
        cases h
  let s : Γ.ContentPattern (Fin n) := ⟨σ, w, fun v i h hv => by
    obtain ⟨h1, h2⟩ := hσ' i v _ hv
    cases ha : p.place i with
    | rest u =>
      rw [ha] at h2
      cases h2
    | move e b =>
      rw [ha] at h1 h2
      cases h2
      exact Option.some_injective _ h1
    | mid e =>
      rw [ha] at h2
      cases h2⟩
  have hs : ∀ i a, s.IsAt i a ↔ p.place i = a := fun i a => by
    cases a with
    | rest v =>
      constructor
      · intro h
        obtain ⟨h1, h2⟩ := hσ' i v _ h
        cases ha : p.place i with
        | rest u =>
          rw [ha] at h1
          cases h1
          rfl
        | move e b =>
          rw [ha] at h2
          cases h2
        | mid e =>
          rw [ha] at h1
          cases h1
      · intro h
        have h1 := hσ i v (by rw [h]; rfl)
        rw [h] at h1
        exact h1
    | move e b =>
      constructor
      · intro h
        obtain ⟨h1, h2⟩ := hσ' i _ _ h
        cases ha : p.place i with
        | move e' b' =>
          rw [ha] at h2
          cases h2
          rfl
        | rest u =>
          rw [ha] at h2
          cases h2
        | mid e =>
          rw [ha] at h2
          cases h2
      · intro h
        have h1 := hσ i (Γ.ends e b) (by rw [h]; rfl)
        rw [h] at h1
        exact h1
    | mid e => exact hw e i
  refine ⟨s, hs, fun e => ?_⟩
  have key : ∀ b, (∀ i ∈ (s.state (Γ.ends e b)).moving (e, b), p.place i = .move e b) ∧
      ((s.state (Γ.ends e b)).moving (e, b)).Pairwise p.lt := fun b => by
    refine ⟨fun i hi => (hs i (.move e b)).1 (mem_moving.1 hi), ?_⟩
    rcases s.state (Γ.ends e b) with _ | ⟨l, _ | m⟩
    · simp
    · simp
    · rw [moving_move]
      split_ifs <;> simp
  refine List.pairwise_append.2 ⟨(key false).2, List.pairwise_append.2 ⟨hw' e, (key true).2,
    fun i hi j hj => ?_⟩, fun i hi j hj => ?_⟩
  · have h1 := (hw e i).1 hi
    have h2 := (key true).1 j hj
    refine p.last j i e h2 (by rw [h1]; rfl) fun h => ?_
    rw [h, h2] at h1
    cases h1
  · have h1 := (key false).1 i hi
    have h2 : (p.place j).edge? = some e ∧ p.place j ≠ .move e false := by
      rcases List.mem_append.1 hj with hj | hj
      · rw [(hw e j).1 hj]
        exact ⟨rfl, nofun⟩
      · rw [(key true).1 j hj]
        exact ⟨rfl, by simp⟩
    exact p.first i j e h1 h2.1 fun h => h2.2 (h ▸ h1)

end Pattern

end TopComb.Multigraph

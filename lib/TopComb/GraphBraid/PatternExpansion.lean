module

public import Mathlib.Order.Sigma
public import TopComb.GraphBraid.ContentPattern
public import TopComb.GraphBraid.VertexExpansion

/-!
# Patterns of labelled points and the expansion of a vertex

Let `A` be a set of ends of edges of a finite graph, and let `v` be a vertex without an end in `A`.
For a nonempty set `H` of ends of edges at `v`, the poset of the patterns with a given content for
the set `A ∪ H` of allowed ends is a vertex expansion of the posets for the set `A`: the vertex `v`
is empty, or a point with some label rests at `v`, or a point with some label moves away from `v` on
one of the ends in `H`. Here `H` can be any nonempty subset of the ends at `v`, and `v` can have
loops.

## Main definitions

* `TopComb.Multigraph.PointedPart Γ A c`: the disjoint union, over the labels `l`, of the posets of
  the patterns whose content together with `l` is `c`.
* `TopComb.Multigraph.letterMap`: the map from this poset to the poset of the patterns with content
  `c` that adds the label `l` to a word at a given end of an edge.

## Main results

* `TopComb.Multigraph.isVertexExpansion_contentPart`: **the vertex expansion.**

## References

* L. Hainaut, B. Knudsen, N. Wawrykow, *Representation asymptotics in the homology of pure graph
  braid groups*, arXiv:2510.00201.
* J. Świątkowski, *Estimates for homological dimension of configuration spaces of graphs*, Colloq.
  Math. 89 (2001), 69–79.
-/

@[expose] public section

noncomputable section

open Set

universe u v w

namespace TopComb.Multigraph

open VertexState ContentPattern

section Defs

variable {V : Type u} {E : Type v} {I : Type w} (Γ : Multigraph V E)

/-- The vertex `v` has no end of an edge in `A`. -/
def IsFreeAt (A : Set (E × Bool)) (v : V) : Prop := ∀ h ∈ A, Γ.ends h.1 h.2 ≠ v

variable [Fintype V] [Fintype E]

/-- The patterns whose content together with the label `l` is `c`. -/
def removePart (A : Set (E × Bool)) (c : Multiset I) (l : I) : Set (Γ.ContentPattern I) :=
  {p | l ::ₘ p.content = c ∧ p.IsAllowed A}

/-- **The patterns with a distinguished label**: the pairs of a label `l` and of a pattern whose
content together with `l` is `c`. As a poset this is the disjoint union over the labels. -/
abbrev PointedPart (A : Set (E × Bool)) (c : Multiset I) : Type (max u v w) :=
  Σ l : I, Γ.removePart A c l

variable {Γ} {A B H : Set (E × Bool)} {c : Multiset I} {v : V} {h : E × Bool}

omit [Fintype V] [Fintype E] in
theorem IsFreeAt.state_eq_none (hv : Γ.IsFreeAt A v) {p : Γ.ContentPattern I}
    (hp : p.IsAllowed A) : p.state v = none := hp.state_eq_none hv

theorem removePart_eq_contentPart {l : I} [DecidableEq I] (hl : l ∈ c) :
    Γ.removePart A c l = Γ.contentPart A (c.erase l) := by
  ext p
  refine and_congr_left fun _ => ⟨fun h => ?_, fun h => ?_⟩
  · rw [← h, Multiset.erase_cons_head]
  · rw [h, Multiset.cons_erase hl]

theorem isEmpty_removePart {l : I} (hl : l ∉ c) : IsEmpty (Γ.removePart A c l) :=
  ⟨fun p => hl (p.2.1 ▸ Multiset.mem_cons_self _ _)⟩

instance finite_removePart [Finite I] {l : I} : Finite (Γ.removePart A c l) := by
  classical
  by_cases hl : l ∈ c
  · rw [removePart_eq_contentPart hl]
    infer_instance
  · have := Γ.isEmpty_removePart (A := A) hl
    infer_instance

/-- A set of allowed ends can be enlarged. -/
def inclPart (hAB : A ⊆ B) (c : Multiset I) : Γ.contentPart A c →o Γ.contentPart B c :=
  ⟨fun p => ⟨p.1, p.2.1, fun v l k hk => ⟨(p.2.2 v l k hk).1.imp fun _ h => ⟨hAB h.1, h.2⟩,
    fun h hh => hAB ((p.2.2 v l k hk).2 h hh)⟩⟩, fun _ _ h => h⟩

/-- **The addition of the distinguished label** to the word of an edge, at the end `h` of this edge.
The vertex at this end has no allowed end. -/
def letterMap (hh : Γ.IsFreeAt A (Γ.ends h.1 h.2)) (c : Multiset I) :
    Γ.PointedPart A c →o Γ.contentPart A c where
  toFun y := ⟨y.2.1.addLetter y.1 h, (content_addLetter _ _).trans y.2.2.1, y.2.2.2⟩
  monotone' := by
    rintro _ _ ⟨l, p, q, hpq⟩
    exact addLetter_le_addLetter hpq l h (hh.state_eq_none q.2.2)

@[simp] theorem coe_letterMap (hh : Γ.IsFreeAt A (Γ.ends h.1 h.2)) (y : Γ.PointedPart A c) :
    (letterMap hh c y).1 = y.2.1.addLetter y.1 h := rfl

theorem letterMap_injective (hh : Γ.IsFreeAt A (Γ.ends h.1 h.2)) :
    Function.Injective (letterMap (I := I) hh c) := by
  rintro ⟨l, p, hp⟩ ⟨l', q, hq⟩ hpq
  obtain ⟨rfl, rfl⟩ := eq_and_eq_of_addLetter_eq (congrArg Subtype.val hpq)
  rfl

omit [Fintype V] [Fintype E] in
theorem ends_eq_of_eq_some {k : Option (E × Bool)}
    (hk : ∀ h, k = some h → h ∈ B ∧ Γ.ends h.1 h.2 = v) (l : I) (l' : I) (h : E × Bool)
    (hh : some (l, k) = some (l', some h)) : Γ.ends h.1 h.2 = v :=
  (hk h (by cases hh; rfl)).2

/-- **The distinguished point is put at the vertex `v`**: it rests there for `k = none`, and it
moves on the end `h` of an edge for `k = some h`. -/
def occupyMap (hv : Γ.IsFreeAt A v) (hAB : A ⊆ B) (k : Option (E × Bool))
    (hk : ∀ h, k = some h → h ∈ B ∧ Γ.ends h.1 h.2 = v) (hB : ∃ h ∈ B, Γ.ends h.1 h.2 = v)
    (c : Multiset I) : Γ.PointedPart A c →o Γ.contentPart B c where
  toFun y := ⟨y.2.1.setState v (some (y.1, k)) (ends_eq_of_eq_some hk y.1),
    (content_setState (hv.state_eq_none y.2.2.2) _ _ _).trans y.2.2.1, fun x l m hx => by
      by_cases hxv : x = v
      · subst hxv
        rw [setState_state_self] at hx
        cases hx
        exact ⟨hB, fun h hh => (hk h hh).1⟩
      · rw [setState_state_of_ne hxv] at hx
        have := y.2.2.2 x l m hx
        exact ⟨this.1.imp fun _ h => ⟨hAB h.1, h.2⟩, fun h hh => hAB (this.2 h hh)⟩⟩
  monotone' := by
    rintro _ _ ⟨l, p, q, hpq⟩
    exact (setState_le_setState_iff (ho := ends_eq_of_eq_some hk l)
      (ho' := ends_eq_of_eq_some hk l) (hv.state_eq_none p.2.2) (hv.state_eq_none q.2.2)
      fun _ => by simp).2 ⟨.refl _, hpq⟩

@[simp] theorem coe_inclPart (hAB : A ⊆ B) (p : Γ.contentPart A c) : (inclPart hAB c p).1 = p.1 :=
  rfl

section OccupyMap

variable {hv : Γ.IsFreeAt A v} {hAB : A ⊆ B} {k k' : Option (E × Bool)}
  {hk : ∀ h, k = some h → h ∈ B ∧ Γ.ends h.1 h.2 = v}
  {hk' : ∀ h, k' = some h → h ∈ B ∧ Γ.ends h.1 h.2 = v} {hB : ∃ h ∈ B, Γ.ends h.1 h.2 = v}

@[simp] theorem occupyMap_state_self (y : Γ.PointedPart A c) :
    (occupyMap hv hAB k hk hB c y).1.state v = some (y.1, k) :=
  setState_state_self (ho := ends_eq_of_eq_some hk y.1)

theorem occupyMap_le_occupyMap_iff {l l' : I} {p : Γ.removePart A c l} {q : Γ.removePart A c l'} :
    occupyMap hv hAB k hk hB c ⟨l, p⟩ ≤ occupyMap hv hAB k' hk' hB c ⟨l', q⟩ ↔
      IsFace (some (l, k)) (some (l', k')) ∧ p.1 ≤ q.1 :=
  setState_le_setState_iff (ho := ends_eq_of_eq_some hk l) (ho' := ends_eq_of_eq_some hk' l')
    (hv.state_eq_none p.2.2) (hv.state_eq_none q.2.2) fun _ => by simp

end OccupyMap

end Defs

section Expansion

variable {V E : Type u} {I : Type} {Γ : Multigraph V E} [Fintype V] [Fintype E]
  {A H : Set (E × Bool)} {v : V}

/-- **The expansion of a vertex.** Let `v` be a vertex without an end in `A`, and let `H` be a
nonempty set of ends of edges at `v`. Then the poset of the patterns with content `c` for the set
`A ∪ H` of allowed ends is a vertex expansion: the part with `v` empty is the poset for `A`, the
part with a point at rest in `v` is the disjoint union of the posets for `A` with one label less,
and the maps `e h` add this label to a word at the end `h`. -/
theorem isVertexExpansion_contentPart (hv : Γ.IsFreeAt A v) (hH : ∀ h ∈ H, Γ.ends h.1 h.2 = v)
    (hne : H.Nonempty) (c : Multiset I) :
    IsVertexExpansion (fun h : H => letterMap (Γ := Γ) (h := h.1) (hH h.1 h.2 ▸ hv) c)
      (inclPart (Γ := Γ) subset_union_left c)
      (occupyMap (Γ := Γ) hv subset_union_left none (fun _ h => nomatch h)
        (hne.imp fun h hh => ⟨Or.inr hh, hH h hh⟩) c)
      (fun h : H => occupyMap (Γ := Γ) hv subset_union_left (some h.1)
        (fun _ hk => Option.some_injective _ hk ▸ ⟨Or.inr h.2, hH h.1 h.2⟩)
        (hne.imp fun h hh => ⟨Or.inr hh, hH h hh⟩) c) where
  exists_eq := by
    rintro ⟨p, rfl, hp⟩
    rcases ho : p.state v with _ | ⟨l, k⟩
    · refine Or.inl ⟨⟨p, rfl, fun x l k hx => ?_⟩, rfl⟩
      have hxv : x ≠ v := by
        rintro rfl
        rw [ho] at hx
        cases hx
      obtain ⟨⟨h, h1, h2⟩, h3⟩ := hp x l k hx
      refine ⟨⟨h, h1.resolve_right fun h4 => hxv (h2.symm.trans (hH h h4)), h2⟩, fun h hk => ?_⟩
      exact (h3 h hk).resolve_right fun h4 => hxv ((p.ends_eq x l h (hk ▸ hx)).symm.trans (hH h h4))
    · let q := p.setState v none nofun
      have hq : q.state v = none := setState_state_self
      have h1 : ∀ ho', q.setState v (some (l, k)) ho' = p := fun ho' => by
        rw [setState_setState, setState_eq_self ho]
      have h2 : l ::ₘ q.content = p.content := by
        have h3 := content_setState hq l k fun l' h hh => p.ends_eq v l' h (ho.trans hh)
        rwa [h1, eq_comm] at h3
      have h3 : q.IsAllowed A := fun x l' m hx => by
        have hxv : x ≠ v := by
          rintro rfl
          rw [hq] at hx
          cases hx
        rw [setState_state_of_ne hxv] at hx
        obtain ⟨⟨h, h4, h5⟩, h6⟩ := hp x l' m hx
        refine ⟨⟨h, h4.resolve_right fun h7 => hxv (h5.symm.trans (hH h h7)), h5⟩, fun h hk => ?_⟩
        exact (h6 h hk).resolve_right fun h7 =>
          hxv ((p.ends_eq x l' h (hk ▸ hx)).symm.trans (hH h h7))
      refine Or.inr ?_
      rcases k with _ | h
      · exact Or.inl ⟨⟨l, q, h2, h3⟩, Subtype.ext (h1 nofun)⟩
      · have hh : h ∈ H := ((hp v l _ ho).2 h rfl).resolve_left fun h4 => hv h h4
          (p.ends_eq v l h ho)
        exact Or.inr ⟨⟨h, hh⟩, ⟨l, q, h2, h3⟩, Subtype.ext (h1 fun _ _ h4 => by
          cases h4
          exact p.ends_eq v l h ho)⟩
  a_le h := h
  b_le {y y'} h := by
    obtain ⟨l, p⟩ := y
    obtain ⟨l', q⟩ := y'
    obtain ⟨h1, h2⟩ := occupyMap_le_occupyMap_iff.1 h
    cases h1.eq_of_rest
    exact .fiber _ _ _ h2
  c_le {h h' y y'} hy := by
    obtain ⟨l, p⟩ := y
    obtain ⟨l', q⟩ := y'
    obtain ⟨h1, h2⟩ := occupyMap_le_occupyMap_iff.1 hy
    have h3 := h1.eq_of_move
    simp only [Option.some.injEq, Prod.mk.injEq] at h3
    obtain ⟨rfl, h3⟩ := h3
    exact ⟨Subtype.ext h3.symm, .fiber _ _ _ h2⟩
  a_le_c {x h y} := le_setState_iff (hv.state_eq_none x.2.2) (hv.state_eq_none y.2.2.2)
    (hH h.1 h.2) (ho := fun _ _ hh => by cases hh; exact hH h.1 h.2)
  b_le_c {y h y'} := by
    obtain ⟨l, p⟩ := y
    obtain ⟨l', q⟩ := y'
    refine occupyMap_le_occupyMap_iff.trans ⟨?_, ?_⟩
    · rintro ⟨h1 | ⟨_, _, h1, h2 | h2⟩, h3⟩
      · simp at h1
      · cases h2
      · cases h1
        cases h2
        exact .fiber _ _ _ h3
    · rintro ⟨_, _, _, h3⟩
      exact ⟨Or.inr ⟨_, _, rfl, Or.inr rfl⟩, h3⟩
  not_c_le_a {h y x} hy := by
    have h1 := hy.1 v
    rw [occupyMap_state_self, coe_inclPart, hv.state_eq_none x.2.2] at h1
    cases h1.eq_of_none
  not_c_le_b {h y y'} hy := by
    have h1 := hy.1 v
    rw [occupyMap_state_self, occupyMap_state_self] at h1
    simpa using h1.eq_of_rest
  not_a_le_b {x y} hy := by
    have h1 := hy.1 v
    rw [occupyMap_state_self, coe_inclPart, hv.state_eq_none x.2.2] at h1
    cases h1.eq_of_rest
  not_b_le_a {y x} hy := by
    have h1 := hy.1 v
    rw [occupyMap_state_self, coe_inclPart, hv.state_eq_none x.2.2] at h1
    cases h1.eq_of_none

end Expansion

end TopComb.Multigraph

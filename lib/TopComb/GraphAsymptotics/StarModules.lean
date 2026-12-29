module

public import TopComb.GraphAsymptotics.PartModule
public import TopComb.GraphAsymptotics.TensorCone

/-!
# Star modules

Let `v` be a vertex of degree at least three with its half-edges, and let `A` be the family with
basis the tuples of words, one word for each half-edge at `v`. The letters at the inner ends of the
words are the letters at `v`. For the homology of the configuration spaces of a star, Proposition
3.8 of arXiv:2510.00201 gives the exact sequences
`0 → H₁ → A(1) ^ (d - 1) → N → 0` and `0 → N → A → S → 0`,
where `S = H₀` has a basis of multisets, `N` is the kernel of the map `A → S`, and the map
`A(1) ^ (d - 1) → A` is the vertex map at `v`. This module has the tensor products of these
sequences with a letter module `D`, whose letters act at the half-edges at other vertices.

The half-edges are the elements of a finite set `H` with a map `f : H → V` to the set of vertices,
and the set of ends is `H × Bool`, where `(h, false)` is the inner end of `h`, at the vertex `f h`.

## Main definitions

* `TopComb.GraphAsymptotics.EndPlacement.letterSet`: tuples of words and multisets as a letter set.
* `TopComb.GraphAsymptotics.piecePlacement f R U`: words for the half-edges at the vertices in
  `U ∖ R`, and multisets for the vertices in `U ∩ R`.
* `TopComb.GraphAsymptotics.starWords f v`, `TopComb.GraphAsymptotics.starSets f v`: the letter sets
  for `A` and for `S`.
* `TopComb.GraphAsymptotics.IsStarDatum f v w`: the cone datum `w` belongs to the vertex `v`.
* `TopComb.GraphAsymptotics.starMap f v w`: the vertex map on the tensor products `D ⊗ A`. Its
  kernel, its image and its cokernel are the functors `D ↦ D ⊗ H₁`, `D ↦ D ⊗ N` and `D ↦ D ⊗ S`.

## Main results

* `TopComb.GraphAsymptotics.WordsAndSets.eqvGen_startMove`: if there are at least three words, then
  two tuples with the same content are related by moves of letters between the beginnings of words.
* `TopComb.GraphAsymptotics.exact_starMap`: the sequence `(D ⊗ A)(1) ^ (d - 1) → D ⊗ A → D ⊗ S → 0`
  is exact.
* `TopComb.GraphAsymptotics.cokernelStarMapIso`: the cokernel of the vertex map is `D ⊗ S`.

## References

* L. Hainaut, B. Knudsen, N. Wawrykow, *Representation asymptotics in the homology of pure graph
  braid groups*, arXiv:2510.00201, Proposition 3.8 and Section 6.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits
open scoped Classical DirectSum

universe u

namespace TopComb.GraphAsymptotics

/-! ### Moves of letters between the beginnings of words -/

namespace WordsAndSets

variable {W M : Type u} {I : Type}

/-- A letter is moved from the beginning of a word to the beginning of a word. -/
def StartMove (p p' : WordsAndSets W M I) : Prop :=
  ∃ (l : I) (q : WordsAndSets W M I) (i j : W),
    p = addLetter (.inl (i, false)) l q ∧ p' = addLetter (.inl (j, false)) l q

theorem addLetter_start_comm {i j : W} (h : i ≠ j) (l l' : I) (p : WordsAndSets W M I) :
    addLetter (.inl (i, false)) l (addLetter (.inl (j, false)) l' p) =
      addLetter (.inl (j, false)) l' (addLetter (.inl (i, false)) l p) :=
  addLetter_comm (fun h' => absurd (congrArg Prod.fst (Sum.inl_injective h')) h) l l' p

theorem content_of_isEmpty [IsEmpty M] (p : WordsAndSets W M I) :
    p.content = ∑ᶠ i, (p.word i : Multiset I) := by
  rw [content, finsum_of_isEmpty (fun m : M => p.set m), add_zero]

/-- If there is a word and there are no multisets, then every content occurs. -/
theorem exists_content_eq [IsEmpty M] (i : W) (m : Multiset I) :
    ∃ p : WordsAndSets W M I, p.content = m := by
  refine ⟨⟨Function.update (fun _ => []) i m.toList, fun x => isEmptyElim x⟩, ?_⟩
  rw [content_of_isEmpty, finsum_eq_single _ i fun j hj => by simp [Function.update_of_ne hj]]
  simp

variable (h3 : ∀ i j : W, ∃ k, k ≠ i ∧ k ≠ j)
include h3

/-- The addition of a letter at the beginning of a word is compatible with moves. -/
theorem eqvGen_addLetter_start (i : W) (l : I) {p p' : WordsAndSets W M I}
    (h : Relation.EqvGen StartMove p p') : Relation.EqvGen StartMove
      (addLetter (.inl (i, false)) l p) (addLetter (.inl (i, false)) l p') := by
  induction h with
  | rel p p' h =>
    obtain ⟨l', q, j, j', rfl, rfl⟩ := h
    obtain ⟨k, hk, hk'⟩ := h3 j j'
    refine .trans _ _ _ (.rel _ _ ⟨l, _, i, k, rfl, rfl⟩) ?_
    refine .trans _ _ _ ?_ (.rel _ _ ⟨l, _, k, i, rfl, rfl⟩)
    rw [addLetter_start_comm hk, addLetter_start_comm hk']
    exact .rel _ _ ⟨l', _, j, j', rfl, rfl⟩
  | refl p => exact .refl _
  | symm p p' _ ih => exact .symm _ _ ih
  | trans p p' p'' _ _ ih ih' => exact .trans _ _ _ ih ih'

/-- **Moves of letters.** If there are at least three words and no multisets, then two tuples with
the same content are related by moves of letters between the beginnings of words. -/
theorem eqvGen_startMove [Finite W] [IsEmpty M] {p p' : WordsAndSets W M I}
    (h : p.content = p'.content) : Relation.EqvGen StartMove p p' := by
  have hc (p : WordsAndSets W M I) (hp : p.content = 0) (i : W) : p.word i = [] := by
    have := Fintype.ofFinite W
    rw [content_of_isEmpty, finsum_eq_sum_of_fintype] at hp
    exact Multiset.coe_eq_zero _ |>.1 (Finset.sum_eq_zero_iff.1 hp i (Finset.mem_univ i))
  have hl (p : WordsAndSets W M I) (hp : p.content ≠ 0) :
      ∃ i l q, p = addLetter (.inl (i, false)) l q := by
    by_contra! h1
    refine hp ?_
    have h2 (i : W) : p.word i = [] := by
      rcases h4 : p.word i with _ | ⟨l, w⟩
      · rfl
      · refine (h1 i l ⟨Function.update p.word i w, p.set⟩ ?_).elim
        refine WordsAndSets.ext ?_ rfl
        simp [addLetter, ← h4]
    rw [content_of_isEmpty]
    exact finsum_eq_zero_of_forall_eq_zero fun i => by rw [h2, Multiset.coe_nil]
  have key : ∀ (n : ℕ) (p p' : WordsAndSets W M I), p.content.card = n → p.content = p'.content →
      Relation.EqvGen StartMove p p' := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro p p' hn h
      by_cases h0 : p.content = 0
      · obtain rfl : p = p' := WordsAndSets.ext
          (funext fun i => (hc p h0 i).trans (hc p' (h ▸ h0) i).symm)
          (funext fun m => isEmptyElim m)
        exact .refl _
      · obtain ⟨i, l, q, rfl⟩ := hl p h0
        obtain ⟨j, l', q', rfl⟩ := hl p' (h ▸ h0)
        rw [content_addLetter] at hn
        rw [content_addLetter, content_addLetter] at h
        rw [Multiset.card_cons] at hn
        obtain ⟨k, hk, -⟩ := h3 i i
        by_cases hll : l = l'
        · subst hll
          refine .trans _ _ _ (eqvGen_addLetter_start h3 i l
            (ih _ (by omega) q q' rfl ((Multiset.cons_inj_right l).1 h))) ?_
          exact .rel _ _ ⟨l, q', i, j, rfl, rfl⟩
        · obtain ⟨-, c, hc1, hc2⟩ | ⟨h5, -⟩ := (Multiset.cons_eq_cons.1 h).symm
          · obtain ⟨e, he⟩ := exists_content_eq (M := M) i c
            have h6 : q.content.card = q'.content.card := by
              rw [hc1, hc2, Multiset.card_cons, Multiset.card_cons]
            have h7 := ih q.content.card (by omega) q (addLetter (.inl (k, false)) l' e) rfl
              (by rw [content_addLetter, he, hc1])
            have h8 := ih q'.content.card (by omega) q'
              (addLetter (.inl (i, false)) l e) rfl (by rw [content_addLetter, he, hc2])
            refine .trans _ _ _ (eqvGen_addLetter_start h3 i l h7) ?_
            refine .trans _ _ _ ?_ (.symm _ _ (eqvGen_addLetter_start h3 j l' h8))
            rw [addLetter_start_comm hk.symm]
            exact .rel _ _ ⟨l', _, k, j, rfl, rfl⟩
          · exact absurd h5 hll
  exact key _ p p' rfl h

end WordsAndSets

/-! ### Tuples of words and multisets as a letter set -/

namespace EndPlacement

variable {X W M : Type u} [Fintype X] [Finite W] [Finite M] (ε : EndPlacement X W M) (I : Type)

omit [Finite W] [Finite M] in
theorem act_congr {I : Type} {w w' : X → List I} (h : ∀ x, ε.place x ≠ none → w x = w' x) :
    ε.act w = ε.act w' :=
  Finset.noncommProd_congr rfl (fun x _ => by
    rcases h1 : ε.place x with _ | y
    · rw [addLetters_none, addLetters_none]
    · rw [h x (by rw [h1]; exact Option.some_ne_none y)]) _

/-- **The tuples of words and multisets as a letter set.** -/
def letterSet : LetterSet X I where
  carrier := WordsAndSets W M I
  ends := {x | ε.place x ≠ none}
  content := WordsAndSets.content
  act := ε.act
  content_act w q := by
    rw [ε.act_congr (w' := offWord {x | ε.place x ≠ none}ᶜ w)
      fun x hx => (offWord_of_notMem (not_not.2 hx)).symm]
    exact ε.content_act (fun x hx => offWord_of_mem (not_not.2 hx)) q
  act_congr q h := congrFun (ε.act_congr h) q
  act_nil q := congrFun (ε.act_of_forall fun _ => rfl) q
  act_append w w' q := congrFun (ε.act_append w w') q

end EndPlacement

/-! ### The letter sets for a star -/

section Star

variable {H V : Type u} [Fintype H] (f : H → V)

/-- **The placement of the ends for a set `U` of vertices**: there is a word for every half-edge at
a vertex in `U ∖ R`, and a multiset for every vertex in `U ∩ R`. The letters at the half-edges at
the other vertices have no component. -/
def piecePlacement (R U : Set V) :
    EndPlacement (H × Bool) {h // f h ∈ U ∧ f h ∉ R} {v // v ∈ U ∧ v ∈ R} where
  place x := if hU : f x.1 ∈ U then
      if hR : f x.1 ∈ R then some (.inr ⟨f x.1, hU, hR⟩) else some (.inl (⟨x.1, hU, hR⟩, x.2))
    else none
  eq_of_eq {x y z} hx hy := by
    have key {x : H × Bool} (hx : (if hU : f x.1 ∈ U then
        if hR : f x.1 ∈ R then some (.inr ⟨f x.1, hU, hR⟩) else some (.inl (⟨x.1, hU, hR⟩, x.2))
        else none : Option (ComponentEnd {h // f h ∈ U ∧ f h ∉ R} {v // v ∈ U ∧ v ∈ R})) =
          some (.inl z)) : x = (z.1.1, z.2) := by
      split_ifs at hx
      · cases hx
      · rw [← Sum.inl_injective (Option.some_injective _ hx)]
    exact (key hx).trans (key hy).symm

variable {f} {R U : Set V} {x : H × Bool}

omit [Fintype H] in
theorem piecePlacement_place_word (hU : f x.1 ∈ U) (hR : f x.1 ∉ R) :
    (piecePlacement f R U).place x = some (.inl (⟨x.1, hU, hR⟩, x.2)) :=
  (dite_eq_left hU).trans (dite_eq_right hR)

omit [Fintype H] in
theorem piecePlacement_place_set (hU : f x.1 ∈ U) (hR : f x.1 ∈ R) :
    (piecePlacement f R U).place x = some (.inr ⟨f x.1, hU, hR⟩) :=
  (dite_eq_left hU).trans (dite_eq_left hR)

omit [Fintype H] in
theorem piecePlacement_place_eq_none_iff : (piecePlacement f R U).place x = none ↔ f x.1 ∉ U := by
  by_cases hU : f x.1 ∈ U
  · by_cases hR : f x.1 ∈ R
    · simp [piecePlacement_place_set hU hR, hU]
    · simp [piecePlacement_place_word hU hR, hU]
  · exact iff_of_true (dite_eq_right hU) hU

variable [Finite V] (I : Type) (f R U)

/-- The tuples of words and multisets for the vertices in `U`, as a letter set. -/
abbrev pieceSet : LetterSet (H × Bool) I := (piecePlacement f R U).letterSet I

theorem pieceSet_ends : (pieceSet f R U I).ends = {x | f x.1 ∈ U} :=
  Set.ext fun _ => piecePlacement_place_eq_none_iff.not.trans not_not

/-- **The letter set for the words at a star**: one word for each half-edge at `v`. -/
abbrev starWords (v : V) : LetterSet (H × Bool) I := pieceSet f ∅ {v} I

/-- **The letter set for the components of configurations on a star**: one multiset. -/
abbrev starSets (v : V) : LetterSet (H × Bool) I := pieceSet f Set.univ {v} I

variable {f I} {v : V}

/-- There is one element of the letter set for every content. -/
theorem starSets_ext {q q' : (starSets f I v).carrier}
    (h : WordsAndSets.content q = WordsAndSets.content q') : q = q' := by
  have key (q : WordsAndSets {h // f h ∈ ({v} : Set V) ∧ f h ∉ Set.univ}
      {v' // v' ∈ ({v} : Set V) ∧ v' ∈ Set.univ} I) (m) : q.set m = q.content := by
    have : IsEmpty {h // f h ∈ ({v} : Set V) ∧ f h ∉ Set.univ} := ⟨fun h => h.2.2 trivial⟩
    rw [WordsAndSets.content, finsum_of_isEmpty (fun h => (q.word h : Multiset I)), zero_add,
      finsum_eq_single _ m fun m' hm => (hm (Subtype.ext (m'.2.1.trans m.2.1.symm))).elim]
  exact WordsAndSets.ext (funext fun h => (h.2.2 trivial).elim)
    (funext fun m => (key q m).trans (h.trans (key q' m).symm))

omit [Fintype H] [Finite V] in
theorem starSets_content (m : Multiset I) :
    WordsAndSets.content (⟨fun h => (h.2.2 trivial).elim, fun _ => m⟩ :
      (starSets f I v).carrier) = m := by
  have : IsEmpty {h // f h ∈ ({v} : Set V) ∧ f h ∉ Set.univ} := ⟨fun h => h.2.2 trivial⟩
  rw [WordsAndSets.content, finsum_of_isEmpty, zero_add]
  exact finsum_eq_single _ ⟨v, rfl, trivial⟩ fun m' hm => (hm (Subtype.ext
    (Set.mem_singleton_iff.1 m'.2.1))).elim

variable (f I v)

/-- **The map of letter sets** from the words at a star to the multisets: all letters are
collected. -/
def starCollect : (starWords f I v).Hom (starSets f I v) where
  toFun p := ⟨fun h => (h.2.2 trivial).elim, fun _ => WordsAndSets.content p⟩
  ends_eq := (pieceSet_ends f _ _ I).trans (pieceSet_ends f _ _ I).symm
  content_eq p := starSets_content _
  map_act w p := starSets_ext (by
    refine (starSets_content _).trans (((starWords f I v).content_act w p).trans ?_)
    refine Eq.trans ?_ ((starSets f I v).content_act w _).symm
    rw [pieceSet_ends, pieceSet_ends]
    exact congrArg (_ + ·) (starSets_content (WordsAndSets.content p)).symm)

/-- **The cone datum of a vertex** of degree at least three: the ends are the inner ends of the
half-edges at `v`, and the pairs consist of the other ends and a fixed end. -/
structure IsStarDatum (w : ConeDatum (H × Bool)) : Prop where
  three_le : 3 ≤ Nat.card {h // f h = v}
  ends_eq : w.ends = {x | f x.1 = v ∧ x.2 = false}
  exists_base : ∃ x₀, (∀ k, w.neg k = x₀) ∧ ∀ x ∈ w.ends, x ≠ x₀ → ∃ k, w.pos k = x

/-! ### The exact sequence -/

variable {f I v} {w : ConeDatum (H × Bool)} (hw : IsStarDatum f v w) {F : Type u} [Field F]
  {c : LetterContent (H × Bool) I}
include hw

omit [Finite V] in
theorem actionMap_sub_mem_range (M : LetterModule (H × Bool) I F) {x y : H × Bool}
    (hx : x ∈ w.ends) (hy : y ∈ w.ends) (z : ShiftModule M c) :
    actionMap M x c z - actionMap M y c z ∈ LinearMap.range (vertexLinear w M c) := by
  obtain ⟨x₀, h1, h2⟩ := hw.exists_base
  have key {x} (hx : x ∈ w.ends) :
      actionMap M x c z - actionMap M x₀ c z ∈ LinearMap.range (vertexLinear w M c) := by
    by_cases h : x = x₀
    · rw [h, sub_self]
      exact Submodule.zero_mem _
    · obtain ⟨k, rfl⟩ := h2 x hx h
      refine ⟨Pi.single k z, ?_⟩
      rw [vertexLinear_apply, Finset.sum_eq_single k, Pi.single_eq_same, h1]
      · intro k' _ hk
        rw [Pi.single_eq_of_ne hk, map_zero, map_zero, sub_zero]
      · exact fun h => (h (Finset.mem_univ _)).elim
  have := Submodule.sub_mem _ (key hx) (key hy)
  rwa [sub_sub_sub_cancel_right] at this

variable (D : LetterModule (H × Bool) I F)

/-- A move of a letter changes an element of `D ⊗ A` by an element of the image of the vertex map.
-/
theorem incl_sub_incl_mem_range {q q' : (starWords f I v).carrier}
    (h : Relation.EqvGen WordsAndSets.StartMove q q') (r : LetterContent (H × Bool) I)
    (hq : WordsAndSets.content q + r.content = c.content)
    (hq' : WordsAndSets.content q' + r.content = c.content) (x : D.obj r) :
    LetterSet.incl (starWords f I v) D ⟨q, r, hq⟩ x -
      LetterSet.incl (starWords f I v) D ⟨q', r, hq'⟩ x ∈
        LinearMap.range (vertexLinear w ((starWords f I v).tensor.obj D) c) := by
  have hcont {q q' : (starWords f I v).carrier}
      (h : Relation.EqvGen WordsAndSets.StartMove q q') :
      WordsAndSets.content q = WordsAndSets.content q' := by
    induction h with
    | rel q q' h =>
      obtain ⟨l, p, i, j, rfl, rfl⟩ := h
      rw [WordsAndSets.content_addLetter, WordsAndSets.content_addLetter]
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  induction h with
  | rel q q' h =>
    obtain ⟨l, p, i, j, rfl, rfl⟩ := h
    let j₀ : LetterIndex c := ⟨l, ⟨WordsAndSets.content p + r.content⟩, by
      rw [← hq, WordsAndSets.content_addLetter, Multiset.cons_add]⟩
    have key (i) (hi : WordsAndSets.content (WordsAndSets.addLetter (.inl (i, false)) l p) +
        r.content = c.content) :
        actionMap ((starWords f I v).tensor.obj D) (i.1, false) c
          (shiftIncl _ j₀ (LetterSet.incl (starWords f I v) D (c := j₀.rest) ⟨p, r, rfl⟩ x)) =
        LetterSet.incl (starWords f I v) D ⟨_, r, hi⟩ x := by
      have hend : ((i.1, false) : H × Bool) ∈ (starWords f I v).ends := by
        rw [pieceSet_ends]
        exact i.2.1
      have h1 : (starWords f I v).act (j₀.hom (i.1, false)).word p =
          WordsAndSets.addLetter (.inl (i, false)) l p := by
        refine (congrFun ((piecePlacement f ∅ {v}).act_eq_addLetters (i.1, false)
          fun h' hh => ite_eq_right hh) p).trans ?_
        have h2 : (j₀.hom (i.1, false)).word (i.1, false) = [l] := ite_eq_left rfl
        exact congrArg₂ (fun y u => EndPlacement.addLetters y u p)
          (piecePlacement_place_word (x := (i.1, false)) i.2.1 i.2.2) h2
      refine (actionMap_incl _ _ _).trans ((LetterSet.tensor_obj_map_incl _ _ _).trans ?_)
      refine (LetterSet.incl_eq_map (Q := starWords f I v) (i := ⟨_, r, hi⟩)
        (j := LetterSet.Index.push (j₀.hom (i.1, false)) ⟨p, r, rfl⟩) _ h1.symm
          (fun y => ?_) x).symm
      by_cases hy : y ∈ (starWords f I v).ends
      · exact offWord_of_mem hy
      · exact (offWord_of_notMem hy).trans (ite_eq_right fun h' : y = _ => hy (h' ▸ hend))
    rw [← key i hq, ← key j hq']
    refine actionMap_sub_mem_range hw _ ?_ ?_ _ <;> rw [hw.ends_eq]
    exacts [⟨i.2.1, rfl⟩, ⟨j.2.1, rfl⟩]
  | refl q => exact (sub_self (LetterSet.incl (starWords f I v) D ⟨q, r, hq⟩ x)).symm ▸
      Submodule.zero_mem _
  | symm q q' h ih =>
    rw [← neg_sub]
    exact Submodule.neg_mem _ (ih hq' hq)
  | trans q q' q'' h h' ih ih' =>
    have h2 := (congrArg (· + r.content) (hcont h)).symm.trans hq
    have := Submodule.add_mem _ (ih hq h2) (ih' h2 hq')
    exact (sub_add_sub_cancel (LetterSet.incl (starWords f I v) D ⟨q, r, hq⟩ x)
      (LetterSet.incl (starWords f I v) D ⟨q', r, h2⟩ x) _) ▸ this

omit [Finite V] in
/-- There are words different from two given words. -/
theorem exists_ne_ne (i j : {h // f h ∈ ({v} : Set V) ∧ f h ∉ (∅ : Set V)}) :
    ∃ k, k ≠ i ∧ k ≠ j := by
  have h1 : Nat.card {h // f h ∈ ({v} : Set V) ∧ f h ∉ (∅ : Set V)} = Nat.card {h // f h = v} :=
    Nat.card_congr (Equiv.subtypeEquivRight fun h => and_iff_left (Set.notMem_empty _))
  by_contra! h
  have h2 : (Finset.univ : Finset {h // f h ∈ ({v} : Set V) ∧ f h ∉ (∅ : Set V)}) ⊆ {i, j} :=
    fun k _ => by
      by_cases hk : k = i
      · simp [hk]
      · simp [h k hk]
  have h3 := (Finset.card_le_card h2).trans Finset.card_le_two
  rw [Finset.card_univ, ← Nat.card_eq_fintype_card, h1] at h3
  have := hw.three_le
  omega

/-- The inner ends act in the same way on the multisets. -/
theorem vertexMap_app_starSets : (vertexMap w).app ((starSets f I v).tensor.obj D) = 0 := by
  have hact {x y : H × Bool} (hx : x ∈ w.ends) (hy : y ∈ w.ends) (c : LetterContent (H × Bool) I) :
      actionMap ((starSets f I v).tensor.obj D) x c =
        actionMap ((starSets f I v).tensor.obj D) y c := by
    have hS {x} (hx : x ∈ w.ends) : x ∈ (starSets f I v).ends := by
      rw [hw.ends_eq] at hx
      rw [pieceSet_ends]
      exact hx.1
    refine ModuleCat.hom_ext (DirectSum.linearMap_ext F fun j => ?_)
    refine DirectSum.linearMap_ext F fun i => LinearMap.ext fun z => ?_
    let M := (starSets f I v).tensor.obj D
    let z' : M.obj j.rest := LetterSet.incl (starSets f I v) D i z
    refine (actionMap_incl (M := M) x j z').trans
      (Eq.trans ?_ (actionMap_incl (M := M) y j z').symm)
    refine (LetterSet.tensor_obj_map_incl _ _ _).trans
      (Eq.trans ?_ (LetterSet.tensor_obj_map_incl _ _ _).symm)
    have hoff {x} (hx : x ∈ w.ends) :
        offWord (starSets f I v).ends (j.hom x).word = fun _ => [] := funext fun y => by
      by_cases hy : y ∈ (starSets f I v).ends
      · exact offWord_of_mem hy
      · exact (offWord_of_notMem hy).trans (ite_eq_right fun h' : y = _ => hy (h' ▸ hS hx))
    refine LetterSet.incl_map_eq _ _ (starSets_ext ?_) ((hoff hx).trans (hoff hy).symm) z
    have h1 := (i.push (j.hom x)).add_eq.trans (i.push (j.hom y)).add_eq.symm
    have h2 : (i.push (j.hom x)).rest.content = (i.push (j.hom y)).rest.content := by
      change ∑ z, (offWord (starSets f I v).ends (j.hom x).word z : Multiset I) + i.rest.content =
        ∑ z, (offWord (starSets f I v).ends (j.hom y).word z : Multiset I) + i.rest.content
      rw [hoff hx, hoff hy]
    rw [h2] at h1
    exact add_right_cancel h1
  refine NatTrans.ext (funext fun c => ModuleCat.hom_ext ?_)
  rw [vertexMap_app_app]
  refine LinearMap.ext fun z => (vertexLinear_apply _ _ _ _).trans
    (Finset.sum_eq_zero fun k _ => ?_)
  rw [hact (w.pos_mem k) (w.neg_mem k), sub_self]

variable (f I v w F) in
/-- **The vertex map of a star**, on the tensor products `D ⊗ A`. The kernel, the image and the
cokernel are `D ⊗ H₁`, `D ⊗ N` and `D ⊗ S`. -/
abbrev starMap : (starWords f I v).tensor (F := F) ⋙ vertexSource w ⟶
    (starWords f I v).tensor ⋙ killEnds w.ends :=
  Functor.whiskerLeft (starWords f I v).tensor (vertexMap w)

variable (f I v w F) in
/-- The map `D ⊗ A ⟶ D ⊗ S`. The letters at the inner ends act as zero. -/
def starCollectMap : (starWords f I v).tensor (F := F) ⋙ killEnds w.ends ⟶
    (starSets f I v).tensor ⋙ killEnds w.ends :=
  Functor.whiskerRight (LetterSet.tensorMap (starCollect f I v)) (killEnds w.ends)

theorem starMap_comp : starMap f I v w F ≫ starCollectMap f I v w F = 0 := by
  ext D : 2
  refine ((vertexMap w).naturality ((LetterSet.tensorMap (starCollect f I v)).app D)).symm.trans ?_
  rw [vertexMap_app_starSets hw]
  exact comp_zero

/-- The words at a star with one word that has all letters. -/
theorem exists_section : ∃ g : (starSets f I v).carrier → (starWords f I v).carrier,
    ∀ q, WordsAndSets.content (g q) = WordsAndSets.content q := by
  have h1 : Nonempty {h // f h = v} := by
    have := hw.three_le
    exact (Nat.card_pos_iff.1 (by omega)).1
  obtain ⟨h, hh⟩ := h1
  have : IsEmpty {v' // v' ∈ ({v} : Set V) ∧ v' ∈ (∅ : Set V)} := ⟨fun x => x.2.2⟩
  exact Classical.skolem.1 fun q => WordsAndSets.exists_content_eq ⟨h, hh, id⟩ _

omit hw in
theorem starCollectMap_app_incl (i : (starWords f I v).Index c) (x : D.obj i.rest) :
    ((starCollectMap f I v w F).app D).app c (LetterSet.incl (starWords f I v) D i x) =
      LetterSet.incl (starSets f I v) D ((starCollect f I v).index i) x :=
  LetterSet.tensorMap_app_app_incl (starCollect f I v) i x

theorem starCollectMap_app_starMap
    (x : (((starWords f I v).tensor ⋙ vertexSource w).obj D).obj c) :
    ((starCollectMap f I v w F).app D).app c (((starMap f I v w F).app D).app c x) = 0 := by
  have h1 : (starMap f I v w F).app D ≫ (starCollectMap f I v w F).app D = 0 :=
    NatTrans.congr_app (starMap_comp hw) D
  have h2 := NatTrans.congr_app h1 c
  exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h2) x

theorem surjective_starCollectMap (c : LetterContent (H × Bool) I) :
    Function.Surjective (((starCollectMap f I v w F).app D).app c) := by
  obtain ⟨g, hg⟩ := exists_section (I := I) hw
  intro z
  change (starSets f I v).TensorModule D c at z
  induction z using DirectSum.induction_on with
  | zero => exact ⟨0, map_zero (((starCollectMap f I v w F).app D).app c).hom⟩
  | of i x =>
    let i₀ : (starWords f I v).Index c :=
      ⟨g i.elt, i.rest, (congrArg (· + i.rest.content) (hg i.elt)).trans i.add_eq⟩
    refine ⟨LetterSet.incl _ D i₀ x, (starCollectMap_app_incl D i₀ x).trans ?_⟩
    have h1 (q) (hq : q = i.elt) (h) : LetterSet.incl (starSets f I v) D ⟨q, i.rest, h⟩ x =
        LetterSet.incl (starSets f I v) D i x := by
      subst hq
      rfl
    exact h1 _ (starSets_ext ((starSets_content _).trans (hg _))) _
  | add z z' h h' =>
    obtain ⟨y, hy⟩ := h
    obtain ⟨y', hy'⟩ := h'
    exact ⟨y + y', (map_add (((starCollectMap f I v w F).app D).app c).hom y y').trans
      (congrArg₂ (· + ·) hy hy')⟩

/-- **Exactness of the sequence of a star** `(D ⊗ A)(1) ^ (d - 1) ⟶ D ⊗ A ⟶ D ⊗ S`. -/
theorem exact_starMap (c : LetterContent (H × Bool) I) :
    Function.Exact (((starMap f I v w F).app D).app c)
      (((starCollectMap f I v w F).app D).app c) := by
  obtain ⟨g, hg⟩ := exists_section (I := I) hw
  let L := (starWords f I v).TensorModule D c
  let r : Submodule F L := LinearMap.range (vertexLinear w ((starWords f I v).tensor.obj D) c)
  let i₀ (i : (starSets f I v).Index c) : (starWords f I v).Index c :=
    ⟨g i.elt, i.rest, (congrArg (· + i.rest.content) (hg i.elt)).trans i.add_eq⟩
  let s : (starSets f I v).TensorModule D c →ₗ[F] L ⧸ r :=
    DirectSum.toModule F _ _ fun i => r.mkQ.comp (LetterSet.incl _ D (i₀ i))
  have hs (z : L) : s (((starCollectMap f I v w F).app D).app c z) = r.mkQ z := by
    induction z using DirectSum.induction_on with
    | zero =>
      have h0 : ((starCollectMap f I v w F).app D).app c (0 : L) = 0 :=
        map_zero (((starCollectMap f I v w F).app D).app c).hom
      exact (congrArg s h0).trans ((map_zero s).trans (map_zero r.mkQ).symm)
    | of i x =>
      refine (congrArg s (starCollectMap_app_incl D i x)).trans
        ((DirectSum.toModule_lof _ _ _).trans ?_)
      refine (Submodule.Quotient.eq r).2 (incl_sub_incl_mem_range hw D ?_ i.rest _ i.add_eq x)
      have : IsEmpty {v' // v' ∈ ({v} : Set V) ∧ v' ∈ (∅ : Set V)} := ⟨fun x => x.2.2⟩
      exact WordsAndSets.eqvGen_startMove (exists_ne_ne hw) ((hg _).trans (starSets_content _))
    | add z z' h h' =>
      have h0 : ((starCollectMap f I v w F).app D).app c (z + z' : L) =
          (((starCollectMap f I v w F).app D).app c z : (starSets f I v).TensorModule D c) +
            ((starCollectMap f I v w F).app D).app c z' :=
        map_add (((starCollectMap f I v w F).app D).app c).hom z z'
      exact (congrArg s h0).trans
        ((map_add s _ _).trans ((congrArg₂ (· + ·) h h').trans (map_add r.mkQ z z').symm))
  refine fun z => ⟨fun hz => ?_, ?_⟩
  · have h1 : r.mkQ z = 0 := (hs z).symm.trans ((congrArg s hz).trans (map_zero s))
    obtain ⟨y, hy⟩ := (Submodule.Quotient.mk_eq_zero r).1 h1
    exact ⟨y, (LinearMap.congr_fun (vertexMap_app_app w _ c) y).trans hy⟩
  · rintro ⟨y, rfl⟩
    exact starCollectMap_app_starMap hw D y

variable (F I) in
/-- The sequence of a star as a complex of functors. -/
abbrev starShort : ShortComplex (LetterModule (H × Bool) I F ⥤ LetterModule (H × Bool) I F) :=
  ShortComplex.mk (starMap f I v w F) (starCollectMap f I v w F) (starMap_comp hw)

theorem exact_starShort : (starShort I hw F).Exact :=
  (ShortComplex.exact_iff_evaluation _).2 fun D => (ShortComplex.exact_iff_evaluation _).2 fun c =>
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).2 (exact_starMap hw D c)

theorem epi_starCollectMap : Epi (starCollectMap f I v w F) :=
  have (D : LetterModule (H × Bool) I F) (c) : Epi (((starCollectMap f I v w F).app D).app c) :=
    (ModuleCat.epi_iff_surjective _).2 (surjective_starCollectMap hw D c)
  have (D : LetterModule (H × Bool) I F) : Epi ((starCollectMap f I v w F).app D) :=
    NatTrans.epi_of_epi_app _
  NatTrans.epi_of_epi_app _

/-- **The cokernel of the vertex map of a star** is the tensor product with the multisets. -/
def cokernelStarMapIso : cokernel (starMap f I v w F) ≅
    (starSets f I v).tensor ⋙ killEnds w.ends :=
  have : Epi (starShort I hw F).g := epi_starCollectMap hw
  (cokernelIsCokernel (starMap f I v w F)).coconePointUniqueUpToIso
    (exact_starShort hw).gIsCokernel

/-! ### Exactness of the functors -/

omit [Finite V] hw in
theorem isExactFunctor_comp {P Q : LetterModule (H × Bool) I F ⥤ LetterModule (H × Bool) I F}
    (hP : IsExactFunctor P) (hQ : IsExactFunctor Q) : IsExactFunctor (P ⋙ Q) :=
  have := hP.1
  have := hP.2
  have := hQ.1
  have := hQ.2
  ⟨inferInstance, inferInstance⟩

/-- The functor `D ↦ D ⊗ S` is exact. -/
theorem isExactFunctor_cokernel_starMap : IsExactFunctor (cokernel (starMap f I v w F)) :=
  ⟨preservesFiniteLimits_of_natIso (cokernelStarMapIso hw).symm,
    preservesFiniteColimits_of_natIso (cokernelStarMapIso hw).symm⟩

/-- The functor `D ↦ D ⊗ H₁` is exact. -/
theorem isExactFunctor_kernel_starMap : IsExactFunctor (kernel (starMap f I v w F)) :=
  kernel_isExact _ ⟨inferInstance, inferInstance⟩ ⟨inferInstance, inferInstance⟩
    (isExactFunctor_cokernel_starMap hw)

/-- The functor `D ↦ D ⊗ N` is exact. -/
theorem isExactFunctor_image_starMap : IsExactFunctor (Abelian.image (starMap f I v w F)) :=
  image_isExact _ ⟨inferInstance, inferInstance⟩ (isExactFunctor_cokernel_starMap hw)

end Star

end TopComb.GraphAsymptotics

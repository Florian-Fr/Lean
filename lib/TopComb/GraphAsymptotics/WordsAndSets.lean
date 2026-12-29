module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Multiset.Fintype
public import TopComb.GraphAsymptotics.ContentGrowth

/-!
# Words and sets of labels

Let `Γ` be a graph whose components are intervals, indexed by `W`, and other trees with a vertex of
degree at least three, indexed by `M`. A component of the configuration space of labelled points on
`Γ` is given by a word for each `w` in `W`, the order of the points on the interval, and by a
multiset for each `m` in `M`, the labels of the points on the tree. Such a tuple of words and
multisets is an element of `WordsAndSets W M I`, where `I` is the type of the labels. Its *content*
is the multiset of all labels.

At each end of a component a letter can be added: at the beginning or at the end of a word, or to a
multiset. The file counts the tuples with a given content.

## Main definitions

* `TopComb.GraphAsymptotics.WordsAndSets`, `TopComb.GraphAsymptotics.WordsAndSets.Part`: the tuples
  of words and multisets, and those with a given content.
* `TopComb.GraphAsymptotics.ComponentEnd`, `TopComb.GraphAsymptotics.WordsAndSets.addLetter`: the
  ends of the components and the addition of a letter.

## Main results

* `TopComb.GraphAsymptotics.WordsAndSets.card_part`: **the number of tuples with a given set `c` of
  labels is `mapWordCount m n k`**, where `n` is the number of words, `m` the number of multisets
  and `k` the number of elements of `c`.
* `TopComb.GraphAsymptotics.WordsAndSets.isSmall_card_part`,
  `TopComb.GraphAsymptotics.WordsAndSets.isLittleO_card_part_sub`: the growth of this number.
* `TopComb.GraphAsymptotics.WordsAndSets.partEquiv`: the word at `i` is empty, or a letter can be
  removed from its beginning.

## References

* L. Hainaut, B. Knudsen, N. Wawrykow, *Representation asymptotics in the homology of pure graph
  braid groups*, arXiv:2510.00201, Section 5.
-/

@[expose] public section

noncomputable section

open Asymptotics Filter Module

namespace TopComb.GraphAsymptotics

universe u v w

variable {W : Type u} {M : Type v} {I : Type w}

/-! ### Tuples of words and multisets -/

variable (W M I) in
/-- **A tuple of words and multisets** of labels, with a word for each element of `W` and a multiset
for each element of `M`. -/
@[ext]
structure WordsAndSets where
  /-- The words. -/
  word : W → List I
  /-- The multisets. -/
  set : M → Multiset I

variable (W M) in
/-- **The ends of the components**: a word has a first end `(w, false)` and a second end
`(w, true)`; a component with a multiset is represented by a single end, because the choice of the
end does not matter for a multiset. -/
abbrev ComponentEnd := W × Bool ⊕ M

/-- The component of an end. -/
def ComponentEnd.component : ComponentEnd W M → W ⊕ M := Sum.map Prod.fst id

@[simp] theorem ComponentEnd.component_inl (x : W × Bool) :
    ComponentEnd.component (.inl x : ComponentEnd W M) = .inl x.1 := rfl

@[simp] theorem ComponentEnd.component_inr (m : M) :
    ComponentEnd.component (.inr m : ComponentEnd W M) = .inr m := rfl

namespace WordsAndSets

variable {p q : WordsAndSets W M I} {c : Multiset I} {l l' : I} {x y : ComponentEnd W M}

/-- The content: the multiset of all labels. -/
def content (p : WordsAndSets W M I) : Multiset I :=
  ∑ᶠ w, (p.word w : Multiset I) + ∑ᶠ m, p.set m

open scoped Classical in
/-- **The addition of a letter** at an end of a component: at the beginning of a word for its first
end, at the end of a word for its second end, and to a multiset. -/
def addLetter (x : ComponentEnd W M) (l : I) (p : WordsAndSets W M I) : WordsAndSets W M I :=
  match x with
  | .inl (w, false) => ⟨Function.update p.word w (l :: p.word w), p.set⟩
  | .inl (w, true) => ⟨Function.update p.word w (p.word w ++ [l]), p.set⟩
  | .inr m => ⟨p.word, Function.update p.set m (l ::ₘ p.set m)⟩

/-- If one summand changes by one label, then so does the sum. -/
theorem sum_eq_cons {J : Type*} [Fintype J] {f g : J → Multiset I} (j : J)
    (h : g j = l ::ₘ f j) (h' : ∀ i ≠ j, g i = f i) : ∑ i, g i = l ::ₘ ∑ i, f i := by
  classical
  rw [← Finset.add_sum_erase _ g (Finset.mem_univ j),
    ← Finset.add_sum_erase _ f (Finset.mem_univ j), h, Multiset.cons_add,
    Finset.sum_congr rfl fun i hi => h' i (Finset.ne_of_mem_erase hi)]

/-- The addition of a letter adds this letter to the content. -/
theorem content_addLetter [Finite W] [Finite M] (x : ComponentEnd W M) (l : I)
    (p : WordsAndSets W M I) : (addLetter x l p).content = l ::ₘ p.content := by
  classical
  cases nonempty_fintype W
  cases nonempty_fintype M
  simp only [content, finsum_eq_sum_of_fintype]
  rcases x with ⟨w, _ | _⟩ | m
  · rw [sum_eq_cons (f := fun w => (p.word w : Multiset I)) w, Multiset.cons_add]
    · rfl
    · simp [addLetter]
    · intro i hi
      simp [addLetter, hi]
  · rw [sum_eq_cons (f := fun w => (p.word w : Multiset I)) w, Multiset.cons_add]
    · rfl
    · simp [addLetter, ← Multiset.coe_add, add_comm, Multiset.singleton_add]
    · intro i hi
      simp [addLetter, hi]
  · rw [sum_eq_cons (f := p.set) m, Multiset.add_cons]
    · rfl
    · simp [addLetter]
    · intro i hi
      simp [addLetter, hi]

/-- Additions of letters at different ends commute. For a multiset the two ends can be equal. -/
theorem addLetter_comm (h : x = y → ∃ m, x = .inr m) (l l' : I) (p : WordsAndSets W M I) :
    addLetter x l (addLetter y l' p) = addLetter y l' (addLetter x l p) := by
  classical
  rcases x with ⟨w, _ | _⟩ | m <;> rcases y with ⟨w', _ | _⟩ | m' <;>
    simp only [addLetter, WordsAndSets.mk.injEq, true_and, and_true]
  any_goals
    by_cases hw : w = w'
    · subst hw
      first
      | (obtain ⟨m, hm⟩ := h rfl; cases hm)
      | simp
    · rw [Function.update_comm hw]
      simp [hw, Ne.symm hw]
  by_cases hm : m = m'
  · subst hm
    simp [Multiset.cons_swap l l']
  · rw [Function.update_comm hm]
    simp [hm, Ne.symm hm]

/-- The addition of a letter is injective in the letter and the tuple. -/
theorem addLetter_injective (w : W) (b : Bool) :
    Function.Injective fun z : I × WordsAndSets W M I => addLetter (.inl (w, b)) z.1 z.2 := by
  classical
  rintro ⟨l, p⟩ ⟨l', q⟩ h
  have h1 : ∀ w', (addLetter (.inl (w, b)) l p).word w' = (addLetter (.inl (w, b)) l' q).word w' :=
    fun w' => congrFun (congrArg word h) w'
  have h2 : p.set = q.set := by
    have := congrArg set h
    cases b <;> exact this
  have h3 : l = l' ∧ p.word w = q.word w := by
    have := h1 w
    cases b <;> simpa [addLetter, and_comm] using this
  refine Prod.ext h3.1 (WordsAndSets.ext (funext fun w' => ?_) h2)
  by_cases hw : w' = w
  · rw [hw, h3.2]
  · have := h1 w'
    cases b <;> simpa [addLetter, hw] using this

/-- The length of a word after the addition of a letter to this word. -/
theorem length_addLetter_self (w : W) (b : Bool) (l : I) (p : WordsAndSets W M I) :
    ((addLetter (.inl (w, b)) l p).word w).length = (p.word w).length + 1 := by
  cases b <;> simp [addLetter]

/-- The addition of a letter to another component does not change a word. -/
theorem addLetter_word_of_ne {w : W} (hx : x.component ≠ .inl w) (l : I)
    (p : WordsAndSets W M I) : (addLetter x l p).word w = p.word w := by
  rcases x with ⟨w', _ | _⟩ | m <;>
    simp_all [addLetter, Function.update_of_ne, ne_comm]

/-! ### The tuples with a given content -/

variable (W M) in
/-- **The tuples of words and multisets with content `c`.** -/
abbrev Part (c : Multiset I) : Type max u v w := {p : WordsAndSets W M I // p.content = c}

variable (W M) in
/-- The pairs of a letter and a tuple of words and multisets with total content `c`. -/
abbrev ShiftPart (c : Multiset I) : Type max u v w :=
  Σ l : I, {p : WordsAndSets W M I // l ::ₘ p.content = c}

section Letter

variable [Finite W] [Finite M]

/-- **The letter action** of an end on the tuples with a given content. -/
def letter (x : ComponentEnd W M) (z : ShiftPart W M c) : Part W M c :=
  ⟨addLetter x z.1 z.2.1, (content_addLetter _ _ _).trans z.2.2⟩

theorem letter_injective (w : W) (b : Bool) :
    Function.Injective (letter (c := c) (.inl (w, b) : ComponentEnd W M)) := by
  rintro ⟨l, p, hp⟩ ⟨l', q, hq⟩ h
  have h1 := addLetter_injective w b (a₁ := (l, p)) (a₂ := (l', q)) (congrArg Subtype.val h)
  cases h1
  rfl

end Letter

theorem finite_setOf_coe_le (c : Multiset I) : {u : List I | (u : Multiset I) ≤ c}.Finite := by
  classical
  refine (c.powerset.toFinset.finite_toSet.biUnion
    (t := fun s => {u : List I | (u : Multiset I) = s})
    fun s _ => ?_).subset fun u hu => ?_
  · induction s using Quot.induction_on with
    | h u =>
      refine u.permutations.toFinset.finite_toSet.subset fun u' hu' => ?_
      simpa using Multiset.coe_eq_coe.1 hu'
  · simpa using hu

theorem word_le_content [Finite W] (p : WordsAndSets W M I) (w : W) :
    (p.word w : Multiset I) ≤ p.content := by
  cases nonempty_fintype W
  rw [content, finsum_eq_sum_of_fintype]
  exact (Finset.single_le_sum (f := fun w => (p.word w : Multiset I)) (fun _ _ => zero_le)
    (Finset.mem_univ w)).trans (Multiset.le_add_right _ _)

theorem set_le_content [Finite M] (p : WordsAndSets W M I) (m : M) : p.set m ≤ p.content := by
  cases nonempty_fintype M
  rw [content, finsum_eq_sum_of_fintype (f := p.set)]
  exact (Finset.single_le_sum (f := p.set) (fun _ _ => zero_le)
    (Finset.mem_univ m)).trans (Multiset.le_add_left _ _)

/-- There are only finitely many tuples with a given content. -/
instance finite_part [Finite W] [Finite M] (c : Multiset I) : Finite (Part W M c) := by
  have h1 : Finite {u : List I // (u : Multiset I) ≤ c} := (finite_setOf_coe_le c).to_subtype
  have h2 : Finite {s : Multiset I // s ≤ c} := by
    classical
    exact Finite.of_injective (fun s => (⟨s.1, by simpa using s.2⟩ : c.powerset.toFinset))
      fun s t h => Subtype.ext (congrArg (fun z => z.1) h)
  refine Finite.of_injective (fun p : Part W M c =>
    ((fun w => ⟨p.1.word w, (word_le_content _ _).trans_eq p.2⟩,
      fun m => ⟨p.1.set m, (set_le_content _ _).trans_eq p.2⟩) :
      (W → {u : List I // (u : Multiset I) ≤ c}) × (M → {s : Multiset I // s ≤ c}))) fun p q h => ?_
  refine Subtype.ext (WordsAndSets.ext (funext fun w => ?_) (funext fun m => ?_))
  · exact congrArg Subtype.val (congrFun (congrArg Prod.fst h) w)
  · exact congrArg Subtype.val (congrFun (congrArg Prod.snd h) m)

/-- For a set `c` of labels, a letter and a tuple with total content `c` are an element `l` of `c`
and a tuple with content `c \ {l}`. -/
def shiftPartEquiv [DecidableEq I] (c : Finset I) :
    ShiftPart W M c.val ≃ Σ l : c, Part W M (c.erase l).val where
  toFun z := ⟨⟨z.1, Finset.mem_def.2 (Multiset.mem_of_le z.2.2.le (Multiset.mem_cons_self _ _))⟩,
    z.2.1,
    (Multiset.erase_cons_head z.1 _).symm.trans (congrArg (Multiset.erase · z.1) z.2.2)⟩
  invFun z := ⟨z.1, z.2.1, by
    rw [z.2.2, Finset.erase_val, Multiset.cons_erase z.1.2]⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem card_shiftPart [Finite W] [Finite M] [DecidableEq I] (c : Finset I) :
    Nat.card (ShiftPart W M c.val) = ∑ l ∈ c, Nat.card (Part W M (c.erase l).val) := by
  rw [Nat.card_congr (shiftPartEquiv c), Nat.card_sigma,
    Finset.sum_coe_sort c fun l => Nat.card (Part W M (c.erase l).val)]

/-! ### The separation of one word -/

variable (i : W)

open scoped Classical in
/-- The tuple with the word `u` at `i` and the components of `q` at all other places. -/
def extend (u : List I) (q : WordsAndSets {w // w ≠ i} M I) : WordsAndSets W M I :=
  ⟨fun w => if h : w = i then u else q.word ⟨w, h⟩, q.set⟩

/-- The tuple without the word at `i`. -/
def remove (p : WordsAndSets W M I) : WordsAndSets {w // w ≠ i} M I := ⟨fun w => p.word w, p.set⟩

@[simp] theorem extend_word_self (u : List I) (q : WordsAndSets {w // w ≠ i} M I) :
    (extend i u q).word i = u := by simp [extend]

@[simp] theorem remove_extend (u : List I) (q : WordsAndSets {w // w ≠ i} M I) :
    remove i (extend i u q) = q := by
  ext w : 2
  · simp [remove, extend, w.2]
  · rfl

@[simp] theorem extend_remove (p : WordsAndSets W M I) : extend i (p.word i) (remove i p) = p := by
  ext w : 2
  · by_cases h : w = i
    · subst h
      simp
    · simp [remove, extend, h]
  · rfl

theorem content_extend [Finite W] (u : List I) (q : WordsAndSets {w // w ≠ i} M I) :
    (extend i u q).content = u + q.content := by
  classical
  cases nonempty_fintype W
  simp only [content, finsum_eq_sum_of_fintype (α := W),
    finsum_eq_sum_of_fintype (α := {w // w ≠ i})]
  rw [Fintype.sum_eq_add_sum_subtype_ne _ i, extend_word_self, add_assoc]
  congr 2
  exact Finset.sum_congr rfl fun w _ => by simp [extend, w.2]

/-- The end of a remaining component as an end of the original components. -/
def _root_.TopComb.GraphAsymptotics.ComponentEnd.incl :
    ComponentEnd {w // w ≠ i} M → ComponentEnd W M := Sum.map (Prod.map Subtype.val id) id

theorem _root_.TopComb.GraphAsymptotics.ComponentEnd.exists_incl_eq
    (h : x.component ≠ .inl i) : ∃ y, ComponentEnd.incl i y = x := by
  rcases x with ⟨w, b⟩ | m
  · exact ⟨.inl (⟨w, fun h1 => h (by simp [h1])⟩, b), rfl⟩
  · exact ⟨.inr m, rfl⟩

theorem _root_.TopComb.GraphAsymptotics.ComponentEnd.incl_injective :
    Function.Injective (ComponentEnd.incl (M := M) i) :=
  (Subtype.val_injective.prodMap Function.injective_id).sumMap Function.injective_id

theorem _root_.TopComb.GraphAsymptotics.ComponentEnd.component_incl_ne
    (y : ComponentEnd {w // w ≠ i} M) : (ComponentEnd.incl i y).component ≠ .inl i := by
  rcases y with ⟨w, b⟩ | m
  · exact fun h => w.2 (Sum.inl_injective h)
  · exact Sum.inr_ne_inl

theorem addLetter_incl_extend (y : ComponentEnd {w // w ≠ i} M) (l : I) (u : List I)
    (q : WordsAndSets {w // w ≠ i} M I) :
    addLetter (y.incl i) l (extend i u q) = extend i u (addLetter y l q) := by
  classical
  rcases y with ⟨w, _ | _⟩ | m <;> ext w' : 2
  any_goals rfl
  all_goals
    by_cases h : w' = i
    · subst h
      simp [ComponentEnd.incl, addLetter, extend, Ne.symm w.2]
    · by_cases h' : w' = w
      · subst h'
        simp [ComponentEnd.incl, addLetter, extend, h]
      · simp [ComponentEnd.incl, addLetter, extend, h, h', Subtype.ext_iff]

theorem addLetter_self_extend (b : Bool) (l : I) (u : List I)
    (q : WordsAndSets {w // w ≠ i} M I) : addLetter (.inl (i, b)) l (extend i u q) =
      extend i (bif b then u ++ [l] else l :: u) q := by
  classical
  cases b <;> ext w' : 2
  any_goals rfl
  all_goals
    by_cases h : w' = i
    · subst h
      simp [addLetter, extend]
    · simp [addLetter, extend, h]

/-! ### The number of tuples -/

/-- The word at `i` is empty, or a letter can be removed from its beginning. -/
def partEquiv [Finite W] [Finite M] (c : Multiset I) :
    Part {w // w ≠ i} M c ⊕ ShiftPart W M c ≃ Part W M c := by
  refine .ofBijective (Sum.elim (fun q => ⟨extend i [] q.1, by rw [content_extend, q.2]; simp⟩)
    (letter (.inl (i, false)))) ⟨?_, ?_⟩
  · refine Function.Injective.sumElim (fun q q' h => ?_) (letter_injective i false) fun q z h => ?_
    · have h1 := congrArg (remove i) (congrArg Subtype.val h)
      exact Subtype.ext (by simpa using h1)
    · have h1 := congrArg (fun p : Part W M c => (p.1.word i).length) h
      simp [letter, addLetter] at h1
  · rintro ⟨p, hp⟩
    obtain ⟨u, q, rfl⟩ : ∃ u q, extend i u q = p := ⟨_, _, extend_remove i p⟩
    rw [content_extend] at hp
    cases u with
    | nil => exact ⟨.inl ⟨q, by simpa using hp⟩, rfl⟩
    | cons l u =>
      refine ⟨.inr ⟨l, extend i u q, ?_⟩, Subtype.ext (addLetter_self_extend i false l u q)⟩
      rw [content_extend, ← hp, ← Multiset.cons_add]
      rfl

theorem card_part_eq_add [Finite W] [Finite M] [DecidableEq I] (c : Finset I) :
    Nat.card (Part W M c.val) = Nat.card (Part {w // w ≠ i} M c.val) +
      ∑ l ∈ c, Nat.card (Part W M (c.erase l).val) := by
  have : Finite (ShiftPart W M c.val) := .of_equiv _ (shiftPartEquiv c).symm
  rw [← Nat.card_congr (partEquiv i c.val), Nat.card_sum, card_shiftPart]

/-- Without words, a tuple of multisets whose content is a set `c` is a map from `c` to `M`. -/
theorem card_part_of_isEmpty [IsEmpty W] [Finite M] (c : Finset I) :
    Nat.card (Part W M c.val) = Nat.card M ^ c.card := by
  classical
  cases nonempty_fintype M
  have h0 : ∀ p : WordsAndSets W M I, p.content = ∑ m, p.set m := fun p => by
    rw [content, finsum_of_isEmpty, zero_add, finsum_eq_sum_of_fintype]
  have key : ∀ (f : c → M) (m : M) (l : c),
      Multiset.count l.1 (((Finset.univ : Finset c).filter fun a => f a = m).val.map Subtype.val) =
        if f l = m then 1 else 0 := fun f m l => by
    rw [Multiset.count_map_eq_count' _ _ Subtype.val_injective, Multiset.count_eq_of_nodup
      (Finset.nodup _)]
    simp only [Finset.mem_val, Finset.mem_filter, Finset.mem_univ, true_and]
  have key' : ∀ (f : c → M) (m : M) (l : I), l ∉ c → Multiset.count l
      (((Finset.univ : Finset c).filter fun a => f a = m).val.map Subtype.val) = 0 :=
    fun f m l hl => Multiset.count_eq_zero_of_notMem fun h => by
      obtain ⟨a, -, rfl⟩ := Multiset.mem_map.1 h
      exact hl a.2
  let F : (c → M) → Part W M c.val := fun f =>
    ⟨⟨isEmptyElim, fun m => ((Finset.univ : Finset c).filter fun a => f a = m).val.map Subtype.val⟩,
      by
        rw [h0]
        ext l
        rw [Multiset.count_sum']
        by_cases hl : l ∈ c
        · rw [Multiset.count_eq_one_of_mem c.nodup hl, Finset.sum_congr rfl fun m _ =>
            key f m ⟨l, hl⟩, Finset.sum_ite_eq]
          simp
        · rw [Finset.sum_eq_zero fun m _ => key' f m l hl, Multiset.count_eq_zero_of_notMem hl]⟩
  have hF : Function.Bijective F := by
    refine ⟨fun f g h => funext fun l => ?_, fun ⟨p, hp⟩ => ?_⟩
    · have h1 := congrArg (fun p : Part W M c.val => Multiset.count l.1 (p.1.set (g l))) h
      simp only [F, key] at h1
      by_contra h2
      simp [h2] at h1
    · rw [h0] at hp
      have h1 : ∀ l ∈ c, ∑ m, Multiset.count l (p.set m) = 1 := fun l hl => by
        rw [← Multiset.count_sum', hp]
        exact Multiset.count_eq_one_of_mem c.nodup hl
      have h2 : ∀ l : c, ∃ m, ∀ m', Multiset.count l.1 (p.set m') = if m = m' then 1 else 0 := by
        intro l
        obtain ⟨m, -, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero
          ((h1 l.1 l.2).trans_ne one_ne_zero)
        have h3 := Finset.add_sum_erase _ (fun m => Multiset.count l.1 (p.set m))
          (Finset.mem_univ m)
        rw [h1 l.1 l.2] at h3
        refine ⟨m, fun m' => ?_⟩
        split_ifs with h
        · subst h
          omega
        · have h4 : ∑ x ∈ Finset.univ.erase m, Multiset.count l.1 (p.set x) = 0 := by omega
          exact Finset.sum_eq_zero_iff.1 h4 m' (Finset.mem_erase.2 ⟨Ne.symm h, Finset.mem_univ _⟩)
      choose f hf using h2
      refine ⟨f, Subtype.ext (WordsAndSets.ext (funext isEmptyElim) (funext fun m => ?_))⟩
      ext l
      by_cases hl : l ∈ c
      · rw [hf ⟨l, hl⟩, key f m ⟨l, hl⟩]
      · rw [key' f m l hl, Multiset.count_eq_zero_of_notMem fun h => hl ?_]
        rw [← Finset.mem_val, ← hp]
        exact Multiset.mem_of_le (Finset.single_le_sum (f := p.set) (fun _ _ => zero_le)
          (Finset.mem_univ m)) h
  rw [← Nat.card_congr (Equiv.ofBijective F hF), Nat.card_fun, Nat.card_eq_fintype_card (α := c),
    Fintype.card_coe]

end WordsAndSets

/-- The number of ways to map some letters to a set with `m` elements and to distribute the others
over `n + 1` words: the last word is empty, or a letter can be removed from it. -/
theorem mapWordCount_succ_eq_add (m n k : ℕ) : mapWordCount m (n + 1) k =
    mapWordCount m n k + k * mapWordCount m (n + 1) (k - 1) := by
  rcases k with _ | k
  · simp [mapWordCount]
  · rw [mapWordCount, mapWordCount, mapWordCount, Nat.add_sub_cancel, Finset.sum_range_succ,
      Finset.sum_range_succ _ (k + 1), Finset.mul_sum, add_right_comm, ← Finset.sum_add_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun l hl => ?_
      have hl' : l ≤ k := by simpa [Nat.lt_succ_iff] using hl
      have h1 := Nat.choose_mul_succ_eq k l
      rw [wordTupleCount_succ_eq_add, show k + 1 - l - 1 = k - l by omega]
      rw [mul_add]
      congr 1
      linear_combination (m ^ l * wordTupleCount (n + 1) (k - l)) * h1.symm
    · simp

namespace WordsAndSets

/-- **The number of tuples of words and multisets** whose content is a set `c` with `k` elements is
`mapWordCount m n k`, where `n` is the number of words and `m` the number of multisets. This is the
dimension of the module `𝒮_m ⊗ 𝒜_n` of arXiv:2510.00201 in degree `k`. -/
theorem card_part [Finite W] [Finite M] (c : Finset I) :
    Nat.card (Part W M c.val) = mapWordCount (Nat.card M) (Nat.card W) c.card := by
  classical
  obtain ⟨n, hn⟩ : ∃ n, Nat.card W = n := ⟨_, rfl⟩
  induction n generalizing W c with
  | zero =>
    have : IsEmpty W := (Finite.card_eq_zero_iff).1 hn
    rw [card_part_of_isEmpty, hn, mapWordCount_zero_right]
  | succ n ih =>
    obtain ⟨i⟩ : Nonempty W := (Finite.card_pos_iff).1 (by omega)
    have h1 : Nat.card {w // w ≠ i} = n := by
      cases nonempty_fintype W
      rw [Nat.card_eq_fintype_card] at hn ⊢
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hn, Nat.add_sub_cancel]
    induction hk : c.card using Nat.strong_induction_on generalizing c with
    | ind k ihk =>
      rw [card_part_eq_add i, ih c h1, h1, hn, hk, mapWordCount_succ_eq_add]
      congr 1
      rw [Finset.sum_congr rfl fun l hl => ihk (k - 1) (by have := Finset.card_pos.2 ⟨l, hl⟩; omega)
        (c.erase l) (by rw [Finset.card_erase_of_mem hl, hk]), Finset.sum_const, hk, hn,
        smul_eq_mul]

/-- The number of tuples of `n` words and `m` multisets with a given set of `k` labels lies in
`o(k ^ d * k!)` for all `d ≥ n`. This is the first statement in Theorem 5.1 of arXiv:2510.00201. -/
theorem isSmall_card_part (W : Type u) (M : Type v) [Finite W] [Finite M] {d : ℕ}
    (h : Nat.card W ≤ d) : IsSmall d fun c : Finset I => Nat.card (Part W M c.val) := by
  simp only [card_part]
  exact .mapWordCount _ h

/-- The number of tuples of `n ≥ 1` words and `m` multisets with a given set of `k` labels has the
leading term `e ^ m / (n - 1)! * (k ^ (n - 1) * k!)`. This is the statement on dimensions in Theorem
5.1 of arXiv:2510.00201 for `n > 0`. -/
theorem isLittleO_card_part_sub (W : Type u) (M : Type v) [Finite W] [Finite M] [Nonempty W] :
    (fun c : Finset I => (Nat.card (Part W M c.val) : ℝ) -
      Real.exp (Nat.card M) / ((Nat.card W - 1).factorial : ℝ) * contentScale (Nat.card W - 1) c)
      =o[contentFilter I] contentScale (Nat.card W - 1) := by
  simp only [card_part]
  exact isLittleO_comp_card (isLittleO_mapWordCount_sub _ Finite.card_pos)

/-! ### The free module on the tuples -/

variable (F : Type*)

theorem finrank_part [Semiring F] [StrongRankCondition F] [Finite W] [Finite M] (c : Finset I) :
    finrank F (Part W M c.val →₀ F) = mapWordCount (Nat.card M) (Nat.card W) c.card := by
  rw [← card_part]
  cases nonempty_fintype (Part W M c.val)
  rw [finrank_finsupp_self, Nat.card_eq_fintype_card]

end WordsAndSets

end TopComb.GraphAsymptotics

module

public import Mathlib.Data.List.Flatten
public import Mathlib.Tactic.Linarith
public import TopComb.DavenportSchinzel.Basic

/-!
# Fan words

Fan words describe the lower envelope of segments that are arranged in fans. A fan consists of `m`
segments with a common left end and with positive slopes; the segments of a fan are numbered by
increasing slope, and the length increases with the slope. The letter `(F, i)` stands for the
segment `i < m` of the fan `F`. In the word there is a token `start F` for the common left end of
the fan, at which the segment `(F, 0)` is lowest, and there are tokens `letter F i` for the other
places at which the segment `(F, i)` is lowest.

The properties of these words that are used are stated as `IsFanWord`: the fans are numbered from
left to right, the segments of a fan appear in increasing order, and two segments of different fans
do not alternate five times. For the last property the left end of a fan counts as an occurrence of
all segments of the fan. The words that are read off are Davenport–Schinzel sequences of order `3`.

## Main definitions

* `TopComb.DavenportSchinzel.FanToken`, `TopComb.DavenportSchinzel.FanToken.read`.
* `TopComb.DavenportSchinzel.IsFanWord f m W`: the word `W` describes `f` fans of `m` segments.
* `TopComb.DavenportSchinzel.Refines M W g`: the condition on the segments if every token `t` of `W`
  is replaced by the word `g t` and every fan by `M` fans.

## Main results

* `TopComb.DavenportSchinzel.IsFanWord.isDavenportSchinzel`: order `3`.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Section 7.2 and Exercise 7.2.1.
-/

@[expose] public section

open List

namespace TopComb.DavenportSchinzel

/-! ### Alternations in words with two letters -/

/-- A word with the letters `true` and `false` that has no alternating subsequence of length `5`. -/
def IsFiveFree (w : List Bool) : Prop := ∀ a, ¬ alternating a (!a) 5 <+ w

theorem isChain_alternating {α : Type*} {a b : α} (h : a ≠ b) (k : ℕ) :
    (alternating a b k).IsChain (· ≠ ·) := by
  induction k generalizing a b with
  | zero => exact isChain_nil
  | succ k ih =>
    cases k with
    | zero => exact isChain_singleton a
    | succ k => exact isChain_cons_cons.2 ⟨h, ih h.symm⟩

private theorem length_le_one {l u : List Bool} (hl : l.IsChain (· ≠ ·)) (h : l <+ u) {a : Bool}
    (hu : ∀ x ∈ u, x = a) : l.length ≤ 1 := by
  match l, hl, h with
  | [], _, _ => exact Nat.zero_le _
  | [_], _, _ => exact le_rfl
  | x :: y :: l, hl, h =>
    refine absurd ?_ (isChain_cons_cons.1 hl).1
    rw [hu x (h.subset (by simp)), hu y (h.subset (by simp))]

private theorem exists_tail {l u v : List Bool} (hl : l.IsChain (· ≠ ·)) (h : l <+ u ++ v)
    {a : Bool} (hu : ∀ x ∈ u, x = a) :
    ∃ l', l'.IsChain (· ≠ ·) ∧ l' <+ v ∧ l.length ≤ l'.length + 1 := by
  obtain ⟨l₁, l₂, rfl, h1, h2⟩ := sublist_append_iff.1 h
  have := length_le_one (isChain_append.1 hl).1 h1 hu
  exact ⟨l₂, (isChain_append.1 hl).2.1, h2, by rw [length_append]; omega⟩

/-- A concatenation of four constant words has no alternation of length `5`. -/
theorem isFiveFree_append {u v w z : List Bool} {a b c d : Bool} (hu : ∀ x ∈ u, x = a)
    (hv : ∀ x ∈ v, x = b) (hw : ∀ x ∈ w, x = c) (hz : ∀ x ∈ z, x = d) :
    IsFiveFree (u ++ (v ++ (w ++ z))) := by
  intro e h
  obtain ⟨l₁, h1, h2, h3⟩ := exists_tail (isChain_alternating (by simp) 5) h hu
  obtain ⟨l₂, h4, h5, h6⟩ := exists_tail h1 h2 hv
  obtain ⟨l₃, h7, h8, h9⟩ := exists_tail h4 h5 hw
  have h10 := length_le_one h7 h8 hz
  rw [length_alternating] at h3
  omega

/-- If every letter is replaced by a word that repeats this letter, then no alternations are
created. -/
theorem IsFiveFree.of_forall_eq_singleton {τ : Type*} {W : List τ} {p q : τ → List Bool}
    (h : IsFiveFree (W.flatMap p)) (hpq : ∀ t ∈ W, ∀ x ∈ q t, p t = [x]) :
    IsFiveFree (W.flatMap q) := by
  have key : ∀ (W : List τ), (∀ t ∈ W, ∀ x ∈ q t, p t = [x]) → ∀ l : List Bool,
      l.IsChain (· ≠ ·) → l <+ W.flatMap q → l <+ W.flatMap p := by
    intro W
    induction W with
    | nil => exact fun _ l _ h => h
    | cons t W ih =>
      intro h1 l hl h
      rw [flatMap_cons] at h ⊢
      obtain ⟨l₁, l₂, rfl, h2, h3⟩ := sublist_append_iff.1 h
      refine Sublist.append ?_
        (ih (fun t ht => h1 t (mem_cons_of_mem _ ht)) l₂ (isChain_append.1 hl).2.1 h3)
      have hq : ∀ x ∈ l₁, p t = [x] := fun x hx => h1 t mem_cons_self x (h2.subset hx)
      match l₁, (isChain_append.1 hl).1, hq with
      | [], _, _ => exact nil_sublist _
      | [x], _, hq => rw [hq x mem_cons_self]
      | x :: y :: l, hc, hq =>
        refine absurd ?_ (isChain_cons_cons.1 hc).1
        have h4 := (hq x (by simp)).symm.trans (hq y (by simp))
        simpa using h4
  exact fun a h1 => h a (key W hpq _ (isChain_alternating (by simp) 5) h1)

theorem IsFiveFree.map_not {w : List Bool} (h : IsFiveFree w) : IsFiveFree (w.map not) := by
  intro a h1
  have h2 := h1.map not
  rw [map_map, map_alternating] at h2
  exact h (!a) (by simpa [Function.comp_def] using h2)

/-- If a letter `c` is not followed by the other letter, then the word consists of two constant
parts. -/
theorem exists_append_of_pairwise {w : List Bool} (c : Bool)
    (h : w.Pairwise fun x y => x = c → y = c) :
    ∃ u v, w = u ++ v ∧ (∀ x ∈ u, x = !c) ∧ ∀ x ∈ v, x = c := by
  induction w with
  | nil => exact ⟨[], [], by simp⟩
  | cons a w ih =>
    obtain ⟨h1, h2⟩ := pairwise_cons.1 h
    by_cases ha : a = c
    · exact ⟨[], a :: w, rfl, by simp, by simpa [ha] using fun x hx => h1 x hx ha⟩
    · obtain ⟨u, v, rfl, h3, h4⟩ := ih h2
      exact ⟨a :: u, v, rfl, by simpa [Bool.eq_not.2 ha] using h3, h4⟩

/-! ### Tokens -/

/-- The tokens of a fan word: the left end of the fan `F`, and the letters `(F, i)`. -/
inductive FanToken
  /-- The left end of the fan `F`. -/
  | start (F : ℕ)
  /-- The segment `i` of the fan `F`. -/
  | letter (F i : ℕ)
  deriving DecidableEq

namespace FanToken

/-- The segment that is lowest at a token. At the left end of a fan it is the one with the smallest
slope. -/
def read : FanToken → ℕ × ℕ
  | start F => (F, 0)
  | letter F i => (F, i)

@[simp] theorem read_start (F : ℕ) : read (start F) = (F, 0) := rfl

@[simp] theorem read_letter (F i : ℕ) : read (letter F i) = (F, i) := rfl

/-- The segment `x` contains the point of a token: the left end of a fan belongs to all segments of
the fan. -/
def Hits (x : ℕ × ℕ) : FanToken → Prop
  | start F => x.1 = F
  | letter F i => x = (F, i)

instance (x : ℕ × ℕ) : DecidablePred (Hits x)
  | start F => inferInstanceAs (Decidable (x.1 = F))
  | letter F i => inferInstanceAs (Decidable (x = (F, i)))

@[simp] theorem hits_start {x : ℕ × ℕ} {F : ℕ} : Hits x (start F) ↔ x.1 = F := Iff.rfl

@[simp] theorem hits_letter {x : ℕ × ℕ} {F i : ℕ} : Hits x (letter F i) ↔ x = (F, i) := Iff.rfl

theorem hits_read (t : FanToken) : Hits t.read t := by cases t <;> simp

/-- The condition on the order of two tokens: the left ends of the fans are numbered from left to
right, the left end of a fan is its first token, and the segments of a fan appear in increasing
order. -/
def Precedes : FanToken → FanToken → Prop
  | start F, start G => F < G
  | start _, letter _ _ => True
  | letter F _, start G => F ≠ G
  | letter F i, letter G j => F = G → i ≤ j

@[simp] theorem precedes_start_start {F G : ℕ} : Precedes (start F) (start G) ↔ F < G := Iff.rfl

@[simp] theorem precedes_start_letter {F G j : ℕ} : Precedes (start F) (letter G j) := trivial

@[simp] theorem precedes_letter_start {F G i : ℕ} : Precedes (letter F i) (start G) ↔ F ≠ G :=
  Iff.rfl

@[simp] theorem precedes_letter_letter {F G i j : ℕ} :
    Precedes (letter F i) (letter G j) ↔ (F = G → i ≤ j) := Iff.rfl

/-- The occurrences of the segments `x` and `y`, as a word with at most one letter. -/
def mark (x y : ℕ × ℕ) (t : FanToken) : List Bool :=
  if Hits x t then [true] else if Hits y t then [false] else []

theorem mem_mark {x y : ℕ × ℕ} {t : FanToken} {a : Bool} :
    a ∈ mark x y t ↔ a = true ∧ Hits x t ∨ a = false ∧ ¬ Hits x t ∧ Hits y t := by
  unfold mark
  split_ifs <;> simp [*]

theorem mark_eq_singleton {x y : ℕ × ℕ} {t : FanToken} {a : Bool} (h : a ∈ mark x y t) :
    mark x y t = [a] := by
  unfold mark at h ⊢
  split_ifs at h ⊢ <;> simp_all

theorem mark_comm {x y : ℕ × ℕ} (h : x.1 ≠ y.1) (t : FanToken) :
    mark y x t = (mark x y t).map not := by
  have h1 : ¬ (Hits x t ∧ Hits y t) := by
    cases t <;> simp only [hits_start, hits_letter] <;> rintro ⟨rfl, h2⟩ <;> simp_all
  unfold mark
  split_ifs <;> simp_all

end FanToken

open FanToken

/-! ### Fan words -/

/-- **Fan words**: the word `W` describes `f` fans of `m` segments each. -/
structure IsFanWord (f m : ℕ) (W : List FanToken) : Prop where
  /-- The order of the tokens. -/
  pairwise : W.Pairwise Precedes
  /-- The left end of each fan occurs. -/
  start_mem_iff : ∀ F, start F ∈ W ↔ F < f
  /-- The letters are segments of the fans. -/
  letter_mem : ∀ F i, letter F i ∈ W → F < f ∧ i < m
  /-- Adjacent letters are different. -/
  isChain : (W.map read).IsChain (· ≠ ·)
  /-- Two segments of different fans do not alternate five times. The left end of a fan counts as an
  occurrence of all segments of the fan. -/
  isFiveFree : ∀ x y : ℕ × ℕ, x.1 < f → y.1 < f → x.2 < m → y.2 < m → x.1 ≠ y.1 →
    IsFiveFree (W.flatMap (mark x y))

variable {f m M : ℕ} {V W : List FanToken} {t : FanToken} {F i : ℕ}

theorem IsFanWord.read_lt (h : IsFanWord f m W) (hm : 1 ≤ m) (ht : t ∈ W) :
    t.read.1 < f ∧ t.read.2 < m := by
  cases t with
  | start F => exact ⟨(h.start_mem_iff F).1 ht, hm⟩
  | letter F i => exact h.letter_mem F i ht

theorem IsFanWord.ne_nil (h : IsFanWord f m W) (hf : 1 ≤ f) : W ≠ [] :=
  ne_nil_of_mem ((h.start_mem_iff 0).2 hf)

/-- A fan word at the left end of a fan: no token of the fan is on the left. -/
theorem IsFanWord.exists_split (h : IsFanWord f m W) (hF : F < f) :
    ∃ W₁ W₂, W = W₁ ++ start F :: W₂ ∧ start F ∉ W₁ ∧ start F ∉ W₂ ∧ (∀ i, letter F i ∉ W₁) := by
  obtain ⟨W₁, W₂, rfl⟩ := mem_iff_append.1 ((h.start_mem_iff F).2 hF)
  obtain ⟨-, h2, h3⟩ := pairwise_append.1 h.pairwise
  refine ⟨W₁, W₂, rfl, fun h4 => ?_, fun h4 => ?_, fun i h4 => ?_⟩
  · exact absurd (h3 _ h4 _ mem_cons_self) (by simp)
  · exact absurd ((pairwise_cons.1 h2).1 _ h4) (by simp)
  · exact absurd (h3 _ h4 _ mem_cons_self) (by simp)

/-- **Fan words lead to Davenport–Schinzel sequences of order `3`.** -/
theorem IsFanWord.isDavenportSchinzel (h : IsFanWord f m W) (hm : 1 ≤ m) :
    IsDavenportSchinzel 3 (W.map read) := by
  refine ⟨h.isChain, ?_⟩
  -- a segment of a fan is not followed by a segment with smaller number
  have key : ∀ x y : ℕ × ℕ, x.1 = y.1 → y.2 < x.2 → ¬ [x, y] <+ W.map read := by
    intro x y h1 h2 h3
    have h4 := (pairwise_map (f := read) (R := fun p q => p.1 = q.1 → p.2 ≤ q.2).2
      (h.pairwise.imp ?_)).sublist h3
    · exact absurd ((pairwise_cons.1 h4).1 y mem_cons_self h1) (by omega)
    · intro t t' h5
      cases t <;> cases t' <;> simp_all
  intro a b hab hs
  by_cases h1 : a.1 = b.1
  · have h2 : a.2 ≠ b.2 := fun h2 => hab (Prod.ext h1 h2)
    have h3 : [a, b] <+ alternating a b 5 := alternating_sublist_of_le a b (k := 2) (by omega)
    have h4 : [b, a] <+ alternating a b 5 :=
      (alternating_sublist_of_le b a (k := 2) (l := 4) (by omega)).cons a
    rcases Nat.lt_or_gt_of_ne h2 with h5 | h5
    · exact key b a h1.symm h5 (h4.trans hs)
    · exact key a b h1 h5 (h3.trans hs)
  · obtain ⟨l, hl, hl'⟩ := sublist_map_iff.1 hs
    have hmem : ∀ x ∈ alternating a b 5, x.1 < f ∧ x.2 < m := fun x hx => by
      obtain ⟨t, ht, rfl⟩ := mem_map.1 (hs.subset hx)
      exact h.read_lt hm ht
    have ha := hmem a (mem_alternating_left a b (by omega))
    have hb := hmem b (mem_alternating_right a b (by omega))
    refine h.isFiveFree a b ha.1 hb.1 ha.2 hb.2 h1 true ?_
    have h2 : l.flatMap (mark a b) = (l.map read).map fun x => decide (x = a) := by
      rw [map_map, ← flatMap_pure_eq_map]
      refine flatMap_congr fun t ht => ?_
      have h3 : t.read ∈ alternating a b 5 := hl' ▸ mem_map_of_mem ht
      rcases eq_or_eq_of_mem_alternating h3 with h4 | h4
      · have h5 : Hits a t := h4 ▸ hits_read t
        simp [mark, h5, h4]
      · have h5 : Hits b t := h4 ▸ hits_read t
        have h6 : ¬ Hits a t := by
          intro h6
          cases t <;> simp_all
        simp [mark, h5, h6, h4, hab.symm]
    rw [← hl', map_alternating] at h2
    have h3 : alternating true (!true) 5 = l.flatMap (mark a b) := by
      rw [h2]
      simp [hab.symm]
    rw [h3]
    exact hl.flatMap _

/-! ### Replacement of tokens by words -/

/-- No token belongs to segments of two different fans. -/
theorem not_hits_of_hits {x y : ℕ × ℕ} (h : x.1 ≠ y.1) (hy : Hits y t) : ¬ Hits x t := by
  cases t with
  | start F => exact fun hx => h (hx.trans hy.symm)
  | letter F i =>
    rw [hits_letter] at hy ⊢
    rintro rfl
    exact h (congrArg Prod.fst hy.symm)

/-- The property of the operations that is used: if the segment `F M + i` of the resulting word
contains the point of a token, then the segment `(F, i)` contains the point of the token that is
replaced. -/
def Refines (M : ℕ) (W : List FanToken) (g : FanToken → List FanToken) : Prop :=
  ∀ t ∈ W, ∀ t' ∈ g t, ∀ F i l, i < M → Hits (F * M + i, l) t' → Hits (F, i) t

variable {G j l l' : ℕ} {g : FanToken → List FanToken}

/-- Segments of different fans. -/
theorem Refines.isFiveFree_of_ne (hg : Refines M W g) (hi : i < M) (hj : j < M)
    (hFG : F ≠ G) (h : IsFiveFree (W.flatMap (mark (F, i) (G, j)))) :
    IsFiveFree (W.flatMap fun t => (g t).flatMap (mark (F * M + i, l) (G * M + j, l'))) := by
  refine h.of_forall_eq_singleton fun t ht a ha => mark_eq_singleton ?_
  obtain ⟨t', ht', ha⟩ := mem_flatMap.1 ha
  rw [mem_mark] at ha ⊢
  rcases ha with ⟨rfl, h2⟩ | ⟨rfl, -, h2⟩
  · exact Or.inl ⟨rfl, hg t ht t' ht' _ _ _ hi h2⟩
  · have h1 := hg t ht t' ht' _ _ _ hj h2
    exact Or.inr ⟨rfl, not_hits_of_hits hFG h1, h1⟩

/-- The part of a word in which a fan does not occur. -/
theorem Refines.flatMap_eq_nil (hg : Refines M W g) (hi : i < M) (hj : j < M)
    (h1 : start F ∉ W) (h2 : ∀ i, letter F i ∉ W) :
    (W.flatMap fun t => (g t).flatMap (mark (F * M + i, l) (F * M + j, l'))) = [] := by
  have h3 : ∀ t ∈ W, ∀ i, ¬ Hits (F, i) t := by
    intro t ht i h
    cases t with
    | start G =>
      obtain rfl : F = G := h
      exact h1 ht
    | letter G k =>
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (hits_letter.1 h)
      exact h2 _ ht
  refine flatMap_eq_nil_iff.2 fun t ht => eq_nil_iff_forall_not_mem.2 fun a ha => ?_
  obtain ⟨t', ht', ha⟩ := mem_flatMap.1 ha
  rcases mem_mark.1 ha with ⟨-, ha⟩ | ⟨-, -, ha⟩
  · exact h3 t ht _ (hg t ht t' ht' _ _ _ hi ha)
  · exact h3 t ht _ (hg t ht t' ht' _ _ _ hj ha)

/-- The part of a word behind the left end of a fan: the segment with the smaller number comes
first. -/
theorem Refines.exists_append (hg : Refines M W g) (hi : i < M) (hj : j < M) (hij : i < j)
    (h1 : start F ∉ W) (h2 : W.Pairwise Precedes) :
    ∃ u v, (W.flatMap fun t => (g t).flatMap (mark (F * M + i, l) (F * M + j, l'))) = u ++ v ∧
      (∀ x ∈ u, x = true) ∧ ∀ x ∈ v, x = false := by
  have h3 : ∀ t ∈ W, ∀ a ∈ (g t).flatMap (mark (F * M + i, l) (F * M + j, l')),
      t = letter F (if a then i else j) := by
    intro t ht a ha
    have h4 : ∀ k, Hits (F, k) t → t = letter F k := by
      intro k h
      cases t with
      | start G =>
        obtain rfl : F = G := h
        exact absurd ht h1
      | letter G k =>
        obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (hits_letter.1 h)
        rfl
    obtain ⟨t', ht', ha⟩ := mem_flatMap.1 ha
    rcases mem_mark.1 ha with ⟨rfl, h5⟩ | ⟨rfl, -, h5⟩
    · simpa using h4 _ (hg t ht t' ht' _ _ _ hi h5)
    · simpa using h4 _ (hg t ht t' ht' _ _ _ hj h5)
  refine exists_append_of_pairwise false (pairwise_flatMap.2
    ⟨fun t ht => pairwise_of_forall_mem_list fun a ha b hb hab => ?_,
      h2.imp_of_mem fun {t t'} ht ht' h => ?_⟩)
  · have h4 := (h3 t ht a ha).symm.trans (h3 t ht b hb)
    subst hab
    cases b
    · rfl
    · simp only [letter.injEq, true_and, Bool.false_eq_true, ite_false, ite_true] at h4
      omega
  · rintro a ha b hb rfl
    rw [h3 t ht _ ha, h3 t' ht' _ hb] at h
    cases b
    · rfl
    · simp only [precedes_letter_letter, Bool.false_eq_true, ite_false, ite_true,
        forall_const] at h
      omega

end TopComb.DavenportSchinzel

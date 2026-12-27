module

public import Mathlib.Tactic.IntervalCases
public import TopComb.DavenportSchinzel.FanWords

/-!
# Operations on fan words

Three operations on fan words are described, which correspond to geometric operations on segments
that are arranged in fans.

* A single fan, with the letters `(0, 0), (0, 1), …, (0, m - 1)`.
* The separation of fans of two segments: the lower segment of each fan is moved to the left by a
  small amount. The left end of the fan is replaced by `a b a` for the two segments `a` and `b`, and
  every segment is a fan of its own.
* The composition of a word `W`, whose fans have `M` segments, with a word `V` that has `M` fans: at
  the left end of each fan of `W` a small copy of `V` is placed, and the segments of the fan are
  moved to the left ends of the fans of this copy. The segment `(F, j)` becomes the last segment of
  the fan `j` of the copy with number `F`. Behind the copy these segments appear in decreasing
  order.

## Main definitions

* `TopComb.DavenportSchinzel.singleFan`, `TopComb.DavenportSchinzel.separateFans`,
  `TopComb.DavenportSchinzel.composeFans`.

## Main results

* `TopComb.DavenportSchinzel.isFanWord_singleFan`, `TopComb.DavenportSchinzel.IsFanWord.separate`,
  `TopComb.DavenportSchinzel.IsFanWord.compose`: the operations lead to fan words.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Section 7.2 and Exercise 7.2.1.
-/

@[expose] public section

open List

namespace TopComb.DavenportSchinzel

open FanToken

variable {f m M F G i j l l' : ℕ} {V W : List FanToken} {s t v : FanToken}

/-! ### The operations -/

/-- The word of a single fan of `m` segments. -/
def singleFan (m : ℕ) : List FanToken := start 0 :: (range' 1 (m - 1)).map (letter 0)

/-- The tokens that replace a token when the two segments of each fan are separated. The segment
`(F, j)` becomes the segment of the fan `2 F + j`. -/
def separateStep : FanToken → List FanToken
  | start F => [start (F * 2), start (F * 2 + 1), letter (F * 2) 0]
  | letter F j => [letter (F * 2 + j) 0]

/-- The word after the separation of the two segments of each fan. -/
def separateFans (W : List FanToken) : List FanToken := W.flatMap separateStep

/-- The tokens of the copy with number `F` of a word with `M` fans. -/
def shiftToken (M F : ℕ) : FanToken → FanToken
  | start i => start (F * M + i)
  | letter i l => letter (F * M + i) l

/-- The tokens that replace a token in the composition with a word `V` that describes `M` fans of
`m` segments. -/
def composeStep (M m : ℕ) (V : List FanToken) : FanToken → List FanToken
  | start F => V.map (shiftToken M F) ++ (range M).reverse.map fun j => letter (F * M + j) m
  | letter F j => [letter (F * M + j) m]

/-- **The composition of fan words**: every left end of a fan of `W` is replaced by a copy of `V`
and the segments of the fan, which become the last segments of the fans of this copy. -/
def composeFans (M m : ℕ) (V W : List FanToken) : List FanToken := W.flatMap (composeStep M m V)

/-! ### Auxiliary statements -/

private theorem mul_add_inj (hi : i < M) (hj : j < M) :
    F * M + i = G * M + j ↔ F = G ∧ i = j := by
  constructor
  · intro h
    rcases lt_trichotomy F G with h1 | rfl | h1
    · have := Nat.mul_le_mul_right M (Nat.succ_le_of_lt h1)
      rw [Nat.succ_mul] at this
      omega
    · exact ⟨rfl, by omega⟩
    · have := Nat.mul_le_mul_right M (Nat.succ_le_of_lt h1)
      rw [Nat.succ_mul] at this
      omega
  · rintro ⟨rfl, rfl⟩
    rfl

private theorem mul_add_lt (hF : F < G) (hi : i < M) : F * M + i < G * M + j := by
  have := Nat.mul_le_mul_right M (Nat.succ_le_of_lt hF)
  rw [Nat.succ_mul] at this
  omega

private theorem exists_eq_mul_add {X : ℕ} (hX : X < f * M) : ∃ F i, F < f ∧ i < M ∧ X = F * M + i :=
  have hM : 0 < M := Nat.pos_of_ne_zero fun h => by simp [h] at hX
  ⟨X / M, X % M, (Nat.div_lt_iff_lt_mul hM).2 hX, Nat.mod_lt _ hM, (Nat.div_add_mod' X M).symm⟩

private theorem isChain_flatMap {τ β : Type*} {W : List τ} {g : τ → List β}
    (h1 : ∀ t ∈ W, (g t).IsChain (· ≠ ·)) (h0 : ∀ t ∈ W, g t ≠ [])
    (h2 : W.IsChain fun t t' => ∀ x ∈ (g t).getLast?, ∀ y ∈ (g t').head?, x ≠ y) :
    (W.flatMap g).IsChain (· ≠ ·) := by
  rw [flatMap_def, isChain_flatten (by simpa using fun t ht => h0 t ht), isChain_map]
  refine ⟨fun l hl => ?_, h2⟩
  obtain ⟨t, ht, rfl⟩ := mem_map.1 hl
  exact h1 t ht

/-- The number of alternations does not depend on the order of the two segments. -/
private theorem isFiveFree_comm {x y : ℕ × ℕ} (h : x.1 ≠ y.1) {N : List FanToken}
    (hN : IsFiveFree (N.flatMap (mark x y))) : IsFiveFree (N.flatMap (mark y x)) := by
  have h1 : N.flatMap (mark y x) = (N.flatMap (mark x y)).map not := by
    rw [map_flatMap]
    exact flatMap_congr fun t _ => mark_comm h t
  exact h1 ▸ hN.map_not

/-! ### A single fan -/

theorem isFanWord_singleFan (hm : 1 ≤ m) : IsFanWord 1 m (singleFan m) where
  pairwise := by
    refine pairwise_cons.2 ⟨fun t ht => ?_, pairwise_map.2 ?_⟩
    · obtain ⟨i, -, rfl⟩ := mem_map.1 ht
      exact precedes_start_letter
    · exact (pairwise_lt_range' (s := 1)).imp fun h _ => h.le
  start_mem_iff F := by simp [singleFan]
  letter_mem F i h := by
    simp only [singleFan, mem_cons, reduceCtorEq, mem_map, mem_range'_1, letter.injEq,
      false_or] at h
    omega
  isChain := by
    have h : (singleFan m).map read = (range' 0 (m - 1 + 1)).map fun i => (0, i) := by
      simp [singleFan, range'_succ, Function.comp_def]
    rw [h, isChain_map]
    exact (Pairwise.imp (fun h => by simpa using ne_of_lt h) (pairwise_lt_range' (s := 0))).isChain
  isFiveFree x y hx hy _ _ h := absurd ((Nat.lt_one_iff.1 hx).trans (Nat.lt_one_iff.1 hy).symm) h

/-! ### Separation of the fans -/

/-- **Separation.** If the fans of a fan word have two segments, then the separation of these
segments leads to a fan word with twice as many fans of one segment. -/
theorem IsFanWord.separate (h : IsFanWord f 2 W) : IsFanWord (f * 2) 1 (separateFans W) where
  pairwise := by
    refine pairwise_flatMap.2 ⟨fun t _ => ?_, h.pairwise.imp_of_mem fun {t t'} ht ht' h1 => ?_⟩
    · cases t <;> simp [separateStep]
    · cases t with
      | start F =>
        cases t' with
        | start G =>
          rw [precedes_start_start] at h1
          simp only [separateStep, mem_cons, not_mem_nil, or_false]
          rintro x (rfl | rfl | rfl) y (rfl | rfl | rfl) <;> simp <;> omega
        | letter G j => simp [separateStep]
      | letter F i =>
        have hi := (h.letter_mem F i ht).2
        cases t' with
        | start G =>
          rw [precedes_letter_start] at h1
          simp only [separateStep, mem_cons, not_mem_nil, or_false]
          rintro x rfl y (rfl | rfl | rfl) <;> simp <;> omega
        | letter G j => simp [separateStep]
  start_mem_iff X := by
    simp only [separateFans, mem_flatMap]
    constructor
    · rintro ⟨t, ht, h1⟩
      cases t with
      | start F =>
        have := (h.start_mem_iff F).1 ht
        simp only [separateStep, mem_cons, start.injEq, reduceCtorEq, not_mem_nil, or_false] at h1
        omega
      | letter F j => simp [separateStep] at h1
    · intro hX
      obtain ⟨F, i, hF, hi, rfl⟩ := exists_eq_mul_add hX
      refine ⟨start F, (h.start_mem_iff F).2 hF, ?_⟩
      interval_cases i <;> simp [separateStep]
  letter_mem X l h1 := by
    simp only [separateFans, mem_flatMap] at h1
    obtain ⟨t, ht, h1⟩ := h1
    cases t with
    | start F =>
      have := (h.start_mem_iff F).1 ht
      simp only [separateStep, mem_cons, letter.injEq, reduceCtorEq, not_mem_nil, or_false,
        false_or] at h1
      omega
    | letter F j =>
      have := h.letter_mem F j ht
      simp only [separateStep, mem_cons, letter.injEq, not_mem_nil, or_false] at h1
      omega
  isChain := by
    rw [separateFans, map_flatMap]
    refine isChain_flatMap (fun t _ => ?_) (fun t _ => ?_)
      (((isChain_map read).1 h.isChain).imp_of_mem_imp fun t t' ht ht' h1 => ?_)
    · cases t <;> simp [separateStep]
    · cases t <;> simp [separateStep]
    · have h2 := h.read_lt (by omega) ht
      have h3 := h.read_lt (by omega) ht'
      cases t <;> cases t' <;> simp [separateStep] at h1 h2 h3 ⊢ <;> omega
  isFiveFree := by
    have hg : Refines 2 W separateStep := by
      intro t ht t' ht' F i l hi h1
      cases t with
      | start H =>
        simp only [separateStep, mem_cons, not_mem_nil, or_false] at ht'
        rw [hits_start]
        rcases ht' with rfl | rfl | rfl <;>
          simp only [hits_start, hits_letter, Prod.mk.injEq] at h1 <;> omega
      | letter H k =>
        have := (h.letter_mem H k ht).2
        simp only [separateStep, mem_cons, not_mem_nil, or_false] at ht'
        subst ht'
        simp only [hits_letter, Prod.mk.injEq] at h1 ⊢
        omega
    -- the case that `x` precedes `y` if both are segments of the same fan
    have main : ∀ F G i j, F < f → G < f → i < 2 → j < 2 → (F ≠ G ∨ i < j) →
        IsFiveFree ((separateFans W).flatMap (mark (F * 2 + i, 0) (G * 2 + j, 0))) := by
      intro F G i j hF hG hi hj hFG
      rw [separateFans, flatMap_assoc]
      by_cases h1 : F = G
      · subst h1
        obtain rfl : i = 0 := by omega
        obtain rfl : j = 1 := by omega
        obtain ⟨W₁, W₂, rfl, h3, h4, h5⟩ := h.exists_split hF
        have h6 := (pairwise_cons.1 (pairwise_append.1 h.pairwise).2.1).2
        have h7 := Refines.flatMap_eq_nil (l := 0) (l' := 0)
          (fun t ht => hg t (mem_append_left _ ht)) hi hj h3 h5
        obtain ⟨u, v, h8, h9, h10⟩ := Refines.exists_append (l := 0) (l' := 0)
          (fun t ht => hg t (mem_append_right _ (mem_cons_of_mem _ ht))) hi hj one_pos h4 h6
        have h11 : (separateStep (start F)).flatMap (mark (F * 2 + 0, 0) (F * 2 + 1, 0)) =
            [true] ++ ([false] ++ [true]) := by
          simp [separateStep, mark]
        rw [flatMap_append, flatMap_cons, h7, nil_append, h8, h11, append_assoc, append_assoc,
          ← append_assoc [true] u v]
        exact isFiveFree_append (a := true) (b := false) (c := true) (d := false) (by simp)
          (by simp) (by simpa using h9) h10
      · exact hg.isFiveFree_of_ne hi hj h1 (h.isFiveFree (F, i) (G, j) hF hG hi hj h1)
    rintro ⟨X, a⟩ ⟨Y, b⟩ hX hY ha hb hXY
    simp only at hX hY ha hb hXY
    obtain rfl : a = 0 := by omega
    obtain rfl : b = 0 := by omega
    obtain ⟨F, i, hF, hi, rfl⟩ := exists_eq_mul_add hX
    obtain ⟨G, j, hG, hj, rfl⟩ := exists_eq_mul_add hY
    by_cases h1 : F ≠ G ∨ i < j
    · exact main F G i j hF hG hi hj h1
    · exact isFiveFree_comm hXY.symm (main G F j i hG hF hj hi (by omega))

/-! ### Composition -/

private theorem read_shiftToken (M F : ℕ) (v : FanToken) :
    (shiftToken M F v).read = (F * M + v.read.1, v.read.2) := by cases v <;> rfl

private theorem mem_composeStep_start : t ∈ composeStep M m V (start F) ↔
    (∃ v ∈ V, shiftToken M F v = t) ∨ ∃ j < M, letter (F * M + j) m = t := by
  simp [composeStep]

private theorem hits_shiftToken (hi : i < M) (hv : v.read.1 < M) :
    Hits (F * M + i, l) (shiftToken M G v) ↔ F = G ∧ Hits (i, l) v := by
  cases v with
  | start k => exact mul_add_inj hi hv
  | letter k l' =>
    simp only [shiftToken, hits_letter, Prod.mk.injEq, mul_add_inj hi (show k < M from hv),
      and_assoc]

private theorem pairwise_composeStep (hm : 1 ≤ m) (hV : IsFanWord M m V) (t : FanToken) :
    (composeStep M m V t).Pairwise Precedes := by
  cases t with
  | letter F j => exact pairwise_singleton _ _
  | start F =>
    refine pairwise_append.2 ⟨pairwise_map.2 (hV.pairwise.imp fun {v v'} h => ?_),
      pairwise_map.2 (pairwise_of_forall_mem_list fun _ _ _ _ _ => le_rfl), ?_⟩
    · cases v <;> cases v' <;> simp only [shiftToken, precedes_start_start, precedes_start_letter,
        precedes_letter_start, precedes_letter_letter, ne_eq, Nat.add_left_cancel_iff,
        Nat.add_lt_add_iff_left] at h ⊢ <;> exact h
    · intro x hx y hy
      obtain ⟨v, hv, rfl⟩ := mem_map.1 hx
      obtain ⟨j, -, rfl⟩ := mem_map.1 hy
      have := (hV.read_lt hm hv).2
      cases v with
      | start i => trivial
      | letter i l => exact fun _ => this.le

/-- **Composition.** If the word `V` describes `M` fans of `m` segments and the word `W` describes
`f` fans of `M` segments, then the composition describes `f M` fans of `m + 1` segments. -/
theorem IsFanWord.compose (hM : 1 ≤ M) (hm : 1 ≤ m) (hV : IsFanWord M m V)
    (hW : IsFanWord f M W) : IsFanWord (f * M) (m + 1) (composeFans M m V W) where
  pairwise := by
    refine pairwise_flatMap.2 ⟨fun t _ => pairwise_composeStep hm hV t,
      hW.pairwise.imp_of_mem fun {t t'} ht ht' h1 x hx y hy => ?_⟩
    cases t with
    | start F =>
      cases t' with
      | start G =>
        have h2 : ∀ i j, i < M → F * M + i < G * M + j := fun i j hi =>
          mul_add_lt (precedes_start_start.1 h1) hi
        rcases mem_composeStep_start.1 hx with ⟨v, hv, rfl⟩ | ⟨i, hi, rfl⟩ <;>
          rcases mem_composeStep_start.1 hy with ⟨v', hv', rfl⟩ | ⟨j, hj, rfl⟩
        · have h3 := h2 _ v'.read.1 (hV.read_lt hm hv).1
          cases v <;> cases v' <;> simp only [shiftToken, read_start, read_letter,
            precedes_start_start, precedes_start_letter, precedes_letter_start,
            precedes_letter_letter] at h3 ⊢ <;> omega
        · have h3 := h2 _ j (hV.read_lt hm hv).1
          cases v <;> simp only [shiftToken, read_letter, precedes_start_letter,
            precedes_letter_letter] at h3 ⊢
          omega
        · have h3 := h2 _ v'.read.1 hi
          cases v' <;> simp only [shiftToken, read_start, read_letter, precedes_letter_start,
            precedes_letter_letter] at h3 ⊢ <;> omega
        · exact fun _ => le_rfl
      | letter G j =>
        obtain rfl := mem_singleton.1 hy
        rcases mem_composeStep_start.1 hx with ⟨v, hv, rfl⟩ | ⟨i, hi, rfl⟩
        · have := (hV.read_lt hm hv).2
          cases v with
          | start i => trivial
          | letter i l => exact fun _ => this.le
        · exact fun _ => le_rfl
    | letter F i =>
      obtain rfl := mem_singleton.1 hx
      have hi := (hW.letter_mem F i ht).2
      cases t' with
      | start G =>
        rcases mem_composeStep_start.1 hy with ⟨v, hv, rfl⟩ | ⟨j, hj, rfl⟩
        · have h2 := (hV.read_lt hm hv)
          cases v with
          | start j => exact fun h3 => h1 ((mul_add_inj hi h2.1).1 h3).1
          | letter j l => exact fun h3 => absurd ((mul_add_inj hi h2.1).1 h3).1 h1
        · exact fun _ => le_rfl
      | letter G j =>
        obtain rfl := mem_singleton.1 hy
        exact fun _ => le_rfl
  start_mem_iff X := by
    simp only [composeFans, mem_flatMap]
    constructor
    · rintro ⟨t, ht, h1⟩
      cases t with
      | start F =>
        have hF := (hW.start_mem_iff F).1 ht
        rcases mem_composeStep_start.1 h1 with ⟨v, hv, h2⟩ | ⟨j, hj, h2⟩
        · cases v with
          | letter i l => cases h2
          | start i =>
            obtain rfl := start.inj h2
            simpa using mul_add_lt (j := 0) hF ((hV.start_mem_iff i).1 hv)
        · cases h2
      | letter F j => exact absurd (mem_singleton.1 h1) (by simp)
    · intro hX
      obtain ⟨F, i, hF, hi, rfl⟩ := exists_eq_mul_add hX
      exact ⟨start F, (hW.start_mem_iff F).2 hF, mem_composeStep_start.2
        (Or.inl ⟨start i, (hV.start_mem_iff i).2 hi, rfl⟩)⟩
  letter_mem X l h1 := by
    simp only [composeFans, mem_flatMap] at h1
    obtain ⟨t, ht, h1⟩ := h1
    cases t with
    | start F =>
      have hF := (hW.start_mem_iff F).1 ht
      rcases mem_composeStep_start.1 h1 with ⟨v, hv, h2⟩ | ⟨j, hj, h2⟩
      · cases v with
        | start i => cases h2
        | letter i l' =>
          obtain ⟨rfl, rfl⟩ := letter.inj h2
          have h3 := hV.letter_mem i l' hv
          exact ⟨by simpa using mul_add_lt (j := 0) hF h3.1, by omega⟩
      · obtain ⟨rfl, rfl⟩ := letter.inj h2
        exact ⟨by simpa using mul_add_lt (j := 0) hF hj, by omega⟩
    | letter F j =>
      obtain ⟨rfl, rfl⟩ := letter.inj (mem_singleton.1 h1)
      have h2 := hW.letter_mem F j ht
      exact ⟨by simpa using mul_add_lt (j := 0) h2.1 h2.2, by omega⟩
  isChain := by
    have hV0 := hV.ne_nil hM
    -- the last letter of the word that replaces a token
    have hlast : ∀ t, ((composeStep M m V t).map read).getLast? =
        some (t.read.1 * M + t.read.2, m) := by
      intro t
      cases t with
      | letter F j => rfl
      | start F =>
        obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le' hM
        simp [composeStep, range_succ_eq_map]
    -- the first letter
    have hhead : ∀ t, ∀ y ∈ ((composeStep M m V t).map read).head?,
        y.2 < m ∨ y = (t.read.1 * M + t.read.2, m) ∧ ∃ F j, t = letter F j := by
      intro t y hy
      cases t with
      | letter F j => exact Or.inr ⟨by simpa [composeStep, eq_comm] using hy, F, j, rfl⟩
      | start F =>
        obtain ⟨v, V', rfl⟩ := exists_cons_of_ne_nil hV0
        simp only [composeStep, map_cons, cons_append, head?_cons, Option.mem_some_iff] at hy
        left
        rw [← hy, read_shiftToken]
        exact (hV.read_lt hm mem_cons_self).2
    rw [composeFans, map_flatMap]
    refine isChain_flatMap (fun t _ => ?_) (fun t _ h1 => ?_)
      (((isChain_map read).1 hW.isChain).imp_of_mem_imp fun t t' ht ht' h1 x hx y hy => ?_)
    · cases t with
      | letter F j => exact isChain_singleton _
      | start F =>
        rw [composeStep, map_append]
        refine isChain_append.2 ⟨?_, ?_, ?_⟩
        · rw [map_map, isChain_map]
          refine ((isChain_map read).1 hV.isChain).imp fun v v' h1 h2 => h1 ?_
          rw [Function.comp_apply, Function.comp_apply, read_shiftToken, read_shiftToken,
            Prod.mk.injEq, Nat.add_left_cancel_iff] at h2
          exact Prod.ext h2.1 h2.2
        · rw [map_map, isChain_map]
          exact (pairwise_reverse.2 (pairwise_lt_range.imp fun {i j} h => by
            simpa using (ne_of_lt h).symm)).isChain
        · intro x hx y hy hxy
          obtain ⟨t, ht, rfl⟩ := mem_map.1 (mem_of_mem_getLast? hx)
          obtain ⟨v, hv, rfl⟩ := mem_map.1 ht
          obtain ⟨t, ht, rfl⟩ := mem_map.1 (mem_of_mem_head? hy)
          obtain ⟨j, -, rfl⟩ := mem_map.1 ht
          have h2 := (hV.read_lt hm hv).2
          rw [read_shiftToken] at hxy
          exact h2.ne (congrArg Prod.snd hxy)
    · have h2 := hlast t
      rw [h1] at h2
      cases h2
    · rw [hlast, Option.mem_some_iff] at hx
      subst hx
      rintro rfl
      rcases hhead t' _ hy with h2 | ⟨h2, -⟩
      · exact h2.false
      · have h3 := (mul_add_inj (hW.read_lt hM ht).2 (hW.read_lt hM ht').2).1
          (congrArg Prod.fst h2)
        exact h1 (Prod.ext h3.1 h3.2)
  isFiveFree := by
    have hg : Refines M W (composeStep M m V) := by
      intro t ht t' ht' F i l hi h1
      cases t with
      | start H =>
        rcases mem_composeStep_start.1 ht' with ⟨v, hv, rfl⟩ | ⟨j, hj, rfl⟩
        · exact ((hits_shiftToken hi (hV.read_lt hm hv).1).1 h1).1
        · exact ((mul_add_inj hi hj).1 (congrArg Prod.fst (hits_letter.1 h1))).1
      | letter H k =>
        obtain rfl := mem_singleton.1 ht'
        obtain ⟨rfl, rfl⟩ := (mul_add_inj hi (hW.letter_mem H k ht).2).1
          (congrArg Prod.fst (hits_letter.1 h1))
        rfl
    -- segments of the copies occur only in the word that replaces the left end of a fan
    have hsmall : ∀ t ∈ W, ∀ t' ∈ composeStep M m V t, ∀ F i l, i < M → l < m →
        Hits (F * M + i, l) t' → t = start F := by
      intro t ht t' ht' F i l hi hl h1
      have h2 := hg t ht t' ht' F i l hi h1
      cases t with
      | start H =>
        obtain rfl : F = H := h2
        rfl
      | letter H k =>
        obtain rfl := mem_singleton.1 ht'
        exact absurd (congrArg Prod.snd (hits_letter.1 h1)) hl.ne
    have hrev : ∀ F i l y, l < m → ∀ a ∈ ((range M).reverse.map fun j =>
        letter (F * M + j) m).flatMap (mark (F * M + i, l) y), a = false := by
      intro F i l y hl a ha
      obtain ⟨t, ht, ha⟩ := mem_flatMap.1 ha
      obtain ⟨j, -, rfl⟩ := mem_map.1 ht
      rcases mem_mark.1 ha with ⟨-, ha⟩ | ⟨rfl, -⟩
      · exact absurd (congrArg Prod.snd (hits_letter.1 ha)) hl.ne
      · rfl
    have main : ∀ F G i j l l', F < f → G < f → i < M → j < M → l ≤ m → l' ≤ m →
        (F = G → i ≠ j) → (l < m ∨ l = m ∧ l' = m ∧ (F ≠ G ∨ i < j)) →
        IsFiveFree ((composeFans M m V W).flatMap (mark (F * M + i, l) (G * M + j, l'))) := by
      intro F G i j l l' hF hG hi hj hl hl' hFG hc
      rw [composeFans, flatMap_assoc]
      by_cases h1 : F ≠ G
      · exact hg.isFiveFree_of_ne hi hj h1 (hW.isFiveFree (F, i) (G, j) hF hG hi hj h1)
      obtain rfl : F = G := not_not.1 h1
      have hij := hFG rfl
      obtain ⟨W₁, W₂, rfl, h3, h4, h5⟩ := hW.exists_split hF
      have h7 := Refines.flatMap_eq_nil (l := l) (l' := l')
        (fun t ht => hg t (mem_append_left _ ht)) hi hj h3 h5
      rw [flatMap_append, flatMap_cons, h7, nil_append]
      rw [composeStep, flatMap_append, flatMap_map]
      -- the part of the copy of `V`
      have hcopy : ∀ L ⊆ V, L.flatMap (fun v => mark (F * M + i, l) (F * M + j, l')
          (shiftToken M F v)) = L.flatMap (mark (i, l) (j, l')) := by
        refine fun L hL => flatMap_congr fun v hv => ?_
        have h8 := (hV.read_lt hm (hL hv)).1
        simp only [mark, hits_shiftToken hi h8, hits_shiftToken hj h8, true_and]
      rw [hcopy V (fun _ h => h)]
      rcases Nat.lt_or_ge l m with hlm | hlm
      · have h8 : ∀ a ∈ W₂.flatMap (fun t => (composeStep M m V t).flatMap
            (mark (F * M + i, l) (F * M + j, l'))), a = false := by
          intro a ha
          obtain ⟨t, ht, ha⟩ := mem_flatMap.1 ha
          obtain ⟨t', ht', ha⟩ := mem_flatMap.1 ha
          rcases mem_mark.1 ha with ⟨-, ha⟩ | ⟨rfl, -⟩
          · exact absurd (hsmall t (mem_append_right _ (mem_cons_of_mem _ ht)) t' ht' F i l hi hlm
              ha ▸ ht) h4
          · rfl
        rcases Nat.lt_or_ge l' m with hlm' | hlm'
        · -- two segments of the copy
          have h9 : W₂.flatMap (fun t => (composeStep M m V t).flatMap
              (mark (F * M + i, l) (F * M + j, l'))) = [] := by
            refine eq_nil_iff_forall_not_mem.2 fun a ha => ?_
            obtain ⟨t, ht, ha⟩ := mem_flatMap.1 ha
            obtain ⟨t', ht', ha⟩ := mem_flatMap.1 ha
            have ht1 := mem_append_right W₁ (mem_cons_of_mem (start F) ht)
            rcases mem_mark.1 ha with ⟨-, ha⟩ | ⟨-, -, ha⟩
            · exact h4 (hsmall t ht1 t' ht' F i l hi hlm ha ▸ ht)
            · exact h4 (hsmall t ht1 t' ht' F j l' hj hlm' ha ▸ ht)
          have h10 : ((range M).reverse.map fun j => letter (F * M + j) m).flatMap
              (mark (F * M + i, l) (F * M + j, l')) = [] := by
            refine flatMap_eq_nil_iff.2 fun t ht => eq_nil_iff_forall_not_mem.2 fun a ha => ?_
            obtain ⟨k, -, rfl⟩ := mem_map.1 ht
            rcases mem_mark.1 ha with ⟨-, ha⟩ | ⟨-, -, ha⟩
            · exact hlm.ne (congrArg Prod.snd (hits_letter.1 ha))
            · exact hlm'.ne (congrArg Prod.snd (hits_letter.1 ha))
          rw [h9, h10, append_nil, append_nil]
          exact hV.isFiveFree (i, l) (j, l') hi hj hlm hlm' hij
        · -- a segment of the copy and a segment of the fan
          obtain ⟨V₁, V₂, rfl, h9, h10, h11⟩ := hV.exists_split hj
          have h12 : ∀ L, L ⊆ V₁ ++ start j :: V₂ → start j ∉ L →
              ∀ a ∈ L.flatMap (mark (i, l) (j, l')), a = true := by
            intro L hL hjL a ha
            obtain ⟨v, hv, ha⟩ := mem_flatMap.1 ha
            rcases mem_mark.1 ha with ⟨rfl, -⟩ | ⟨-, -, ha⟩
            · rfl
            · cases v with
              | start k =>
                obtain rfl : j = k := ha
                exact absurd hv hjL
              | letter k k' =>
                have h13 := (hV.letter_mem k k' (hL hv)).2
                have h14 := congrArg Prod.snd (hits_letter.1 ha)
                simp only at h14
                omega
          have h13 : mark (i, l) (j, l') (start j) = [false] := by simp [mark, hij]
          rw [flatMap_append, flatMap_cons, h13, append_assoc, append_assoc, append_assoc]
          refine isFiveFree_append (h12 V₁ (subset_append_left _ _) h9) (b := false) (by simp)
            (h12 V₂ (fun _ h => mem_append_right _ (mem_cons_of_mem _ h)) h10) (d := false) ?_
          intro a ha
          rcases mem_append.1 ha with ha | ha
          · exact hrev F i l _ hlm a ha
          · exact h8 a ha
      · -- two segments of the fan
        obtain ⟨rfl, rfl, h8⟩ := hc.resolve_left (by omega)
        have h9 : i < j := h8.resolve_left (fun h => h rfl)
        obtain ⟨u, v, h10, h11, h12⟩ := Refines.exists_append (l := l') (l' := l')
          (fun t ht => hg t (mem_append_right _ (mem_cons_of_mem _ ht))) hi hj h9 h4
          (pairwise_cons.1 (pairwise_append.1 hW.pairwise).2.1).2
        have h13 : ∀ v ∈ V, ∀ k, Hits (k, l') v → v = start k := by
          intro v hv k h
          cases v with
          | start k' =>
            obtain rfl : k = k' := h
            rfl
          | letter k' k₂ =>
            exact absurd (congrArg Prod.snd (hits_letter.1 h)) (hV.letter_mem k' k₂ hv).2.ne'
        obtain ⟨u₁, v₁, h14, h15, h16⟩ := exists_append_of_pairwise false
          (w := V.flatMap (mark (i, l') (j, l'))) (pairwise_flatMap.2
            ⟨fun v _ => by unfold mark; split_ifs <;> simp, hV.pairwise.imp_of_mem
              fun {v v'} hv hv' h a ha b hb hab => by
                subst hab
                rcases mem_mark.1 hb with ⟨-, hb⟩ | ⟨rfl, -⟩
                · have ha := (mem_mark.1 ha).resolve_left (by simp)
                  rw [h13 v hv j ha.2.2, h13 v' hv' i hb, precedes_start_start] at h
                  omega
                · rfl⟩)
        obtain ⟨u₂, v₂, h17, h18, h19⟩ := exists_append_of_pairwise true
          (w := ((range M).reverse.map fun j => letter (F * M + j) l').flatMap
            (mark (F * M + i, l') (F * M + j, l'))) (pairwise_flatMap.2
            ⟨fun v _ => by unfold mark; split_ifs <;> simp, pairwise_map.2
              ((pairwise_reverse.2 pairwise_lt_range).imp
                fun {k k'} h a ha b hb hab => by
                  subst hab
                  rcases mem_mark.1 hb with ⟨rfl, -⟩ | ⟨-, -, hb⟩
                  · rfl
                  · have ha := (mem_mark.1 ha).resolve_right (by simp)
                    have h1 := congrArg Prod.fst (hits_letter.1 ha.2)
                    have h2 := congrArg Prod.fst (hits_letter.1 hb)
                    simp only at h1 h2
                    omega)⟩)
        rw [h10, h14, h17]
        have h20 : u₁ ++ v₁ ++ (u₂ ++ v₂) ++ (u ++ v) = u₁ ++ ((v₁ ++ u₂) ++ ((v₂ ++ u) ++ v)) := by
          simp only [append_assoc]
        rw [h20]
        refine isFiveFree_append (a := true) (b := false) (c := true) (d := false)
          (by simpa using h15) ?_ ?_ h12
        · intro a ha
          rcases mem_append.1 ha with ha | ha
          exacts [h16 a ha, by simpa using h18 a ha]
        · intro a ha
          rcases mem_append.1 ha with ha | ha
          exacts [h19 a ha, h11 a ha]
    rintro ⟨X, l⟩ ⟨Y, l'⟩ hX hY hl hl' hXY
    simp only at hX hY hl hl' hXY
    obtain ⟨F, i, hF, hi, rfl⟩ := exists_eq_mul_add hX
    obtain ⟨G, j, hG, hj, rfl⟩ := exists_eq_mul_add hY
    have hFG : F = G → i ≠ j := by
      rintro rfl rfl
      exact hXY rfl
    by_cases h1 : l < m ∨ l = m ∧ l' = m ∧ (F ≠ G ∨ i < j)
    · exact main F G i j l l' hF hG hi hj (by omega) (by omega) hFG h1
    · exact isFiveFree_comm (Ne.symm hXY) (main G F j i l' l hG hF hj hi (by omega) (by omega)
        (fun h => (hFG h.symm).symm) (by
          by_cases h2 : F = G
          · have := hFG h2
            omega
          · omega))

end TopComb.DavenportSchinzel

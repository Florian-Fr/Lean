module

public import ColorfulWords.Defs

@[expose] public section

/-!
# Alternating words (arXiv:2205.04776)

A `d`-colorful word on two letters `x ≠ y` is an alternating word `x y x y ⋯` of length `d + 2`
(`isColorfulWord_pair_iff`; Remark 6 of F. Frick, R. A. Jeffs, *Colorful Words and $d$-Tverberg
Complexes*). The longest alternating subword of `W` starting with `x` is found greedily
(`altCount`, `alt_sublist_iff`).
-/

open scoped List

namespace ColorfulWords

variable {α : Type*}

/-- The alternating word `x y x y ⋯` of length `L`. -/
def alt (x y : α) : ℕ → List α
  | 0 => []
  | L + 1 => x :: alt y x L

@[simp] theorem alt_zero (x y : α) : alt x y 0 = [] := rfl

@[simp] theorem alt_succ (x y : α) (L : ℕ) : alt x y (L + 1) = x :: alt y x L := rfl

@[simp] theorem length_alt (x y : α) (L : ℕ) : (alt x y L).length = L := by
  induction L generalizing x y with
  | zero => rfl
  | succ L ih => simp [ih]

theorem map_alt {β : Type*} (f : α → β) (x y : α) (L : ℕ) :
    (alt x y L).map f = alt (f x) (f y) L := by
  induction L generalizing x y with
  | zero => rfl
  | succ L ih => simp [ih]

theorem alt_succ_right (x y : α) (L : ℕ) :
    alt x y (L + 1) = alt x y L ++ [if L % 2 = 0 then x else y] := by
  induction L generalizing x y with
  | zero => simp
  | succ L ih =>
    rw [alt_succ, ih, alt_succ, List.cons_append]
    congr 2
    rcases Nat.mod_two_eq_zero_or_one L with h | h
    · rw [ite_eq_left h, ite_eq_right (by omega)]
    · rw [ite_eq_right (by omega), ite_eq_left (by omega)]

theorem drop_alt (x y : α) (L k : ℕ) :
    (alt x y (L + k)).drop k = if k % 2 = 0 then alt x y L else alt y x L := by
  induction k generalizing x y with
  | zero => simp
  | succ k ih =>
    rw [show L + (k + 1) = L + k + 1 by ring, alt_succ, List.drop_succ_cons, ih]
    rcases Nat.mod_two_eq_zero_or_one k with h | h
    · rw [ite_eq_left h, ite_eq_right (by omega)]
    · rw [ite_eq_right (by omega), ite_eq_left (by omega)]

theorem isChain_alt {x y : α} (hxy : x ≠ y) (L : ℕ) : (alt x y L).IsChain (· ≠ ·) := by
  induction L generalizing x y with
  | zero => exact List.IsChain.nil
  | succ L ih =>
    rcases L with _ | L
    · exact List.IsChain.singleton _
    · rw [alt_succ, alt_succ]
      exact List.IsChain.cons_cons hxy (by simpa using ih hxy.symm)

theorem mem_alt {x y z : α} {L : ℕ} (h : z ∈ alt x y L) : z = x ∨ z = y := by
  induction L generalizing x y with
  | zero => simp at h
  | succ L ih =>
    rcases List.mem_cons.1 h with h | h
    · exact Or.inl h
    · exact (ih h).symm

variable [DecidableEq α]

theorem count_alt_le {x y : α} (hxy : x ≠ y) (z : α) (L : ℕ) :
    (alt x y L).count z ≤ (L + 1) / 2 := by
  induction L using Nat.strong_induction_on generalizing x y with
  | _ L ih =>
    rcases L with _ | _ | L
    · simp
    · simp only [alt_succ, alt_zero, List.count_singleton]
      split <;> omega
    · have h := ih L (by omega) (x := x) (y := y) hxy
      have e : (alt x y (L + 1 + 1)).count z = (alt x y L).count z +
          (if y = z then 1 else 0) + (if x = z then 1 else 0) := by
        simp only [alt_succ, List.count_cons, beq_iff_eq]
      rw [e]
      by_cases hx : x = z
      · have hy : ¬ y = z := fun h => hxy (hx.trans h.symm)
        rw [ite_eq_left hx, ite_eq_right hy]
        omega
      · rw [ite_eq_right hx]
        split <;> omega

/-- The length of a longest alternating subword `x y x ⋯` of a word, computed greedily. -/
def altCount (x y : α) : List α → ℕ
  | [] => 0
  | z :: l => if z = x then altCount y x l + 1 else altCount x y l

theorem altCount_le_succ (x y : α) (l : List α) : altCount x y l ≤ altCount y x l + 1 := by
  induction l generalizing x y with
  | nil => simp [altCount]
  | cons z l ih =>
    simp only [altCount]
    by_cases hx : z = x
    · rw [ite_eq_left hx]
      by_cases hy : z = y
      · rw [ite_eq_left hy]; have := ih y x; omega
      · rw [ite_eq_right hy]
    · rw [ite_eq_right hx]
      by_cases hy : z = y
      · rw [ite_eq_left hy]; have := ih x y; omega
      · rw [ite_eq_right hy]; exact ih x y

theorem altCount_le_cons (x y z : α) (l : List α) : altCount x y l ≤ altCount x y (z :: l) := by
  simp only [altCount]
  split
  · exact altCount_le_succ x y l
  · exact le_rfl

/-- **Greedy alternation**: `x y x ⋯` of length `L` is a subword of `l` if and only if
`L ≤ altCount x y l`. -/
theorem alt_sublist_iff {x y : α} (hxy : x ≠ y) (L : ℕ) (l : List α) :
    alt x y L <+ l ↔ L ≤ altCount x y l := by
  induction l generalizing x y L with
  | nil =>
    simp only [List.sublist_nil, altCount, Nat.le_zero]
    constructor
    · intro h; simpa using congrArg List.length h
    · rintro rfl; rfl
  | cons z l ih =>
    rcases L with _ | L
    · simp
    rw [alt_succ]
    constructor
    · intro h
      rcases List.sublist_cons_iff.1 h with h | ⟨r, hr, h⟩
      · have := (ih hxy (L + 1) ).1 (by rwa [alt_succ])
        exact this.trans (altCount_le_cons x y z l)
      · simp only [List.cons.injEq] at hr
        obtain ⟨rfl, rfl⟩ := hr
        simp only [altCount, ite_true]
        have := (ih hxy.symm L).1 h
        omega
    · intro h
      simp only [altCount] at h
      by_cases hz : z = x
      · rw [ite_eq_left hz] at h
        subst hz
        exact ((ih hxy.symm L).2 (by omega)).cons_cons z
      · rw [ite_eq_right hz] at h
        have := (ih hxy (L + 1)).2 h
        rw [alt_succ] at this
        exact this.cons z

omit [DecidableEq α] in
/-- A word of `≠`-chained letters from `{x, y}` is alternating. -/
theorem eq_alt_of_isChain {x y : α} (hxy : x ≠ y) :
    ∀ l : List α, l.IsChain (· ≠ ·) → (∀ z ∈ l, z = x ∨ z = y) →
      l = alt x y l.length ∨ l = alt y x l.length := by
  intro l
  induction l with
  | nil => simp
  | cons u l ih =>
    intro hch hl
    rcases l with _ | ⟨v, l⟩
    · rcases hl u (by simp) with rfl | rfl <;> simp
    · have hch' := List.isChain_cons_cons.1 hch
      rcases ih hch'.2 (fun z hz => hl z (List.mem_cons_of_mem _ hz)) with h | h
      · have hv : v = x := by
          have h' := h; rw [List.length_cons, alt_succ] at h'; exact (List.cons.inj h').1
        have hu : u = y := by
          rcases hl u (by simp) with hu | hu
          · exact absurd (hu.trans hv.symm) hch'.1
          · exact hu
        right
        rw [List.length_cons, alt_succ, hu, ← h]
      · have hv : v = y := by
          have h' := h; rw [List.length_cons, alt_succ] at h'; exact (List.cons.inj h').1
        have hu : u = x := by
          rcases hl u (by simp) with hu | hu
          · exact hu
          · exact absurd (hu.trans hv.symm) hch'.1
        left
        rw [List.length_cons, alt_succ, hu, ← h]

theorem toFinset_alt_two {x y : α} : (alt x y 2).toFinset = {x, y} := by
  ext z; simp [alt]

/-- **Remark 6 of arXiv:2205.04776**: a `d`-colorful word on two letters `x ≠ y` is an
alternating word `x y x ⋯` or `y x y ⋯` of length `d + 2`. -/
theorem isColorfulWord_pair_iff {x y : α} (hxy : x ≠ y) (d : ℕ) (V : List α) :
    IsColorfulWord d {x, y} V ↔ V = alt x y (d + 2) ∨ V = alt y x (d + 2) := by
  have hcard : ({x, y} : Finset α).card = 2 := Finset.card_pair hxy
  unfold IsColorfulWord
  rw [hcard]
  simp only [Finset.insert_nonempty, true_and, Nat.add_one_sub_one, Nat.one_mul, block]
  constructor
  · rintro ⟨hlen, hb⟩
    have hlen' : V.length = d + 2 := by omega
    rw [← hlen']
    refine eq_alt_of_isChain hxy V ?_ fun z hz => ?_
    · rw [List.isChain_iff_getElem]
      intro i hi heq
      have hb' := hb i (by omega)
      rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega)] at hb'
      simp only [List.take_succ_cons, List.take_zero, heq] at hb'
      have := congrArg Finset.card hb'
      rw [hcard] at this
      simp at this
    · have hc : IsColorfulWord d {x, y} V := ⟨by simp, by rw [hcard]; omega, by
        intro k hk; rw [hcard]; simpa [block] using hb k hk⟩
      simpa using hc.mem hz
  · have key : ∀ u v : α, u ≠ v → {u, v} = ({x, y} : Finset α) →
        (alt u v (d + 2)).length = d + 1 + 1 ∧
          ∀ k ≤ d, (List.take 2 (List.drop k (alt u v (d + 2)))).toFinset = {x, y} := by
      intro u v huv hset
      refine ⟨by simp, fun k hk => ?_⟩
      rw [show d + 2 = (d + 2 - k) + k by omega, drop_alt]
      obtain ⟨j, hj⟩ : ∃ j, d + 2 - k = j + 2 := ⟨d - k, by omega⟩
      rw [hj]
      split <;> simp [alt, ← hset, Finset.pair_comm]
    rintro (rfl | rfl)
    · exact key x y hxy rfl
    · exact key y x hxy.symm (Finset.pair_comm y x)

/-- Two letters `x ≠ y` span a `d`-colorful subword of `W` if and only if `W` contains an
alternating subword of length `d + 2` on them. -/
theorem hasColorful_pair_iff {x y : α} (hxy : x ≠ y) (d : ℕ) (W : List α) :
    HasColorful d {x, y} W ↔ d + 2 ≤ altCount x y W ∨ d + 2 ≤ altCount y x W := by
  rw [← alt_sublist_iff hxy, ← alt_sublist_iff hxy.symm]
  constructor
  · rintro ⟨V, hV, hc⟩
    rcases (isColorfulWord_pair_iff hxy d V).1 hc with rfl | rfl
    · exact Or.inl hV
    · exact Or.inr hV
  · rintro (h | h)
    · exact ⟨_, h, (isColorfulWord_pair_iff hxy d _).2 (Or.inl rfl)⟩
    · exact ⟨_, h, (isColorfulWord_pair_iff hxy d _).2 (Or.inr rfl)⟩

theorem hasColorful_pair_iff_alt {x y : α} (hxy : x ≠ y) (d : ℕ) (W : List α) :
    HasColorful d {x, y} W ↔ alt x y (d + 2) <+ W ∨ alt y x (d + 2) <+ W := by
  rw [hasColorful_pair_iff hxy, alt_sublist_iff hxy, alt_sublist_iff hxy.symm]

end ColorfulWords

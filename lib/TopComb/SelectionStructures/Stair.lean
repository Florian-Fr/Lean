module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Int.Notation

/-!
# Stairs in chessboards

Let `a`, `b`, `d` be natural numbers with `d + 1 ≤ min {a, b, ⌊(a + b + 1) / 3⌋}` and
`a, b ≤ 2 d + 1`. The `(a, b, d + 1)`-stair is the set of the squares `(i, j)` of the `a × b` board
with `b - (2 d + 1) ≤ j - i ≤ (2 d + 1) - a`.

* `stair a b d`: the stair, as a set of squares in `Fin a × Fin b`.
* `ContainsStair D e T`: the board `T` contains a copy of the squares of an `(a, b, D + 1)`-stair
  that are not in `e` rows and `e` columns.
* `ContainsStair.filter`: after the removal of a row and a column, `e` increases by one.
* `ContainsStair.corner_or`: **the combinatorial part of the induction for the connectivity.** If
  `T` contains a stair without `e` rows and `e` columns, then either `T` contains a stair for
  `D - 1` without `e - 1` rows and `e - 1` columns, or the first square of the stair is not in these
  rows and columns, possibly after a rotation of the board.
* `StairIndex.corner`: the squares of the stair that are not in the first row, the first column and
  one more column contain a stair for `D - 1`.

Stairs are due to G. M. Ziegler, *Shellability of chessboard complexes*, Israel J. Math. 87 (1994),
97–110. The definition is Definition 3 of P. Soberón, *KKM theorems and discrete geometry beyond
matroids*, arXiv:2606.16832. Here the inequality is used with `a` and `b` exchanged compared to the
text, in accordance with the figure in that paper; see
`TopComb.SelectionStructures.not_isSelectionStructure_of_mem` for the case `a = 2`, `b = 3`,
`d = 1`.
-/

@[expose] public section

open Finset

namespace TopComb.SelectionStructures

/-- The `(a, b, d + 1)`-stair (Definition 3 of arXiv:2606.16832): the squares `(i, j)` of the
`a × b` board with `b - (2 d + 1) ≤ j - i ≤ (2 d + 1) - a`. The inequality is used with `a` and `b`
exchanged compared to the text. For example, the `(2, 3, 2)`-stair consists of the four squares
`(0, 0)`, `(0, 1)`, `(1, 1)`, `(1, 2)`. -/
def stair (a b d : ℕ) : Finset (Fin a × Fin b) :=
  univ.filter fun v => (b : ℤ) - (2 * d + 1) ≤ (v.2 : ℤ) - (v.1 : ℤ) ∧
    (v.2 : ℤ) - (v.1 : ℤ) ≤ (2 * d + 1) - (a : ℤ)

theorem mem_stair {a b d : ℕ} {v : Fin a × Fin b} : v ∈ stair a b d ↔
    (b : ℤ) - (2 * d + 1) ≤ (v.2 : ℤ) - (v.1 : ℤ) ∧
      (v.2 : ℤ) - (v.1 : ℤ) ≤ (2 * d + 1) - (a : ℤ) := by
  simp [stair]

example : stair 2 3 1 = {(0, 0), (0, 1), (1, 1), (1, 2)} := by decide +kernel

/-! ### Stairs with natural numbers as coordinates -/

/-- The numbers `α = 2 D + 1 - a` and `β = 2 D + 1 - b` of a stair. The condition `α + β ≤ D` says
that `a + b ≥ 3 D + 2`. -/
structure StairIndex (D a b α β : ℕ) : Prop where
  row : a + α = 2 * D + 1
  col : b + β = 2 * D + 1
  le : α + β ≤ D

/-- The square `(i, j)` belongs to the stair with the numbers `α = 2 D + 1 - a` and
`β = 2 D + 1 - b`. -/
def InStair (a b α β i j : ℕ) : Prop := i < a ∧ j < b ∧ i ≤ j + β ∧ j ≤ i + α

theorem StairIndex.symm {D a b α β : ℕ} (h : StairIndex D a b α β) : StairIndex D b a β α :=
  ⟨h.col, h.row, by have := h.le; omega⟩

theorem InStair.symm {a b α β i j : ℕ} (h : InStair a b α β i j) : InStair b a β α j i :=
  ⟨h.2.1, h.1, h.2.2.2, h.2.2.1⟩

/-- The stair with the numbers `a`, `b`, `α`, `β` contains a copy of a stair for `D` that avoids the
rows in `I` and the columns in `J`. -/
def Reduces (D a b α β : ℕ) (I J : Finset ℕ) : Prop :=
  ∃ (a' b' α' β' : ℕ) (ρ σ : ℕ → ℕ), StairIndex D a' b' α' β' ∧ Set.InjOn ρ (Set.Iio a') ∧
    Set.InjOn σ (Set.Iio b') ∧ (∀ p < a', ρ p < a ∧ ρ p ∉ I) ∧ (∀ q < b', σ q < b ∧ σ q ∉ J) ∧
    ∀ p q, InStair a' b' α' β' p q → InStair a b α β (ρ p) (σ q)

theorem Reduces.symm {D a b α β : ℕ} {I J : Finset ℕ} (h : Reduces D a b α β I J) :
    Reduces D b a β α J I := by
  obtain ⟨a', b', α', β', ρ, σ, h, h₁, h₂, h₃, h₄, h₅⟩ := h
  exact ⟨b', a', β', α', σ, ρ, h.symm, h₂, h₁, h₄, h₃, fun p q hpq => (h₅ q p hpq.symm).symm⟩

/-- The injective map of the natural numbers that omits `i`. -/
def skip (i p : ℕ) : ℕ := if p < i then p else p + 1

theorem skip_injective (i : ℕ) : Function.Injective (skip i) := by
  intro p q h
  unfold skip at h
  split_ifs at h <;> omega

theorem skip_spec (i p : ℕ) : p < i ∧ skip i p = p ∨ i ≤ p ∧ skip i p = p + 1 := by
  unfold skip
  split_ifs <;> omega

variable {D a b α β i j : ℕ}

/-- The squares outside the first row, the first column and a further column `j`, if the first row
has more than one square. -/
theorem StairIndex.corner (h : StairIndex (D + 1) a b α β) (hα : 0 < α) (j : ℕ) :
    Reduces D a b α β {0} {0, j} := by
  obtain ⟨h₁, h₂, h₃⟩ := h
  refine ⟨a - 1, b - 2, α - 1, β, fun p => p + 1, fun q => skip j (q + 1),
    ⟨by omega, by omega, by omega⟩, fun p _ q _ h => Nat.succ_injective h,
    fun p _ q _ h => Nat.succ_injective (skip_injective j h),
    fun p hp => ⟨by dsimp only; omega, by simp⟩, fun q hq => ?_, ?_⟩
  · have := skip_spec j (q + 1)
    simp only [mem_insert, mem_singleton]
    omega
  · rintro p q ⟨h₄, h₅, h₆, h₇⟩
    have := skip_spec j (q + 1)
    refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp only <;> omega

/-- The squares outside the row `i` and the column `j`, if `α` and `β` are positive. -/
private theorem reduces_of_pos (h : StairIndex (D + 1) a b α β) (hα : 0 < α) (hβ : 0 < β)
    (hi : i < a) (hj : j < b) : Reduces D a b α β {i} {j} := by
  obtain ⟨h₁, h₂, h₃⟩ := h
  refine ⟨a - 1, b - 1, α - 1, β - 1, skip i, skip j, ⟨by omega, by omega, by omega⟩,
    (skip_injective i).injOn, (skip_injective j).injOn, fun p hp => ?_, fun q hq => ?_, ?_⟩
  · have := skip_spec i p
    rw [mem_singleton]
    omega
  · have := skip_spec j q
    rw [mem_singleton]
    omega
  · rintro p q ⟨h₄, h₅, h₆, h₇⟩
    have := skip_spec i p
    have := skip_spec j q
    refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

/-- The squares outside the row `i` and the column `j`, if `α = 0`. One more row is removed. -/
private theorem reduces_of_eq_zero (h : StairIndex (D + 1) a b 0 β) (hi : i < a) (hj : j < b)
    (hβ : 0 < β) (hij : i ≤ j ∨ j + β ≤ i) : Reduces D a b 0 β {i} {j} := by
  obtain ⟨h₁, h₂, h₃⟩ := h
  obtain ⟨i₁, i₂, hi₁₂, hi₂, hii, hi₁j, hji₂⟩ : ∃ i₁ i₂, i₁ < i₂ ∧ i₂ < a ∧ (i = i₁ ∨ i = i₂) ∧
      i₁ ≤ j ∧ j + β ≤ i₂ := by
    rcases hij with hij | hij
    · exact ⟨i, a - 1, by omega, by omega, by omega, by omega, by omega⟩
    · exact ⟨0, i, by omega, by omega, by omega, by omega, by omega⟩
  have key : ∀ p, p < i₁ ∧ skip i₂ (skip i₁ p) = p ∨
      i₁ ≤ p ∧ p + 1 < i₂ ∧ skip i₂ (skip i₁ p) = p + 1 ∨
      i₂ ≤ p + 1 ∧ skip i₂ (skip i₁ p) = p + 2 := fun p => by
    have := skip_spec i₁ p
    have := skip_spec i₂ (skip i₁ p)
    omega
  refine ⟨a - 2, b - 1, 0, β - 1, fun p => skip i₂ (skip i₁ p), skip j,
    ⟨by omega, by omega, by omega⟩, ((skip_injective i₂).comp (skip_injective i₁)).injOn,
    (skip_injective j).injOn, fun p hp => ?_, fun q hq => ?_, ?_⟩
  · have := key p
    rw [mem_singleton]
    dsimp only
    omega
  · have := skip_spec j q
    rw [mem_singleton]
    omega
  · rintro p q ⟨h₄, h₅, h₆, h₇⟩
    have := key p
    have := skip_spec j q
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (try dsimp only) <;> omega

/-- The squares outside the row `i` and the column `j` of a diagonal. -/
private theorem reduces_diagonal (h : StairIndex (D + 1) a b 0 0) (hi : i < a) (hj : j < b) :
    Reduces D a b 0 0 {i} {j} := by
  obtain ⟨h₁, h₂, h₃⟩ := h
  obtain ⟨i₁, i₂, hi₁₂, hi₂, hi', hj'⟩ : ∃ i₁ i₂, i₁ < i₂ ∧ i₂ < a ∧ (i = i₁ ∨ i = i₂) ∧
      (j = i₁ ∨ j = i₂) := by
    rcases lt_trichotomy i j with h | h | h
    · exact ⟨i, j, by omega, by omega, by omega, by omega⟩
    · rcases Nat.eq_zero_or_pos i with h₀ | h₀
      · exact ⟨0, 1, by omega, by omega, by omega, by omega⟩
      · exact ⟨0, i, by omega, by omega, by omega, by omega⟩
    · exact ⟨j, i, by omega, by omega, by omega, by omega⟩
  have key : ∀ p, skip i₂ (skip i₁ p) ≤ p + 2 ∧ skip i₂ (skip i₁ p) ≠ i₁ ∧
      skip i₂ (skip i₁ p) ≠ i₂ := fun p => by
    have := skip_spec i₁ p
    have := skip_spec i₂ (skip i₁ p)
    omega
  have hinj := (skip_injective i₂).comp (skip_injective i₁)
  refine ⟨a - 2, b - 2, 0, 0, fun p => skip i₂ (skip i₁ p), fun p => skip i₂ (skip i₁ p),
    ⟨by omega, by omega, by omega⟩, hinj.injOn, hinj.injOn, fun p hp => ?_, fun q hq => ?_, ?_⟩
  · have := key p
    rw [mem_singleton]
    dsimp only
    omega
  · have := key q
    rw [mem_singleton]
    dsimp only
    omega
  · rintro p q ⟨h₄, h₅, h₆, h₇⟩
    obtain rfl : p = q := by omega
    have := key p
    refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp only <;> omega

/-- **Removing a row and a column.** The squares of the stair outside the row `i` and the column `j`
contain a stair for `D`, except possibly if one of the numbers `α`, `β` is zero, the other one is
positive, and `(i, j)` is an inner square of the stair. -/
theorem StairIndex.reduces (h : StairIndex (D + 1) a b α β) (hi : i < a) (hj : j < b)
    (h₁ : α = 0 → 0 < β → i ≤ j ∨ j + β ≤ i) (h₂ : β = 0 → 0 < α → j ≤ i ∨ i + α ≤ j) :
    Reduces D a b α β {i} {j} := by
  rcases Nat.eq_zero_or_pos α with rfl | hα <;> rcases Nat.eq_zero_or_pos β with rfl | hβ
  · exact reduces_diagonal h hi hj
  · exact reduces_of_eq_zero h hi hj hβ (h₁ rfl hβ)
  · exact (reduces_of_eq_zero h.symm hj hi hα (h₂ rfl hα)).symm
  · exact reduces_of_pos h hα hβ hi hj

/-! ### Boards that contain a stair -/

variable {A B : Type*} [DecidableEq A] [DecidableEq B]

/-- The rows `f i` for `i < a` and the columns `g j` for `j < b` define a copy of a stair in the
board `T`, except for the squares in the rows `R` and in the columns `C`, where `R` and `C` have at
most `e` elements. -/
structure IsStairIn (D e a b α β : ℕ) (f : ℕ → A) (g : ℕ → B) (R : Finset A) (C : Finset B)
    (T : Finset (A × B)) : Prop where
  index : StairIndex D a b α β
  injOn_row : Set.InjOn f (Set.Iio a)
  injOn_col : Set.InjOn g (Set.Iio b)
  mem : ∀ i j, InStair a b α β i j → f i ∉ R → g j ∉ C → (f i, g j) ∈ T
  card_row : #R ≤ e
  card_col : #C ≤ e

/-- The board `T` contains a copy of an `(a, b, D + 1)`-stair, except for the squares in at most `e`
rows and at most `e` columns. -/
def ContainsStair (D e : ℕ) (T : Finset (A × B)) : Prop :=
  ∃ (a b α β : ℕ) (f : ℕ → A) (g : ℕ → B) (R : Finset A) (C : Finset B),
    IsStairIn D e a b α β f g R C T

variable {e : ℕ} {f : ℕ → A} {g : ℕ → B} {R : Finset A} {C : Finset B} {T T' : Finset (A × B)}

omit [DecidableEq A] [DecidableEq B] in
theorem ContainsStair.mono (h : ContainsStair D e T) (hT : T ⊆ T') : ContainsStair D e T' := by
  obtain ⟨a, b, α, β, f, g, R, C, h⟩ := h
  exact ⟨a, b, α, β, f, g, R, C, h.index, h.injOn_row, h.injOn_col,
    fun i j hij hi hj => hT (h.mem i j hij hi hj), h.card_row, h.card_col⟩

/-- After the removal of `n` rows and `n` columns the number `e` increases by at most `n`. -/
theorem ContainsStair.filter (h : ContainsStair D e T) (R' : Finset A) (C' : Finset B) {n : ℕ}
    (hR : #R' ≤ n) (hC : #C' ≤ n) :
    ContainsStair D (e + n) (T.filter fun v => v.1 ∉ R' ∧ v.2 ∉ C') := by
  obtain ⟨a, b, α, β, f, g, R, C, h⟩ := h
  refine ⟨a, b, α, β, f, g, R ∪ R', C ∪ C', h.index, h.injOn_row, h.injOn_col,
    fun i j hij hi hj => ?_, (card_union_le _ _).trans (Nat.add_le_add h.card_row hR),
    (card_union_le _ _).trans (Nat.add_le_add h.card_col hC)⟩
  rw [mem_union, not_or] at hi hj
  exact mem_filter.2 ⟨h.mem i j hij hi.1 hj.1, hi.2, hj.2⟩

/-- A copy of a stair for `D` that avoids the rows `f i`, `i ∈ I`, and the columns `g j`, `j ∈ J`.
-/
theorem IsStairIn.containsStair_filter {I J : Finset ℕ} (h : IsStairIn D e a b α β f g R C T)
    {D' : ℕ} (hr : Reduces D' a b α β I J) :
    ContainsStair D' e (T.filter fun v => (∀ i < a, i ∈ I → v.1 ≠ f i) ∧
      ∀ j < b, j ∈ J → v.2 ≠ g j) := by
  obtain ⟨a', b', α', β', ρ, σ, h', h₁, h₂, h₃, h₄, h₅⟩ := hr
  refine ⟨a', b', α', β', f ∘ ρ, g ∘ σ, R, C, h',
    h.injOn_row.comp h₁ fun p hp => (h₃ p hp).1, h.injOn_col.comp h₂ fun q hq => (h₄ q hq).1,
    fun p q hpq hp hq => mem_filter.2 ⟨h.mem _ _ (h₅ p q hpq) hp hq, fun i hi hiI he => ?_,
      fun j hj hjJ he => ?_⟩, h.card_row, h.card_col⟩
  · exact (h₃ p hpq.1).2 (h.injOn_row (h₃ p hpq.1).1 hi he ▸ hiI)
  · exact (h₄ q hpq.2.1).2 (h.injOn_col (h₄ q hpq.2.1).1 hj he ▸ hjJ)

omit [DecidableEq A] [DecidableEq B] in
/-- Rotation of the board. -/
theorem IsStairIn.reflect (h : IsStairIn D e a b α β f g R C T) :
    IsStairIn D e a b α β (fun i => f (a - 1 - i)) (fun j => g (b - 1 - j)) R C T := by
  have hi := h.index
  obtain ⟨h₁, h₂, h₃⟩ := h.index
  refine ⟨hi, fun p hp q hq hpq => ?_, fun p hp q hq hpq => ?_, fun i j hij => ?_, h.card_row,
    h.card_col⟩
  · rw [Set.mem_Iio] at hp hq
    have := h.injOn_row (show a - 1 - p < a by omega) (show a - 1 - q < a by omega) hpq
    omega
  · rw [Set.mem_Iio] at hp hq
    have := h.injOn_col (show b - 1 - p < b by omega) (show b - 1 - q < b by omega) hpq
    omega
  · obtain ⟨h₄, h₅, h₆, h₇⟩ := hij
    exact h.mem _ _ ⟨by omega, by omega, by omega, by omega⟩

/-- Let `R` have at most `e + 1` elements. There is an `i < n` such that at most `e` elements of `R`
have the form `f p` with `p < n` and are different from `f i`. -/
private theorem exists_card_erase_le {V : Type*} [DecidableEq V] {n : ℕ} (hn : 0 < n) (f : ℕ → V)
    {R : Finset V} (hR : #R ≤ e + 1) :
    ∃ i < n, #((R.filter fun v => ∃ p < n, f p = v).erase (f i)) ≤ e := by
  rcases (R.filter fun v => ∃ p < n, f p = v).eq_empty_or_nonempty with h | ⟨v, hv⟩
  · exact ⟨0, hn, by simp [h]⟩
  · obtain ⟨-, i, hi, rfl⟩ := mem_filter.1 hv
    refine ⟨i, hi, ?_⟩
    have := (card_filter_le R (fun v => ∃ p < n, f p = v)).trans hR
    rw [card_erase_of_mem hv]
    omega

private theorem card_erase_le_of_mem {V : Type*} [DecidableEq V] {n i : ℕ} (hi : i < n) (f : ℕ → V)
    {R : Finset V} (hR : #R ≤ e + 1) (hiR : f i ∈ R) :
    #((R.filter fun v => ∃ p < n, f p = v).erase (f i)) ≤ e := by
  have := (card_filter_le R (fun v => ∃ p < n, f p = v)).trans hR
  rw [card_erase_of_mem (mem_filter.2 ⟨hiR, i, hi, rfl⟩)]
  omega

/-- The reduction of `D` and `e` by one. -/
private theorem IsStairIn.containsStair_of_reduces (h : IsStairIn (D + 1) (e + 1) a b α β f g R C T)
    (hr : Reduces D a b α β {i} {j}) (hi : i < a) (hj : j < b)
    (hR : #((R.filter fun v => ∃ p < a, f p = v).erase (f i)) ≤ e)
    (hC : #((C.filter fun v => ∃ q < b, g q = v).erase (g j)) ≤ e) : ContainsStair D e T := by
  obtain ⟨a', b', α', β', ρ, σ, h', h₁, h₂, h₃, h₄, h₅⟩ := hr
  refine ⟨a', b', α', β', f ∘ ρ, g ∘ σ, _, _, h',
    h.injOn_row.comp h₁ fun p hp => (h₃ p hp).1, h.injOn_col.comp h₂ fun q hq => (h₄ q hq).1,
    fun p q hpq hp hq => h.mem _ _ (h₅ p q hpq) (fun hp' => hp ?_) fun hq' => hq ?_, hR, hC⟩
  · refine mem_erase.2 ⟨fun he => (h₃ p hpq.1).2 ?_, mem_filter.2 ⟨hp', _, (h₃ p hpq.1).1, rfl⟩⟩
    exact mem_singleton.2 (h.injOn_row (h₃ p hpq.1).1 hi he)
  · refine mem_erase.2 ⟨fun he => (h₄ q hpq.2.1).2 ?_,
      mem_filter.2 ⟨hq', _, (h₄ q hpq.2.1).1, rfl⟩⟩
    exact mem_singleton.2 (h.injOn_col (h₄ q hpq.2.1).1 hj he)

/-- **The two cases of the induction.** If `T` contains a stair for `D` without `e` rows and `e`
columns, then either one can choose the copy of the stair such that its first square `(f 0, g 0)` is
not in these rows and columns, or `D` and `e` are positive and `T` contains a stair for `D - 1`
without `e - 1` rows and `e - 1` columns. -/
theorem ContainsStair.corner_or (h : ContainsStair D e T) (he : e ≤ D) :
    (∃ (a b α β : ℕ) (f : ℕ → A) (g : ℕ → B) (R : Finset A) (C : Finset B),
      IsStairIn D e a b α β f g R C T ∧ f 0 ∉ R ∧ g 0 ∉ C) ∨
    ∃ D' e', D = D' + 1 ∧ e = e' + 1 ∧ ContainsStair D' e' T := by
  obtain ⟨a, b, α, β, f, g, R, C, h⟩ := h
  by_cases h₀ : f 0 ∉ R ∧ g 0 ∉ C
  · exact .inl ⟨a, b, α, β, f, g, R, C, h, h₀⟩
  by_cases h₁ : f (a - 1) ∉ R ∧ g (b - 1) ∉ C
  · exact .inl ⟨a, b, α, β, _, _, R, C, h.reflect, h₁⟩
  right
  have hpos : 0 < e := by
    rcases not_and_or.1 h₀ with h' | h' <;> rw [not_not] at h'
    · exact (card_pos.2 ⟨_, h'⟩).trans_le h.card_row
    · exact (card_pos.2 ⟨_, h'⟩).trans_le h.card_col
  obtain ⟨e, rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
  obtain ⟨D, rfl⟩ : ∃ D', D = D' + 1 := ⟨D - 1, by omega⟩
  refine ⟨D, e, rfl, rfl, ?_⟩
  obtain ⟨h₂, h₃, h₄⟩ := h.index
  have ha : 0 < a := by omega
  have hb : 0 < b := by omega
  have hrow : ∀ i < a, f i ∈ R → _ := fun i hi => card_erase_le_of_mem hi f h.card_row
  have hcol : ∀ j < b, g j ∈ C → _ := fun j hj => card_erase_le_of_mem hj g h.card_col
  suffices H : ∃ i < a, ∃ j < b, #((R.filter fun v => ∃ p < a, f p = v).erase (f i)) ≤ e ∧
      #((C.filter fun v => ∃ q < b, g q = v).erase (g j)) ≤ e ∧
      (α = 0 → 0 < β → i ≤ j ∨ j + β ≤ i) ∧ (β = 0 → 0 < α → j ≤ i ∨ i + α ≤ j) by
    obtain ⟨i, hi, j, hj, hR, hC, h₅, h₆⟩ := H
    exact h.containsStair_of_reduces (h.index.reduces hi hj h₅ h₆) hi hj hR hC
  rcases not_and_or.1 h₀ with h₅ | h₅ <;> rcases not_and_or.1 h₁ with h₆ | h₆ <;>
    rw [not_not] at h₅ h₆
  · obtain ⟨j, hj, hC⟩ := exists_card_erase_le hb g h.card_col
    by_cases h₇ : j < α
    · exact ⟨a - 1, by omega, j, hj, hrow _ (by omega) h₆, hC, by omega, by omega⟩
    · exact ⟨0, ha, j, hj, hrow _ ha h₅, hC, by omega, by omega⟩
  · exact ⟨0, ha, b - 1, by omega, hrow _ ha h₅, hcol _ (by omega) h₆, by omega, by omega⟩
  · exact ⟨a - 1, by omega, 0, hb, hrow _ (by omega) h₆, hcol _ hb h₅, by omega, by omega⟩
  · obtain ⟨i, hi, hR⟩ := exists_card_erase_le ha f h.card_row
    by_cases h₇ : i < β
    · exact ⟨i, hi, b - 1, by omega, hR, hcol _ (by omega) h₆, by omega, by omega⟩
    · exact ⟨i, hi, 0, hb, hR, hcol _ hb h₅, by omega, by omega⟩

end TopComb.SelectionStructures

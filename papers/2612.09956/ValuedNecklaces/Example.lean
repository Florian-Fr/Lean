module

public import ValuedNecklaces.Universal
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases

/-!
# The necklace `a⁶b²a²`

Proposition 4.9 of arXiv:2612.09956: for the necklace `a⁶b²a²` with two colors the parameter
`cut(N)` is four. The upper bound is the flipping sequence of Table 2 of the paper. For the lower
bound, the fair bisections with at most three cuts are the fourteen words of `words`, and no walk
of five flips in this set leads from a word to its complement.
-/

@[expose] public section

open Finset TopComb.FairDivision TopComb.Necklace

namespace ValuedNecklaces

/-- The colors of the necklace `a⁶b²a²`, with `a = 0` and `b = 1`. -/
def sixTwoTwo : Fin 10 → Fin 2 := ![0, 0, 0, 0, 0, 0, 1, 1, 0, 0]

instance {n : ℕ} {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] [Fintype ι] [Fintype κ]
    (b : Fin n → κ) (p : Fin n → ι) : Decidable (IsFair b p) :=
  inferInstanceAs (Decidable (∀ c i j, #{m ∈ bundle p i | b m = c} = #{m ∈ bundle p j | b m = c}))

/-! ### The upper bound -/

/-- The first beads of the pairs of Table 2 of arXiv:2612.09956. -/
def tableLeft (j : ℕ) : Fin 10 := ([0, 1, 2, 3, 6] : List (Fin 10)).getD j 0

/-- The second beads of the pairs of Table 2 of arXiv:2612.09956. -/
def tableRight (j : ℕ) : Fin 10 := ([4, 5, 8, 9, 7] : List (Fin 10)).getD j 0

/-- **Table 2** of arXiv:2612.09956: a flipping sequence of fair bisections of `a⁶b²a²` with at most
four cuts. -/
theorem isFairFlippingSequence_table :
    IsFairFlippingSequence sixTwoTwo 4 5 tableLeft tableRight := by
  have h1 : ∀ i < 5, ∀ j < 5, tableLeft i = tableLeft j → i = j := by decide
  have h2 : ∀ i < 5, ∀ j < 5, tableRight i = tableRight j → i = j := by decide
  have h3 : ∀ i < 5, ∀ j < 5, tableLeft i ≠ tableRight j := by decide
  have h4 : ∀ i < 6, IsFair sixTwoTwo (side (flipSet 5 tableLeft tableRight i)) := by
    decide +kernel
  have h5 : ∀ i < 6, #{e : Fin 9 | side (flipSet 5 tableLeft tableRight i) e.castSucc ≠
      side (flipSet 5 tableLeft tableRight i) e.succ} ≤ 4 := by decide +kernel
  exact ⟨⟨fun i hi j hj h => h1 i hi j hj h, fun i hi j hj h => h2 i hi j hj h, h3⟩, rfl,
    fun i hi => h4 i (by omega), fun i hi => (numCuts_eq_card _).trans_le (h5 i (by omega))⟩

/-! ### The lower bound -/

/-- The fair bisections `Q 0, …, Q 6` of `a⁶b²a²` with at most three cuts whose seventh bead belongs
to the first part (Step 1 of the proof of Proposition 4.9 of arXiv:2612.09956), and their
complements. -/
def words : List (Fin 10 → Fin 2) :=
  [![0, 0, 0, 0, 1, 1, 0, 1, 1, 1], ![0, 0, 0, 1, 1, 0, 0, 1, 1, 1],
    ![0, 0, 1, 1, 0, 0, 0, 1, 1, 1], ![0, 1, 1, 0, 0, 0, 0, 1, 1, 1],
    ![1, 1, 0, 0, 0, 0, 0, 1, 1, 1], ![1, 1, 1, 0, 0, 0, 0, 1, 1, 0],
    ![1, 1, 1, 1, 0, 0, 0, 1, 0, 0], ![1, 1, 1, 1, 0, 0, 1, 0, 0, 0],
    ![1, 1, 1, 0, 0, 1, 1, 0, 0, 0], ![1, 1, 0, 0, 1, 1, 1, 0, 0, 0],
    ![1, 0, 0, 1, 1, 1, 1, 0, 0, 0], ![0, 0, 1, 1, 1, 1, 1, 0, 0, 0],
    ![0, 0, 0, 1, 1, 1, 1, 0, 0, 1], ![0, 0, 0, 0, 1, 1, 1, 0, 1, 1]]

/-- Step 1 of the proof of Proposition 4.9 of arXiv:2612.09956. -/
theorem mem_words {p : Fin 10 → Fin 2} (h1 : IsFair sixTwoTwo p) (h2 : numCuts p ≤ 3) :
    p ∈ words := by
  have key : ∀ x₀ x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ x₉ : Fin 2,
      IsFair sixTwoTwo ![x₀, x₁, x₂, x₃, x₄, x₅, x₆, x₇, x₈, x₉] →
      #{e : Fin 9 | ![x₀, x₁, x₂, x₃, x₄, x₅, x₆, x₇, x₈, x₉] e.castSucc ≠
        ![x₀, x₁, x₂, x₃, x₄, x₅, x₆, x₇, x₈, x₉] e.succ} ≤ 3 →
      ![x₀, x₁, x₂, x₃, x₄, x₅, x₆, x₇, x₈, x₉] ∈ words := by decide +kernel
  have hp : p = ![p 0, p 1, p 2, p 3, p 4, p 5, p 6, p 7, p 8, p 9] := by
    funext e
    fin_cases e <;> rfl
  rw [numCuts_eq_card] at h2
  rw [hp] at h1 h2 ⊢
  exact key _ _ _ _ _ _ _ _ _ _ h1 h2

/-- The words that differ in exactly two places from one of the words in `l`. -/
def neighbors (l : List (Fin 10 → Fin 2)) : List (Fin 10 → Fin 2) :=
  words.filter fun p => l.any fun q => decide (#{e | q e ≠ p e} = 2)

/-- Steps 2 and 3 of the proof of Proposition 4.9 of arXiv:2612.09956: five flips do not lead from a
word to its complement. -/
theorem compl_notMem_neighbors : ∀ p ∈ words, (fun e => 1 - p e) ∉ neighbors^[5] [p] := by
  decide +kernel

/-- The words of consecutive bisections of a flipping sequence differ in exactly two places. -/
theorem card_side_ne {n m i : ℕ} {x y : ℕ → Fin n} (h : IsFlipMatching m x y) (hi : i < m) :
    #{e | side (flipSet m x y i) e ≠ side (flipSet m x y (i + 1)) e} = 2 := by
  obtain ⟨D, h1, h2, h3, h4⟩ := h.exists_step hi
  have hne : x i ≠ y i := h.ne i hi i hi
  refine Eq.trans (congrArg card ?_) (card_pair hne)
  ext e
  rw [mem_filter, h3, h4, side, side]
  by_cases hx : e = x i
  · subst hx; simp [h1, hne]
  by_cases hy : e = y i
  · subst hy; simp [h2, hne.symm]
  · simp [hx, hy]

theorem not_isFairFlippingSequence_three {m : ℕ} {x y : ℕ → Fin 10} :
    ¬ IsFairFlippingSequence sixTwoTwo 3 m x y := by
  intro h
  obtain rfl : m = 5 := by have := h.card; omega
  have hmem : ∀ i ≤ 5, side (flipSet 5 x y i) ∈ words := fun i hi =>
    mem_words (h.fair i hi) (h.cuts i hi)
  have hwalk : ∀ i ≤ 5, side (flipSet 5 x y i) ∈ neighbors^[i] [side (flipSet 5 x y 0)] := by
    intro i
    induction i with
    | zero => exact fun _ => List.mem_singleton_self _
    | succ i ih =>
      intro hi
      rw [Function.iterate_succ_apply', neighbors, List.mem_filter, List.any_eq_true]
      exact ⟨hmem _ hi, _, ih (by omega), decide_eq_true (card_side_ne h.matching (by omega))⟩
  refine compl_notMem_neighbors _ (hmem 0 (by omega)) ?_
  convert hwalk 5 le_rfl using 1
  have h0 : flipSet 5 x y 5 = (flipSet 5 x y 0)ᶜ := by
    rw [compl_flipSet h.matching h.card (by omega), flipSet_self, flipSet_zero]
  funext e
  rw [h0]
  generalize flipSet 5 x y 0 = A
  by_cases he : e ∈ A <;> simp [side, he]

/-- Every color occurs an even number of times in `a⁶b²a²`. -/
theorem even_sixTwoTwo : ∀ c, 2 ∣ #{e | sixTwoTwo e = c} := by decide

/-- **Proposition 4.9** of arXiv:2612.09956: the necklace `a⁶b²a²` satisfies `cut(N) = 4`. -/
theorem proposition_4_9 : cutNumber sixTwoTwo = 4 := by
  refine le_antisymm (Nat.sInf_le ⟨_, _, _, isFairFlippingSequence_table⟩) ?_
  by_contra! h
  obtain ⟨m, x, y, h⟩ := (cutNumber_le_iff (by omega) even_sixTwoTwo).1 (Nat.le_of_lt_succ h)
  exact not_isFairFlippingSequence_three h

end ValuedNecklaces

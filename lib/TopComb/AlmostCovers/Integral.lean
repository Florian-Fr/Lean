module

public import TopComb.AlmostCovers.Lower
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Integral almost covers

One coordinate plane per coordinate and `k - t` copies of the plane at
Hamming weight `t` give the upper bound. Together with the interpolation
inequalities this yields Theorem 1.1 of arXiv:1904.12885.
-/

noncomputable section

namespace TopComb.AlmostCovers

open Finset

variable {α ι : Type*}

/-- A family with specified integral multiplicities. -/
def copies (A : Finset ι) (f : ι → α → ℝ) (m : ι → ℕ) :=
  A.toList.flatMap fun i => List.replicate (m i) (f i)

lemma copies_length (A : Finset ι) (f : ι → α → ℝ) (m : ι → ℕ) :
    (copies A f m).length = ∑ i ∈ A, m i := by
  simp [copies, List.length_flatMap, sum_map_toList]

lemma copies_count (A : Finset ι) (f : ι → α → ℝ) (m : ι → ℕ) (S : Finset α) :
    (copies A f m).countP (hits S) = ∑ i ∈ A, if hits S (f i) then m i else 0 := by
  rw [copies, List.countP_flatMap, sum_map_toList]
  simp [List.countP_replicate]

lemma copies_valid {A : Finset ι} {f : ι → α → ℝ} {m : ι → ℕ}
    (h : ∀ i ∈ A, f i ≠ 0) : ∀ w ∈ copies A f m, w ≠ 0 := by
  intro w hw
  obtain ⟨i, hi, he⟩ := List.mem_flatMap.mp hw
  rw [(List.mem_replicate.mp he).2]
  exact h i (mem_toList.mp hi)

variable {n k : ℕ}

/-- The indicator vector of a subset. -/
def normal (S : Finset (Fin n)) : Fin n → ℝ := fun i => if i ∈ S then 1 else 0

lemma normal_ne {S : Finset (Fin n)} (h : S.Nonempty) : normal S ≠ 0 := by
  obtain ⟨i, hi⟩ := h
  intro e
  simpa [normal, hi] using congrFun e i

lemma upper_cover (n k : ℕ) :
    ∃ L : List (Fin n → ℝ), Cover k L ∧ L.length ≤ n + k.choose 2 := by
  by_cases h : n = 0
  · subst n
    refine ⟨[], ⟨by simp, ?_⟩, by simp⟩
    rintro S ⟨i, _⟩
    exact Fin.elim0 i
  let f : Fin n → Fin n → ℝ := fun i => normal {i}
  let g : ℕ → Fin n → ℝ := fun t _ => 1 / ((t : ℝ) + 1)
  let m := fun t => k - 1 - t
  let X := copies univ f (fun _ => 1)
  let Y := copies (range k) g m
  refine ⟨X ++ Y, ⟨?_, ?_⟩, ?_⟩
  · intro w hw
    rcases List.mem_append.mp hw with hx | hy
    · exact copies_valid (fun _ _ => normal_ne (singleton_nonempty _)) w hx
    · refine copies_valid (f := g) (fun i _ => ?_) w hy
      intro e
      exact absurd (congrFun e ⟨0, by omega⟩)
        (show (1 : ℝ) / (i + 1) ≠ 0 by positivity)
  · intro S hs
    have xcount : X.countP (hits S) = S.card := by
      have hhit (i : Fin n) : hits S (f i) = true ↔ i ∈ S := by
        by_cases hi : i ∈ S <;> simp [hits, f, normal, hi]
      simp [X, copies_count, hhit]
    rw [List.countP_append, xcount]
    by_cases lt : S.card < k
    · have pos := card_pos.mpr hs
      let t := S.card - 1
      have ht : t ∈ range k := mem_range.mpr (by unfold t; omega)
      have hhit : hits S (g t) = true := by
        simp only [hits, decide_eq_true_eq, g, sum_const, nsmul_eq_mul]
        have eq : (S.card : ℝ) = (t : ℝ) + 1 := by exact_mod_cast (by unfold t; omega)
        rw [eq]
        field_simp
      have le := single_le_sum (f := fun i => if hits S (g i) then m i else 0)
        (fun _ _ => Nat.zero_le _) ht
      simp only [hhit, ↓reduceIte] at le
      unfold Y
      rw [copies_count]
      unfold m at le ⊢
      unfold t at le
      omega
    · omega
  · simp only [X, Y, List.length_append, copies_length, sum_const, card_univ,
      Fintype.card_fin, smul_eq_mul, mul_one, m]
    rw [sum_range_reflect (fun i => i), sum_range_id, Nat.choose_two_right]

/-- Minimum number of hyperplanes, with repetitions counted. -/
def minimum (n k : ℕ) : ℕ :=
  have ex : ∃ m, ∃ L : List (Fin n → ℝ), Cover k L ∧ L.length = m := by
    obtain ⟨L, h, _⟩ := upper_cover n k
    exact ⟨_, L, h, rfl⟩
  open Classical in Nat.find ex

lemma exists_minimum (n k : ℕ) :
    ∃ L : List (Fin n → ℝ), Cover k L ∧ L.length = minimum n k := by
  classical
  unfold minimum
  exact Nat.find_spec (p := fun m => ∃ L : List (Fin n → ℝ), Cover k L ∧ L.length = m) _

lemma Cover.minimum_le {L : List (Fin n → ℝ)} (h : Cover k L) : minimum n k ≤ L.length := by
  classical
  unfold minimum
  exact Nat.find_min' _ ⟨L, h, rfl⟩

lemma upper (n k : ℕ) : minimum n k ≤ n + k.choose 2 := by
  obtain ⟨_, h, le⟩ := upper_cover n k
  exact h.minimum_le.trans le

/-- Theorem 1.1, triple covers. -/
theorem minimum_three (hn : 2 ≤ n) : minimum n 3 = n + 3 := by
  obtain ⟨L, h, e⟩ := exists_minimum n 3
  exact le_antisymm (upper n 3) ((lower_three hn h).trans_eq e)

/-- Theorem 1.1, higher multiplicities. -/
theorem minimum_bounds (hn : 3 ≤ n) (hk : 4 ≤ k) :
    n + k + 1 ≤ minimum n k ∧ minimum n k ≤ n + k.choose 2 := by
  obtain ⟨L, h, e⟩ := exists_minimum n k
  exact ⟨(lower_general hn hk h).trans_eq e, upper n k⟩

end TopComb.AlmostCovers

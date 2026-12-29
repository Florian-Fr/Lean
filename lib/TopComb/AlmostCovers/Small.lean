module

public import TopComb.AlmostCovers.Rounding
public import TopComb.Combinatorics.AlonFuredi
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.IntervalCases

@[expose] public section

/-!
# Small multiplicities and small cubes

The Alon–Füredi bound gives the one-cover minimum. Explicit integral families
on cubes of dimensions three through five give the numerical part of Theorem
2.3 and the residue classes needed in Theorem 3.4.
-/

noncomputable section

namespace TopComb.AlmostCovers

open Finset

variable {n k : ℕ}

lemma minimum_add (n k l : ℕ) :
    minimum n (k + l) ≤ minimum n k + minimum n l := by
  obtain ⟨A, ha, ea⟩ := exists_minimum n k
  obtain ⟨B, hb, eb⟩ := exists_minimum n l
  have cover : Cover (k + l) (A ++ B) := by
    constructor
    · intro a h
      exact (List.mem_append.mp h).elim (ha.valid a) (hb.valid a)
    · intro S hs
      rw [List.countP_append]
      exact Nat.add_le_add (ha.many S hs) (hb.many S hs)
  simpa [ea, eb] using cover.minimum_le

lemma minimum_one (n : ℕ) : minimum n 1 = n := by
  apply le_antisymm (by simpa using upper n 1)
  obtain ⟨L, h, e⟩ := exists_minimum n 1
  have grid (x : Fin n → ℝ) (hx : ∀ i, x i ∈ ({0, 1} : Finset ℝ)) (ne : x ≠ 0) :
      ∃ a ∈ L.toFinset, a ⬝ᵥ x = 1 := by
    let S := univ.filter (fun i => x i = 1)
    have bit (i : Fin n) : x i = 0 ∨ x i = 1 := by simpa using hx i
    have hs : S.Nonempty := by
      by_contra! he
      apply ne
      funext i
      exact (bit i).resolve_right fun hi => by
        have : i ∈ S := by simp [S, hi]
        simp [he] at this
    obtain ⟨a, ha, eq⟩ := List.countP_pos_iff.mp (h.many S hs)
    refine ⟨a, List.mem_toFinset.mpr ha, Eq.trans ?_ (of_decide_eq_true eq)⟩
    unfold dotProduct S
    rw [sum_filter]
    apply sum_congr rfl
    intro i _
    rcases bit i with hi | hi <;> simp [hi]
  have le := TopComb.sum_card_sub_one_le_card_equations (fun _ : Fin n => ({0, 1} : Finset ℝ))
    L.toFinset id (fun _ => 1) (p := 0) (by simp) (by simp) grid
  simpa using (le.trans L.toFinset_card_le).trans_eq e

lemma minimum_two (hn : 0 < n) : minimum n 2 = n + 1 := by
  apply le_antisymm (upper n 2)
  obtain ⟨L, h, e⟩ := exists_minimum n 2
  cases L with
  | nil =>
    have := h.many {⟨0, hn⟩} (singleton_nonempty _)
    simp at this
  | cons a L =>
    have ht : Cover 1 L := by
      refine ⟨fun b hb => h.valid b (List.mem_cons_of_mem _ hb), fun S hs => ?_⟩
      have m := h.many S hs
      rw [List.countP_cons] at m
      split at m <;> omega
    have := ht.minimum_le
    rw [minimum_one] at this
    simp only [List.length_cons] at e
    exact (Nat.add_le_add_right this 1).trans_eq e

/-- A finite certificate using integer normals. -/
def Witness (k : ℕ) (L : List (Fin n → ℤ)) : Prop :=
  (∀ a ∈ L, a ≠ 0) ∧ ∀ S : Finset (Fin n), S ≠ ∅ →
    k ≤ L.countP (fun w => decide (∑ i ∈ S, w i = 1))

instance (k : ℕ) (L : List (Fin n → ℤ)) : Decidable (Witness k L) := by
  unfold Witness
  infer_instance

lemma Witness.bound {L : List (Fin n → ℤ)} (h : Witness k L) :
    minimum n k ≤ L.length := by
  let f (a : Fin n → ℤ) (i : Fin n) : ℝ := a i
  have cover : Cover k (L.map f) := by
    constructor
    · intro b hb e
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
      exact h.1 a ha (funext fun i => by simpa [f] using congrFun e i)
    · intro S hs
      have eq : hits S ∘ f = (fun w : Fin n → ℤ => decide (∑ i ∈ S, w i = 1)) := by
        funext w
        simp [hits, f, ← Int.cast_sum]
      rw [List.countP_map, eq]
      exact h.2 S hs.ne_empty
  simpa using cover.minimum_le

lemma four_in_four : minimum 4 4 ≤ 9 := by
  have h : Witness 4 (![1,0,0,0] :: ![0,1,0,0] :: ![0,0,1,0] :: ![0,0,0,1] ::
      [![1,0,0,1], ![0,1,0,1], ![0,0,1,1], ![1,1,1,0], ![1,1,1,1]]) := by
    decide +kernel
  exact h.bound

lemma four_in_five : minimum 5 4 ≤ 10 := by
  have h : Witness 4 [![1,0,0,0,0], ![0,1,0,0,0], ![0,0,1,0,0], ![0,0,0,1,0], ![0,0,0,0,1],
      ![1,1,1,0,0], ![0,1,1,1,0], ![0,0,1,1,1], ![1,0,0,1,1], ![1,1,0,0,1]] := by
    decide +kernel
  exact h.bound

lemma seven_in_three : minimum 3 7 ≤ 13 := by
  have h : Witness 7 [![1,0,0], ![1,0,0], ![0,1,0], ![0,1,0], ![0,0,1], ![0,0,1],
      ![1,1,0], ![1,1,0], ![1,0,1], ![1,0,1], ![0,1,1], ![-1,1,1], ![1,1,1]] := by
    decide +kernel
  exact h.bound

/-- Theorem 2.3. -/
theorem minimum_four (hn : 3 ≤ n) :
    (minimum n 4 = n + 5 ∨ minimum n 4 = n + 6) ∧ (n ≤ 5 → minimum n 4 = n + 5) := by
  obtain ⟨lo, hi⟩ := minimum_bounds hn (by decide : 4 ≤ 4)
  have c : Nat.choose 4 2 = 6 := by decide
  rw [c] at hi
  have lt : minimum 3 4 ≤ 8 :=
    (minimum_add 3 2 2).trans (by rw [minimum_two (by decide : 0 < 3)])
  constructor
  · omega
  intro h
  have h4 := four_in_four
  have h5 := four_in_five
  interval_cases n <;> omega

/-- Theorem 3.4(i). -/
theorem two_cube (hk : 1 ≤ k) : minimum 2 k = ⌈(3 : ℝ) * k / 2⌉₊ := by
  have hi : 2 * minimum 2 k ≤ 3 * k + 1 := by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      by_cases h : 3 ≤ k
      · have a := minimum_add 2 (k - 2) 2
        rw [Nat.sub_add_cancel (by omega), minimum_two (by decide : 0 < 2)] at a
        have := ih (k - 2) (by omega) (by omega)
        omega
      · interval_cases k <;> simp [minimum_one, minimum_two (by decide : 0 < 2)]
  have lo := integral_lower 2 k
  norm_num [H, sum_range_succ] at lo
  have pos : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hp : 0 < minimum 2 k := by
    exact_mod_cast (show (0 : ℝ) < minimum 2 k by linarith)
  symm
  rw [Nat.ceil_eq_iff hp.ne', Nat.cast_sub hp]
  push_cast
  constructor <;> linarith [show (2 : ℝ) * minimum 2 k ≤ 3 * k + 1 by exact_mod_cast hi]

/-- Theorem 3.4(ii), with the single-cover case given by `minimum_one`. -/
theorem three_cube (hk : 2 ≤ k) : minimum 3 k = ⌈(11 : ℝ) * k / 6⌉₊ := by
  have six : minimum 3 6 = 11 := by
    have h := integral_exact (n := 3) (k := 6) (by decide +kernel)
    norm_num [H, sum_range_succ] at h
    exact_mod_cast (show (minimum 3 6 : ℝ) = 11 by linarith)
  have hi : 6 * minimum 3 k ≤ 11 * k + 5 := by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      by_cases h : 8 ≤ k
      · have a := minimum_add 3 (k - 6) 6
        rw [Nat.sub_add_cancel (by omega), six] at a
        have := ih (k - 6) (by omega) (by omega)
        omega
      · have h2 := minimum_two (by decide : 0 < 3)
        have h3 := minimum_three (by decide : 2 ≤ 3)
        have h4 := (minimum_four (by decide : 3 ≤ 3)).2 (by decide)
        have h5 : minimum 3 5 ≤ 10 := (minimum_add 3 2 3).trans (by omega)
        have h7 := seven_in_three
        interval_cases k <;> omega
  have lo := integral_lower 3 k
  norm_num [H, sum_range_succ] at lo
  have pos : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hp : 0 < minimum 3 k := by
    exact_mod_cast (show (0 : ℝ) < minimum 3 k by linarith)
  symm
  rw [Nat.ceil_eq_iff hp.ne', Nat.cast_sub hp]
  push_cast
  constructor <;> linarith [show (6 : ℝ) * minimum 3 k ≤ 11 * k + 5 by exact_mod_cast hi]

end TopComb.AlmostCovers

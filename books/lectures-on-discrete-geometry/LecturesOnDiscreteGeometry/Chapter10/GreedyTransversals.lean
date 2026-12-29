module

public import TopComb.Piercing.GreedyTransversals

/-!
# Chapter 10: The greedy algorithm for transversals

J. Matoušek, *Lectures on Discrete Geometry*, Section 10.1, pp. 235–236.

`TopComb.Piercing.IsGreedyTransversal U s l` says that `l` is a possible result of the greedy
algorithm for the sets `U i`, `i ∈ s`: each point of the list `l` lies in the largest possible
number of those sets that contain no earlier point of the list, and this number is positive; at the
end every set contains a point of the list.
-/

public section

open Finset TopComb.Piercing

namespace LecturesOnDiscreteGeometry

/-- **The greedy bound** (p. 236), observed by Lovász; also Exercise 10.1.4(b). Let `U i`, `i ∈ ι`,
be finitely many nonempty sets such that no point lies in more than `Δ` of them. The greedy
algorithm ends with a transversal, and every transversal that it finds has at most
`τ* (1 + 1/2 + ⋯ + 1/Δ) ≤ τ* (1 + ln Δ)` points. -/
theorem page_236_greedy {ι X : Type*} [Fintype ι] {U : ι → Set X} (hU : ∀ i, (U i).Nonempty)
    {Δ : ℕ} (hΔ : ∀ x, {i | x ∈ U i}.ncard ≤ Δ) :
    (∃ l, IsGreedyTransversal U univ l) ∧ ∀ l, IsGreedyTransversal U univ l →
      (∀ i, ∃ x ∈ l, x ∈ U i) ∧
      (l.length : ℝ) ≤ fractionalTransversalNumber U * ∑ k ∈ Icc 1 Δ, 1 / (k : ℝ) ∧
      (l.length : ℝ) ≤ fractionalTransversalNumber U * (1 + Real.log Δ) := by
  refine ⟨exists_isGreedyTransversal univ fun i _ => hU i, fun l h =>
    ⟨fun i => h.exists_mem i (mem_univ i), ?_, (h.length_le hU hΔ).2⟩⟩
  refine (h.length_le hU hΔ).1.trans_eq (congrArg _ ?_)
  have h1 := sum_Ico_add' (fun k : ℕ => 1 / (k : ℝ)) 0 Δ 1
  simp only [Nat.cast_add, Nat.cast_one, zero_add] at h1
  rw [range_eq_Ico, h1]
  exact sum_congr (by ext k; simp only [mem_Ico, mem_Icc]; omega) fun _ _ => rfl

/-- **The greedy algorithm for the set cover problem** (pp. 235–236), a theorem of Chvátal and
Lovász. Let `S j`, `j ∈ κ`, be subsets of a finite set `X`. The greedy algorithm, which always takes
a set that contains the largest possible number of points that are not covered yet, finds a cover of
`X` with at most `(1 + ln |X|) · k` sets if there is a cover of `X` by `k` of the sets. -/
theorem page_236_set_cover {X κ : Type*} [Fintype X] {S : κ → Set X} {K : Finset κ}
    (hK : ∀ x, ∃ j ∈ K, x ∈ S j) :
    (∃ l, IsGreedyTransversal (fun x => {j | x ∈ S j}) univ l) ∧
      ∀ l, IsGreedyTransversal (fun x => {j | x ∈ S j}) univ l →
        (∀ x, ∃ j ∈ l, x ∈ S j) ∧ (l.length : ℝ) ≤ (1 + Real.log (Fintype.card X)) * #K :=
  ⟨exists_isGreedyTransversal univ fun x _ => (hK x).imp fun _ h => h.2, fun _ h =>
    h.length_le_of_cover hK⟩

end LecturesOnDiscreteGeometry

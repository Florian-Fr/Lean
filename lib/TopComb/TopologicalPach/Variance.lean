module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Missing a family of pairwise independent events, arXiv:1610.05053 -/

@[expose] public section
noncomputable section
namespace TopComb.TopologicalPach

open Finset
open scoped Classical

variable {X : Type} [Fintype X] {m q : ℕ}

/-- Events avoided by a sample. -/
def missed (A : Fin m → Finset X) := univ.filter fun x => ∀ i, x ∉ A i

private def weight (q : ℕ) (S : Finset X) (x : X) : ℝ := if x ∈ S then q else 0

private theorem weight_sum (S : Finset X) : ∑ x, weight q S x = (#S : ℝ) * q := by
  simp [weight]

private theorem weight_pair (S T : Finset X) :
    ∑ x, weight q S x * weight q T x = (#(S ∩ T) : ℝ) * q ^ 2 := by
  have h (x) : weight q S x * weight q T x = if x ∈ S ∩ T then (q : ℝ)^2 else 0 := by
    by_cases hs : x ∈ S <;> by_cases ht : x ∈ T <;> simp [weight, hs, ht, sq]
  simp only [h]
  rw [← sum_filter, show {x ∈ (univ : Finset X) | x ∈ S ∩ T} = S ∩ T from by ext; simp]
  simp

/-- The number missing all `m` events of probability `1/q` is at most `q/m`
times the total number of samples. -/
theorem card_missed_mul (A : Fin m → Finset X)
    (h : ∀ i, #(A i) * q = Fintype.card X)
    (hp : ∀ i j, i ≠ j → #(A i ∩ A j) * q ^ 2 = Fintype.card X) :
    #(missed A) * m ≤ q * Fintype.card X := by
  rcases m.eq_zero_or_pos with hm|hm
  · simp [hm]
  let N : ℝ := Fintype.card X
  let w (i) (x) := weight q (A i) x - 1
  have hr (i) : (#(A i) : ℝ) * q = N := by unfold N; exact_mod_cast h i
  have pair (i j) : ∑ x, w i x * w j x = if i = j then N * (q - 1) else 0 := by
    simp only [w, sub_mul, mul_sub, one_mul, mul_one, sum_sub_distrib, weight_pair,
      weight_sum, hr, sum_const, card_univ, nsmul_eq_mul]
    split
    · rename_i he
      subst j
      rw [inter_self]
      change _ - _ - (N - N) = _
      rw [sq, ← mul_assoc, hr]
      ring
    · rename_i hne
      have he : (#(A i ∩ A j) : ℝ) * q ^ 2 = N := by unfold N; exact_mod_cast hp i j hne
      rw [he]
      change _ - _ - (N - N) = _
      ring
  have sum_sq : ∑ x, (∑ i, w i x)^2 = (m : ℝ) * (N * (q - 1)) := by
    simp_rw [sq, sum_mul, mul_sum]
    rw [sum_comm]
    apply Eq.trans (b := ∑ _ : Fin m, N * (q - 1))
    · apply sum_congr rfl
      intro i _
      rw [sum_comm]
      simp [pair]
    · simp
  have bound : (#(missed A) : ℝ) * m ^ 2 ≤ (m : ℝ) * (N * (q - 1)) := by
    rw [← sum_sq, ← nsmul_eq_mul, ← sum_const]
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ (missed A))
      (fun x _ _ => sq_nonneg (∑ i, w i x)))
    apply sum_le_sum
    intro x hx
    have ha := (mem_filter.mp hx).2
    simp [w, weight, ha]
  have hm' : (0 : ℝ) < m := by positivity
  suffices (#(missed A) : ℝ) * m ≤ (q : ℝ) * N by unfold N at this; exact_mod_cast this
  apply le_of_mul_le_mul_left _ hm'
  have hn : 0 ≤ (m : ℝ) * N := by unfold N; positivity
  linarith only [bound, hn]

end TopComb.TopologicalPach

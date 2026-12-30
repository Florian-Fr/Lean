module

public import TopComb.Probability.ColoredPercolation
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Interval
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Parity coupling of any number of percolations

Equation (10) in Gladkov and Pak, *Positive dependence for colored percolation*.
Take `n` independent uniform subsets of a finite ground set and their symmetric
difference. Every `n` of these `n + 1` percolations are mutually independent.
For arbitrary decreasing events, the probability of the full intersection is
at least the product of their marginal probabilities.

The proof uses convolution on the Boolean cube. Convolution of two antitone
functions is antitone, as one sees by pairing summands differing at one coordinate.
Thus the probability of the intersection is largest at zero parity shift, and
averaging over all shifts gives the product of the marginal probabilities.
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical symmDiff

namespace TopComb.ColoredPercolation

variable {ι : Type*} [DecidableEq ι] {n : ℕ}

/-- Symmetric difference of a finite sequence of subsets. -/
def parity (X : Fin n → Finset ι) : Finset ι := (List.ofFn X).foldr (· ∆ ·) ∅

variable [Fintype ι]

/-- The joint probability that each of the `n` samples satisfies its own event,
and that their symmetric difference belongs to `W`. -/
def parityProb (U : Fin n → Set (Finset ι)) (W : Set (Finset ι)) : ℝ :=
  (∑ X : Fin n → Finset ι, (∏ i, value (U i) (X i)) * value W (parity X)) /
    (2 ^ Fintype.card ι) ^ n

/-- Convolution under symmetric difference on the Boolean cube. -/
def cubeConv (f g : Finset ι → ℝ) (X : Finset ι) : ℝ :=
  ∑ Y, f Y * g (Y ∆ X)

/-- Adding a point to the argument cannot increase the convolution. -/
theorem cubeConv_antitone {f g : Finset ι → ℝ} (hf : Antitone f) (hg : Antitone g) :
    Antitone (cubeConv f g) := by
  rw [antitone_iff_forall_insert_le]
  intro X i hi
  let s := (univ : Finset ι).erase i
  have hs : i ∉ s := notMem_erase _ _
  have he : (insert i s).powerset = univ := by
    rw [show insert i s = univ from insert_erase (mem_univ i), powerset_univ]
  unfold cubeConv
  rw [← he, sum_powerset_insert hs, sum_powerset_insert hs, ← sum_add_distrib,
    ← sum_add_distrib]
  refine sum_le_sum fun Y hY => ?_
  have hj := notMem_mono (mem_powerset.mp hY) hs
  have h : Y ∆ insert i X = insert i (Y ∆ X) ∧
      insert i Y ∆ X = insert i (Y ∆ X) ∧ insert i Y ∆ insert i X = Y ∆ X := by
    refine ⟨?_, ?_, ?_⟩ <;> ext j <;> by_cases hji : j = i
    all_goals simp [mem_symmDiff, hji, hi, hj]
  rw [h.1, h.2.1, h.2.2]
  have h₁ := sub_nonneg.mpr (hf (subset_insert i Y))
  have h₂ := sub_nonneg.mpr (hg (subset_insert i (Y ∆ X)))
  linarith only [mul_nonneg h₁ h₂]

/-- Clear the denominator and allow a fixed extra set to be toggled. -/
private def shifted (U : Fin n → Set (Finset ι)) (W : Set (Finset ι)) (S : Finset ι) : ℝ :=
  ∑ X : Fin n → Finset ι, (∏ i, value (U i) (X i)) * value W (parity X ∆ S)

private theorem shifted_zero (U : Fin 0 → Set (Finset ι)) (W : Set (Finset ι)) :
    shifted U W = value W := by
  ext S
  simp [shifted, parity, show (∅ : Finset ι) ∆ S = S from bot_symmDiff _]

private theorem shifted_succ (U : Fin (n + 1) → Set (Finset ι)) (W : Set (Finset ι)) :
    shifted U W = cubeConv (value (U 0)) (shifted (fun i => U i.succ) W) := by
  ext S
  unfold shifted cubeConv
  rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => Finset ι)).sum_comp,
    Fintype.sum_prod_type]
  refine sum_congr rfl fun Y _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun X _ => ?_
  simp [Fin.consEquiv, parity, List.ofFn_succ, Fin.prod_univ_succ, mul_assoc,
    symmDiff_assoc, symmDiff_left_comm]

omit [Fintype ι] [DecidableEq ι] in
private theorem value_antitone {U : Set (Finset ι)} (hu : IsLowerSet U) :
    Antitone (value U) := by
  intro X Y h
  by_cases hy : Y ∈ U
  · simp [value, hy, hu h hy]
  · by_cases hx : X ∈ U <;> simp [value, hx, hy]

private theorem shifted_antitone {U : Fin n → Set (Finset ι)} {W : Set (Finset ι)}
    (hu : ∀ i, IsLowerSet (U i)) (hw : IsLowerSet W) : Antitone (shifted U W) := by
  induction n with
  | zero =>
    rw [shifted_zero]
    exact value_antitone hw
  | succ n ih =>
    rw [shifted_succ]
    exact cubeConv_antitone (value_antitone (hu 0)) (ih (fun i => hu i.succ))

private theorem sum_xor (X : Finset ι) (f : Finset ι → ℝ) :
    (∑ Y, f (X ∆ Y)) = ∑ Y, f Y :=
  sum_nbij' (X ∆ ·) (X ∆ ·) (fun _ _ => mem_univ _) (fun _ _ => mem_univ _)
    (fun _ _ => symmDiff_symmDiff_cancel_left ..)
    (fun _ _ => symmDiff_symmDiff_cancel_left ..) (fun _ _ => rfl)

private theorem sum_shifted (U : Fin n → Set (Finset ι)) (W : Set (Finset ι)) :
    (∑ S, shifted U W S) = (∏ i, total univ (value (U i))) * total univ (value W) := by
  unfold shifted total
  rw [sum_comm, powerset_univ, Fintype.prod_sum, sum_mul]
  refine sum_congr rfl fun X _ => ?_
  rw [← mul_sum, sum_xor]

private theorem shifted_constant (U : Fin n → Set (Finset ι)) (W : Set (Finset ι))
    (h : W = Set.univ ∨ ∃ i, U i = Set.univ) (S T : Finset ι) :
    shifted U W S = shifted U W T := by
  rcases h with rfl | ⟨i, hi⟩
  · simp [shifted, value]
  induction n generalizing S T with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [shifted_succ]
    cases i using Fin.cases with
    | zero =>
      simp only [hi, cubeConv, show value (Set.univ : Set (Finset ι)) = fun _ => 1 by
        ext; simp [value], one_mul]
      simp_rw [symmDiff_comm _ S, symmDiff_comm _ T, sum_xor]
    | succ j =>
      unfold cubeConv
      exact sum_congr rfl fun Y _ =>
        congrArg (_ * ·) (ih (fun i => U i.succ) _ _ j hi)

private theorem average_shifted (U : Fin n → Set (Finset ι)) (W : Set (Finset ι)) :
    (∏ i, halfProb univ (U i)) * halfProb univ W =
      (∑ S, shifted U W S) / (2 ^ Fintype.card ι) ^ (n + 1) := by
  unfold halfProb
  rw [sum_shifted, prod_div_distrib, prod_const, card_univ, card_univ, Fintype.card_fin,
    div_mul_div_comm, pow_succ]

private theorem average_zero (U : Fin n → Set (Finset ι)) (W : Set (Finset ι)) :
    parityProb U W = (∑ _S : Finset ι, shifted U W ∅) / (2 ^ Fintype.card ι) ^ (n + 1) := by
  rw [sum_const, card_univ, Fintype.card_finset, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
    pow_succ', mul_div_mul_left _ _ (by positivity)]
  simp only [parityProb, shifted, show ∀ X : Finset ι, X ∆ ∅ = X from fun _ => symmDiff_bot _]

/-- Any `n` of the `n + 1` samples in the parity coupling are mutually independent.
Omitting a coordinate is encoded by imposing the full event there. -/
theorem parity_independent (U : Fin n → Set (Finset ι)) (W : Set (Finset ι))
    (h : W = Set.univ ∨ ∃ i, U i = Set.univ) :
    parityProb U W = (∏ i, halfProb univ (U i)) * halfProb univ W := by
  rw [average_shifted, average_zero]
  exact congrArg (· / _) (sum_congr rfl fun _ _ => shifted_constant U W h _ _)

/-- Gladkov and Pak, inequality (10) for `k = n + 1` decreasing events. -/
theorem parity_downward {U : Fin n → Set (Finset ι)} {W : Set (Finset ι)}
    (hu : ∀ i, IsLowerSet (U i)) (hw : IsLowerSet W) :
    (∏ i, halfProb univ (U i)) * halfProb univ W ≤ parityProb U W := by
  rw [average_shifted, average_zero]
  exact div_le_div_of_nonneg_right
    (sum_le_sum fun _ _ => shifted_antitone hu hw (empty_subset _)) (by positivity)

end TopComb.ColoredPercolation

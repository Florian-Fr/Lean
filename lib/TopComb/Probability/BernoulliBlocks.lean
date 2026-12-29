module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import TopComb.Probability.BernoulliSamples
import Mathlib.Analysis.Complex.Exponential

@[expose] public section

/-!
# Independent events on disjoint blocks of a random subset

`TopComb.FiniteSample.bernoulliMean p V f` is the expectation of `f S` for a random subset `S` of a
finite set `V` that contains each element independently with probability `p`. Functions that depend
on the traces of `S` on pairwise disjoint blocks `E i ⊆ V` are independent:

* `bernoulliMean_prod_of_pairwiseDisjoint`: the expectation of their product is the product of their
  expectations;
* `bernoulliProb_le_card_filter_le`: an exponential bound for the upper tail. If at most `N` events
  live on pairwise disjoint blocks and each has probability at most `q`, then at least `(q + δ) N`
  of them occur with probability at most `exp (-δ² N / 4)`.
* `exists_forall_not_of_sum_bernoulliProb_lt_one`: events whose probabilities have a sum below `1`
  are avoided by some sample.

The tail bound comes from the exponential moment with parameter `δ / 2`. Hoeffding's
inequality gives the stronger bound `exp (-2 δ² N)`.
-/

noncomputable section

open Finset

namespace TopComb.FiniteSample

variable {α ι : Type*} [DecidableEq α] {p : ℝ} {V : Finset α} {W : Finset ι} {E : ι → Finset α}

/-- **Independence over disjoint blocks**: if `F i S` depends only on `S ∩ E i`, for pairwise
disjoint sets `E i`, then the expectation of the product of the `F i` is the product of the
expectations. -/
theorem bernoulliMean_prod_of_pairwiseDisjoint (p : ℝ) (hE : ∀ i ∈ W, E i ⊆ V)
    (hd : (W : Set ι).PairwiseDisjoint E) {F : ι → Finset α → ℝ}
    (hF : ∀ i ∈ W, ∀ S, F i S = F i (S ∩ E i)) :
    bernoulliMean p V (fun S => ∏ i ∈ W, F i S) = ∏ i ∈ W, bernoulliMean p V (F i) := by
  classical
  induction W using Finset.induction_on with
  | empty => simp
  | insert a W ha ih =>
    rw [coe_insert, Set.pairwiseDisjoint_insert_of_notMem (by simpa using ha)] at hd
    rw [forall_mem_insert] at hE hF
    have ih := ih hE.2 hd.1 hF.2
    -- the other factors do not depend on the block of `a`
    have h1 : ∀ i ∈ W, ∀ S T, S ⊆ E a → F i (S ∪ T) = F i T := fun i hi S T hS => by
      rw [hF.2 i hi, hF.2 i hi T, union_inter_distrib_right,
        disjoint_iff_inter_eq_empty.1 ((hd.2 i hi).mono_left hS), empty_union]
    have h2 : bernoulliMean p V (fun S => ∏ i ∈ W, F i S) =
        bernoulliMean p (V \ E a) fun S => ∏ i ∈ W, F i S := by
      refine bernoulliMean_of_subset sdiff_subset fun S hS => prod_congr rfl fun i hi => ?_
      have h3 : S = S ∩ E a ∪ S ∩ (V \ E a) := by
        rw [← inter_union_distrib_left, union_sdiff_of_subset hE.1, inter_eq_left.2 hS]
      conv_lhs => rw [h3]
      exact h1 i hi _ _ inter_subset_right
    simp only [prod_insert ha]
    rw [← ih, h2, bernoulliMean_of_subset hE.1 fun S _ => hF.1 S]
    conv_lhs => rw [← union_sdiff_of_subset hE.1]
    rw [bernoulliMean_union disjoint_sdiff, mul_comm, ← bernoulliMean_const_mul]
    refine bernoulliMean_congr fun S hS => ?_
    rw [mul_comm, ← bernoulliMean_const_mul]
    refine bernoulliMean_congr fun T hT => ?_
    rw [prod_congr rfl fun i hi => h1 i hi S T hS, hF.1, union_inter_distrib_right,
      inter_eq_left.2 hS, disjoint_iff_inter_eq_empty.1 (subset_sdiff.1 hT).2, union_empty]

/-- **An upper tail bound for events on disjoint blocks.** Let `P i`, for `i ∈ W`, be events that
depend only on the traces of the random set on pairwise disjoint sets `E i`, each of probability at
most `q`, and let `|W| ≤ N`. Then at least `(q + δ) N` of the events occur with probability at most
`exp (-δ² N / 4)`. -/
theorem bernoulliProb_le_card_filter_le (hp : 0 ≤ p) (hp1 : p ≤ 1) (hE : ∀ i ∈ W, E i ⊆ V)
    (hd : (W : Set ι).PairwiseDisjoint E) {P : ι → Finset α → Prop}
    [∀ S, DecidablePred fun i => P i S]
    (hP : ∀ i ∈ W, ∀ S, P i S ↔ P i (S ∩ E i)) {q δ N : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hq : ∀ i ∈ W, bernoulliProb p V (P i) ≤ q) (hδ : 0 ≤ δ) (hδ2 : δ ≤ 2) (hN : #W ≤ N) :
    bernoulliProb p V (fun S => (q + δ) * N ≤ #{i ∈ W | P i S}) ≤ Real.exp (-(δ ^ 2 * N / 4)) := by
  have hN0 : 0 ≤ N := (Nat.cast_nonneg _).trans hN
  set t := δ / 2 with ht
  have ht0 : 0 ≤ t := by positivity
  have hexp : Real.exp t - 1 ≤ t + t ^ 2 := by
    have := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (x := t)
      (by rw [abs_of_nonneg ht0]; linarith))).2
    linarith
  set F : ι → Finset α → ℝ := fun i S => if P i S then Real.exp t else 1 with hFdef
  -- the exponential moment of one event
  have hF1 : ∀ i ∈ W, bernoulliMean p V (F i) ≤ Real.exp ((t + t ^ 2) * q) := fun i hi => by
    have h1 : bernoulliMean p V (F i) = 1 + (Real.exp t - 1) * bernoulliProb p V (P i) := by
      rw [bernoulliProb, ← bernoulliMean_const_mul, ← bernoulliMean_const p V 1,
        ← bernoulliMean_add, bernoulliMean_const]
      exact bernoulliMean_congr fun S _ => by simp only [hFdef]; split_ifs <;> ring
    have h2 : (Real.exp t - 1) * bernoulliProb p V (P i) ≤ (t + t ^ 2) * q :=
      mul_le_mul hexp (hq i hi) (bernoulliProb_nonneg hp hp1 _ _) (by positivity)
    rw [h1]
    linarith [Real.add_one_le_exp ((t + t ^ 2) * q)]
  have hF0 : ∀ i S, 0 ≤ F i S := fun i S => by
    simp only [hFdef]; split_ifs <;> positivity
  -- the indicator of the event is bounded by an exponential
  have h1 : bernoulliProb p V (fun S => (q + δ) * N ≤ #{i ∈ W | P i S}) ≤
      Real.exp (-(t * ((q + δ) * N))) * bernoulliMean p V fun S => ∏ i ∈ W, F i S := by
    rw [bernoulliProb, ← bernoulliMean_const_mul]
    refine bernoulliMean_mono hp hp1 fun S _ => ?_
    split_ifs with h
    · have h2 : ∏ i ∈ W, F i S = Real.exp (t * #{i ∈ W | P i S}) := by
        rw [mul_comm, Real.exp_nat_mul, ← prod_const, prod_filter]
      rw [h2, ← Real.exp_add, Real.one_le_exp_iff]
      linarith [mul_le_mul_of_nonneg_left h ht0]
    · exact mul_nonneg (Real.exp_pos _).le (prod_nonneg fun i _ => hF0 i S)
  refine h1.trans ?_
  rw [bernoulliMean_prod_of_pairwiseDisjoint p hE hd
    fun i hi S => if_congr (hP i hi S) rfl rfl]
  have h2 : ∏ i ∈ W, bernoulliMean p V (F i) ≤ Real.exp (N * ((t + t ^ 2) * q)) := by
    refine (prod_le_prod₀ (fun i _ => bernoulliMean_nonneg hp hp1 fun S _ => hF0 i S) hF1).trans ?_
    rw [prod_const, ← Real.exp_nat_mul]
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hN (by positivity))
  refine (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h3 : t ^ 2 * q * N ≤ t ^ 2 * 1 * N := by gcongr
  rw [ht] at h3 ⊢
  linear_combination h3

omit [DecidableEq α] in
/-- **The union bound for existence**: if the probabilities of finitely many events have a sum below
`1`, then some sample avoids all of them. -/
theorem exists_forall_not_of_sum_bernoulliProb_lt_one (hp : 0 ≤ p) (hp1 : p ≤ 1)
    {P : ι → Finset α → Prop} (h : ∑ i ∈ W, bernoulliProb p V (P i) < 1) :
    ∃ S ⊆ V, ∀ i ∈ W, ¬ P i S := by
  by_contra! hcon
  refine lt_irrefl (1 : ℝ) (lt_of_le_of_lt ?_ h)
  refine le_trans (le_of_eq ?_) (bernoulliProb_exists_le hp hp1 V W P)
  rw [← bernoulliMean_const p V 1, bernoulliProb]
  exact bernoulliMean_congr fun S hS => (ite_eq_left (hcon S hS)).symm

end TopComb.FiniteSample

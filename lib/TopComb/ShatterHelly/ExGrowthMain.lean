module

public import TopComb.ShatterHelly.ExGrowth
public import TopComb.ShatterHelly.ExDefs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Data.Nat.Choose.Sum

/-!
# Intersections of many open sets

Let `U_1, …, U_n` be open subsets of a space that is `d`-thin over a field `F`, for example of
`ℝ^d`, with `b_q(S) ≤ B` for all `S ≠ ∅` and `q` with `|S| + q ≤ d`. Then
`b_q(S) ≤ (e² - e) B |S|^(d-q) < 5 B |S|^(d-q)` for all `S ≠ ∅` and `0 ≤ q < d`, and these
homology groups are finite-dimensional.

The proof combines the two bounds of `TopComb.ShatterHelly.ExGrowth`:
`b_q(S) ≤ ∑_{∅ ≠ T ⊆ S} b_{q+|T|-1}(U^T)`, where the terms with `q + |T| > d` vanish by thinness,
and `b_{q+|T|-1}(U^T) ≤ ∑_{∅ ≠ W ⊆ T} b_{q+|T|-|W|}(W) ≤ (2^|T| - 1) B`.

## Main results

* `TopComb.ShatterHelly.betti_unionF_le_of_lowBetti`: the bound for the unions.
* `TopComb.ShatterHelly.betti_inter_le_growth`: **the bound `b_q(S) ≤ (e² - e) B |S|^(d-q)`**.
* `TopComb.ShatterHelly.betti_inter_lt_growth`: the bound `b_q(S) < 5 B |S|^(d-q)`.
-/

@[expose] public section

noncomputable section

open Finset Module CategoryTheory Limits

universe u

namespace TopComb.ShatterHelly

variable {F : Type u} [Field F] {X : Type u} [TopologicalSpace X] {n d B : ℕ}

/-- The unions in a thin space: `H_{q+|T|-1}(U^T)` is finite-dimensional, it vanishes if
`q + |T| > d`, and otherwise its dimension is at most `(2^|T| - 1) B`. -/
theorem betti_unionF_le_of_lowBetti (hX : IsThin F d X) {A : Fin n → Set X}
    (hA : ∀ i, IsOpen (A i)) (hAB : LowBettiLE F A d B) {T : Finset (Fin n)} (hT : T.Nonempty)
    (q : ℕ) :
    Module.Finite F (fieldHomology F (unionF A T) (q + T.card - 1)) ∧
      betti F (unionF A T) (q + T.card - 1) ≤
        if q + T.card ≤ d then (2 ^ T.card - 1) * B else 0 := by
  classical
  have hT1 : 1 ≤ T.card := card_pos.2 hT
  split_ifs with hqT
  · set m := q + T.card - 1 with hm
    obtain ⟨h1, h2⟩ := betti_unionF_le (K := F) T A hA hT m fun W hW hWne hWc =>
      hAB.1 W hWne _ (by omega)
    refine ⟨h1, h2.trans ?_⟩
    calc ∑ W ∈ T.powerset with (W.Nonempty ∧ W.card ≤ m + 1), betti F (inter A W) (m + 1 - W.card)
        ≤ ∑ W ∈ T.powerset with (W.Nonempty ∧ W.card ≤ m + 1), B :=
          sum_le_sum fun W hW => by
            have hWc := (mem_filter.1 hW).2.2
            exact hAB.2 W (mem_filter.1 hW).2.1 _ (by omega)
      _ = (T.powerset.filter fun W => W.Nonempty ∧ W.card ≤ m + 1).card * B := by
          rw [sum_const, smul_eq_mul]
      _ ≤ (2 ^ T.card - 1) * B := by
          refine Nat.mul_le_mul_right _ ?_
          have hsub : (T.powerset.filter fun W => W.Nonempty ∧ W.card ≤ m + 1) ⊆
              T.powerset.erase ∅ := fun W hW => by
            have := mem_filter.1 hW
            exact mem_erase.2 ⟨this.2.1.ne_empty, this.1⟩
          refine (card_le_card hsub).trans ?_
          rw [card_erase_of_mem (empty_mem_powerset T), card_powerset]
  · have hz : IsZero (fieldHomology F (unionF A T) (q + T.card - 1)) :=
      hX ⟨unionF A T, isOpen_unionF hA T⟩ (q + T.card - 1) (by omega)
    have : Subsingleton (fieldHomology F (unionF A T) (q + T.card - 1)) :=
      ModuleCat.subsingleton_of_isZero hz
    exact ⟨inferInstance, by rw [betti, finrank_zero_of_subsingleton]⟩

/-- `∑_{k ≤ N} (2^k - 1) / k! ≤ e² - e`. -/
theorem sum_two_pow_sub_one_div_le (N : ℕ) :
    ∑ k ∈ range N, ((2 : ℝ) ^ k - 1) / k.factorial ≤ Real.exp 2 - Real.exp 1 := by
  have h2 : HasSum (fun k : ℕ => (2 : ℝ) ^ k / k.factorial) (Real.exp 2) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp 2
  have h1 : HasSum (fun k : ℕ => (1 : ℝ) ^ k / k.factorial) (Real.exp 1) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp 1
  have h := h2.sub h1
  refine le_of_eq_of_le (sum_congr rfl fun k _ => ?_) (sum_le_hasSum _ (fun k _ => ?_) h)
  · rw [one_pow, sub_div]
  · rw [one_pow, ← sub_div]
    exact div_nonneg (sub_nonneg.2 (one_le_pow₀ (by norm_num))) (by positivity)

/-- `e² - e < 5`. -/
theorem exp_two_sub_exp_one_lt : Real.exp 2 - Real.exp 1 < 5 := by
  have h : Real.exp 2 = Real.exp 1 ^ 2 := by
    rw [← Real.exp_nat_mul]
    norm_num
  have h1 := Real.exp_one_lt_d9
  have h0 := Real.exp_one_gt_d9
  rw [h]
  nlinarith

/-- **Proposition (intersections of many open sets).** Let `U_1, …, U_n` be open subsets of a space
that is `d`-thin over the field `F`, for example of `ℝ^d`, such that `H_q(U_S; F)` has dimension at
most `B` for all `S ≠ ∅` and `q` with `|S| + q ≤ d`. Then for all `S ≠ ∅` and `0 ≤ q < d` the
homology `H_q(U_S; F)` is finite-dimensional and `b_q(S) ≤ (e² - e) B |S|^(d-q)`. -/
theorem betti_inter_le_growth (hX : IsThin F d X) {A : Fin n → Set X} (hA : ∀ i, IsOpen (A i))
    (hAB : LowBettiLE F A d B) {S : Finset (Fin n)} (hS : S.Nonempty) {q : ℕ} (hq : q < d) :
    Module.Finite F (fieldHomology F (inter A S) q) ∧
      (bettiInter F A S q : ℝ) ≤ (Real.exp 2 - Real.exp 1) * B * (S.card : ℝ) ^ (d - q) := by
  classical
  obtain ⟨h1, h2⟩ := betti_inter_le_sum (K := F) S A hA hS q fun T _ hT =>
    (betti_unionF_le_of_lowBetti hX hA hAB hT q).1
  refine ⟨h1, ?_⟩
  set s := S.card with hs
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast card_pos.2 hS
  let g : ℕ → ℕ := fun k => if k ≠ 0 ∧ q + k ≤ d then (2 ^ k - 1) * B else 0
  have h3 : bettiInter F A S q ≤ ∑ k ∈ range (s + 1), s.choose k * g k := by
    refine h2.trans ?_
    calc ∑ T ∈ S.powerset with T.Nonempty, betti F (unionF A T) (q + T.card - 1)
        ≤ ∑ T ∈ S.powerset with T.Nonempty, g T.card := by
          refine sum_le_sum fun T hT => ?_
          have hTne := (mem_filter.1 hT).2
          refine (betti_unionF_le_of_lowBetti hX hA hAB hTne q).2.trans (le_of_eq ?_)
          simp only [g, ne_eq, (card_pos.2 hTne).ne', not_false_eq_true, true_and]
      _ ≤ ∑ T ∈ S.powerset, g T.card := sum_le_sum_of_subset (filter_subset _ _)
      _ = ∑ k ∈ range (s + 1), s.choose k * g k := by
          rw [sum_powerset_apply_card]
          rfl
  have h4 : ∀ k ∈ range (s + 1), ((s.choose k * g k : ℕ) : ℝ) ≤
      (s : ℝ) ^ (d - q) * B * (((2 : ℝ) ^ k - 1) / k.factorial) := by
    intro k _
    have hk2 : (0 : ℝ) ≤ (2 : ℝ) ^ k - 1 := sub_nonneg.2 (one_le_pow₀ (by norm_num))
    by_cases hk : k ≠ 0 ∧ q + k ≤ d
    · have hg0 : g k = (2 ^ k - 1) * B := ite_eq_left_iff.2 fun h => absurd hk h
      have hg : (g k : ℝ) = ((2 : ℝ) ^ k - 1) * B := by
        rw [hg0]
        push_cast [Nat.one_le_two_pow]
        ring
      have hc : (s.choose k : ℝ) ≤ (s : ℝ) ^ k / k.factorial := Nat.choose_le_pow_div k s
      have hpow : (s : ℝ) ^ k ≤ (s : ℝ) ^ (d - q) := pow_le_pow_right₀ hs1 (by omega)
      push_cast
      rw [hg]
      calc (s.choose k : ℝ) * (((2 : ℝ) ^ k - 1) * B)
          ≤ (s : ℝ) ^ k / k.factorial * (((2 : ℝ) ^ k - 1) * B) :=
            mul_le_mul_of_nonneg_right hc (by positivity)
        _ ≤ (s : ℝ) ^ (d - q) / k.factorial * (((2 : ℝ) ^ k - 1) * B) := by
            gcongr
        _ = _ := by ring
    · have hg : g k = 0 := ite_eq_right_iff.2 fun h => absurd h hk
      rw [hg, mul_zero, Nat.cast_zero]
      positivity
  calc (bettiInter F A S q : ℝ) ≤ ((∑ k ∈ range (s + 1), s.choose k * g k : ℕ) : ℝ) := by
        exact_mod_cast h3
    _ = ∑ k ∈ range (s + 1), ((s.choose k * g k : ℕ) : ℝ) := by push_cast; rfl
    _ ≤ ∑ k ∈ range (s + 1), (s : ℝ) ^ (d - q) * B * (((2 : ℝ) ^ k - 1) / k.factorial) :=
        sum_le_sum h4
    _ = (s : ℝ) ^ (d - q) * B * ∑ k ∈ range (s + 1), ((2 : ℝ) ^ k - 1) / k.factorial := by
        rw [mul_sum]
    _ ≤ (s : ℝ) ^ (d - q) * B * (Real.exp 2 - Real.exp 1) :=
        mul_le_mul_of_nonneg_left (sum_two_pow_sub_one_div_le _) (by positivity)
    _ = _ := by ring

/-- **The bound `b_q(S) < 5 B |S|^(d-q)`**, under the hypotheses of `betti_inter_le_growth`, for
`B ≥ 1`. -/
theorem betti_inter_lt_growth (hX : IsThin F d X) {A : Fin n → Set X} (hA : ∀ i, IsOpen (A i))
    (hAB : LowBettiLE F A d B) (hB : 1 ≤ B) {S : Finset (Fin n)} (hS : S.Nonempty) {q : ℕ}
    (hq : q < d) : (bettiInter F A S q : ℝ) < 5 * B * (S.card : ℝ) ^ (d - q) := by
  refine (betti_inter_le_growth hX hA hAB hS hq).2.trans_lt ?_
  have hB' : (0 : ℝ) < B := by exact_mod_cast hB
  have hs : (0 : ℝ) < (S.card : ℝ) ^ (d - q) := pow_pos (by exact_mod_cast card_pos.2 hS) _
  have := exp_two_sub_exp_one_lt
  have : 0 < (B : ℝ) * (S.card : ℝ) ^ (d - q) := mul_pos hB' hs
  nlinarith

/-- **The case of `ℝ^d`.** For open subsets `U_1, …, U_n` of `ℝ^d`, `d ≥ 1`, with `b_q(S) ≤ B` for
all `S ≠ ∅` and `|S| + q ≤ d`, the homology `H_q(U_S; F)` is finite-dimensional and
`b_q(S) ≤ (e² - e) B |S|^(d-q) < 5 B |S|^(d-q)` for all `S ≠ ∅` and `0 ≤ q < d`. -/
theorem betti_inter_le_growth_euclidean {F : Type} [Field F] {n d B : ℕ} (hd : 1 ≤ d)
    (hB : 1 ≤ B) {A : Fin n → Set (EuclideanSpace ℝ (Fin d))} (hA : ∀ i, IsOpen (A i))
    (hAB : LowBettiLE F A d B) {S : Finset (Fin n)} (hS : S.Nonempty) {q : ℕ} (hq : q < d) :
    Module.Finite F (fieldHomology F (inter A S) q) ∧
      (bettiInter F A S q : ℝ) ≤ (Real.exp 2 - Real.exp 1) * B * (S.card : ℝ) ^ (d - q) ∧
      (bettiInter F A S q : ℝ) < 5 * B * (S.card : ℝ) ^ (d - q) := by
  have hX : IsThin F d (EuclideanSpace ℝ (Fin d)) :=
    isThin_normedSpace F _ (finrank_euclideanSpace_fin) hd
  obtain ⟨h1, h2⟩ := betti_inter_le_growth hX hA hAB hS hq
  exact ⟨h1, h2, betti_inter_lt_growth hX hA hAB hB hS hq⟩

end TopComb.ShatterHelly

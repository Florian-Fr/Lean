module

public import TopComb.Convex.MomentHyperplanes
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Set.Card

/-!
# The constant of the fractional Helly theorem is best possible

A family of `m` hyperplanes in general position in `ℝ^d` and `n - m` copies of `ℝ^d` has the
following intersection pattern: a subfamily has a common point if and only if it contains at most
`d` of the hyperplanes (`TopComb.exists_convex_family_inter_nonempty_iff`). Hence no point belongs
to more than `n - m + d` of the sets, and all but `C(m, d + 1)` of the subfamilies with `d + 1`
members have a common point.

`TopComb.exists_family_forall_ncard_lt`: **for `β > 1 - (1 - α)^{1/(d + 1)}` and all large `n` there
are `n` convex sets in `ℝ^d` such that at least `α · C(n, d + 1)` of the subfamilies with `d + 1`
members have a common point, but no point belongs to `β n` of the sets.** So the bound in
`TopComb.Leray.fractional_helly_of_convex` cannot be improved. The family has
`m = ⌊(1 - α)^{1/(d + 1)} n⌋` hyperplanes.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Section 8.1.
* G. Kalai, *Intersection patterns of convex sets*, Israel J. Math. 48 (1984), 161–174.
-/

public section

open Finset

namespace TopComb

/-- Hyperplanes in general position and copies of the whole space: for `m ≤ n` there are `n` convex
sets in `ℝ^d` such that a subfamily has a common point if and only if at most `d` of its members
have an index smaller than `m`. -/
theorem exists_convex_family_inter_nonempty_iff (d m n : ℕ) :
    ∃ F : Fin n → Set (Fin d → ℝ), (∀ i, Convex ℝ (F i)) ∧
      ∀ s : Finset (Fin n), (⋂ i ∈ s, F i).Nonempty ↔ #{i ∈ s | i.val < m} ≤ d := by
  classical
  refine ⟨fun i => if (i : ℕ) < m then momentHyperplane d (i : ℕ) else Set.univ, fun i => ?_,
    fun s => ?_⟩
  · dsimp only
    split_ifs
    exacts [convex_momentHyperplane _, convex_univ]
  · let e : Fin n ↪ ℝ := ⟨fun i => ((i : ℕ) : ℝ), fun i j h => Fin.ext (Nat.cast_injective h)⟩
    rw [← card_map e, ← momentHyperplane_inter_nonempty_iff]
    refine iff_of_eq (congrArg Set.Nonempty ?_)
    ext x
    simp only [Set.mem_iInter, mem_map, mem_filter, forall_exists_index, and_imp]
    constructor
    · rintro h _ i hi him rfl
      have h1 := h i hi
      rwa [ite_eq_left him] at h1
    · intro h i hi
      split_ifs with him
      exacts [h _ i hi him rfl, Set.mem_univ x]

/-- The binomial coefficients satisfy `C(m, k) n^k ≤ m^k C(n, k)` for `m ≤ n`. -/
theorem choose_mul_pow_le_pow_mul_choose {m n : ℕ} (h : m ≤ n) (k : ℕ) :
    m.choose k * n ^ k ≤ m ^ k * n.choose k := by
  have key : m.descFactorial k * n ^ k ≤ m ^ k * n.descFactorial k := by
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 : (m - k) * n ≤ m * (n - k) := by
        rw [Nat.sub_mul, Nat.mul_sub, mul_comm m k]
        exact Nat.sub_le_sub_left (Nat.mul_le_mul_left k h) _
      calc m.descFactorial (k + 1) * n ^ (k + 1)
          = ((m - k) * n) * (m.descFactorial k * n ^ k) := by
            rw [Nat.descFactorial_succ]; ring
        _ ≤ (m * (n - k)) * (m ^ k * n.descFactorial k) := Nat.mul_le_mul h1 ih
        _ = m ^ (k + 1) * n.descFactorial (k + 1) := by
            rw [Nat.descFactorial_succ]; ring
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose] at key
  refine Nat.le_of_mul_le_mul_left ?_ k.factorial_pos
  calc k.factorial * (m.choose k * n ^ k) = k.factorial * m.choose k * n ^ k := by ring
    _ ≤ m ^ k * (k.factorial * n.choose k) := key
    _ = k.factorial * (m ^ k * n.choose k) := by ring

/-- **The fractional Helly theorem with the constant `1 - (1 - α)^{1/(d + 1)}` is best possible**:
for every larger constant `β` and every sufficiently large `n` there are `n` convex sets in `ℝ^d`
such that at least `α · C(n, d + 1)` of the subfamilies of `d + 1` sets have a common point, while
every point belongs to fewer than `β n` of the sets. -/
theorem exists_family_forall_ncard_lt (d : ℕ) {α β : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hβ : 1 - (1 - α) ^ (1 / (d + 1 : ℝ)) < β) :
    ∃ N : ℕ, ∀ n ≥ N, d + 1 ≤ n ∧ ∃ F : Fin n → Set (Fin d → ℝ), (∀ i, Convex ℝ (F i)) ∧
      α * n.choose (d + 1) ≤
        {s : Finset (Fin n) | #s = d + 1 ∧ (⋂ i ∈ s, F i).Nonempty}.ncard ∧
      ∀ x, ({i | x ∈ F i}.ncard : ℝ) < β * n := by
  classical
  set γ : ℝ := (1 - α) ^ (1 / (d + 1 : ℝ)) with hγ
  have hγ0 : 0 ≤ γ := Real.rpow_nonneg (by linarith) _
  have hγ1 : γ ≤ 1 := Real.rpow_le_one (by linarith) (by linarith) (by positivity)
  have hγp : γ ^ (d + 1) = 1 - α := by
    rw [hγ, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    push_cast
    rw [one_div, inv_mul_cancel₀ (by positivity), Real.rpow_one]
  obtain ⟨N, hN⟩ := exists_nat_gt ((d + 1) / (β - (1 - γ)))
  have hpos : 0 < β - (1 - γ) := by linarith
  refine ⟨max N (d + 1), fun n hn => ⟨(le_max_right _ _).trans hn, ?_⟩⟩
  have hn0 : 0 < n := (Nat.succ_pos d).trans_le ((le_max_right _ _).trans hn)
  have hnN : (d + 1 : ℝ) < (β - (1 - γ)) * n := by
    rw [div_lt_iff₀ hpos] at hN
    have : (N : ℝ) ≤ n := by exact_mod_cast (le_max_left _ _).trans hn
    nlinarith
  set m := ⌊γ * n⌋₊ with hm
  have hmle : (m : ℝ) ≤ γ * n := Nat.floor_le (by positivity)
  have hmlt : γ * n < m + 1 := Nat.lt_floor_add_one _
  have hmn : m ≤ n := by
    have : (m : ℝ) ≤ n := hmle.trans (mul_le_of_le_one_left (by positivity) hγ1)
    exact_mod_cast this
  obtain ⟨F, hF, hiff⟩ := exists_convex_family_inter_nonempty_iff d m n
  have hcardm : #{i : Fin n | (i : ℕ) < m} = m := by
    rw [Fin.card_filter_val_lt, min_eq_right hmn]
  refine ⟨F, hF, ?_, fun x => ?_⟩
  · -- the subfamilies of `d + 1` hyperplanes are the only ones without a common point
    have hset : {s : Finset (Fin n) | #s = d + 1 ∧ (⋂ i ∈ s, F i).Nonempty} =
        ((powersetCard (d + 1) univ \ powersetCard (d + 1) {i : Fin n | (i : ℕ) < m} :
          Finset (Finset (Fin n))) : Set (Finset (Fin n))) := by
      ext s
      simp only [Set.mem_ofPred_eq, coe_sdiff, Set.mem_sdiff, mem_coe, mem_powersetCard,
        subset_univ, true_and, hiff]
      refine and_congr_right fun hs => ?_
      rw [← not_lt, not_iff_not, and_iff_left hs]
      constructor
      · intro h i hi
        have h1 : #{i ∈ s | i.val < m} = #s := le_antisymm (card_filter_le _ _) (by omega)
        exact mem_filter.2 ⟨mem_univ i, card_filter_eq_iff.1 h1 i hi⟩
      · intro h
        rw [filter_true_of_mem fun i hi => (mem_filter.1 (h hi)).2]
        omega
    rw [hset, Set.ncard_coe_finset, card_sdiff_of_subset
      (powersetCard_mono (subset_univ _)), card_powersetCard, card_powersetCard, card_univ,
      Fintype.card_fin, hcardm, Nat.cast_sub (Nat.choose_le_choose _ hmn)]
    have h1 : (m.choose (d + 1) : ℝ) * n ^ (d + 1) ≤ m ^ (d + 1) * n.choose (d + 1) := by
      exact_mod_cast choose_mul_pow_le_pow_mul_choose hmn (d + 1)
    have h2 : (m : ℝ) ^ (d + 1) ≤ (1 - α) * n ^ (d + 1) := by
      rw [← hγp, ← mul_pow]
      gcongr
    have hnp : (0 : ℝ) < (n : ℝ) ^ (d + 1) := by positivity
    have h3 : (m.choose (d + 1) : ℝ) ≤ (1 - α) * n.choose (d + 1) := by
      refine le_of_mul_le_mul_right (h1.trans ?_) hnp
      calc (m : ℝ) ^ (d + 1) * n.choose (d + 1) ≤ (1 - α) * n ^ (d + 1) * n.choose (d + 1) := by
            gcongr
        _ = _ := by ring
    linarith
  · have h1 : #{i | x ∈ F i} ≤ d + (n - m) := by
      have h2 := (hiff {i | x ∈ F i}).1 ⟨x, by simp⟩
      have h3 : #{i ∈ ({i | x ∈ F i} : Finset (Fin n)) | ¬ i.val < m} ≤ n - m := by
        calc _ ≤ #{i : Fin n | ¬ (i : ℕ) < m} :=
              card_le_card (filter_subset_filter _ (subset_univ _))
          _ = n - m := by
            have := card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
              fun i => (i : ℕ) < m
            rw [hcardm, card_univ, Fintype.card_fin] at this
            omega
      rw [← card_filter_add_card_filter_not (s := ({i | x ∈ F i} : Finset (Fin n)))
        fun i => (i : ℕ) < m]
      omega
    have h4 : {i | x ∈ F i}.ncard = #{i | x ∈ F i} := by
      rw [← Set.ncard_coe_finset]
      simp
    have h5 : (#{i | x ∈ F i} : ℝ) ≤ d + (n - m) := by
      rw [← Nat.cast_sub hmn]
      exact_mod_cast h1
    rw [h4]
    linarith

end TopComb

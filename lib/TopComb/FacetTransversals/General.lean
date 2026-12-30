module

public import TopComb.FacetTransversals.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TopComb.Combinatorics.CompleteMissingTuplesCounting
import TopComb.Convex.FractionalHellySharp

/-!
# An upper bound for transversal numbers of pure complexes

For a nonempty family of `m` facets of size `d ≥ 1` on `n` vertices, put
`r = n + 1 - T`, where `T` is the transversal number. Every `r`-set contains a facet.
The counting bound for Turán systems gives `n^d ≤ m r^d`, implying Theorem 3.1 of
I. Novik and H. Zheng, *Transversal numbers of simplicial polytopes, spheres, and
pure complexes*, arXiv:2407.19693.
-/

@[expose] public section

open Finset TopComb.HypergraphMatching

namespace TopComb.FacetTransversals

variable {α : Type*} {V : Finset α} {F : Finset (Finset α)} {d : ℕ}

/-- The counting bound for the complements of transversals. -/
theorem pow_card_le_mul_pow (hF : Uniform V d F) (hne : F.Nonempty) (hd : 0 < d) :
    #V ^ d ≤ #F * (#V + 1 - transversalNumber V F) ^ d := by
  classical
  obtain ⟨T, hT, hcard⟩ := exists_min_transversal hF hd
  obtain ⟨e, he⟩ := hne
  obtain ⟨x, -, hx⟩ := hT.2 e he
  have hpos := card_pos.2 (show T.Nonempty from ⟨x, hx⟩)
  have hle := card_le_card hT.1
  let r := #V + 1 - transversalNumber V F
  have hr : r ≤ #V := by unfold r; omega
  have hsys : IsTuranSystem V r d F := by
    refine ⟨fun A hA => mem_powersetCard.2 (hF A hA), fun R hR => ?_⟩
    obtain ⟨hsub, hsize⟩ := mem_powersetCard.1 hR
    by_contra! h
    have hcomp : IsTransversal V F (V \ R) := by
      refine ⟨sdiff_subset, fun A hA => ?_⟩
      obtain ⟨y, hy, hyR⟩ := Finset.not_subset.1 (h A hA)
      exact ⟨y, hy, mem_sdiff.2 ⟨(hF A hA).1 hy, hyR⟩⟩
    have := hcomp.number_le
    rw [card_sdiff_of_subset hsub, hsize] at this
    unfold r at this
    omega
  obtain ⟨hdr, hc⟩ := hsys.choose_le_card_mul_choose hr
  refine Nat.le_of_mul_le_mul_right ?_ (Nat.choose_pos (hdr.trans hr))
  calc
    #V ^ d * (#V).choose d = (#V).choose d * #V ^ d := mul_comm _ _
    _ ≤ (#F * r.choose d) * #V ^ d := Nat.mul_le_mul_right _ hc
    _ = #F * (r.choose d * #V ^ d) := mul_assoc _ _ _
    _ ≤ #F * (r ^ d * (#V).choose d) :=
      Nat.mul_le_mul_left _ (choose_mul_pow_le_pow_mul_choose hr d)
    _ = #F * r ^ d * (#V).choose d := (mul_assoc _ _ _).symm

/-- The upper bound of Theorem 3.1 of arXiv:2407.19693 with coefficient `1`. -/
theorem transversalNumber_le_sub_rpow (hF : Uniform V d F) (hd : 0 < d) :
    (transversalNumber V F : ℝ) ≤ #V + 1 - (#V : ℝ) * (#F : ℝ) ^ (-(1 : ℝ) / d) := by
  obtain ⟨T, hT, hcard⟩ := exists_min_transversal hF hd
  have ht : transversalNumber V F ≤ #V := hcard ▸ card_le_card hT.1
  have hd' : (d : ℝ) ≠ 0 := by positivity
  rcases F.eq_empty_or_nonempty with rfl | hne
  · rw [card_empty, Nat.cast_zero, Real.zero_rpow (div_ne_zero (by norm_num) hd'),
      mul_zero, sub_zero]
    exact (Nat.cast_le.2 ht).trans (le_add_of_nonneg_right zero_le_one)
  have hm : 0 < (#F : ℝ) := by exact_mod_cast card_pos.2 hne
  rw [le_sub_comm, ← Nat.cast_add_one, ← Nat.cast_sub (by omega)]
  refine le_of_pow_le_pow_left₀ hd.ne' (by positivity) ?_
  rw [mul_pow, ← Real.rpow_mul_natCast hm.le, div_mul_cancel₀ _ hd', Real.rpow_neg_one,
    ← div_eq_mul_inv, div_le_iff₀ hm, mul_comm]
  exact_mod_cast pow_card_le_mul_pow hF hne hd

/-- **Transversal number of a pure complex**, Theorem 3.1 of arXiv:2407.19693.
The estimate holds for every number of vertices. -/
theorem transversalNumber_le (hF : Uniform V d F) (hd : 2 ≤ d) :
    (transversalNumber V F : ℝ) ≤
      #V + 1 - 1 / Real.exp 1 * (#V : ℝ) * (#F : ℝ) ^ (-(1 : ℝ) / d) := by
  refine (transversalNumber_le_sub_rpow hF (by omega)).trans (sub_le_sub_left ?_ _)
  have h : 1 / Real.exp 1 ≤ 1 := by
    rw [div_le_iff₀ (Real.exp_pos _), one_mul]
    exact Real.one_le_exp zero_le_one
  gcongr
  exact mul_le_of_le_one_left (by positivity) h

end TopComb.FacetTransversals

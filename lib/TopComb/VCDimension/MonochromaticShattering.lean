module

public import Mathlib.Combinatorics.SetFamily.Shatter
public import Mathlib.Data.Set.Card
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Shattered sets with traces of one colour

Let the subsets of a set of `d` elements be coloured with at most `N` colours. If
`N (C(d, 0) + ⋯ + C(d, k - 1)) < 2 ^ d`, then there are `k` elements such that all `2 ^ k` subsets
of these elements are the traces of subsets of one colour. This is a consequence of the pigeonhole
principle and the Sauer–Shelah lemma. In applications a set `A` of points is shattered, the colour
of a subset `B` is the position of a point that belongs to `B`, and one passes to a smaller
shattered set for which all these positions agree.

## Main results

* `TopComb.VCDimension.exists_monochromatic_traces`: the statement above.
* `TopComb.VCDimension.sum_choose_quarter_lt`: the numerical condition for `d = 8 m`, `k = 2 m`, if
  the number of colours is at most `2 ^ m`, `m ≥ 1`.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Section 10.3, proof of Theorem 10.3.5.
-/

public section

open Finset

namespace TopComb.VCDimension

/-- **Shattered sets with traces of one colour.** Let the subsets of a set of `d` elements be
coloured with the colours from a set `T`, and let `|T| (C(d, 0) + ⋯ + C(d, k - 1)) < 2 ^ d`. Then
there are `k` elements `e 0, …, e (k - 1)` and for every subset `B` of `{0, …, k - 1}` a subset
`g B`, all of the same colour, that contains exactly the elements `e i` with `i ∈ B`. -/
theorem exists_monochromatic_traces {κ : Type*} {d k : ℕ} (c : Finset (Fin d) → κ) {T : Set κ}
    (hT : T.Finite) (hc : ∀ B, c B ∈ T)
    (h : T.ncard * ∑ i ∈ range k, d.choose i < 2 ^ d) :
    ∃ (e : Fin k ↪ Fin d) (g : Finset (Fin k) → Finset (Fin d)),
      (∀ B i, e i ∈ g B ↔ i ∈ B) ∧ ∀ B B', c (g B) = c (g B') := by
  classical
  obtain ⟨y, -, hy⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to (s := univ)
    (t := hT.toFinset) (f := c) (n := ∑ i ∈ range k, d.choose i)
    (fun B _ => hT.mem_toFinset.2 (hc B)) (by
      rwa [← Set.ncard_eq_toFinset_card T hT, card_univ, Fintype.card_finset, Fintype.card_fin])
  set 𝒜 : Finset (Finset (Fin d)) := {B | c B = y} with h𝒜
  obtain ⟨S, hS, hk⟩ : ∃ S, 𝒜.Shatters S ∧ k ≤ #S := by
    by_contra! hlt
    refine absurd (hy.trans_le (card_le_card_shatterer 𝒜)) (not_lt.2 ?_)
    have h1 : 𝒜.shatterer ⊆ (range k).biUnion fun i => univ.powersetCard i := fun S hS =>
      mem_biUnion.2 ⟨#S, mem_range.2 (hlt S (mem_shatterer.1 hS)), by simp⟩
    refine (card_le_card h1).trans (card_biUnion_le.trans_eq ?_)
    simp
  obtain ⟨S', hS', hcard⟩ := exists_subset_card_eq hk
  have hS2 := hS.mono_right hS'
  let e := S'.orderEmbOfFin hcard
  have hmem (i) : e i ∈ S' := S'.orderEmbOfFin_mem hcard i
  have key (B : Finset (Fin k)) : ∃ U, c U = y ∧ ∀ i, e i ∈ U ↔ i ∈ B := by
    obtain ⟨U, hU, h2⟩ := hS2 (t := B.map e.toEmbedding) fun x hx => by
      obtain ⟨i, -, rfl⟩ := mem_map.1 hx
      exact hmem i
    refine ⟨U, (mem_filter.1 hU).2, fun i => ?_⟩
    have h3 := Finset.ext_iff.1 h2 (e i)
    rw [mem_inter, and_iff_right (hmem i)] at h3
    exact h3.trans (mem_map' _)
  choose g hg1 hg2 using key
  exact ⟨e.toEmbedding, g, hg2, fun B B' => (hg1 B).trans (hg1 B').symm⟩

/-- The numerical condition of `exists_monochromatic_traces` for at most `2 ^ m` colours and a
quarter of the elements. -/
theorem sum_choose_quarter_lt {m N : ℕ} (hm : 1 ≤ m) (hN : N ≤ 2 ^ m) :
    N * ∑ i ∈ range (2 * m), (8 * m).choose i < 2 ^ (8 * m) := by
  -- the sum is at most `3 ^ (2 m) (4 / 3) ^ (8 m)`
  have h1 : 3 ^ (6 * m) * ∑ i ∈ range (2 * m), (8 * m).choose i ≤ 4 ^ (8 * m) := by
    calc 3 ^ (6 * m) * ∑ i ∈ range (2 * m), (8 * m).choose i
        ≤ ∑ i ∈ range (2 * m), 3 ^ (8 * m - i) * (8 * m).choose i := by
          rw [mul_sum]
          refine sum_le_sum fun i hi => ?_
          have := mem_range.1 hi
          gcongr 3 ^ ?_ * _
          omega
      _ ≤ ∑ i ∈ range (8 * m + 1), 3 ^ (8 * m - i) * (8 * m).choose i :=
          sum_le_sum_of_subset (range_subset_range.2 (by omega))
      _ = 4 ^ (8 * m) := by
          have := add_pow (1 : ℕ) 3 (8 * m)
          simpa using this.symm
  have h2 : N * 4 ^ (8 * m) < 3 ^ (6 * m) * 2 ^ (8 * m) := by
    calc N * 4 ^ (8 * m) ≤ 2 ^ m * 4 ^ (8 * m) := by gcongr
      _ = (2 * 4 ^ 8) ^ m := by rw [mul_pow, pow_mul]
      _ < (3 ^ 6 * 2 ^ 8) ^ m := Nat.pow_lt_pow_left (by norm_num) (by omega)
      _ = 3 ^ (6 * m) * 2 ^ (8 * m) := by rw [mul_pow, pow_mul, pow_mul]
  refine lt_of_mul_lt_mul_left (a := 3 ^ (6 * m)) ?_ (Nat.zero_le _)
  calc 3 ^ (6 * m) * (N * ∑ i ∈ range (2 * m), (8 * m).choose i)
      = N * (3 ^ (6 * m) * ∑ i ∈ range (2 * m), (8 * m).choose i) := by ring
    _ ≤ N * 4 ^ (8 * m) := by gcongr
    _ < _ := h2

end TopComb.VCDimension

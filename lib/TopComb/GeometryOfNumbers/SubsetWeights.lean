module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.Rearrangement
public import Mathlib.Algebra.Order.Star.Real

/-!
# Weights of finite sets of natural numbers

For a finite set `S = {s_1 < ⋯ < s_k}` of natural numbers let `gapWeight S` be the product of the
numbers `1 / (s_j - s_{j-1})`, where `s_0 = -1`. So the numbers `s + 1`, `s ∈ S`, are the indices
`1, 2, …` of the source below.

* `gapWeight`, `gapWeight_insert`: the weight and its recursion;
* `layerSum a k m`: the sum of `gapWeight S * ∏ s ∈ S, a s` over the sets `S` with `k` elements and
  the largest element `m - 1`, as a recursive function;
* `sum_powersetCard_gapWeight`: the relation between these sums and sums over finite sets;
* `mul_layerSum_le`, `mul_layerSum_one`: `m * layerSum a k m ≤ k * a (m - 1) * ∑ j < m, …` for a
  nonincreasing sequence `a`, with equality for the constant sequence `1`.

## References

* J. Wang, F. Xue, *Bounds for lattice points in terms of volume and successive minima*
  (arXiv:2610.41125), Section 5.
-/

@[expose] public section

open Finset

namespace TopComb.GeometryOfNumbers

/-! ### Weights -/

/-- The number `s' + 1` for the largest element `s' < s` of `S`, and `0` if there is none. -/
def gapStart (S : Finset ℕ) (s : ℕ) : ℕ := (S.filter (· < s)).sup (· + 1)

/-- **The weight of a finite set** `{s_1 < ⋯ < s_k}` of natural numbers: the product of the numbers
`1 / (s_j - s_{j-1})`, where `s_0 = -1`. -/
noncomputable def gapWeight (S : Finset ℕ) : ℝ := ∏ s ∈ S, ((s : ℝ) + 1 - gapStart S s)⁻¹

@[simp] theorem gapWeight_empty : gapWeight ∅ = 1 := by simp [gapWeight]

theorem gapStart_le (S : Finset ℕ) (s : ℕ) : gapStart S s ≤ s :=
  Finset.sup_le fun _ ht => (Finset.mem_filter.1 ht).2

theorem gapWeight_pos (S : Finset ℕ) : 0 < gapWeight S := by
  refine Finset.prod_pos fun s _ => inv_pos.2 ?_
  have : (gapStart S s : ℝ) ≤ s := by exact_mod_cast gapStart_le S s
  linarith

theorem gapWeight_insert {S : Finset ℕ} {m : ℕ} (h : ∀ s ∈ S, s < m) :
    gapWeight (insert m S) = gapWeight S * ((m : ℝ) + 1 - (S.sup (· + 1) : ℕ))⁻¹ := by
  have hm : m ∉ S := fun h1 => (h m h1).false
  rw [gapWeight, Finset.prod_insert hm, mul_comm, gapWeight]
  congr 1
  · refine Finset.prod_congr rfl fun s hs => ?_
    rw [gapStart, Finset.filter_insert, ite_eq_right (h s hs).not_gt, gapStart]
  · rw [gapStart, Finset.filter_insert, ite_eq_right (lt_irrefl m), Finset.filter_true_of_mem h]

/-! ### Sums with a fixed largest element -/

/-- The sum of `gapWeight S * ∏ s ∈ S, a s` over the sets `S` with `k` elements and the largest
element `m - 1` (for `k = 0`: the value `1` at `m = 0`, and `0` otherwise). -/
noncomputable def layerSum (a : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, m => if m = 0 then 1 else 0
  | _ + 1, 0 => 0
  | k + 1, m + 1 => a m * ∑ j ∈ range (m + 1), layerSum a k j / (m + 1 - j)

variable {a : ℕ → ℝ}

theorem layerSum_succ_zero (a : ℕ → ℝ) (k : ℕ) : layerSum a (k + 1) 0 = 0 := by rw [layerSum]

theorem layerSum_succ_succ (a : ℕ → ℝ) (k m : ℕ) :
    layerSum a (k + 1) (m + 1) = a m * ∑ j ∈ range (m + 1), layerSum a k j / (m + 1 - j) := by
  rw [layerSum]

theorem layerSum_zero_left (a : ℕ → ℝ) (m : ℕ) : layerSum a 0 m = if m = 0 then 1 else 0 := by
  rw [layerSum]

theorem layerSum_nonneg (ha : ∀ i, 0 ≤ a i) (k m : ℕ) : 0 ≤ layerSum a k m := by
  induction k generalizing m with
  | zero => rw [layerSum_zero_left]; split_ifs <;> norm_num
  | succ k ih =>
    cases m with
    | zero => rw [layerSum_succ_zero]
    | succ m =>
      rw [layerSum_succ_succ]
      refine mul_nonneg (ha m) (Finset.sum_nonneg fun j hj => div_nonneg (ih j) ?_)
      have : (j : ℝ) ≤ m := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
      linarith

private theorem sum_powersetCard_range_succ (k m : ℕ) (f : Finset ℕ → ℝ) :
    ∑ S ∈ powersetCard (k + 1) (range (m + 1)), f S =
      ∑ S ∈ powersetCard (k + 1) (range m), f S +
        ∑ S ∈ powersetCard k (range m), f (insert m S) := by
  have h1 : m ∉ range m := by simp
  have h2 : ∀ S ∈ powersetCard k (range m), m ∉ S := fun S hS h =>
    h1 ((mem_powersetCard.1 hS).1 h)
  rw [range_add_one, powersetCard_succ_insert h1, sum_union, sum_image]
  · intro S hS T hT h
    have := congrArg (fun U => erase U m) h
    simpa [erase_insert (h2 S hS), erase_insert (h2 T hT)] using this
  · refine disjoint_left.2 fun S hS hS' => ?_
    obtain ⟨T, _, rfl⟩ := mem_image.1 hS'
    exact h1 ((mem_powersetCard.1 hS).1 (mem_insert_self m T))

/-- Sums over the sets with `k` elements, arranged by the largest element. -/
theorem sum_powersetCard_gapWeight (a : ℕ → ℝ) (k n : ℕ) (g : ℕ → ℝ) :
    ∑ S ∈ powersetCard k (range n), gapWeight S * (∏ s ∈ S, a s) * g (S.sup (· + 1)) =
      ∑ j ∈ range (n + 1), layerSum a k j * g j := by
  induction k generalizing n g with
  | zero =>
    simp [layerSum_zero_left]
  | succ k ih =>
    induction n with
    | zero =>
      have h : powersetCard (k + 1) (∅ : Finset ℕ) = ∅ := powersetCard_eq_empty.2 (by simp)
      simp [layerSum_succ_zero, h]
    | succ n ihn =>
      rw [sum_powersetCard_range_succ, ihn, sum_range_succ _ (n + 1)]
      congr 1
      rw [layerSum_succ_succ]
      have h1 : ∀ S ∈ powersetCard k (range n), ∀ s ∈ S, s < n := fun S hS s hs =>
        mem_range.1 ((mem_powersetCard.1 hS).1 hs)
      have h2 : ∀ S ∈ powersetCard k (range n),
          gapWeight (insert n S) * (∏ s ∈ insert n S, a s) * g ((insert n S).sup (· + 1)) =
            a n * g (n + 1) * (gapWeight S * (∏ s ∈ S, a s) *
              (fun j : ℕ => ((n : ℝ) + 1 - j)⁻¹) (S.sup (· + 1))) := fun S hS => by
        have h3 : n ∉ S := fun h => (h1 S hS n h).false
        have h4 : (insert n S).sup (· + 1) = n + 1 := by
          rw [sup_insert]
          exact sup_eq_left.2 (Finset.sup_le fun s hs => by have := h1 S hS s hs; omega)
        rw [gapWeight_insert (h1 S hS), prod_insert h3, h4]
        ring
      rw [sum_congr rfl h2, ← mul_sum, ih n fun j : ℕ => ((n : ℝ) + 1 - j)⁻¹]
      simp only [div_eq_mul_inv]
      ring

/-! ### The comparison -/

/-- The reflection of the coefficients: for a nonincreasing sequence `a`. -/
private theorem sum_div_reflect_le (ha : Antitone a) (i N : ℕ) :
    ∑ u ∈ range N, a (i + u) / (N - u) ≤ ∑ u ∈ range N, a (i + u) / (u + 1) := by
  rw [← Fin.sum_univ_eq_sum_range (fun u => a (i + u) / (N - u)),
    ← Fin.sum_univ_eq_sum_range (fun u => a (i + u) / ((u : ℝ) + 1))]
  have h1 : Monovary (fun u : Fin N => a (i + u)) (fun u : Fin N => ((u : ℝ) + 1)⁻¹) := by
    intro u v huv
    refine ha ?_
    have h2 := (inv_lt_inv₀ (by positivity) (by positivity)).1 huv
    have h3 : ((v : ℕ) : ℝ) < (u : ℕ) := by linarith
    have h4 : (v : ℕ) < u := by exact_mod_cast h3
    omega
  refine le_trans (le_of_eq ?_)
    ((h1.sum_mul_comp_perm_le_sum_mul (σ := Fin.revPerm)).trans_eq ?_)
  · refine Finset.sum_congr rfl fun u _ => ?_
    have h2 : ((Fin.rev u : ℕ) : ℝ) + 1 = N - u := by
      rw [Fin.val_rev, Nat.cast_sub u.2]; push_cast; ring
    rw [Fin.revPerm_apply, h2, div_eq_mul_inv]
  · exact Finset.sum_congr rfl fun u _ => (div_eq_mul_inv _ _).symm

private theorem sum_div_reflect_one (i N : ℕ) :
    ∑ u ∈ range N, (fun _ : ℕ => (1 : ℝ)) (i + u) / (N - u) =
      ∑ u ∈ range N, (fun _ : ℕ => (1 : ℝ)) (i + u) / (u + 1) := by
  rw [← sum_range_reflect]
  refine Finset.sum_congr rfl fun u hu => ?_
  have h1 := mem_range.1 hu
  have h2 : ((N - 1 - u : ℕ) : ℝ) = N - 1 - u := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
  rw [h2]
  congr 1
  ring

/-- The induction for the comparison, for a relation `r` that is `≤` or `=`. -/
private theorem rel_layerSum (r : ℝ → ℝ → Prop) (hrefl : ∀ x, r x x)
    (htrans : ∀ x y z, r x y → r y z → r x z)
    (hadd : ∀ x y z w, r x y → r z w → r (x + z) (y + w))
    (hmul : ∀ c x y, 0 ≤ c → r x y → r (c * x) (c * y)) (ha0 : ∀ i, 0 ≤ a i)
    (href : ∀ i N, r (∑ u ∈ range N, a (i + u) / (N - u)) (∑ u ∈ range N, a (i + u) / (u + 1)))
    (k m : ℕ) : r ((m + 1) * layerSum a (k + 1) (m + 1))
      ((k + 1) * a m * ∑ j ∈ range (m + 1), layerSum a k j) := by
  have hsum (s : Finset ℕ) (f g : ℕ → ℝ) (h : ∀ i ∈ s, r (f i) (g i)) :
      r (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
    induction s using Finset.induction_on with
    | empty => simpa using hrefl 0
    | insert i s hi ih =>
      rw [sum_insert hi, sum_insert hi]
      exact hadd _ _ _ _ (h i (mem_insert_self i s)) (ih fun j hj => h j (mem_insert_of_mem hj))
  induction k generalizing m with
  | zero =>
    have h1 : (m : ℝ) + 1 ≠ 0 := by positivity
    have h2 : ((m : ℝ) + 1) * layerSum a (0 + 1) (m + 1) =
        (((0 : ℕ) : ℝ) + 1) * a m * ∑ j ∈ range (m + 1), layerSum a 0 j := by
      rw [layerSum_succ_succ, sum_range_succ', sum_range_succ']
      simp only [layerSum_zero_left]
      simp
      field_simp
    rw [h2]; exact hrefl _
  | succ k ih =>
    -- the terms `j * layerSum a (k + 1) j`
    have h1 (j : ℕ) (hj : j ∈ range (m + 1)) :
        (m + 1) * (layerSum a (k + 1) j / (m + 1 - j)) =
          layerSum a (k + 1) j + j * layerSum a (k + 1) j / (m + 1 - j) := by
      have h2 : (j : ℝ) ≤ m := by exact_mod_cast Nat.lt_succ_iff.1 (mem_range.1 hj)
      have h3 : (m : ℝ) + 1 - j ≠ 0 := by linarith
      field_simp
      ring
    have h2 : (m + 1) * layerSum a (k + 1 + 1) (m + 1) =
        a m * (∑ j ∈ range (m + 1), layerSum a (k + 1) j +
          ∑ l ∈ range m, (l + 1) * layerSum a (k + 1) (l + 1) / (m - l)) := by
      rw [layerSum_succ_succ, mul_left_comm, mul_sum, sum_congr rfl h1, sum_add_distrib]
      congr 2
      rw [sum_range_succ']
      simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_mul, zero_div, add_zero]
      refine sum_congr rfl fun l _ => ?_
      congr 1
      ring
    have h3 : r (∑ l ∈ range m, (l + 1) * layerSum a (k + 1) (l + 1) / (m - l))
        (∑ l ∈ range m, (k + 1) * a l * (∑ i ∈ range (l + 1), layerSum a k i) / (m - l)) := by
      refine hsum _ _ _ fun l hl => ?_
      have h4 : (l : ℝ) + 1 ≤ m := by exact_mod_cast mem_range.1 hl
      have h5 : 0 ≤ ((m : ℝ) - l)⁻¹ := inv_nonneg.2 (by linarith)
      have := hmul _ _ _ h5 (ih l)
      simpa only [div_eq_mul_inv, mul_comm (((m : ℝ) - l)⁻¹)] using this
    -- exchange of the sums
    have hswap (f : ℕ → ℕ → ℝ) : ∑ l ∈ range m, ∑ i ∈ range (l + 1), f i l =
        ∑ i ∈ range m, ∑ u ∈ range (m - i), f i (i + u) := by
      rw [sum_sigma', sum_sigma']
      refine sum_nbij' (fun p => ⟨p.2, p.1 - p.2⟩) (fun p => ⟨p.1 + p.2, p.1⟩) ?_ ?_ ?_ ?_ ?_ <;>
        simp only [mem_sigma, mem_range, Sigma.forall] <;> intro p q h
      · omega
      · omega
      · rw [Nat.add_sub_cancel' (by omega)]
      · rw [Nat.add_sub_cancel_left]
      · rw [Nat.add_sub_cancel' (by omega)]
    have h4 : ∑ l ∈ range m, (k + 1) * a l * (∑ i ∈ range (l + 1), layerSum a k i) / (m - l) =
        (k + 1) * ∑ i ∈ range m, layerSum a k i *
          ∑ u ∈ range (m - i), a (i + u) / (((m - i : ℕ) : ℝ) - u) := by
      have h5 (l : ℕ) : (k + 1) * a l * (∑ i ∈ range (l + 1), layerSum a k i) / (m - l) =
          (k + 1) * ∑ i ∈ range (l + 1), layerSum a k i * (a l / (m - l)) := by
        rw [← sum_mul]; ring
      rw [sum_congr rfl fun l _ => h5 l, ← mul_sum, hswap]
      congr 1
      refine sum_congr rfl fun i hi => ?_
      rw [mul_sum]
      refine sum_congr rfl fun u _ => ?_
      rw [Nat.cast_sub (mem_range.1 hi).le]; push_cast
      rw [sub_sub]
    have h5 : ∑ j ∈ range (m + 1), layerSum a (k + 1) j =
        ∑ i ∈ range m, layerSum a k i * ∑ u ∈ range (m - i), a (i + u) / ((u : ℝ) + 1) := by
      rw [sum_range_succ', layerSum_succ_zero, add_zero]
      have h6 (l : ℕ) : layerSum a (k + 1) (l + 1) =
          ∑ i ∈ range (l + 1), layerSum a k i * (a l / (l + 1 - i)) := by
        rw [layerSum_succ_succ, mul_sum]
        exact sum_congr rfl fun i _ => by ring
      rw [sum_congr rfl fun l _ => h6 l, hswap]
      refine sum_congr rfl fun i _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun u _ => ?_
      push_cast
      congr 2
      ring
    have h6 : r (∑ l ∈ range m, (l + 1) * layerSum a (k + 1) (l + 1) / (m - l))
        ((k + 1) * ∑ j ∈ range (m + 1), layerSum a (k + 1) j) := by
      refine htrans _ _ _ h3 ?_
      rw [h4, h5]
      refine hmul _ _ _ (by positivity) (hsum _ _ _ fun i _ => ?_)
      exact hmul _ _ _ (layerSum_nonneg ha0 k i) (href i (m - i))
    rw [h2]
    have h7 : ((k + 1 : ℕ) + 1 : ℝ) * a m * ∑ j ∈ range (m + 1), layerSum a (k + 1) j =
        a m * (∑ j ∈ range (m + 1), layerSum a (k + 1) j +
          (k + 1) * ∑ j ∈ range (m + 1), layerSum a (k + 1) j) := by push_cast; ring
    rw [h7]
    exact hmul _ _ _ (ha0 m) (hadd _ _ _ _ (hrefl _) h6)

/-- The comparison of consecutive degrees for a nonincreasing nonnegative sequence. -/
theorem mul_layerSum_le (ha : Antitone a) (ha0 : ∀ i, 0 ≤ a i) (k m : ℕ) :
    (m + 1) * layerSum a (k + 1) (m + 1) ≤
      (k + 1) * a m * ∑ j ∈ range (m + 1), layerSum a k j :=
  rel_layerSum (· ≤ ·) (fun _ => le_rfl) (fun _ _ _ => le_trans) (fun _ _ _ _ => add_le_add)
    (fun _ _ _ hc h => mul_le_mul_of_nonneg_left h hc) ha0 (sum_div_reflect_le ha) k m

/-- The comparison of consecutive degrees is an equality for the constant sequence `1`. -/
theorem mul_layerSum_one (k m : ℕ) :
    (m + 1) * layerSum (fun _ => 1) (k + 1) (m + 1) =
      (k + 1) * ∑ j ∈ range (m + 1), layerSum (fun _ => 1) k j := by
  have h := rel_layerSum (a := fun _ => 1) (· = ·) (fun _ => rfl) (fun _ _ _ => Eq.trans)
    (fun _ _ _ _ h h' => by rw [h, h']) (fun _ _ _ _ h => by rw [h]) (fun _ => zero_le_one)
    sum_div_reflect_one k m
  simpa using h

end TopComb.GeometryOfNumbers

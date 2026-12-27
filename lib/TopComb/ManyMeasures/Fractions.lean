module

public import TopComb.ManyMeasures.PositiveParts
public import Mathlib.Algebra.Order.Floor.Semiring

/-!
# Convex partitions in which every part has a fraction of many measures

Let `μ j` be `m` finite measures on `ℝ^d` with densities and `μ j (ℝ^d) > 0`. The theorems of this
file give partitions of `ℝ^d` into `n` convex parts `C i` such that for every part the inequality
`μ j (C i) ≥ ε μ j (ℝ^d)` holds for at least `c` of the `m` measures. They are results of
P. V. M. Blagojević, N. Palić, P. Soberón, G. M. Ziegler, *Cutting a part from many measures*,
arXiv:1710.05118, with the following numbers.

* `exists_isConvexPartition_card_fraction`: **Theorem 1.9**, for `m ≥ n (c - d) + d` and
  `ε = 1 / (n ((n - 1) (⌈c / d⌉ - 1) + 1))`; the inequality `ε ≥ d / (c n²)` is
  `div_le_fraction`, and `exists_isConvexPartition_card_fraction_div` is the theorem with the
  fraction `d / (c n²)`;
* `exists_isConvexPartition_card_prescribed_fraction`: **Theorem 1.10, first part**, for a
  prescribed fraction `0 < α < 1 / n` and `m ≥ (c - d) (1 - α) / (1 / n - α) + d - 1`;
* `exists_isConvexPartition_card_prescribed_fraction_of_eq_intCast`: **Theorem 1.10, second part**:
  if `(1 - α) / (1 / n - α)` is an integer, then `m ≥ (c - d) (1 - α) / (1 / n - α)` suffices;
* `exists_isConvexPartition_card_fraction_two_mul_sub_one`: the example after Theorem 1.10, for
  `α = 1 / (2 n - 1)` and `m ≥ 2 n (c - d)`.

As in the paper, the measures are divided into `d` blocks, the sums of the normalized measures of
the blocks are divided equally, and the quantitative pigeonhole principle
`le_card_filter_le_of_le_sum` is applied to every block and every part.
-/

@[expose] public section

open MeasureTheory Finset

namespace TopComb.ManyMeasures

variable {J : Type*} {d n c m : ℕ}

/-- Let `M k` and `r k ≤ M k` be natural numbers for `k` in `Fin d` with
`r k - 1 + ε (M k - r k + 1) ≤ M k / n`. For at least `∑ k, M k` measures there is a convex
partition into `n` parts such that every part has at least the fraction `ε` of at least `∑ k, r k`
measures. -/
theorem exists_isConvexPartition_card_fraction_of_blocks [Fintype J] (hd : 1 ≤ d) (hn : 1 ≤ n)
    {ε : ℝ} (hε : ε ≤ 1) {r M : Fin d → ℕ} (hr : ∀ k, r k ≤ M k)
    (hM : ∀ k, (r k : ℝ) - 1 + ε * (M k - r k + 1) ≤ M k / n) (hJ : ∑ k, M k ≤ Fintype.card J)
    (μ : J → Measure (EuclideanSpace ℝ (Fin d))) [∀ j, IsFiniteMeasure (μ j)]
    (hμ : ∀ j, μ j ≪ volume) (h₀ : ∀ j, 0 < μ j Set.univ) :
    ∃ C : Fin n → Set (EuclideanSpace ℝ (Fin d)), IsConvexPartition C ∧
      ∀ i, ∑ k, r k ≤ #{j | ε * (μ j).real Set.univ ≤ (μ j).real (C i)} := by
  obtain ⟨I, -, hI, hcard⟩ := exists_disjoint_subsets_card_eq (t := (univ : Finset J)) (m := M)
    (by rwa [card_univ])
  obtain ⟨C, hC, -, h⟩ := exists_isConvexPartition_blocks (S := Empty) hd hn (by simp) μ hμ h₀ I
    (fun _ => 0) fun _ => Measure.AbsolutelyContinuous.zero _
  refine ⟨C, hC, fun i => sum_le_card_filter_of_disjoint hI fun k => ?_⟩
  refine (le_card_filter_le_of_le_sum (s := I k) (ε := ε)
    (x := fun j => (μ j).real (C i) / (μ j).real Set.univ) (fun j _ =>
      div_le_one_of_le₀ (measureReal_mono (Set.subset_univ _)) measureReal_nonneg)
    ((hr k).trans (hcard k).ge) hε ?_).trans
    (card_le_card (monotone_filter_right _ fun j _ hj => ?_))
  · rw [h, hcard]
    exact hM k
  · exact (le_div_iff₀ (measureReal_univ_pos (h₀ j))).1 hj

/-! ### The fraction for the smallest number of measures -/

/-- The inequality `d / (c n²) ≤ 1 / (n ((n - 1) (⌈c / d⌉ - 1) + 1))` in Theorem 1.9 of
arXiv:1710.05118. -/
theorem div_le_fraction (hd : 1 ≤ d) (hn : 1 ≤ n) (hc : d ≤ c) :
    (d / (c * n ^ 2) : ℝ) ≤ 1 / (n * ((n - 1) * (⌈(c / d : ℝ)⌉₊ - 1) + 1)) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hc' : (d : ℝ) ≤ c := by exact_mod_cast hc
  have h₁ : (1 : ℝ) ≤ c / d := (one_le_div hd').2 hc'
  have h₂ : (⌈(c / d : ℝ)⌉₊ : ℝ) - 1 < c / d := by
    linarith [Nat.ceil_lt_add_one (a := (c / d : ℝ)) (by positivity)]
  have h₃ : (1 : ℝ) ≤ ⌈(c / d : ℝ)⌉₊ := h₁.trans (Nat.le_ceil _)
  have h₄ : (n - 1 : ℝ) * (⌈(c / d : ℝ)⌉₊ - 1) + 1 ≤ n * (c / d) := by
    nlinarith [mul_le_mul_of_nonneg_left h₂.le (sub_nonneg.2 hn')]
  have h₅ : (0 : ℝ) < (n - 1) * (⌈(c / d : ℝ)⌉₊ - 1) + 1 := by
    nlinarith [mul_nonneg (sub_nonneg.2 hn') (sub_nonneg.2 h₃)]
  have h₆ : (d / (c * n ^ 2) : ℝ) = 1 / (n * (n * (c / d))) := by
    have : (0 : ℝ) < c := hd'.trans_le hc'
    field_simp
  rw [h₆]
  exact one_div_le_one_div_of_le (by positivity) (by gcongr)

/-- **Theorem 1.9** of P. V. M. Blagojević, N. Palić, P. Soberón, G. M. Ziegler, *Cutting a part
from many measures* (arXiv:1710.05118). Let `d ≥ 1`, `n ≥ 1`, `c ≥ d` and `m ≥ n (c - d) + d`, and
let `μ j` be `m` finite measures on `ℝ^d` with densities and `μ j (ℝ^d) > 0`. There is a partition
of `ℝ^d` into `n` convex parts such that every part has at least the fraction
`1 / (n ((n - 1) (⌈c / d⌉ - 1) + 1))` of at least `c` of the measures. (The paper has `d ≥ 2`,
`n ≥ 2` and `m = n (c - d) + d`.) -/
theorem exists_isConvexPartition_card_fraction (hd : 1 ≤ d) (hn : 1 ≤ n) (hc : d ≤ c)
    (hm : n * (c - d) + d ≤ m) (μ : Fin m → Measure (EuclideanSpace ℝ (Fin d)))
    [∀ j, IsFiniteMeasure (μ j)] (hμ : ∀ j, μ j ≪ volume) (h₀ : ∀ j, 0 < μ j Set.univ) :
    ∃ C : Fin n → Set (EuclideanSpace ℝ (Fin d)), IsConvexPartition C ∧
      ∀ i, c ≤ #{j | 1 / (n * ((n - 1) * (⌈(c / d : ℝ)⌉₊ - 1) + 1)) * (μ j).real Set.univ ≤
        (μ j).real (C i)} := by
  obtain ⟨r, hr, hr'⟩ := exists_fin_sum_eq_balanced hd (c - d)
  have hsum : ∑ k, (r k + 1) = c := by
    rw [sum_add_distrib, hr]
    simp
    lia
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hN (k) : (r k : ℝ) ≤ ⌈(c / d : ℝ)⌉₊ - 1 := by
    have h₁ : (r k : ℝ) < c / d := by
      rw [lt_div_iff₀ hd']
      exact_mod_cast (hr' k).2.trans_eq (Nat.sub_add_cancel hc)
    have h₂ : r k + 1 ≤ ⌈(c / d : ℝ)⌉₊ := Nat.lt_ceil.2 h₁
    have h₃ : (r k : ℝ) + 1 ≤ ⌈(c / d : ℝ)⌉₊ := by exact_mod_cast h₂
    linarith
  set N : ℝ := ⌈(c / d : ℝ)⌉₊ - 1
  have hN₀ : 0 ≤ N := (Nat.cast_nonneg _).trans (hN ⟨0, hd⟩)
  have h₁ : 1 ≤ (n - 1) * N + 1 := by nlinarith [mul_nonneg (sub_nonneg.2 hn') hN₀]
  have h₂ : 1 ≤ n * ((n - 1) * N + 1) := by nlinarith
  have h₃ (k) : ((r k + 1 : ℕ) : ℝ) - 1 + 1 / (n * ((n - 1) * N + 1)) *
      ((n * r k + 1 : ℕ) - (r k + 1 : ℕ) + 1) ≤ (n * r k + 1 : ℕ) / n := by
    have h₄ : 1 / (n * ((n - 1) * N + 1)) * ((n - 1) * r k + 1) ≤ (1 / n : ℝ) := by
      have h₅ := mul_le_mul_of_nonneg_left (hN k) (sub_nonneg.2 hn')
      rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by linarith) (by linarith), one_mul,
        mul_comm]
      gcongr
    push_cast
    rw [add_div, mul_div_cancel_left₀ _ (by linarith : (n : ℝ) ≠ 0)]
    linarith
  obtain ⟨C, hC, h⟩ := exists_isConvexPartition_card_fraction_of_blocks hd hn
    (ε := 1 / (n * ((n - 1) * N + 1))) (r := fun k => r k + 1) (M := fun k => n * r k + 1)
    (div_le_one_of_le₀ h₂ (by linarith))
    (fun k => Nat.add_le_add_right (Nat.le_mul_of_pos_left _ hn) 1) h₃
    (by
      rw [sum_add_distrib, ← mul_sum, hr]
      simpa using hm) μ hμ h₀
  exact ⟨C, hC, fun i => hsum.symm.trans_le (h i)⟩

/-- **Theorem 1.9** of arXiv:1710.05118 with the simpler fraction `d / (c n²)`: under the hypotheses
of `exists_isConvexPartition_card_fraction` there is a partition of `ℝ^d` into `n` convex parts such
that every part has at least the fraction `d / (c n²)` of at least `c` of the measures. -/
theorem exists_isConvexPartition_card_fraction_div (hd : 1 ≤ d) (hn : 1 ≤ n) (hc : d ≤ c)
    (hm : n * (c - d) + d ≤ m) (μ : Fin m → Measure (EuclideanSpace ℝ (Fin d)))
    [∀ j, IsFiniteMeasure (μ j)] (hμ : ∀ j, μ j ≪ volume) (h₀ : ∀ j, 0 < μ j Set.univ) :
    ∃ C : Fin n → Set (EuclideanSpace ℝ (Fin d)), IsConvexPartition C ∧
      ∀ i, c ≤ #{j | (d / (c * n ^ 2) : ℝ) * (μ j).real Set.univ ≤ (μ j).real (C i)} := by
  obtain ⟨C, hC, h⟩ := exists_isConvexPartition_card_fraction hd hn hc hm μ hμ h₀
  exact ⟨C, hC, fun i => (h i).trans (card_le_card (monotone_filter_right _ fun j _ hj =>
    (mul_le_mul_of_nonneg_right (div_le_fraction hd hn hc) measureReal_nonneg).trans hj))⟩

/-! ### Prescribed fractions -/

/-- Theorem 1.10 for given sizes `M k` of the blocks, where `r k ≥ 2`, the sum of the `r k` is `c`,
and `M k ≥ (r k - 1) (1 - α) / (1 / n - α)`. -/
theorem exists_isConvexPartition_card_prescribed_fraction_aux (hd : 1 ≤ d) (hn : 2 ≤ n) {α : ℝ}
    (hα₀ : 0 < α) (hα : α < 1 / n) {r M : Fin d → ℕ} (hr : ∀ k, 2 ≤ r k)
    (hM : ∀ k, (r k - 1 : ℝ) * ((1 - α) / (1 / n - α)) ≤ M k) (hm : ∑ k, M k ≤ m)
    (μ : Fin m → Measure (EuclideanSpace ℝ (Fin d))) [∀ j, IsFiniteMeasure (μ j)]
    (hμ : ∀ j, μ j ≪ volume) (h₀ : ∀ j, 0 < μ j Set.univ) :
    ∃ C : Fin n → Set (EuclideanSpace ℝ (Fin d)), IsConvexPartition C ∧
      ∀ i, ∑ k, r k ≤ #{j | α * (μ j).real Set.univ ≤ (μ j).real (C i)} := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hα' : 0 < 1 / n - α := sub_pos.2 hα
  have hn₁ : (1 / n : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le two_pos hn'
  refine exists_isConvexPartition_card_fraction_of_blocks hd (by lia) (by linarith) (fun k => ?_)
    (fun k => ?_) (by simpa using hm) μ hμ h₀
  · have hr' : (2 : ℝ) ≤ r k := by exact_mod_cast hr k
    have hq : 2 ≤ (1 - α) / (1 / n - α) := by
      rw [le_div_iff₀ hα']
      linarith
    have h₁ := hM k
    rw [← Nat.cast_le (α := ℝ)]
    nlinarith
  · have h₁ := hM k
    rw [← mul_div_assoc, div_le_iff₀ hα'] at h₁
    rw [div_eq_mul_one_div (M k : ℝ)]
    linarith

/-- **Theorem 1.10, first part**, of P. V. M. Blagojević, N. Palić, P. Soberón, G. M. Ziegler,
*Cutting a part from many measures* (arXiv:1710.05118). Let `d ≥ 1`, `n ≥ 2`, `c ≥ 2 d`,
`0 < α < 1 / n` and `m ≥ (c - d) (1 - α) / (1 / n - α) + d - 1`, and let `μ j` be `m` finite
measures on `ℝ^d` with densities and `μ j (ℝ^d) > 0`. There is a partition of `ℝ^d` into `n` convex
parts such that every part has at least the fraction `α` of at least `c` of the measures. (The paper
has `d ≥ 2`.) -/
theorem exists_isConvexPartition_card_prescribed_fraction (hd : 1 ≤ d) (hn : 2 ≤ n)
    (hc : 2 * d ≤ c) {α : ℝ} (hα₀ : 0 < α) (hα : α < 1 / n)
    (hm : (c - d) * ((1 - α) / (1 / n - α)) + d - 1 ≤ m)
    (μ : Fin m → Measure (EuclideanSpace ℝ (Fin d))) [∀ j, IsFiniteMeasure (μ j)]
    (hμ : ∀ j, μ j ≪ volume) (h₀ : ∀ j, 0 < μ j Set.univ) :
    ∃ C : Fin n → Set (EuclideanSpace ℝ (Fin d)), IsConvexPartition C ∧
      ∀ i, c ≤ #{j | α * (μ j).real Set.univ ≤ (μ j).real (C i)} := by
  obtain ⟨r, hr, hr'⟩ := exists_fin_sum_eq_balanced hd c
  have hr₂ (k) : 2 ≤ r k := ((Nat.le_div_iff_mul_le hd).2 hc).trans (hr' k).1
  set q : ℝ := (1 - α) / (1 / n - α)
  have hq : 0 ≤ q := by
    have : (1 / n : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast (by lia : 1 ≤ n)) (by positivity)
    exact div_nonneg (by linarith) (by linarith)
  have hpos (k) : 0 ≤ (r k - 1 : ℝ) * q := by
    have : (2 : ℝ) ≤ r k := by exact_mod_cast hr₂ k
    exact mul_nonneg (by linarith) hq
  obtain ⟨C, hC, h⟩ := exists_isConvexPartition_card_prescribed_fraction_aux hd hn hα₀ hα hr₂
    (M := fun k => ⌈(r k - 1 : ℝ) * q⌉₊) (fun k => Nat.le_ceil _) (by
      have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
      have h₁ : ∑ k, (⌈(r k - 1 : ℝ) * q⌉₊ : ℝ) < ∑ k, ((r k - 1 : ℝ) * q + 1) :=
        sum_lt_sum_of_nonempty univ_nonempty fun k _ => Nat.ceil_lt_add_one (hpos k)
      have h₂ : ∑ k, ((r k - 1 : ℝ) * q + 1) = (c - d) * q + d := by
        rw [sum_add_distrib, ← sum_mul, sum_sub_distrib, ← Nat.cast_sum, hr]
        simp
      have h₃ : ((∑ k, ⌈(r k - 1 : ℝ) * q⌉₊ : ℕ) : ℝ) < (m + 1 : ℕ) := by
        push_cast
        linarith
      exact Nat.lt_succ_iff.1 (by exact_mod_cast h₃)) μ hμ h₀
  exact ⟨C, hC, fun i => hr.symm.trans_le (h i)⟩

/-- **Theorem 1.10, second part**, of P. V. M. Blagojević, N. Palić, P. Soberón, G. M. Ziegler,
*Cutting a part from many measures* (arXiv:1710.05118). If `(1 - α) / (1 / n - α)` is an integer,
then the conclusion of `exists_isConvexPartition_card_prescribed_fraction` holds for
`m ≥ (c - d) (1 - α) / (1 / n - α)` measures. -/
theorem exists_isConvexPartition_card_prescribed_fraction_of_eq_intCast (hd : 1 ≤ d) (hn : 2 ≤ n)
    (hc : 2 * d ≤ c) {α : ℝ} (hα₀ : 0 < α) (hα : α < 1 / n) {z : ℤ}
    (hz : (1 - α) / (1 / n - α) = z) (hm : (c - d) * ((1 - α) / (1 / n - α)) ≤ m)
    (μ : Fin m → Measure (EuclideanSpace ℝ (Fin d))) [∀ j, IsFiniteMeasure (μ j)]
    (hμ : ∀ j, μ j ≪ volume) (h₀ : ∀ j, 0 < μ j Set.univ) :
    ∃ C : Fin n → Set (EuclideanSpace ℝ (Fin d)), IsConvexPartition C ∧
      ∀ i, c ≤ #{j | α * (μ j).real Set.univ ≤ (μ j).real (C i)} := by
  obtain ⟨r, hr, hr'⟩ := exists_fin_sum_eq_balanced hd c
  have hr₂ (k) : 2 ≤ r k := ((Nat.le_div_iff_mul_le hd).2 hc).trans (hr' k).1
  have hz₀ : 0 ≤ z := by
    have : (1 / n : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast (by lia : 1 ≤ n)) (by positivity)
    have h := div_nonneg (a := 1 - α) (b := 1 / n - α) (by linarith) (by linarith)
    rw [hz] at h
    exact_mod_cast h
  lift z to ℕ using hz₀
  have hrc (k) : ((r k - 1 : ℕ) : ℝ) = r k - 1 := by
    rw [Nat.cast_sub (by linarith [hr₂ k]), Nat.cast_one]
  obtain ⟨C, hC, h⟩ := exists_isConvexPartition_card_prescribed_fraction_aux hd hn hα₀ hα hr₂
    (M := fun k => (r k - 1) * z) (fun k => by rw [hz, Nat.cast_mul, hrc, Int.cast_natCast]) (by
      rw [← Nat.cast_le (α := ℝ), Nat.cast_sum]
      simp only [Nat.cast_mul, hrc]
      rw [← sum_mul, sum_sub_distrib, ← Nat.cast_sum, hr]
      rw [hz, Int.cast_natCast] at hm
      simpa using hm) μ hμ h₀
  exact ⟨C, hC, fun i => hr.symm.trans_le (h i)⟩

/-- **The example after Theorem 1.10** of arXiv:1710.05118, for the fraction `α = 1 / (2 n - 1)`.
For `d ≥ 1`, `n ≥ 2`, `c ≥ 2 d` and `m ≥ 2 n (c - d)` measures there is a partition of `ℝ^d` into
`n` convex parts such that every part has at least the fraction `1 / (2 n - 1)` of at least `c` of
the measures. -/
theorem exists_isConvexPartition_card_fraction_two_mul_sub_one (hd : 1 ≤ d) (hn : 2 ≤ n)
    (hc : 2 * d ≤ c) (hm : 2 * n * (c - d) ≤ m)
    (μ : Fin m → Measure (EuclideanSpace ℝ (Fin d))) [∀ j, IsFiniteMeasure (μ j)]
    (hμ : ∀ j, μ j ≪ volume) (h₀ : ∀ j, 0 < μ j Set.univ) :
    ∃ C : Fin n → Set (EuclideanSpace ℝ (Fin d)), IsConvexPartition C ∧
      ∀ i, c ≤ #{j | (1 / (2 * n - 1) : ℝ) * (μ j).real Set.univ ≤ (μ j).real (C i)} := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h₁ : (0 : ℝ) < 2 * n - 1 := by linarith
  have h₂ : (0 : ℝ) < n - 1 := by linarith
  have hα : (1 / (2 * n - 1) : ℝ) < 1 / n := one_div_lt_one_div_of_lt (by linarith) (by linarith)
  have hq : (1 - 1 / (2 * n - 1)) / (1 / n - 1 / (2 * n - 1)) = ((2 * n : ℤ) : ℝ) := by
    rw [div_eq_iff (sub_pos.2 hα).ne']
    push_cast
    field_simp
    ring
  refine exists_isConvexPartition_card_prescribed_fraction_of_eq_intCast hd hn hc (by positivity)
    hα hq ?_ μ hμ h₀
  rw [hq]
  have h₃ : ((2 * n * (c - d) : ℕ) : ℝ) ≤ m := by exact_mod_cast hm
  push_cast [Nat.cast_sub (by lia : d ≤ c)] at h₃ ⊢
  linarith

end TopComb.ManyMeasures

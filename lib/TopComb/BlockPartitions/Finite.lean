module

public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Data.Nat.Find
public import Mathlib.Algebra.BigOperators.Intervals

/-!
# Partitions of finite sequences into blocks of almost equal size

A sequence `a 0, …, a (n - 1)` is cut into `k` blocks of consecutive elements, where empty blocks
are allowed. Such a partition is given by its cut points `0 = c 0 ≤ c 1 ≤ ⋯ ≤ c k = n`, and block
`i` consists of the elements `a m` with `c i ≤ m < c (i + 1)`. The results are from I. Bárány,
V. S. Grinberg, *Block Partitions of Sequences*, arXiv:1308.2452.

* `IsBlockPartition n k c`: the sequence `c` is the sequence of cut points of a partition of
  `{0, …, n - 1}` into `k` blocks; every element lies in exactly one block
  (`IsBlockPartition.existsUnique_mem`).
* `exists_isBlockPartition_forall_abs_sub_le_one`: for a function of blocks that is zero on empty
  blocks and grows by at most one if an element is added, some partition into `k` blocks has values
  that differ by at most one.
* `exists_blockSum_le_add_one`: if `a m ∈ [0, 1]` for all `m`, then some partition into `k` blocks
  has sums that differ by at most one. The constant is best possible
  (`exists_blockSum_one_add_one_le`).
* `exists_blockSum_le_add_one_of_sum_nonneg`: the same for `a m ≤ 1` with nonnegative total sum;
  `exists_blockSum_le_add_one_of_abs_le_one`: the same for `a m ∈ [-1, 1]`.
* `exists_norm_blockSum_le_add_one`: the same for the `ℓ_p` norms of the sums of nonnegative vectors
  of norm at most one.

## Proof

The partition is found without an algorithm: choose a partition whose smallest value `m` is as large
as possible. The partition that greedily takes blocks as long as possible with value at most `m + 1`
then exhausts the sequence with `k` blocks. By induction on `i`, every cut point between the two
partitions is reached by `i` blocks with values in `[m, m + 1]`.
-/

@[expose] public section

open Finset
open scoped ENNReal

namespace TopComb.BlockPartitions

/-- The numbers `c 0, …, c k` are the cut points of a partition of the sequence of the elements
`0, …, n - 1` into `k` blocks of consecutive elements. Block `i` consists of the elements `m` with
`c i ≤ m < c (i + 1)`, for `i < k`, and can be empty. The values of `c` after `k` are not used. -/
structure IsBlockPartition (n k : ℕ) (c : ℕ → ℕ) : Prop where
  zero : c 0 = 0
  last : c k = n
  le_succ : ∀ i < k, c i ≤ c (i + 1)

/-- The sum of the elements of block `i` of the partition of the sequence `a` with cut points
`c`. -/
def blockSum {E : Type*} [AddCommMonoid E] (a : ℕ → E) (c : ℕ → ℕ) (i : ℕ) : E :=
  ∑ m ∈ Ico (c i) (c (i + 1)), a m

/-- Conditions (i) and (ii) in Section 4 of arXiv:1308.2452 for a function `s` of the blocks of a
sequence of `n` elements. The value of the block of the elements `m` with `i ≤ m < j` is `s i j`. It
is zero for empty blocks, nonnegative, and grows by at most one if an element is added at one of the
ends. -/
structure IsMonotoneSize (n : ℕ) (s : ℕ → ℕ → ℝ) : Prop where
  self : ∀ i ≤ n, s i i = 0
  nonneg : ∀ i j, i ≤ j → j ≤ n → 0 ≤ s i j
  le_right : ∀ i j, i ≤ j → j < n → s i j ≤ s i (j + 1)
  right_le : ∀ i j, i ≤ j → j < n → s i (j + 1) ≤ s i j + 1
  le_left : ∀ i j, i < j → j ≤ n → s (i + 1) j ≤ s i j
  left_le : ∀ i j, i < j → j ≤ n → s i j ≤ s (i + 1) j + 1

namespace IsBlockPartition

variable {n k : ℕ} {c : ℕ → ℕ}

theorem mono (h : IsBlockPartition n k c) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ k) : c i ≤ c j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact (ih (by omega)).trans (h.le_succ j (by omega))

theorem le (h : IsBlockPartition n k c) {i : ℕ} (hi : i ≤ k) : c i ≤ n :=
  (h.mono hi le_rfl).trans h.last.le

/-- Every element of the sequence lies in exactly one block. -/
theorem existsUnique_mem (h : IsBlockPartition n k c) {m : ℕ} (hm : m < n) :
    ∃! i, i < k ∧ c i ≤ m ∧ m < c (i + 1) := by
  classical
  have hex : ∃ j, j ≤ k ∧ m < c j := ⟨k, le_rfl, by rwa [h.last]⟩
  obtain ⟨hk, hlt⟩ := Nat.find_spec hex
  have hpos : Nat.find hex ≠ 0 := fun h0 => by
    rw [h0, h.zero] at hlt
    omega
  obtain ⟨i, hi⟩ := Nat.exists_eq_add_one_of_ne_zero hpos
  rw [hi] at hk hlt
  have hle : c i ≤ m := by
    by_contra! hcon
    exact Nat.find_min hex (m := i) (by omega) ⟨by omega, hcon⟩
  refine ⟨i, ⟨by omega, hle, hlt⟩, fun j ⟨hj, hj1, hj2⟩ => ?_⟩
  rcases lt_trichotomy j i with hji | hji | hji
  · have := h.mono (i := j + 1) (j := i) hji (by omega)
    omega
  · exact hji
  · have := h.mono (i := i + 1) (j := j) hji hj.le
    omega

/-- There is a partition into `k` blocks for every positive `k`. -/
theorem exists_of_pos (n : ℕ) (hk : 0 < k) : ∃ c, IsBlockPartition n k c :=
  ⟨fun i => if i = 0 then 0 else n, by simp, by simp [hk.ne'], fun i _ => by
    by_cases hi : i = 0 <;> simp [hi]⟩

/-- The sums of the blocks add up to the sum of the sequence. -/
theorem sum_blockSum {E : Type*} [AddCommMonoid E] (h : IsBlockPartition n k c) (a : ℕ → E) :
    ∑ i ∈ range k, blockSum a c i = ∑ m ∈ range n, a m := by
  have key : ∀ j ≤ k, ∑ i ∈ range j, blockSum a c i = ∑ m ∈ range (c j), a m := by
    intro j
    induction j with
    | zero => simp [h.zero]
    | succ j ih =>
      intro hj
      rw [sum_range_succ, ih (by omega), blockSum, sum_range_add_sum_Ico _ (h.le_succ j hj)]
  rw [key k le_rfl, h.last]

end IsBlockPartition

/-! ### Functions of blocks that grow by at most one -/

namespace IsMonotoneSize

variable {n k : ℕ} {s : ℕ → ℕ → ℝ}

theorem mono_right (hs : IsMonotoneSize n s) {i j j' : ℕ} (hij : i ≤ j) (hj : j ≤ j')
    (hn : j' ≤ n) : s i j ≤ s i j' := by
  induction j', hj using Nat.le_induction with
  | base => exact le_rfl
  | succ l hl ih => exact (ih (by omega)).trans (hs.le_right i l (by omega) (by omega))

theorem mono_left (hs : IsMonotoneSize n s) {i i' j : ℕ} (hi : i ≤ i') (hij : i' ≤ j)
    (hn : j ≤ n) : s i' j ≤ s i j := by
  induction i', hi using Nat.le_induction with
  | base => exact le_rfl
  | succ l hl ih => exact (hs.le_left l j (by omega) hn).trans (ih (by omega))

/-- Some partition into `k` blocks has the largest possible smallest value. -/
theorem exists_max_min (hk : 0 < k) (s : ℕ → ℕ → ℝ) :
    ∃ m c, IsBlockPartition n k c ∧ (∀ i < k, m ≤ s (c i) (c (i + 1))) ∧
      ∀ d, IsBlockPartition n k d → ∃ i < k, s (d i) (d (i + 1)) ≤ m := by
  classical
  let V : Finset ℝ := ((range (n + 1)) ×ˢ (range (n + 1))).image fun p => s p.1 p.2
  let M : Finset ℝ := {v ∈ V | ∃ c, IsBlockPartition n k c ∧ ∀ i < k, v ≤ s (c i) (c (i + 1))}
  have hM : ∀ d, IsBlockPartition n k d → ∃ i < k, s (d i) (d (i + 1)) ∈ M := by
    intro d hd
    obtain ⟨i, hi, hmin⟩ := exists_min_image (range k) (fun i => s (d i) (d (i + 1)))
      ⟨0, mem_range.2 hk⟩
    rw [mem_range] at hi
    refine ⟨i, hi, mem_filter.2 ⟨mem_image.2 ⟨(d i, d (i + 1)), ?_, rfl⟩, d, hd,
      fun j hj => hmin j (mem_range.2 hj)⟩⟩
    have h1 := hd.le (i := i) hi.le
    have h2 := hd.le (i := i + 1) hi
    simp only [mem_product, mem_range]
    omega
  obtain ⟨c₀, hc₀⟩ := IsBlockPartition.exists_of_pos n hk
  obtain ⟨i₀, -, hi₀⟩ := hM c₀ hc₀
  obtain ⟨m, hm, hmax⟩ := exists_max_image M id ⟨_, hi₀⟩
  obtain ⟨-, c, hc, hcm⟩ := mem_filter.1 hm
  exact ⟨m, c, hc, hcm, fun d hd => (hM d hd).imp fun i hi => ⟨hi.1, hmax _ hi.2⟩⟩

/-- The end of the longest block that begins at `p` and has value at most `t`. -/
noncomputable def blockEnd (n : ℕ) (s : ℕ → ℕ → ℝ) (t : ℝ) (p : ℕ) : ℕ :=
  open Classical in Nat.findGreatest (fun q => p ≤ q ∧ s p q ≤ t) n

theorem blockEnd_spec (hs : IsMonotoneSize n s) {t : ℝ} (ht : 0 ≤ t) {p : ℕ} (hp : p ≤ n) :
    p ≤ blockEnd n s t p ∧ s p (blockEnd n s t p) ≤ t := by
  classical
  exact Nat.findGreatest_spec (P := fun q => p ≤ q ∧ s p q ≤ t) hp
    ⟨le_rfl, (hs.self p hp).trans_le ht⟩

theorem blockEnd_le (n : ℕ) (s : ℕ → ℕ → ℝ) (t : ℝ) (p : ℕ) : blockEnd n s t p ≤ n := by
  classical
  exact Nat.findGreatest_le n

theorem lt_of_blockEnd_lt (hs : IsMonotoneSize n s) {t : ℝ} (ht : 0 ≤ t) {p : ℕ}
    (hpn : p ≤ n) (hp : blockEnd n s (t + 1) p < n) : t < s p (blockEnd n s (t + 1) p) := by
  classical
  have h1 := (hs.blockEnd_spec (by positivity : (0 : ℝ) ≤ t + 1) hpn).1
  by_contra! hcon
  have h2 := hs.right_le p _ h1 hp
  exact Nat.findGreatest_is_greatest (P := fun q => p ≤ q ∧ s p q ≤ t + 1) (Nat.lt_succ_self _) hp
    ⟨h1.trans (Nat.le_succ _), h2.trans (by linarith)⟩

/-- Let `c 0, c 1, …` be cut points of blocks with values at least `m`, and `H 0, H 1, …` cut points
of blocks with values at most `m + 1` such that the values of the blocks are at least `m` as long as
the end of the sequence is not reached. Then every number from `min (c i) (H i)` to `H i` is the
last cut point of `i` blocks with values in `[m, m + 1]`. -/
theorem exists_chain (hs : IsMonotoneSize n s) {m : ℝ} (hm : 0 ≤ m) {c H : ℕ → ℕ}
    (hc : IsBlockPartition n k c) (hcm : ∀ i < k, m ≤ s (c i) (c (i + 1))) (hH0 : H 0 = 0)
    (hHn : ∀ i, H i ≤ n) (hH : ∀ i, H i ≤ H (i + 1)) (hHle : ∀ i, s (H i) (H (i + 1)) ≤ m + 1)
    (hHm : ∀ i, H (i + 1) < n → m ≤ s (H i) (H (i + 1))) :
    ∀ i ≤ k, ∀ q, min (c i) (H i) ≤ q → q ≤ H i → ∃ d : ℕ → ℕ, d 0 = 0 ∧ d i = q ∧
      ∀ j < i, d j ≤ d (j + 1) ∧ m ≤ s (d j) (d (j + 1)) ∧ s (d j) (d (j + 1)) ≤ m + 1 := by
  classical
  intro i
  induction i with
  | zero => exact fun _ q _ hq => ⟨fun _ => 0, rfl, (Nat.le_zero.1 (hH0 ▸ hq)).symm, by simp⟩
  | succ i ih =>
    intro hi q hq1 hq2
    have hqn : q ≤ n := hq2.trans (hHn _)
    have hcs := hc.le_succ i hi
    have hHs := hH i
    -- the smallest admissible starting point of the last block
    have hstart : min (c i) (H i) ≤ q ∧ m ≤ s (min (c i) (H i)) q := by
      by_cases hcH : c (i + 1) ≤ H (i + 1)
      · rw [min_eq_left hcH] at hq1
        refine ⟨by omega, (hcm i hi).trans ?_⟩
        exact (hs.mono_right hcs hq1 hqn).trans
          (hs.mono_left (min_le_left _ _) (hcs.trans hq1) hqn)
      · push Not at hcH
        rw [min_eq_right hcH.le] at hq1
        have hq : q = H (i + 1) := le_antisymm hq2 hq1
        subst hq
        exact ⟨by omega, (hHm i (hcH.trans_le (hc.le hi))).trans
          (hs.mono_left (min_le_right _ _) hHs hqn)⟩
    -- the largest starting point for which the last block has value at least `m`
    obtain ⟨p, hp1, hp2, hp3, hp4⟩ : ∃ p, min (c i) (H i) ≤ p ∧ p ≤ min (H i) q ∧ m ≤ s p q ∧
        s p q ≤ m + 1 := by
      let P : ℕ → Prop := fun p => m ≤ s p q
      have hle : min (c i) (H i) ≤ min (H i) q := by omega
      have hP := Nat.findGreatest_spec (P := P) hle hstart.2
      have hge := Nat.le_findGreatest (P := P) hle hstart.2
      have hlt := Nat.findGreatest_le (P := P) (min (H i) q)
      refine ⟨Nat.findGreatest P (min (H i) q), hge, hlt, hP, ?_⟩
      rcases hlt.eq_or_lt with heq | hlt
      · rw [heq]
        rcases le_total (H i) q with h | h
        · rw [min_eq_left h]
          exact (hs.mono_right h hq2 (hHn _)).trans (hHle i)
        · rw [min_eq_right h, hs.self q hqn]
          positivity
      · have h1 := Nat.findGreatest_is_greatest (P := P) (Nat.lt_succ_self _) hlt
        have h2 := hs.left_le (Nat.findGreatest P (min (H i) q)) q (by omega) hqn
        simp only [P, not_le, Nat.succ_eq_add_one] at h1
        linarith
    obtain ⟨d, hd0, hdi, hd⟩ := ih (by omega) p hp1 (by omega)
    refine ⟨fun j => if j ≤ i then d j else q, by simp [hd0], by simp, fun j hj => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
    · simpa [hj.le, Nat.succ_le_of_lt hj] using hd j hj
    · simp only [le_refl, ↓reduceIte, add_le_iff_nonpos_right, nonpos_iff_eq_zero, one_ne_zero, hdi]
      exact ⟨by omega, hp3, hp4⟩

end IsMonotoneSize

/-- Theorem 4.1 of arXiv:1308.2452. Let `s` be a function of the blocks of a sequence of `n`
elements that is zero for empty blocks, nonnegative, and grows by at most one if an element is
added. Then for every `k ≥ 1` there is a partition into `k` blocks for which the values of `s`
differ by at most one. -/
theorem exists_isBlockPartition_forall_abs_sub_le_one {n k : ℕ} (hk : 0 < k) {s : ℕ → ℕ → ℝ}
    (hs : IsMonotoneSize n s) : ∃ c, IsBlockPartition n k c ∧
      ∀ i < k, ∀ j < k, |s (c i) (c (i + 1)) - s (c j) (c (j + 1))| ≤ 1 := by
  obtain ⟨m, c, hc, hcm, hmax⟩ := IsMonotoneSize.exists_max_min (n := n) hk s
  have hm : 0 ≤ m := by
    obtain ⟨i, hi, him⟩ := hmax c hc
    exact (hs.nonneg _ _ (hc.le_succ i hi) (hc.le hi)).trans him
  let H : ℕ → ℕ := fun i => (IsMonotoneSize.blockEnd n s (m + 1))^[i] 0
  have hHs : ∀ i, H (i + 1) = IsMonotoneSize.blockEnd n s (m + 1) (H i) := fun i =>
    Function.iterate_succ_apply' _ _ _
  have hHn : ∀ i, H i ≤ n := by
    rintro (_ | i)
    · exact Nat.zero_le _
    · rw [hHs]
      exact IsMonotoneSize.blockEnd_le _ _ _ _
  have hspec := fun i => hs.blockEnd_spec (by positivity : (0 : ℝ) ≤ m + 1) (hHn i)
  simp only [← hHs] at hspec
  have hlt : ∀ i, H (i + 1) < n → m < s (H i) (H (i + 1)) := fun i hi => by
    rw [hHs] at hi ⊢
    exact hs.lt_of_blockEnd_lt hm (hHn i) hi
  have hmono : Monotone H := monotone_nat_of_le_succ fun i => (hspec i).1
  -- the blocks that are as long as possible exhaust the sequence
  have hHk : H k = n := by
    by_contra hne
    have hHk : H k < n := lt_of_le_of_ne (hHn k) hne
    obtain ⟨i, hi, him⟩ := hmax (fun j => if j < k then H j else n)
      ⟨by simp [hk, H], by simp, fun j hj => by
        by_cases hj' : j + 1 < k
        · simpa [hj, hj'] using (hspec j).1
        · simpa [hj, hj'] using hHn j⟩
    have h1 := hlt i ((hmono (Nat.succ_le_of_lt hi)).trans_lt hHk)
    by_cases hi' : i + 1 < k
    · simp only [hi, hi', ↓reduceIte] at him
      linarith
    · simp only [hi, hi', ↓reduceIte] at him
      have := hs.mono_right (hspec i).1 (hHn (i + 1)) le_rfl
      linarith
  obtain ⟨d, hd0, hdk, hd⟩ := hs.exists_chain hm hc hcm rfl hHn (fun i => (hspec i).1)
    (fun i => (hspec i).2) (fun i hi => (hlt i hi).le) k le_rfl n (by simp [hHk, hc.last]) hHk.ge
  refine ⟨d, ⟨hd0, hdk, fun i hi => (hd i hi).1⟩, fun i hi j hj => ?_⟩
  obtain ⟨-, h1, h2⟩ := hd i hi
  obtain ⟨-, h3, h4⟩ := hd j hj
  exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩

/-! ### Sums of numbers and norms of sums of vectors -/

/-- Theorem 2.1 of arXiv:1308.2452. If `a 0, …, a (n - 1)` are numbers in `[0, 1]` and `k ≥ 1`, then
some partition of the sequence into `k` blocks satisfies `max b_i ≤ min b_i + 1` for the sums `b_i`
of the blocks. -/
theorem exists_blockSum_le_add_one {n k : ℕ} (hk : 0 < k) {a : ℕ → ℝ}
    (ha : ∀ m < n, a m ∈ Set.Icc (0 : ℝ) 1) : ∃ c, IsBlockPartition n k c ∧
      ∀ i < k, ∀ j < k, blockSum a c i ≤ blockSum a c j + 1 := by
  have hs : IsMonotoneSize n fun p q => ∑ m ∈ Ico p q, a m :=
    { self := by simp
      nonneg := fun i j _ hj => sum_nonneg fun m hm => (ha m (by grind)).1
      le_right := fun i j hij hj => by
        simpa [sum_Ico_succ_top hij] using (ha j hj).1
      right_le := fun i j hij hj => by
        simpa [sum_Ico_succ_top hij] using (ha j hj).2
      le_left := fun i j hij hj => by
        simpa [sum_eq_sum_Ico_succ_bot hij] using (ha i (by omega)).1
      left_le := fun i j hij hj => by
        have := (ha i (by omega)).2
        rw [sum_eq_sum_Ico_succ_bot hij]
        linarith }
  obtain ⟨c, hc, h⟩ := exists_isBlockPartition_forall_abs_sub_le_one hk hs
  refine ⟨c, hc, fun i hi j hj => ?_⟩
  have := (abs_le.1 (h i hi j hj)).2
  unfold blockSum
  linarith

/-- The constant one is best possible, see the remarks after Theorem 2.1 of arXiv:1308.2452. If all
`n` elements are one and `k` does not divide `n`, then for every partition into `k` blocks
`max b_i ≥ min b_i + 1`. -/
theorem exists_blockSum_one_add_one_le {n k : ℕ} (hkn : ¬ k ∣ n) {c : ℕ → ℕ}
    (hc : IsBlockPartition n k c) :
    ∃ i < k, ∃ j < k, blockSum (fun _ => (1 : ℝ)) c i + 1 ≤ blockSum (fun _ => (1 : ℝ)) c j := by
  by_contra! hcon
  simp only [blockSum, sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one] at hcon
  have hle : ∀ i < k, ∀ j < k, c (j + 1) - c j ≤ c (i + 1) - c i := fun i hi j hj => by
    have := hcon i hi j hj
    norm_cast at this
    omega
  have hsum := hc.sum_blockSum fun _ => 1
  simp only [blockSum, sum_const, Nat.card_Ico, smul_eq_mul, mul_one, card_range] at hsum
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact hkn (by simp [← hsum])
  · refine hkn ⟨c 1 - c 0, ?_⟩
    rw [← hsum, sum_congr rfl fun i hi =>
      le_antisymm (hle 0 hk i (mem_range.1 hi)) (hle i (mem_range.1 hi) 0 hk)]
    simp

/-- A remark after Theorem 2.1 of arXiv:1308.2452. If the sum of the sequence is larger than `k - 1`
and `max b_i ≤ min b_i + 1`, then no block is empty. -/
theorem lt_succ_of_blockSum_le_add_one {n k : ℕ} {a : ℕ → ℝ} {c : ℕ → ℕ}
    (hc : IsBlockPartition n k c)
    (h : ∀ i < k, ∀ j < k, blockSum a c i ≤ blockSum a c j + 1)
    (hsum : (k : ℝ) - 1 < ∑ m ∈ range n, a m) {i : ℕ} (hi : i < k) : c i < c (i + 1) := by
  by_contra! hcon
  have h0 : blockSum a c i = 0 := by simp [blockSum, hcon]
  rw [← hc.sum_blockSum a, ← add_sum_erase _ _ (mem_range.2 hi), h0, zero_add] at hsum
  have h1 : ∑ j ∈ (range k).erase i, blockSum a c j ≤ ∑ j ∈ (range k).erase i, (1 : ℝ) :=
    sum_le_sum fun j hj => by simpa [h0] using h j (by simpa using (mem_erase.1 hj).2) i hi
  rw [sum_const, card_erase_of_mem (mem_range.2 hi), card_range, nsmul_eq_mul, mul_one,
    Nat.cast_sub (by omega)] at h1
  push_cast at h1
  linarith

/-- The `ℓ_p` norm is monotone on nonnegative vectors. -/
theorem norm_le_norm_of_nonneg {ι : Type*} [Fintype ι] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {x y : PiLp p fun _ : ι => ℝ} (hx : ∀ i, 0 ≤ x i) (hxy : ∀ i, x i ≤ y i) : ‖x‖ ≤ ‖y‖ := by
  have hn : ∀ i, ‖x i‖ ≤ ‖y i‖ := fun i => by
    rw [Real.norm_of_nonneg (hx i), Real.norm_of_nonneg ((hx i).trans (hxy i))]
    exact hxy i
  rcases eq_or_ne p ∞ with rfl | hp
  · rw [PiLp.norm_eq_ciSup, PiLp.norm_eq_ciSup]
    exact ciSup_mono (Set.finite_range _).bddAbove hn
  · have hp0 : 0 < p.toReal :=
      ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' hp
    rw [PiLp.norm_eq_sum hp0, PiLp.norm_eq_sum hp0]
    exact Real.rpow_le_rpow (sum_nonneg fun i _ => by positivity) (sum_le_sum fun i _ =>
      Real.rpow_le_rpow (norm_nonneg _) (hn i) hp0.le) (by positivity)

/-- The example after Theorem 4.1 of arXiv:1308.2452. Let `a 0, …, a (n - 1)` be vectors in `ℝ^d`
with nonnegative coordinates and `ℓ_p` norm at most one, where `1 ≤ p ≤ ∞`. For `k ≥ 1` some
partition of the sequence into `k` blocks has the property that the norms of the sums of the blocks
differ by at most one. -/
theorem exists_norm_blockSum_le_add_one {ι : Type*} [Fintype ι] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {n k : ℕ} (hk : 0 < k) {a : ℕ → PiLp p fun _ : ι => ℝ} (ha : ∀ m < n, ∀ i, 0 ≤ a m i)
    (ha1 : ∀ m < n, ‖a m‖ ≤ 1) : ∃ c, IsBlockPartition n k c ∧
      ∀ i < k, ∀ j < k, |‖blockSum a c i‖ - ‖blockSum a c j‖| ≤ 1 := by
  have hnn : ∀ {i j : ℕ}, j ≤ n → ∀ l, 0 ≤ (∑ m ∈ Ico i j, a m) l := fun hj l => by
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    exact sum_nonneg fun m hm => ha m (by grind) l
  have hs : IsMonotoneSize n fun p q => ‖∑ m ∈ Ico p q, a m‖ :=
    { self := by simp
      nonneg := fun i j _ _ => norm_nonneg _
      le_right := fun i j hij hj => by
        rw [sum_Ico_succ_top hij]
        exact norm_le_norm_of_nonneg (hnn hj.le) fun l => by simpa using ha j hj l
      right_le := fun i j hij hj => by
        rw [sum_Ico_succ_top hij]
        exact (norm_add_le _ _).trans (by linarith [ha1 j hj])
      le_left := fun i j hij hj => by
        rw [sum_eq_sum_Ico_succ_bot hij]
        exact norm_le_norm_of_nonneg (hnn hj) fun l => by simpa using ha i (by omega) l
      left_le := fun i j hij hj => by
        rw [sum_eq_sum_Ico_succ_bot hij]
        exact (norm_add_le _ _).trans (by linarith [ha1 i (by omega)]) }
  exact exists_isBlockPartition_forall_abs_sub_le_one hk hs

/-! ### Sequences with negative elements -/

/-- If all elements are at most one and the sum of the block from `p` to `q` is positive, then the
shortest block with positive sum that begins at `p` has sum in `(0, 1]`. -/
theorem exists_first_pos {a : ℕ → ℝ} {p q : ℕ} (hq : 0 < ∑ m ∈ Ico p q, a m)
    (ha : ∀ m < q, a m ≤ 1) : ∃ h, p < h ∧ h ≤ q ∧ 0 < ∑ m ∈ Ico p h, a m ∧
      ∑ m ∈ Ico p h, a m ≤ 1 ∧ ∀ j < h, ∑ m ∈ Ico p j, a m ≤ 0 := by
  classical
  have hex : ∃ h, 0 < ∑ m ∈ Ico p h, a m := ⟨q, hq⟩
  have hspec := Nat.find_spec hex
  have hmin : ∀ j < Nat.find hex, ∑ m ∈ Ico p j, a m ≤ 0 := fun j hj =>
    not_lt.1 (Nat.find_min hex hj)
  have hle : Nat.find hex ≤ q := Nat.find_min' hex hq
  have hlt : p < Nat.find hex := by
    by_contra! hcon
    rw [Ico_eq_empty (by omega), sum_empty] at hspec
    exact hspec.false
  refine ⟨Nat.find hex, hlt, hle, hspec, ?_, hmin⟩
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt hlt)
  rw [hj, Nat.succ_eq_add_one, sum_Ico_succ_top (by omega)]
  linarith [hmin j (by omega), ha j (by omega)]

/-- Lemma 2.5 of arXiv:1308.2452. A sequence of numbers `a m ≤ 1` with nonnegative sum has a
partition into nonempty blocks with sums in `[0, 1]`. -/
theorem exists_blockSum_mem_Icc {n : ℕ} {a : ℕ → ℝ} (ha : ∀ m < n, a m ≤ 1)
    (hsum : 0 ≤ ∑ m ∈ range n, a m) : ∃ l c, IsBlockPartition n l c ∧
      ∀ i < l, c i < c (i + 1) ∧ blockSum a c i ∈ Set.Icc (0 : ℝ) 1 := by
  have key : ∀ r p : ℕ, p + r = n → 0 ≤ ∑ m ∈ Ico p n, a m → ∃ (l : ℕ) (c : ℕ → ℕ),
      c 0 = p ∧ c l = n ∧ ∀ i < l, c i < c (i + 1) ∧ blockSum a c i ∈ Set.Icc (0 : ℝ) 1 := by
    intro r
    induction r using Nat.strong_induction_on with
    | _ r ih =>
      intro p hp hS
      rcases Nat.eq_zero_or_pos r with rfl | hr
      · exact ⟨0, fun _ => p, rfl, hp, by simp⟩
      by_cases hS1 : ∑ m ∈ Ico p n, a m ≤ 1
      · refine ⟨1, fun i => if i = 0 then p else n, by simp, by simp, fun i hi => ?_⟩
        obtain rfl : i = 0 := by omega
        simp only [blockSum, ↓reduceIte, zero_add, one_ne_zero]
        exact ⟨by omega, hS, hS1⟩
      push Not at hS1
      obtain ⟨h, hph, hhn, h0, h1, -⟩ := exists_first_pos (zero_lt_one.trans hS1) ha
      have hadd := sum_Ico_consecutive a hph.le hhn
      obtain ⟨l, c, hc0, hcl, hc⟩ := ih (n - h) (by omega) h (by omega) (by linarith)
      refine ⟨l + 1, fun i => Nat.casesOn i p c, rfl, hcl, ?_⟩
      rintro (_ | i) hi
      · simp only [blockSum, hc0]
        exact ⟨hph, h0.le, h1⟩
      · exact hc i (by omega)
  obtain ⟨l, c, hc0, hcl, hc⟩ := key n 0 (zero_add n) (by rwa [← range_eq_Ico])
  exact ⟨l, c, ⟨hc0, hcl, fun i hi => (hc i hi).1.le⟩, hc⟩

/-- Blocks of blocks: the sums of consecutive blocks add up to the sum of their union. -/
theorem sum_Ico_blockSum {E : Type*} [AddCommMonoid E] (a : ℕ → E) {c : ℕ → ℕ} {p q : ℕ}
    (hpq : p ≤ q) (hc : ∀ i, p ≤ i → i < q → c i ≤ c (i + 1)) :
    c p ≤ c q ∧ ∑ i ∈ Ico p q, blockSum a c i = ∑ m ∈ Ico (c p) (c q), a m := by
  induction q, hpq using Nat.le_induction with
  | base => simp
  | succ q hpq ih =>
    obtain ⟨h1, h2⟩ := ih fun i hi hiq => hc i hi (by omega)
    have h3 := hc q hpq (Nat.lt_succ_self q)
    exact ⟨h1.trans h3, by rw [sum_Ico_succ_top hpq, h2, blockSum, sum_Ico_consecutive a h1 h3]⟩

/-- Theorem 2.4 of arXiv:1308.2452. If `a 0, …, a (n - 1)` are numbers with `a m ≤ 1` and
nonnegative sum and `k ≥ 1`, then some partition of the sequence into `k` blocks satisfies
`max b_i ≤ min b_i + 1` for the sums `b_i` of the blocks. -/
theorem exists_blockSum_le_add_one_of_sum_nonneg {n k : ℕ} (hk : 0 < k) {a : ℕ → ℝ}
    (ha : ∀ m < n, a m ≤ 1) (hsum : 0 ≤ ∑ m ∈ range n, a m) : ∃ c, IsBlockPartition n k c ∧
      ∀ i < k, ∀ j < k, blockSum a c i ≤ blockSum a c j + 1 := by
  obtain ⟨l, e, he, hel⟩ := exists_blockSum_mem_Icc ha hsum
  obtain ⟨d, hd, h⟩ := exists_blockSum_le_add_one hk (n := l) (a := blockSum a e)
    fun i hi => (hel i hi).2
  have hcomp : ∀ i < k, e (d i) ≤ e (d (i + 1)) ∧
      blockSum (blockSum a e) d i = blockSum a (e ∘ d) i := fun i hi =>
    sum_Ico_blockSum a (hd.le_succ i hi) fun j _ hj => he.le_succ j (hj.trans_le (hd.le hi))
  refine ⟨e ∘ d, ⟨by simp [hd.zero, he.zero], by simp [hd.last, he.last],
    fun i hi => (hcomp i hi).1⟩, fun i hi j hj => ?_⟩
  rw [← (hcomp i hi).2, ← (hcomp j hj).2]
  exact h i hi j hj

/-- Corollary 2.6 of arXiv:1308.2452. If `a 0, …, a (n - 1)` are numbers in `[-1, 1]` and `k ≥ 1`,
then some partition of the sequence into `k` blocks satisfies `max b_i - min b_i ≤ 1` for the sums
`b_i` of the blocks. -/
theorem exists_blockSum_le_add_one_of_abs_le_one {n k : ℕ} (hk : 0 < k) {a : ℕ → ℝ}
    (ha : ∀ m < n, a m ∈ Set.Icc (-1 : ℝ) 1) : ∃ c, IsBlockPartition n k c ∧
      ∀ i < k, ∀ j < k, blockSum a c i - blockSum a c j ≤ 1 := by
  rcases le_total 0 (∑ m ∈ range n, a m) with hS | hS
  · obtain ⟨c, hc, h⟩ := exists_blockSum_le_add_one_of_sum_nonneg hk (fun m hm => (ha m hm).2) hS
    exact ⟨c, hc, fun i hi j hj => by linarith [h i hi j hj]⟩
  · obtain ⟨c, hc, h⟩ := exists_blockSum_le_add_one_of_sum_nonneg hk (a := fun m => -a m)
      (fun m hm => by linarith [(ha m hm).1]) (by simpa using hS)
    refine ⟨c, hc, fun i hi j hj => ?_⟩
    have := h j hj i hi
    simp only [blockSum, sum_neg_distrib] at this ⊢
    linarith

end TopComb.BlockPartitions

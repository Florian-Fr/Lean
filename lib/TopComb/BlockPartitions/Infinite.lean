module

public import TopComb.BlockPartitions.Finite
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Partitions of infinite sequences into blocks of almost equal size

An infinite sequence `a 0, a 1, …` is cut into infinitely many blocks of consecutive elements, where
empty blocks are allowed and every element belongs to a block. The results are from I. Bárány,
V. S. Grinberg, *Block Partitions of Sequences*, arXiv:1308.2452.

* `IsInfiniteBlockPartition c`: the sequence `c` is the sequence of cut points of a partition of `ℕ`
  into blocks; every element lies in exactly one block
  (`IsInfiniteBlockPartition.existsUnique_mem`).
* `IsBalancedAround a c x`: the sums `b i` of the blocks are bounded and satisfy
  `inf b ≤ x ≤ sup b ≤ inf b + 1`.
* `exists_isBalancedAround`: if `a m ∈ [0, 1]` and the sum of the sequence diverges, then for every
  `x ≥ 0` there is such a partition; `not_isBalancedAround_of_summable`: there is none for `x > 1`
  if the sum converges.
* `exists_isBalancedAround_of_le_one`: the same for `a m ≤ 1` if the partial sums are not bounded
  above.

## Proof

Let `x > 0`, and take blocks that are as short as possible with sum at least `x`. If the sum of the
first `k` blocks is smaller than `k x + 1` for all `k`, then the infimum of the block sums is `x`.
Otherwise the theorem for finite sequences gives `k` blocks with smallest sum `m ≤ x` and largest
sum at least `x`, and the partition is continued by blocks with sums in `[m, m + 1]`.
-/

@[expose] public section

open Finset Filter

namespace TopComb.BlockPartitions

/-- The numbers `c 0 ≤ c 1 ≤ ⋯` are the cut points of a partition of the infinite sequence of the
elements `0, 1, …` into blocks of consecutive elements. Block `i` consists of the elements `m` with
`c i ≤ m < c (i + 1)` and can be empty. Since `c` tends to infinity, every element belongs to a
block. -/
structure IsInfiniteBlockPartition (c : ℕ → ℕ) : Prop where
  zero : c 0 = 0
  mono : Monotone c
  tendsto : Tendsto c atTop atTop

/-- Every element of the sequence lies in exactly one block. -/
theorem IsInfiniteBlockPartition.existsUnique_mem {c : ℕ → ℕ} (hc : IsInfiniteBlockPartition c)
    (m : ℕ) : ∃! i, c i ≤ m ∧ m < c (i + 1) := by
  obtain ⟨k, hk⟩ := (hc.tendsto.eventually_gt_atTop m).exists
  have hp : IsBlockPartition (c k) k c := ⟨hc.zero, rfl, fun i _ => hc.mono i.le_succ⟩
  obtain ⟨i, ⟨-, hi⟩, huniq⟩ := hp.existsUnique_mem hk
  refine ⟨i, hi, fun j hj => huniq j ⟨?_, hj⟩⟩
  by_contra! hkj
  have := hc.mono hkj
  omega

/-- The sums `b i` of the blocks of the sequence `a` with cut points `c` are bounded, and
`inf b ≤ x ≤ sup b ≤ inf b + 1`. -/
structure IsBalancedAround (a : ℕ → ℝ) (c : ℕ → ℕ) (x : ℝ) : Prop where
  bddBelow : BddBelow (Set.range (blockSum a c))
  bddAbove : BddAbove (Set.range (blockSum a c))
  iInf_le : ⨅ i, blockSum a c i ≤ x
  le_iSup : x ≤ ⨆ i, blockSum a c i
  iSup_le : ⨆ i, blockSum a c i ≤ (⨅ i, blockSum a c i) + 1

/-- If all block sums lie in `[m, m + 1]`, their infimum is `m ≤ x` and one of them is at least `x`,
then they are balanced around `x`. -/
theorem IsBalancedAround.of_forall_mem_Icc {a : ℕ → ℝ} {c : ℕ → ℕ} {x m : ℝ}
    (h : ∀ i, blockSum a c i ∈ Set.Icc m (m + 1)) (hinf : ∀ ε > 0, ∃ i, blockSum a c i < m + ε)
    (hmx : m ≤ x) (hx : ∃ i, x ≤ blockSum a c i) : IsBalancedAround a c x := by
  have hb : BddBelow (Set.range (blockSum a c)) := ⟨m, by rintro _ ⟨i, rfl⟩; exact (h i).1⟩
  have hB : BddAbove (Set.range (blockSum a c)) := ⟨m + 1, by rintro _ ⟨i, rfl⟩; exact (h i).2⟩
  have hm : ⨅ i, blockSum a c i = m := by
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (le_ciInf fun i => (h i).1)
    obtain ⟨i, hi⟩ := hinf ε hε
    exact (ciInf_le hb i).trans hi.le
  obtain ⟨j, hj⟩ := hx
  exact ⟨hb, hB, hm.trans_le hmx, hj.trans (le_ciSup hB j), hm ▸ ciSup_le fun i => (h i).2⟩

section Steps

variable {a : ℕ → ℝ}

/-- If the partial sums are not bounded above, then neither are the sums of the blocks that begin at
`p`. -/
theorem exists_lt_sum_Ico (hS : ∀ K : ℝ, ∃ n, K < ∑ m ∈ range n, a m) (p : ℕ) (K : ℝ) :
    ∃ q, p ≤ q ∧ K < ∑ m ∈ Ico p q, a m := by
  obtain ⟨n, hn⟩ := hS (|K| + ∑ m ∈ range p, |a m|)
  have h1 : ∀ q ≤ p, ∑ m ∈ range q, a m ≤ ∑ m ∈ range p, |a m| := fun q hq =>
    (sum_le_sum fun m _ => le_abs_self (a m)).trans
      (sum_le_sum_of_subset_of_nonneg (range_subset_range.2 hq) fun _ _ _ => abs_nonneg _)
  have hpn : p ≤ n := by
    by_contra! hcon
    linarith [h1 n hcon.le, abs_nonneg K]
  refine ⟨n, hpn, ?_⟩
  rw [sum_Ico_eq_sub _ hpn]
  linarith [h1 p le_rfl, le_abs_self K]

/-- The shortest block that begins at `p` and has sum at least `x > 0`. -/
theorem exists_shortest (ha : ∀ m, a m ≤ 1) (hS : ∀ K : ℝ, ∃ n, K < ∑ m ∈ range n, a m) {x : ℝ}
    (hx : 0 < x) (p : ℕ) : ∃ q, p < q ∧ ∑ m ∈ Ico p q, a m ∈ Set.Icc x (x + 1) ∧
      ∀ j, x ≤ ∑ m ∈ Ico p j, a m → q ≤ j := by
  classical
  have hex : ∃ q, x ≤ ∑ m ∈ Ico p q, a m := (exists_lt_sum_Ico hS p x).imp fun q hq => hq.2.le
  have hspec := Nat.find_spec hex
  have hlt : p < Nat.find hex := by
    by_contra! hcon
    rw [Ico_eq_empty (by omega), sum_empty] at hspec
    linarith
  refine ⟨Nat.find hex, hlt, ⟨hspec, ?_⟩, fun j hj => Nat.find_min' hex hj⟩
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_one_of_ne_zero (Nat.ne_zero_of_lt hlt)
  have hmin := Nat.find_min hex (m := j) (by omega)
  rw [hj, sum_Ico_succ_top (by omega)]
  linarith [ha j]

/-- For `m ≥ 0` there is a nonempty block that begins at `p` and has sum in `[m, m + 1]`. -/
theorem exists_nonempty_block (ha : ∀ m, a m ≤ 1)
    (hS : ∀ K : ℝ, ∃ n, K < ∑ m ∈ range n, a m) {m : ℝ} (hm : 0 ≤ m) (p : ℕ) :
    ∃ q, p < q ∧ ∑ l ∈ Ico p q, a l ∈ Set.Icc m (m + 1) := by
  classical
  have hex : ∃ q, m + 1 < ∑ l ∈ Ico p q, a l := (exists_lt_sum_Ico hS p _).imp fun q hq => hq.2
  have hspec := Nat.find_spec hex
  have hlt : p < Nat.find hex := by
    by_contra! hcon
    rw [Ico_eq_empty (by omega), sum_empty] at hspec
    linarith
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_one_of_ne_zero (Nat.ne_zero_of_lt hlt)
  have hmin := Nat.find_min hex (m := j) (by omega)
  rw [hj, sum_Ico_succ_top (by omega)] at hspec
  have hpj : p ≠ j := by
    rintro rfl
    rw [Ico_self, sum_empty] at hspec
    linarith [ha p]
  exact ⟨j, by omega, by linarith [ha j], not_lt.1 hmin⟩

/-- A partition of the first `c k` elements into `k` blocks with sums in `[m, m + 1]` can be
continued by blocks with sums in `[m, m + 1]`. -/
theorem exists_extension (ha : ∀ m, a m ≤ 1) (hS : ∀ K : ℝ, ∃ n, K < ∑ m ∈ range n, a m) {m : ℝ}
    (hm : 0 ≤ m) {n k : ℕ} {c : ℕ → ℕ} (hc : IsBlockPartition n k c)
    (hcm : ∀ i < k, blockSum a c i ∈ Set.Icc m (m + 1)) :
    ∃ d, IsInfiniteBlockPartition d ∧ (∀ i, blockSum a d i ∈ Set.Icc m (m + 1)) ∧
      ∀ i < k, blockSum a d i = blockSum a c i := by
  choose f hf hfm using exists_nonempty_block ha hS hm
  let d : ℕ → ℕ := fun i => if i < k then c i else f^[i - k] n
  have hd : ∀ i < k, d i = c i ∧ d (i + 1) = c (i + 1) := by
    intro i hi
    refine ⟨ite_eq_left hi, ?_⟩
    rcases (Nat.succ_le_of_lt hi).lt_or_eq with h | h
    · exact ite_eq_left h
    · simp [d, ← h, ← hc.last]
  have hd' : ∀ i, k ≤ i → d (i + 1) = f (d i) := by
    intro i hi
    simp only [d, not_lt.2 hi, not_lt.2 (hi.trans i.le_succ), ↓reduceIte, Nat.succ_sub hi,
      Function.iterate_succ_apply']
  have hsum : ∀ i < k, blockSum a d i = blockSum a c i := fun i hi => by
    rw [blockSum, (hd i hi).1, (hd i hi).2, blockSum]
  refine ⟨d, ⟨?_, monotone_nat_of_le_succ fun i => ?_, ?_⟩, fun i => ?_, hsum⟩
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [d, ← hc.last, hc.zero]
    · rw [(hd 0 hk).1, hc.zero]
  · rcases lt_or_ge i k with hi | hi
    · rw [(hd i hi).1, (hd i hi).2]
      exact hc.le_succ i hi
    · rw [hd' i hi]
      exact (hf _).le
  · rw [← tendsto_add_atTop_iff_nat k]
    refine (strictMono_nat_of_lt_succ fun i => ?_).tendsto_atTop
    rw [Nat.add_right_comm, hd' _ (Nat.le_add_left k i)]
    exact hf _
  · rcases lt_or_ge i k with hi | hi
    · rw [hsum i hi]
      exact hcm i hi
    · rw [blockSum, hd' i hi]
      exact hfm _

end Steps

/-- Theorem 3.1 of arXiv:1308.2452, with the hypothesis that the partial sums are not bounded
above. -/
theorem exists_isBalancedAround_of_forall_exists_lt {a : ℕ → ℝ}
    (ha : ∀ m, a m ∈ Set.Icc (0 : ℝ) 1) (hS : ∀ K : ℝ, ∃ n, K < ∑ m ∈ range n, a m) {x : ℝ}
    (hx : 0 ≤ x) : ∃ c, IsInfiniteBlockPartition c ∧ IsBalancedAround a c x := by
  classical
  have ha1 : ∀ m, a m ≤ 1 := fun m => (ha m).2
  have hSmono : Monotone fun n => ∑ m ∈ range n, a m :=
    monotone_nat_of_le_succ fun n => by simpa [sum_range_succ] using (ha n).1
  rcases hx.eq_or_lt with rfl | hx
  · -- an empty block and blocks with one element
    have h0 : blockSum a (fun i => i - 1) 0 = 0 := by simp [blockSum]
    refine ⟨fun i => i - 1, ⟨rfl, fun i j hij => Nat.sub_le_sub_right hij 1,
      tendsto_sub_atTop_nat 1⟩, .of_forall_mem_Icc (m := 0) (fun i => ?_)
      (fun ε hε => ⟨0, by rw [h0]; linarith⟩) le_rfl ⟨0, h0.ge⟩⟩
    rcases i with _ | i
    · simp [h0]
    · simpa [blockSum] using ha i
  choose f hf hfx hfmin using exists_shortest ha1 hS hx
  let G : ℕ → ℕ := fun i => f^[i] 0
  have hG : ∀ i, G (i + 1) = f (G i) := fun i => Function.iterate_succ_apply' _ _ _
  have hGmono : StrictMono G := strictMono_nat_of_lt_succ fun i => by
    rw [hG]
    exact hf _
  have hGx : ∀ i, blockSum a G i ∈ Set.Icc x (x + 1) := fun i => by
    rw [blockSum, hG]
    exact hfx _
  have hGsum : ∀ k, ∑ i ∈ range k, blockSum a G i = ∑ m ∈ range (G k), a m := fun k =>
    IsBlockPartition.sum_blockSum ⟨rfl, rfl, fun i _ => (hGmono i.lt_succ_self).le⟩ a
  by_cases hcase : ∀ k : ℕ, ∑ m ∈ range (G k), a m < k * x + 1
  · -- the sums of the shortest blocks have infimum `x`
    refine ⟨G, ⟨rfl, hGmono.monotone, hGmono.tendsto_atTop⟩,
      .of_forall_mem_Icc hGx (fun ε hε => ?_) le_rfl ⟨0, (hGx 0).1⟩⟩
    by_contra! hcon
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
    have h1 := hcase k
    rw [← hGsum] at h1
    have h2 := card_nsmul_le_sum (range k) (fun i => blockSum a G i) _ fun i _ => hcon i
    rw [card_range, nsmul_eq_mul] at h2
    rw [div_lt_iff₀ hε] at hk
    linarith
  · -- a finite partition with smallest sum at most `x` and largest sum at least `x`
    push Not at hcase
    obtain ⟨k, hk⟩ := hcase
    have hk0 : 0 < k := by
      rcases Nat.eq_zero_or_pos k with rfl | h
      · norm_num [G] at hk
      · exact h
    have hkx : 0 < k * x := by positivity
    have hex : ∃ n, k * x ≤ ∑ m ∈ range n, a m := ⟨G k, by linarith⟩
    have hspec := Nat.find_spec hex
    have hlt : ∑ m ∈ range (Nat.find hex), a m < k * x + 1 := by
      obtain ⟨j, hj⟩ := Nat.exists_eq_add_one_of_ne_zero (n := Nat.find hex) fun h0 => by
        rw [h0, sum_range_zero] at hspec
        linarith
      have hmin := Nat.find_min hex (m := j) (by omega)
      rw [hj, sum_range_succ]
      linarith [ha1 j]
    generalize Nat.find hex = n at hspec hlt
    obtain ⟨c, hc, hcb⟩ := exists_blockSum_le_add_one hk0 (n := n) fun m _ => ha m
    obtain ⟨i, hi, hmin⟩ := exists_min_image (range k) (blockSum a c) ⟨0, mem_range.2 hk0⟩
    rw [mem_range] at hi
    have hix : blockSum a c i ≤ x := by
      by_contra! hcon
      -- every cut point is at least the cut point of the shortest blocks
      have hle : ∀ j ≤ k, G j ≤ c j := by
        intro j
        induction j with
        | zero => exact fun _ => Nat.zero_le _
        | succ j ih =>
          intro hj
          have h1 := ih (by omega)
          have h2 := hc.le_succ j hj
          rw [hG]
          refine hfmin _ _ ?_
          have h3 := hcon.le.trans (hmin j (mem_range.2 hj))
          refine h3.trans (sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico_left h1)
            fun m _ _ => (ha m).1)
      have := hSmono (hle k le_rfl)
      simp only [hc.last] at this
      linarith
    obtain ⟨j, hj, hjx⟩ : ∃ j < k, x ≤ blockSum a c j := by
      by_contra! hcon
      have h1 := sum_lt_sum_of_nonempty (s := range k) ⟨0, mem_range.2 hk0⟩
        fun j hj => hcon j (mem_range.1 hj)
      rw [hc.sum_blockSum, sum_const, card_range, nsmul_eq_mul] at h1
      linarith
    have hi0 : 0 ≤ blockSum a c i := sum_nonneg fun m _ => (ha m).1
    obtain ⟨d, hd, hdm, hdc⟩ := exists_extension ha1 hS hi0 hc fun l hl =>
      ⟨hmin l (mem_range.2 hl), hcb l hl i hi⟩
    exact ⟨d, hd, .of_forall_mem_Icc hdm (fun ε hε => ⟨i, by rw [hdc i hi]; linarith⟩) hix
      ⟨j, by rwa [hdc j hj]⟩⟩

/-- Theorem 3.1 of arXiv:1308.2452. If `a 0, a 1, …` are numbers in `[0, 1]` with divergent sum and
`x ≥ 0`, then some partition of the sequence into blocks satisfies
`inf b_i ≤ x ≤ sup b_i ≤ inf b_i + 1` for the sums `b_i` of the blocks. -/
theorem exists_isBalancedAround {a : ℕ → ℝ} (ha : ∀ m, a m ∈ Set.Icc (0 : ℝ) 1)
    (hS : ¬ Summable a) {x : ℝ} (hx : 0 ≤ x) :
    ∃ c, IsInfiniteBlockPartition c ∧ IsBalancedAround a c x :=
  exists_isBalancedAround_of_forall_exists_lt ha (fun K =>
    (((not_summable_iff_tendsto_nat_atTop_of_nonneg fun m => (ha m).1).1 hS).eventually_gt_atTop
      K).exists) hx

/-- A remark before Theorem 3.1 of arXiv:1308.2452. If the sum of the sequence converges, then there
is no such partition for `x > 1`. -/
theorem not_isBalancedAround_of_summable {a : ℕ → ℝ} (hS : Summable a) {x : ℝ} (hx : 1 < x)
    {c : ℕ → ℕ} (hc : IsInfiniteBlockPartition c) : ¬ IsBalancedAround a c x := by
  intro h
  have h1 := hS.hasSum.tendsto_sum_nat.comp hc.tendsto
  have h2 := (h1.comp (tendsto_add_atTop_nat 1)).sub h1
  rw [sub_self] at h2
  have h3 : ⨅ i, blockSum a c i ≤ 0 := ge_of_tendsto' h2 fun i => by
    refine (ciInf_le h.bddBelow i).trans_eq ?_
    exact sum_Ico_eq_sub _ (hc.mono i.le_succ)
  linarith [h.le_iSup, h.iSup_le]

/-- Theorem 3.2 of arXiv:1308.2452. If `a 0, a 1, …` are numbers with `a m ≤ 1` whose partial sums
are not bounded above and `x ≥ 0`, then some partition of the sequence into blocks satisfies
`inf b_i ≤ x ≤ sup b_i ≤ inf b_i + 1` for the sums `b_i` of the blocks. -/
theorem exists_isBalancedAround_of_le_one {a : ℕ → ℝ} (ha : ∀ m, a m ≤ 1)
    (hS : ∀ k : ℕ, ∃ n, (k : ℝ) < ∑ m ∈ range n, a m) {x : ℝ} (hx : 0 ≤ x) :
    ∃ c, IsInfiniteBlockPartition c ∧ IsBalancedAround a c x := by
  replace hS : ∀ K : ℝ, ∃ n, K < ∑ m ∈ range n, a m := fun K => by
    obtain ⟨k, hk⟩ := exists_nat_gt K
    exact (hS k).imp fun n => hk.trans
  -- blocks with sums in `(0, 1]`
  have hstep : ∀ p, ∃ q, p < q ∧ ∑ m ∈ Ico p q, a m ∈ Set.Icc (0 : ℝ) 1 ∧
      ∀ j < q, ∑ m ∈ Ico p j, a m ≤ 0 := fun p => by
    obtain ⟨q, -, hq⟩ := exists_lt_sum_Ico hS p 0
    obtain ⟨h, h1, -, h2, h3, h4⟩ := exists_first_pos hq fun m _ => ha m
    exact ⟨h, h1, ⟨h2.le, h3⟩, h4⟩
  choose f hf hf1 hf0 using hstep
  let e : ℕ → ℕ := fun i => f^[i] 0
  have he : ∀ i, e (i + 1) = f (e i) := fun i => Function.iterate_succ_apply' _ _ _
  have hemono : StrictMono e := strictMono_nat_of_lt_succ fun i => by
    rw [he]
    exact hf _
  have heb : ∀ i, blockSum a e i ∈ Set.Icc (0 : ℝ) 1 := fun i => by
    rw [blockSum, he]
    exact hf1 _
  have hesum : ∀ k, ∑ i ∈ range k, blockSum a e i = ∑ m ∈ range (e k), a m := fun k =>
    IsBlockPartition.sum_blockSum ⟨rfl, rfl, fun i _ => (hemono i.lt_succ_self).le⟩ a
  -- the partial sums at the cut points are upper bounds for the earlier partial sums
  have hrec : ∀ i, ∀ j < e (i + 1), ∑ m ∈ range j, a m ≤ ∑ m ∈ range (e i), a m := by
    have hlast : ∀ i j, e i ≤ j → j < e (i + 1) →
        ∑ m ∈ range j, a m ≤ ∑ m ∈ range (e i), a m := fun i j hij hj => by
      rw [he] at hj
      have := hf0 _ j hj
      rw [sum_Ico_eq_sub _ hij] at this
      linarith
    intro i
    induction i with
    | zero => exact fun j hj => hlast 0 j (Nat.zero_le _) hj
    | succ i ih =>
      intro j hj
      rcases lt_or_ge j (e (i + 1)) with h | h
      · refine (ih j h).trans ?_
        rw [← hesum, ← hesum, sum_range_succ]
        linarith [(heb i).1]
      · exact hlast _ j h hj
  obtain ⟨d, hd, hdx⟩ := exists_isBalancedAround_of_forall_exists_lt heb (fun K => by
    obtain ⟨n, hn⟩ := hS K
    exact ⟨n, hn.trans_le ((hrec n n (hemono.id_le (n + 1))).trans_eq (hesum n).symm)⟩) hx
  have hcomp : blockSum (blockSum a e) d = blockSum a (e ∘ d) := funext fun i =>
    (sum_Ico_blockSum a (hd.mono i.le_succ) fun j _ _ => hemono.monotone j.le_succ).2
  refine ⟨e ∘ d, ⟨by simp [hd.zero, e], hemono.monotone.comp hd.mono,
    hemono.tendsto_atTop.comp hd.tendsto⟩, ?_⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := hdx
  rw [hcomp] at h1 h2 h3 h4 h5
  exact ⟨h1, h2, h3, h4, h5⟩

end TopComb.BlockPartitions

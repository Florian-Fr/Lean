module

public import TopComb.LexShelling.KEqualPartitions
public import TopComb.LexShelling.Intervals

/-!
# The homotopy type of the k-equal partition lattice

Let `3 ≤ k < n`. The poset of the partitions of a set with `n` elements that are different from `⊥`
and `⊤` and in which every block has one element or at least `k` elements is homotopy equivalent to
a wedge of spheres of the dimensions `n - 3 - t (k - 2)`, for the numbers `t ≥ 1` with `t k ≤ n`.
This is obtained from the EL-labeling `KEqualPartition.stepLabel` by counting the falling chains:
the number `t` is the number of the blocks that are formed from `k` singletons.

* `kEqualNumber k t m j`, `kEqualBetti k t n`: the numbers of spheres, given by a recursion on `t`.
  If the sums are inserted into each other, `kEqualBetti k t n` is `(t - 1)!` times the sum of the
  products of `j ^ e_j * (n - j k - e_0 - ⋯ - e_j - 1).choose (k - 1)` for `0 ≤ j < t`, and of
  `t ^ e_t`, over all sequences `e_0, …, e_t` of numbers with the sum `n - t k`.
* `kEqualBetti_one`: the number of the spheres of dimension `n - k - 1` is
  `(n - 1).choose (k - 1)`.
* `KEqualPartition.natCard_isFallingChain`: **the number of the falling chains** above a partition,
  for all `k ≥ 2`.
* `KEqualPartition.isNonpureShellable_orderComplex`: shellability.
* `KEqualPartition.finrank_reducedCellCohomology`,
  `KEqualPartition.finrank_reducedCellCohomology_eq_zero`: **the Betti numbers.**
* `KEqualPartition.nonempty_homotopyEquiv_sphereWedge`: **the homotopy type.**
* `KEqualPartition.mu_bot_top`: the Möbius function.

## References

* A. Björner, V. Welker, *The homology of "k-equal" manifolds and related partition lattices*, Adv.
  Math. 110 (1995), 277–313.
* A. Björner, M. L. Wachs, *Shellable nonpure complexes and posets. I*, Trans. Amer. Math. Soc. 348
  (1996), 1299–1327.
-/

@[expose] public section

open Finset CategoryTheory PreAbstractSimplicialComplex TauCeti.AbstractSimplicialComplex
open scoped ContinuousMap

universe w u

namespace TopComb.LexShelling

open AcyclicCat ArrowChain

/-! ### Numbers -/

section Numbers

variable (k : ℕ)

/-- The number of the falling chains of length `l` above a partition with `m` singletons and `j`
other blocks. A falling chain first moves the largest singleton, in each step, to one of the other
blocks or to a new block; then the block with the largest minimum is merged with one of the others.
-/
def fallingCount : ℕ → ℕ → ℕ → ℕ
  | 0, m, j => if m = 0 ∧ j = 1 then 1 else 0
  | l + 1, 0, j => (j - 1) * fallingCount l 0 (j - 1)
  | l + 1, m + 1, j =>
    m.choose (k - 1) * fallingCount l (m + 1 - k) (j + 1) + j * fallingCount l m j

/-- The number of the falling chains above a partition with `m` singletons and `j` other blocks for
which `t` new blocks are formed. The number `e` is the number of the singletons that are moved to
the `j` blocks before the first new block is formed. -/
def kEqualNumber : ℕ → ℕ → ℕ → ℕ
  | 0, m, j => j ^ m * (j - 1).factorial
  | t + 1, m, j => ∑ e ∈ range (m + 1),
      j ^ e * (m - e - 1).choose (k - 1) * kEqualNumber t (m - e - k) (j + 1)

/-- **The Betti numbers of the k-equal partition lattice** of a set with `n` elements: the number of
the falling chains for which `t` blocks are formed. -/
def kEqualBetti (t n : ℕ) : ℕ := kEqualNumber k t n 0

variable {k}

theorem kEqualNumber_succ_zero (hk : 2 ≤ k) (t j : ℕ) : kEqualNumber k (t + 1) 0 j = 0 := by
  rw [kEqualNumber]
  simp [Nat.choose_eq_zero_of_lt (show 0 < k - 1 by omega)]

theorem kEqualNumber_succ_succ (t m j : ℕ) : kEqualNumber k (t + 1) (m + 1) j =
    m.choose (k - 1) * kEqualNumber k t (m + 1 - k) (j + 1) + j * kEqualNumber k (t + 1) m j := by
  rw [kEqualNumber, sum_range_succ', kEqualNumber, mul_sum, add_comm]
  congr 1
  · simp
  · refine sum_congr rfl fun e _ => ?_
    rw [Nat.add_sub_add_right, pow_succ']
    ring

theorem kEqualNumber_eq_zero (hk : 2 ≤ k) {t m : ℕ} (h : m < t * k) (j : ℕ) :
    kEqualNumber k t m j = 0 := by
  induction t generalizing m j with
  | zero => simp at h
  | succ t ih =>
    rw [kEqualNumber]
    refine sum_eq_zero fun e _ => ?_
    by_cases h' : m - e < k
    · rw [Nat.choose_eq_zero_of_lt (by omega), mul_zero, zero_mul]
    · rw [ih (by rw [Nat.succ_mul] at h; omega), mul_zero]

/-- **The Betti number for one block**: the number for `t = 1` is `(n - 1).choose (k - 1)`. -/
theorem kEqualBetti_one {n : ℕ} : kEqualBetti k 1 n = (n - 1).choose (k - 1) := by
  rw [kEqualBetti, kEqualNumber, sum_eq_single 0]
  · simp [kEqualNumber]
  · intro e _ he
    simp [he]
  · simp

/-- For `k ≥ 3` the length of a falling chain determines the number of the blocks that are formed.
-/
theorem fallingCount_eq (hk : 3 ≤ k) (l : ℕ) : ∀ m j, 0 < m + j →
    (∀ t, l + t * k + 1 = m + j + 2 * t → fallingCount k l m j = kEqualNumber k t m j) ∧
      ((∀ t, l + t * k + 1 ≠ m + j + 2 * t) → fallingCount k l m j = 0) := by
  have huniq : ∀ {a b t t' : ℕ}, a + t * k = b + 2 * t → a + t' * k = b + 2 * t' → t = t' := by
    intro a b t t' h h'
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hk
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h₁ | h₁ <;>
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt h₁
      have := Nat.zero_le (d * c)
      ring_nf at h h' this
      omega
  induction l with
  | zero =>
    intro m j hmj
    rw [fallingCount]
    refine ⟨fun t ht => ?_, fun h => ite_eq_right ?_⟩
    · cases t with
      | zero =>
        by_cases hm : m = 0
        · obtain rfl : j = 1 := by omega
          simp [hm, kEqualNumber]
        · obtain rfl : j = 0 := by omega
          simp [hm, kEqualNumber]
      | succ t =>
        rw [kEqualNumber_eq_zero (by omega) (by omega), ite_eq_right]
        rintro ⟨rfl, rfl⟩
        have := Nat.mul_le_mul_left (t + 1) hk
        omega
    · rintro ⟨rfl, rfl⟩
      exact h 0 (by omega)
  | succ l ih =>
    intro m j hmj
    cases m with
    | zero =>
      rw [fallingCount]
      by_cases hj : j ≤ 1
      · rw [show j - 1 = 0 by omega, zero_mul]
        refine ⟨fun t ht => ?_, fun _ => rfl⟩
        cases t with
        | zero => omega
        | succ t => rw [kEqualNumber_succ_zero (by omega)]
      · obtain ⟨h₁, h₂⟩ := ih 0 (j - 1) (by omega)
        refine ⟨fun t ht => ?_, fun h => ?_⟩
        · rw [h₁ t (by omega)]
          cases t with
          | zero =>
            rw [kEqualNumber, kEqualNumber, pow_zero, pow_zero, one_mul, one_mul,
              Nat.mul_factorial_pred (by omega)]
          | succ t =>
            rw [kEqualNumber_succ_zero (by omega), kEqualNumber_succ_zero (by omega), mul_zero]
        · rw [h₂ fun t ht => h t (by omega), mul_zero]
    | succ m =>
      rw [fallingCount]
      -- the chains that begin with a new block
      have hA : ∀ t, l + 1 + (t + 1) * k + 1 = m + 1 + j + 2 * (t + 1) →
          m.choose (k - 1) * fallingCount k l (m + 1 - k) (j + 1) =
            m.choose (k - 1) * kEqualNumber k t (m + 1 - k) (j + 1) := fun t ht => by
        by_cases hkm : k ≤ m + 1
        · rw [(ih (m + 1 - k) (j + 1) (by omega)).1 t (by rw [Nat.succ_mul] at ht; omega)]
        · rw [Nat.choose_eq_zero_of_lt (by omega), zero_mul, zero_mul]
      have hA' : (∀ t, l + 1 + (t + 1) * k + 1 ≠ m + 1 + j + 2 * (t + 1)) →
          m.choose (k - 1) * fallingCount k l (m + 1 - k) (j + 1) = 0 := fun h => by
        by_cases hkm : k ≤ m + 1
        · rw [(ih (m + 1 - k) (j + 1) (by omega)).2 fun t ht => h t
            (by rw [Nat.succ_mul]; omega), mul_zero]
        · rw [Nat.choose_eq_zero_of_lt (by omega), zero_mul]
      -- the chains that begin with the addition of a singleton
      have hB : ∀ t, l + 1 + t * k + 1 = m + 1 + j + 2 * t →
          j * fallingCount k l m j = j * kEqualNumber k t m j := fun t ht => by
        rcases Nat.eq_zero_or_pos j with rfl | hj
        · rw [zero_mul, zero_mul]
        · rw [(ih m j (by omega)).1 t (by omega)]
      refine ⟨fun t ht => ?_, fun h => ?_⟩
      · rw [hB t ht]
        cases t with
        | zero =>
          rw [hA' fun t' ht' => ?_, kEqualNumber, kEqualNumber, pow_succ']
          · ring
          · have := huniq (a := l + 1 + 1) (b := m + 1 + j) (t := 0) (t' := t' + 1) (by omega)
              (by omega)
            omega
        | succ t => rw [hA t ht, kEqualNumber_succ_succ]
      · rw [hA' fun t => h (t + 1), zero_add]
        rcases Nat.eq_zero_or_pos j with rfl | hj
        · rw [zero_mul]
        · rw [(ih m j (by omega)).2 fun t ht => h t (by omega), mul_zero]

end Numbers

namespace KEqualPartition

variable {α : Type u} [Fintype α] [LinearOrder α] {k : ℕ} {x y w : KEqualPartition α k}
  {T : Finset α} {a b c : α}

/-! ### The greatest element -/

/-- If the set has at least `k` elements, the partition with one block is the greatest element. -/
instance instOrderTop [h : Fact (k ≤ Fintype.card α)] : OrderTop (KEqualPartition α k) where
  top := ⟨⊤, fun a _ => by
    rw [show partBlock (⊤ : Setoid α) a = univ from eq_univ_of_forall fun b =>
      mem_partBlock.mpr trivial]
    exact h.out⟩
  le_top x := (le_top : x.1 ≤ ⊤)

theorem top_rel [Fact (k ≤ Fintype.card α)] (a b : α) : (⊤ : KEqualPartition α k).1 a b := trivial

variable (hk : 2 ≤ k)

include hk

theorem singletonPoints_top [h : Fact (k ≤ Fintype.card α)] :
    singletonPoints (⊤ : KEqualPartition α k).1 = ∅ :=
  eq_empty_of_forall_notMem fun a ha => by
    obtain ⟨b, -, hb⟩ := exists_mem_ne (s := (univ : Finset α))
      (by rw [card_univ]; exact hk.trans h.out) a
    exact hb (mem_singletonPoints.mp ha b (top_rel a b))

omit hk in
theorem card_blockMinima_top [Fact (k ≤ Fintype.card α)] :
    (blockMinima (⊤ : KEqualPartition α k).1).card ≤ 1 :=
  card_le_one.mpr fun _ ha _ hb => eq_of_mem_blockMinima ha hb (top_rel _ _)

theorem eq_top_iff_card [h : Fact (k ≤ Fintype.card α)] :
    x = ⊤ ↔ (singletonPoints x.1).card = 0 ∧ (blockMinima x.1).card = 1 := by
  constructor
  · rintro rfl
    have h₀ := singletonPoints_top (α := α) hk
    refine ⟨card_eq_zero.mpr h₀, (card_blockMinima_top).antisymm (card_pos.mpr ?_)⟩
    obtain ⟨a⟩ : Nonempty α := Fintype.card_pos_iff.mp (by have := h.out; omega)
    obtain ⟨b, hb, -⟩ := exists_mem_blockMinima (r := (⊤ : KEqualPartition α k).1) (a := a)
      (h₀ ▸ notMem_empty a)
    exact ⟨b, hb⟩
  · rintro ⟨h₁, h₂⟩
    have hS : ∀ a, a ∉ singletonPoints x.1 := fun a => card_eq_zero.mp h₁ ▸ notMem_empty a
    refine le_antisymm le_top fun a b _ => ?_
    obtain ⟨a', ha', haa'⟩ := exists_mem_blockMinima (hS a)
    obtain ⟨b', hb', hbb'⟩ := exists_mem_blockMinima (hS b)
    obtain rfl := card_le_one.mp h₂.le _ ha' _ hb'
    exact x.1.trans' haa' (x.1.symm' hbb')

/-! ### The minima after a step -/

omit hk in
theorem glue_congr {T' : Finset α} (h : T = T') (hT : IsStep x T) (hT' : IsStep x T') :
    x.glue T hT = x.glue T' hT' := by
  subst h
  rfl

omit hk in
theorem disjoint_blockMinima (hT : T ⊆ singletonPoints x.1) : Disjoint (blockMinima x.1) T :=
  disjoint_left.mpr fun _ ha haT => (mem_blockMinima.mp ha).1 (hT haT)

theorem card_blockMinima_glue (h : IsStep x T) :
    (blockMinima (x.glue T h).1).card = (blockMinima x.1 \ T).card + 1 := by
  have hne : T.Nonempty := card_pos.mp (by have := h.le_card; omega)
  have e : blockMinima (x.glue T h).1 = insert (T.min' hne) (blockMinima x.1 \ T) := by
    ext a
    rw [mem_blockMinima_glue hk, mem_insert, mem_sdiff, and_comm (a := a ∈ blockMinima x.1)]
    refine or_congr_left ⟨fun h => ?_, ?_⟩
    · exact (h.2 _ (T.min'_mem hne)).antisymm (T.min'_le _ h.1)
    · rintro rfl
      exact ⟨T.min'_mem hne, fun b hb => T.min'_le b hb⟩
  rw [e, card_insert_of_notMem fun h => (mem_sdiff.mp h).2 (T.min'_mem hne)]

theorem card_blockMinima_create (hT : T ⊆ singletonPoints x.1) (hk' : T.card = k) :
    (blockMinima (x.glue T (.create hT hk')).1).card = (blockMinima x.1).card + 1 := by
  rw [card_blockMinima_glue hk, sdiff_eq_self_of_disjoint (disjoint_blockMinima hT)]

theorem card_blockMinima_add (ha : a ∈ singletonPoints x.1) (hb : b ∈ blockMinima x.1) :
    (blockMinima (x.glue _ (.add ha hb)).1).card = (blockMinima x.1).card := by
  rw [card_blockMinima_glue hk]
  have e : blockMinima x.1 \ insert a (partBlock x.1 b) = (blockMinima x.1).erase b := by
    ext d
    rw [mem_sdiff, mem_erase, mem_insert, mem_partBlock, and_comm]
    refine and_congr_left fun hd => not_congr ⟨?_, ?_⟩
    · rintro (rfl | h)
      · exact ((mem_blockMinima.mp hd).1 ha).elim
      · exact (eq_of_mem_blockMinima hb hd h).symm
    · rintro rfl
      exact Or.inr (x.1.refl' d)
  rw [e, card_erase_of_mem hb]
  have := card_pos.mpr ⟨b, hb⟩
  omega

/-! ### The first steps of the falling chains -/

omit hk in
/-- The covering relations in which the largest singleton is moved, or, if there are no singletons,
the block with the largest minimum is merged with another one. -/
def IsGreedy (x y : KEqualPartition α k) : Prop :=
  (ofLex (stepLabel x y)).1 = (singletonPoints x.1).max ∧
    (singletonPoints x.1 = ∅ → (ofLex (stepLabel x y)).2 = (blockMinima x.1).max)

omit hk in
theorem stepLabel_fst_le (x y : KEqualPartition α k) :
    (ofLex (stepLabel x y)).1 ≤ (singletonPoints x.1).max := max_mono sdiff_subset

omit hk in
theorem stepLabel_snd_le (x y : KEqualPartition α k) :
    (ofLex (stepLabel x y)).2 ≤ (blockMinima x.1).max := max_mono sdiff_subset

/-- If there are no singletons, a covering relation merges two blocks. -/
theorem exists_merge_of_covBy (h : x ⋖ y) (hS : singletonPoints x.1 = ∅) :
    ∃ b c, ∃ (hb : b ∈ blockMinima x.1) (hc : c ∈ blockMinima x.1) (h : b < c),
      y = x.glue _ (.merge hb hc h) := by
  obtain ⟨T, hT, rfl⟩ := (covBy_iff hk).mp h
  cases hT with
  | create hT hk' =>
    rw [hS, subset_empty] at hT
    rw [hT, card_empty] at hk'
    omega
  | add ha hb => exact (notMem_empty _ (hS ▸ ha)).elim
  | merge hb hc h => exact ⟨_, _, hb, hc, ‹_›, rfl⟩

/-- After a greedy step the labels do not increase. -/
theorem IsGreedy.not_lt (h : IsGreedy x y) (hxy : x ⋖ y) : ¬ stepLabel x y < stepLabel y w := by
  intro hlt
  rcases (singletonPoints x.1).eq_empty_or_nonempty with hS | hS
  · obtain ⟨b, c, hb, hc, hbc, rfl⟩ := exists_merge_of_covBy hk hxy hS
    have h₂ := h.2 hS
    have hS' := singletonPoints_merge hk hb hc hbc
    have h₁ := stepLabel_fst_le (x.glue _ (.merge hb hc hbc)) w
    rw [hS', hS, max_empty, le_bot_iff] at h₁
    have h₃ := stepLabel_snd_le (x.glue _ (.merge hb hc hbc)) w
    rw [stepLabel_merge hk hb hc hbc] at hlt h₂
    rcases Prod.Lex.lt_iff.mp hlt with h₄ | ⟨-, h₄⟩
    · rw [h₁] at h₄
      exact not_lt_bot h₄
    · have h₅ : (c : WithBot α) < _ := lt_of_lt_of_le h₄ h₃
      rw [blockMinima_merge hk hb hc hbc] at h₅
      have h₆ : (c : WithBot α) = (blockMinima x.1).max := h₂
      exact (h₆ ▸ max_mono (erase_subset c _) : ((blockMinima x.1).erase c).max ≤ c).not_gt h₅
  · obtain ⟨m, hm⟩ := max_of_nonempty hS
    have h₁ := h.1
    rw [hm] at h₁
    have h₂ : (m : WithBot α) ≤ (ofLex (stepLabel y w)).1 :=
      h₁ ▸ (Prod.Lex.lt_iff.mp hlt).elim (fun h => h.le) fun h => h.1.le
    have h₃ := h₂.trans (stepLabel_fst_le y w)
    obtain ⟨m', hm'⟩ : ∃ m' : α, (singletonPoints y.1).max = m' := by
      refine max_of_nonempty (nonempty_iff_ne_empty.mpr fun e => ?_)
      rw [e, max_empty, le_bot_iff] at h₃
      exact WithBot.coe_ne_bot h₃
    have h₄ := mem_of_max hm'
    rw [hm'] at h₃
    have h₅ := le_max (singletonPoints_anti hxy.le h₄)
    rw [hm] at h₅
    obtain rfl := (WithBot.coe_le_coe.mp h₃).antisymm (WithBot.coe_le_coe.mp h₅)
    exact (mem_sdiff.mp (mem_of_max h₁)).2 h₄

variable [Fact (k ≤ Fintype.card α)]

/-- If a covering relation `x ⋖ y` is followed by a greedy one with a label that is not larger, or
if `y` is the greatest element, it is greedy. -/
theorem isGreedy_of_covBy (hxy : x ⋖ y) (h : y = ⊤ ∨ ∃ w, IsGreedy y w ∧
    ¬ stepLabel x y < stepLabel y w) : IsGreedy x y := by
  rcases (singletonPoints x.1).eq_empty_or_nonempty with hS | hS
  · obtain ⟨b, c, hb, hc, hbc, rfl⟩ := exists_merge_of_covBy hk hxy hS
    have hS' := (singletonPoints_merge hk hb hc hbc).trans hS
    rw [IsGreedy, stepLabel_merge hk hb hc hbc, hS]
    refine ⟨rfl, fun _ => ?_⟩
    change (c : WithBot α) = _
    refine (le_max hc).antisymm (not_lt.mp fun hlt => ?_)
    obtain ⟨m, hm⟩ := max_of_nonempty ⟨c, hc⟩
    have hmM := mem_of_max hm
    rw [hm] at hlt
    have hcm := WithBot.coe_lt_coe.mp hlt
    have hmy : m ∈ blockMinima (x.glue _ (.merge hb hc hbc)).1 := by
      rw [blockMinima_merge hk hb hc hbc]
      exact mem_erase.mpr ⟨hcm.ne', hmM⟩
    rcases h with h | ⟨w, hw, hle⟩
    · have hby : b ∈ blockMinima (x.glue _ (.merge hb hc hbc)).1 := by
        rw [blockMinima_merge hk hb hc hbc]
        exact mem_erase.mpr ⟨hbc.ne, hb⟩
      have h₁ := card_blockMinima_top (α := α) (k := k)
      rw [← h] at h₁
      exact (hbc.trans hcm).ne (card_le_one.mp h₁ _ hby _ hmy)
    · refine hle (Prod.Lex.lt_iff.mpr (Or.inr ?_))
      rw [stepLabel_merge hk hb hc hbc, hw.1, hw.2 hS', hS']
      exact ⟨rfl, hlt.trans_le (le_max hmy)⟩
  · refine ⟨(stepLabel_fst_le x y).antisymm (not_lt.mp fun hlt => ?_),
      fun h' => (hS.ne_empty h').elim⟩
    obtain ⟨m, hm⟩ := max_of_nonempty hS
    have hmS := mem_of_max hm
    rw [hm] at hlt
    have hmy : m ∈ singletonPoints y.1 := by
      by_contra h'
      exact (le_max (mem_sdiff.mpr ⟨hmS, h'⟩)).not_gt hlt
    rcases h with rfl | ⟨w, hw, hle⟩
    · rw [singletonPoints_top hk] at hmy
      exact notMem_empty m hmy
    · exact hle (lt_of_fst_lt (hlt.trans_le (hw.1 ▸ le_max hmy)))

omit hk in
/-- A saturated chain to the greatest element with labels that do not increase. -/
def IsFallingChain (c : ArrowChain x ⊤) : Prop :=
  c.IsSaturated ∧ (c.labels (edgeLabeling stepLabel)).IsChain fun p q => ¬ p < q

theorem isGreedy_of_isFalling {z : KEqualPartition α k} (hz : z = ⊤) {d : ArrowChain y z}
    (hd : d.IsSaturated) (hxy : x ⋖ y) (h : ((covCons hxy d).labels
      (edgeLabeling stepLabel)).IsChain fun p q => ¬ p < q) : IsGreedy x y := by
  induction d generalizing x with
  | nil => exact isGreedy_of_covBy hk hxy (Or.inl hz)
  | @cons y w _ f hf d ih =>
    have hyw : y ⋖ w := (indecomposable_iff_covBy f).mp hd.1
    rw [labels_covCons, labels_cons, List.isChain_cons_cons] at h
    exact isGreedy_of_covBy hk hxy (Or.inr ⟨w, ih hz hd.2 hyw h.2, h.1⟩)

theorem isFallingChain_covCons_iff (hxy : x ⋖ y) (d : ArrowChain y ⊤) :
    IsFallingChain (covCons hxy d) ↔ IsGreedy x y ∧ IsFallingChain d := by
  constructor
  · rintro ⟨h₁, h₂⟩
    have h₃ := (isSaturated_covCons hxy d).mp h₁
    refine ⟨isGreedy_of_isFalling hk rfl h₃ hxy h₂, h₃, ?_⟩
    rw [labels_covCons] at h₂
    exact h₂.tail
  · rintro ⟨h₁, h₂, h₃⟩
    refine ⟨(isSaturated_covCons hxy d).mpr h₂, ?_⟩
    rw [labels_covCons]
    cases d with
    | nil => exact List.isChain_singleton _
    | cons f hf d => exact List.isChain_cons_cons.mpr ⟨h₁.not_lt hk hxy, h₃⟩

/-- The number of the falling chains if the greedy first steps are given by a family. -/
theorem natCard_isFallingChain_succ {ι : Type*} [Fintype ι] (f : ι → KEqualPartition α k)
    (hinj : Function.Injective f) (hf : ∀ i, x ⋖ f i ∧ IsGreedy x (f i))
    (hsurj : ∀ y, x ⋖ y → IsGreedy x y → ∃ i, f i = y) (l : ℕ) :
    Nat.card {c : ArrowChain x (⊤ : KEqualPartition α k) // IsFallingChain c ∧ c.length = l + 1} =
      ∑ i, Nat.card {c : ArrowChain (f i) ⊤ // IsFallingChain c ∧ c.length = l} := by
  rw [← Nat.card_sigma]
  refine (Nat.card_congr (Equiv.ofBijective (fun p : Σ i, {c : ArrowChain (f i) ⊤ //
    IsFallingChain c ∧ c.length = l} => (⟨covCons (hf p.1).1 p.2.1,
      (isFallingChain_covCons_iff hk _ _).mpr ⟨(hf p.1).2, p.2.2.1⟩,
      congrArg (· + 1) p.2.2.2⟩ : {c : ArrowChain x (⊤ : KEqualPartition α k) //
        IsFallingChain c ∧ c.length = l + 1})) ⟨?_, ?_⟩)).symm
  · rintro ⟨i, c, hc⟩ ⟨j, d, hd⟩ h
    have h' : covCons (hf i).1 c = covCons (hf j).1 d := congrArg Subtype.val h
    obtain rfl := hinj (eq_of_covCons_eq h')
    obtain rfl := covCons_injective h'
    rfl
  · rintro ⟨c, hc, hl⟩
    cases c with
    | nil => simp at hl
    | @cons _ y _ g hg d =>
      have hxy : x ⋖ y := (indecomposable_iff_covBy g).mp hc.1.1
      obtain ⟨h₁, h₂⟩ := (isFallingChain_covCons_iff hk hxy d).mp hc
      obtain ⟨i, rfl⟩ := hsurj y hxy h₁
      exact ⟨⟨i, d, h₂, Nat.succ.inj hl⟩, rfl⟩

/-- **The number of the falling chains.** It only depends on the length, on the number `m` of the
singletons of `x` and on the number `j` of the other blocks. -/
theorem natCard_isFallingChain (l : ℕ) : ∀ x : KEqualPartition α k,
    Nat.card {c : ArrowChain x ⊤ // IsFallingChain c ∧ c.length = l} =
      fallingCount k l (singletonPoints x.1).card (blockMinima x.1).card := by
  induction l with
  | zero =>
    intro x
    rw [fallingCount]
    split_ifs with h
    · obtain rfl := (eq_top_iff_card hk).mpr h
      refine Nat.card_eq_one_iff_unique.mpr ⟨⟨fun c d => Subtype.ext ?_⟩,
        ⟨⟨.nil _, ⟨trivial, List.isChain_nil⟩, rfl⟩⟩⟩
      exact c.1.eq_nil.trans d.1.eq_nil.symm
    · refine Nat.card_eq_zero.mpr (Or.inl ⟨fun c => h ((eq_top_iff_card hk).mp ?_)⟩)
      obtain ⟨c, -, hc⟩ := c
      cases c with
      | nil => rfl
      | cons f hf d => simp at hc
  | succ l ih =>
    intro x
    rcases (singletonPoints x.1).eq_empty_or_nonempty with hS | hS
    · -- the block with the largest minimum is merged with another block
      rw [hS, card_empty, fallingCount]
      rcases (blockMinima x.1).eq_empty_or_nonempty with hB | hB
      · rw [natCard_isFallingChain_succ hk (ι := Empty) (fun i => i.elim) (fun i => i.elim)
          (fun i => i.elim) (fun y hxy _ => ?_), hB]
        · simp
        · obtain ⟨b, _, hb, -⟩ := exists_merge_of_covBy hk hxy hS
          exact (notMem_empty b (hB ▸ hb)).elim
      obtain ⟨m, hm⟩ := max_of_nonempty hB
      have hmB := mem_of_max hm
      have hlt : ∀ b : {b // b ∈ (blockMinima x.1).erase m}, b.1 < m := fun b =>
        lt_of_le_of_ne (WithBot.coe_le_coe.mp (hm ▸ le_max (mem_of_mem_erase b.2)))
          (ne_of_mem_erase b.2)
      let f : {b // b ∈ (blockMinima x.1).erase m} → KEqualPartition α k := fun b =>
        x.glue _ (.merge (mem_of_mem_erase b.2) hmB (hlt b))
      rw [natCard_isFallingChain_succ hk f ?_ ?_ ?_, sum_congr rfl fun b _ => ih (f b),
        sum_congr rfl fun b _ => ?_, sum_const, card_univ, Fintype.card_coe, card_erase_of_mem hmB,
        smul_eq_mul]
      · rw [singletonPoints_merge hk (mem_of_mem_erase b.2) hmB (hlt b),
          blockMinima_merge hk (mem_of_mem_erase b.2) hmB (hlt b), card_erase_of_mem hmB, hS,
          card_empty]
      · intro b b' h
        have h₁ := glue_injective hk _ _ h
        have h₂ : b.1 ∈ partBlock x.1 b' ∪ partBlock x.1 m :=
          h₁ ▸ mem_union_left _ (mem_partBlock.mpr (x.1.refl' _))
        refine Subtype.ext ((mem_union.mp h₂).elim (fun h => ?_) fun h => ?_)
        · exact (eq_of_mem_blockMinima (mem_of_mem_erase b'.2) (mem_of_mem_erase b.2)
            (mem_partBlock.mp h)).symm
        · exact ((hlt b).ne (eq_of_mem_blockMinima hmB (mem_of_mem_erase b.2)
            (mem_partBlock.mp h)).symm).elim
      · refine fun b => ⟨covBy_glue hk _, ?_⟩
        rw [IsGreedy, stepLabel_merge hk (mem_of_mem_erase b.2) hmB (hlt b), hS, hm]
        exact ⟨rfl, fun _ => rfl⟩
      · intro y hxy hy
        obtain ⟨b, c, hb, hc, hbc, rfl⟩ := exists_merge_of_covBy hk hxy hS
        have h := hy.2 hS
        rw [stepLabel_merge hk hb hc hbc, hm] at h
        obtain rfl := WithBot.coe_injective h
        exact ⟨⟨b, mem_erase.mpr ⟨hbc.ne, hb⟩⟩, rfl⟩
    · -- the largest singleton is moved to a new block or to one of the other blocks
      obtain ⟨m, hm⟩ := max_of_nonempty hS
      have hmS := mem_of_max hm
      obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (card_pos.mpr hS).ne'
      have hT : ∀ T : {T // T ∈ powersetCard (k - 1) ((singletonPoints x.1).erase m)},
          insert m T.1 ⊆ singletonPoints x.1 ∧ (insert m T.1).card = k := fun T => by
        obtain ⟨h₁, h₂⟩ := mem_powersetCard.mp T.2
        refine ⟨insert_subset hmS (h₁.trans (erase_subset _ _)), ?_⟩
        rw [card_insert_of_notMem fun h => notMem_erase m _ (h₁ h), h₂]
        omega
      let f : {T // T ∈ powersetCard (k - 1) ((singletonPoints x.1).erase m)} ⊕
          {b // b ∈ blockMinima x.1} → KEqualPartition α k := Sum.elim
        (fun T => x.glue _ (.create (hT T).1 (hT T).2)) fun b => x.glue _ (.add hmS b.2)
      rw [natCard_isFallingChain_succ hk f ?_ ?_ ?_, sum_congr rfl fun b _ => ih (f b),
        Fintype.sum_sum_type, hn, Nat.succ_eq_add_one, fallingCount]
      · congr 1
        · rw [sum_congr rfl fun T _ => ?_, sum_const, card_univ, Fintype.card_coe,
            card_powersetCard, card_erase_of_mem hmS, hn, smul_eq_mul, Nat.succ_sub_one]
          change fallingCount k l (singletonPoints (x.glue _ (.create (hT T).1 (hT T).2)).1).card
            (blockMinima (x.glue _ (.create (hT T).1 (hT T).2)).1).card = _
          rw [card_blockMinima_create hk (hT T).1 (hT T).2, singletonPoints_glue hk,
            card_sdiff_of_subset (hT T).1,
            (hT T).2, hn]
        · rw [sum_congr rfl fun b _ => ?_, sum_const, card_univ, Fintype.card_coe, smul_eq_mul]
          change fallingCount k l (singletonPoints (x.glue _ (.add hmS b.2)).1).card
            (blockMinima (x.glue _ (.add hmS b.2)).1).card = _
          rw [card_blockMinima_add hk hmS b.2, singletonPoints_glue hk, card_sdiff,
            inter_comm, inter_insert_of_mem hmS, singletonPoints_inter_partBlock b.2, hn]
          rfl
      · have hself : ∀ b, b ∈ partBlock x.1 b := fun b => mem_partBlock.mpr (x.1.refl' b)
        have hne : ∀ b ∈ blockMinima x.1, b ≠ m := fun b hb h =>
          (mem_blockMinima.mp hb).1 (h ▸ hmS)
        rintro (T | b) (T' | b') h
        · have h₁ := glue_injective hk (.create (hT T).1 (hT T).2)
            (.create (hT T').1 (hT T').2) h
          have h₂ : ∀ T : {T // T ∈ powersetCard (k - 1) ((singletonPoints x.1).erase m)},
              m ∉ T.1 := fun T h => notMem_erase m _ ((mem_powersetCard.mp T.2).1 h)
          have h₃ := congrArg (·.erase m) h₁
          simp only [erase_insert (h₂ _)] at h₃
          exact congrArg Sum.inl (Subtype.ext h₃)
        · have h₁ := glue_injective hk (.create (hT T).1 (hT T).2) (.add hmS b'.2) h
          exact ((mem_blockMinima.mp b'.2).1 ((hT T).1 (h₁ ▸ mem_insert_of_mem (hself b'.1)))).elim
        · have h₁ := glue_injective hk (.add hmS b.2) (.create (hT T').1 (hT T').2) h
          exact ((mem_blockMinima.mp b.2).1 ((hT T').1 (h₁ ▸ mem_insert_of_mem (hself b.1)))).elim
        · have h₁ := glue_injective hk (.add hmS b.2) (.add hmS b'.2) h
          have h₂ : b.1 ∈ insert m (partBlock x.1 b'.1) := h₁ ▸ mem_insert_of_mem (hself b.1)
          exact congrArg Sum.inr (Subtype.ext (eq_of_mem_blockMinima b'.2 b.2 (mem_partBlock.mp
            ((mem_insert.mp h₂).resolve_left (hne _ b.2)))).symm)
      · have hSe : ∀ {p : Prop}, singletonPoints x.1 = ∅ → p := fun h => (hS.ne_empty h).elim
        rintro (T | b)
        · refine ⟨covBy_glue hk (.create (hT T).1 (hT T).2), ?_, hSe⟩
          change (ofLex (stepLabel x (x.glue _ (.create (hT T).1 (hT T).2)))).1 = _
          rw [stepLabel_create_fst hk (hT T).1 (hT T).2]
          exact (max_mono (hT T).1).antisymm (hm ▸ le_max (mem_insert_self _ _))
        · refine ⟨covBy_glue hk (.add hmS b.2), ?_, hSe⟩
          change (ofLex (stepLabel x (x.glue _ (.add hmS b.2)))).1 = _
          rw [stepLabel_add_fst hk hmS b.2, hm]
      · intro y hxy hy
        obtain ⟨T, hT', rfl⟩ := (covBy_iff hk).mp hxy
        have h₁ := hy.1
        cases hT' with
        | create hTS hk' =>
          rw [stepLabel_create_fst hk hTS hk', hm] at h₁
          have hmT := mem_of_max h₁
          have h₂ : insert m (T.erase m) = T := insert_erase hmT
          refine ⟨Sum.inl ⟨T.erase m, mem_powersetCard.mpr ⟨erase_subset_erase m hTS, ?_⟩⟩, ?_⟩
          · rw [card_erase_of_mem hmT, hk']
          · exact glue_congr h₂ (.create (by rwa [h₂]) (by rwa [h₂])) (.create hTS hk')
        | add ha hb =>
          rw [stepLabel_add_fst hk ha hb, hm] at h₁
          obtain rfl := WithBot.coe_injective h₁
          exact ⟨Sum.inr ⟨_, hb⟩, rfl⟩
        | merge hb hc hbc =>
          rw [stepLabel_merge hk hb hc hbc, hm] at h₁
          exact (WithBot.coe_ne_bot h₁.symm).elim

/-! ### The homotopy type -/

omit hk in
theorem isFalling_iff {c : SaturatedChain x (⊤ : KEqualPartition α k)} {r : ArrowChain ⊥ x} :
    IsFalling (ofArrowLabeling ⊥ (edgeLabeling stepLabel)) r c.1 ↔ IsFallingChain c.1 := by
  rw [IsFalling, rootedLabels_ofArrowLabeling]
  exact (and_iff_right c.2).symm

/-- **The number of the falling chains of the k-equal partition lattice** with a given length. -/
theorem natCard_falling (l : ℕ) : Nat.card {c : SaturatedChain (⊥ : KEqualPartition α k) ⊤ //
    IsFalling (ofArrowLabeling ⊥ (edgeLabeling stepLabel)) (.nil ⊥) c.1 ∧ c.1.length = l} =
      fallingCount k l (Fintype.card α) 0 := by
  have hS : singletonPoints (⊥ : KEqualPartition α k).1 = univ := eq_univ_of_forall fun a =>
    mem_singletonPoints.mpr fun b h => (show a = b from h).symm
  have hB : blockMinima (⊥ : KEqualPartition α k).1 = ∅ := eq_empty_of_forall_notMem fun a ha =>
    (mem_blockMinima.mp ha).1 (hS ▸ mem_univ a)
  have h := natCard_isFallingChain hk l (⊥ : KEqualPartition α k)
  rw [hS, hB, card_univ, card_empty] at h
  rw [← h]
  exact Nat.card_congr
    { toFun := fun c => ⟨c.1.1, isFalling_iff.mp c.2.1, c.2.2⟩
      invFun := fun c => ⟨⟨c.1, c.2.1.1⟩, isFalling_iff.mpr c.2.1, c.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

omit [Fact (k ≤ Fintype.card α)] in
/-- If the set has more than `k` elements, the k-equal partition lattice has elements different
from the least and the greatest one. -/
theorem nonempty_Ioo [Fact (k ≤ Fintype.card α)] (h : k < Fintype.card α) :
    Nonempty (Set.Ioo (⊥ : KEqualPartition α k) ⊤) := by
  have hS : singletonPoints (⊥ : KEqualPartition α k).1 = univ := eq_univ_of_forall fun a =>
    mem_singletonPoints.mpr fun b h => (show a = b from h).symm
  obtain ⟨T, -, hT⟩ := exists_subset_card_eq (s := (univ : Finset α)) (n := k) h.le
  have hstep : IsStep (⊥ : KEqualPartition α k) T := .create (hS ▸ subset_univ T) hT
  refine ⟨⟨_, lt_glue hk hstep, lt_top_iff_ne_top.mpr fun e => ?_⟩⟩
  have h₁ := singletonPoints_glue hk hstep
  rw [e, singletonPoints_top hk, hS] at h₁
  have h₂ := card_le_card (sdiff_eq_empty_iff_subset.mp h₁.symm)
  rw [card_univ] at h₂
  omega

omit [Fact (k ≤ Fintype.card α)] in
theorem isCLLabeling_stepLabel : IsCLLabeling (ofArrowLabeling (⊥ : KEqualPartition α k)
    (edgeLabeling stepLabel)) := isCLLabeling_ofArrowLabeling (isELLabeling_stepLabel hk)

/-- **The k-equal partition lattice is shellable** (Björner and Wachs): the order complex of the
partitions different from `⊥` and `⊤` is shellable. For `k ≥ 3` it is usually not pure. -/
theorem isNonpureShellable_orderComplex [Nonempty (Set.Ioo (⊥ : KEqualPartition α k) ⊤)] :
    IsNonpureShellable
      (orderComplex (Set.Ioo (⊥ : KEqualPartition α k) ⊤)).toPreAbstractSimplicialComplex :=
  IsCLLabeling.isNonpureShellable_Ioo (κ := ofArrowLabeling (⊥ : KEqualPartition α k)
    (edgeLabeling stepLabel)) (r := .nil ⊥) (isCLLabeling_stepLabel hk) trivial

omit hk in
/-- **The Betti numbers of the k-equal partition lattice** (Björner and Welker, Björner and Wachs).
Let `3 ≤ k < n`. The rank of the reduced cohomology in degree `d` of the poset of the partitions
different from `⊥` and `⊤` is `kEqualBetti k t n` if `d = n - 3 - t (k - 2)`. -/
theorem finrank_reducedCellCohomology (hk : 3 ≤ k)
    [Nonempty (Set.Ioo (⊥ : KEqualPartition α k) ⊤)] (R : Type w) [Ring R]
    [StrongRankCondition R] {d t : ℕ} (h : d + t * (k - 2) + 3 = Fintype.card α) :
    Module.finrank R (reducedCellCohomology R R (nerve (Set.Ioo (⊥ : KEqualPartition α k) ⊤)) d) =
      kEqualBetti k t (Fintype.card α) := by
  rw [IsCLLabeling.finrank_reducedCellCohomology_Ioo (κ := ofArrowLabeling (⊥ : KEqualPartition α k)
    (edgeLabeling stepLabel)) (r := .nil ⊥) (isCLLabeling_stepLabel (by omega)) trivial,
    natCard_falling (by omega)]
  refine (fallingCount_eq hk (d + 2) _ 0 (by omega)).1 t ?_
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [show 3 + c - 2 = c + 1 by omega] at h
  rw [← h]
  ring

omit hk in
/-- In all other degrees the reduced cohomology of the k-equal partition lattice has rank zero. -/
theorem finrank_reducedCellCohomology_eq_zero (hk : 3 ≤ k)
    [Nonempty (Set.Ioo (⊥ : KEqualPartition α k) ⊤)] (R : Type w) [Ring R]
    [StrongRankCondition R] {d : ℕ} (h : ∀ t, d + t * (k - 2) + 3 ≠ Fintype.card α) :
    Module.finrank R (reducedCellCohomology R R (nerve (Set.Ioo (⊥ : KEqualPartition α k) ⊤)) d) =
      0 := by
  rw [IsCLLabeling.finrank_reducedCellCohomology_Ioo (κ := ofArrowLabeling (⊥ : KEqualPartition α k)
    (edgeLabeling stepLabel)) (r := .nil ⊥) (isCLLabeling_stepLabel (by omega)) trivial,
    natCard_falling (by omega)]
  have hn : 3 ≤ Fintype.card α := hk.trans (Fact.out : k ≤ Fintype.card α)
  refine (fallingCount_eq hk (d + 2) _ 0 (by omega)).2 fun t ht => h t ?_
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [show 3 + c - 2 = c + 1 by omega]
  have e : t * (3 + c) = t * (c + 1) + 2 * t := by ring
  omega

omit hk in
/-- The falling chains with the numbers of the blocks that are formed. -/
theorem exists_equiv_falling (hk : 3 ≤ k) :
    ∃ e : {c : SaturatedChain (⊥ : KEqualPartition α k) ⊤ //
        IsFalling (ofArrowLabeling ⊥ (edgeLabeling stepLabel)) (.nil ⊥) c.1} ≃
      Σ t : ℕ, Fin (kEqualBetti k t (Fintype.card α)),
      ∀ c, c.1.1.length + (e c).1 * k + 1 = Fintype.card α + 2 * (e c).1 := by
  have hn : 3 ≤ Fintype.card α := hk.trans (Fact.out : k ≤ Fintype.card α)
  let X := {c : SaturatedChain (⊥ : KEqualPartition α k) ⊤ //
    IsFalling (ofArrowLabeling ⊥ (edgeLabeling stepLabel)) (.nil ⊥) c.1}
  have hX : ∀ l, Nat.card {c : X // c.1.1.length = l} = fallingCount k l (Fintype.card α) 0 :=
    fun l => (Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter _ _)).trans
      (natCard_falling (by omega) l)
  have hcount := fun l => fallingCount_eq hk l (Fintype.card α) 0 (by omega)
  -- the number of the blocks that are formed
  have hex : ∀ c : X, ∃ t, c.1.1.length + t * k + 1 = Fintype.card α + 2 * t := fun c => by
    by_contra hno
    push Not at hno
    have h₁ := (hX c.1.1.length).trans ((hcount _).2 hno)
    exact (Nat.card_pos_iff.mpr ⟨⟨⟨c, rfl⟩⟩, inferInstance⟩ : 0 < Nat.card
      {d : X // d.1.1.length = c.1.1.length}).ne' h₁
  choose g hg using hex
  have huniq : ∀ {a t t' : ℕ}, a + t * k + 1 = Fintype.card α + 2 * t →
      a + t' * k + 1 = Fintype.card α + 2 * t' → t = t' := by
    intro a t t' h h'
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hk
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h₁ | h₁ <;>
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt h₁
      have := Nat.zero_le (d * c)
      ring_nf at h h' this
      omega
  have hfib : ∀ t, Nonempty ({c : X // g c = t} ≃ Fin (kEqualBetti k t (Fintype.card α))) := by
    intro t
    refine ⟨Finite.equivFinOfCardEq ?_⟩
    by_cases hl : ∃ l, l + t * k + 1 = Fintype.card α + 2 * t
    · obtain ⟨l, hl⟩ := hl
      rw [kEqualBetti, ← (hcount l).1 t hl, ← hX l]
      refine Nat.card_congr (Equiv.subtypeEquivRight fun c => ⟨?_, ?_⟩)
      · rintro rfl
        have := hg c
        omega
      · rintro rfl
        exact huniq (hg c) hl
    · rw [kEqualBetti, kEqualNumber_eq_zero (by omega) (by
        by_contra h
        have h₀ : t = 0 → t * k = 0 := fun h => by rw [h, zero_mul]
        exact hl ⟨Fintype.card α + 2 * t - t * k - 1, by omega⟩)]
      exact Nat.card_eq_zero.mpr (Or.inl ⟨fun c => hl ⟨_, c.2 ▸ hg c.1⟩⟩)
  refine ⟨(Equiv.sigmaFiberEquiv g).symm.trans (Equiv.sigmaCongrRight fun t => (hfib t).some),
    fun c => hg c⟩

omit hk in
/-- **The homotopy type of the k-equal partition lattice** (Björner and Welker). Let `3 ≤ k < n`.
The order complex of the partitions different from `⊥` and `⊤` is homotopy equivalent to a wedge of
spheres, with `kEqualBetti k t n` spheres of dimension `n - 3 - t (k - 2)` for each `t`. -/
theorem nonempty_homotopyEquiv_sphereWedge {α : Type} [Fintype α] [LinearOrder α] {k : ℕ}
    [Fact (k ≤ Fintype.card α)] (hk : 3 ≤ k) [Nonempty (Set.Ioo (⊥ : KEqualPartition α k) ⊤)] :
    Nonempty (Nerve.Poly
      (orderComplex (Set.Ioo (⊥ : KEqualPartition α k) ⊤)).toPreAbstractSimplicialComplex ≃ₕ
      TopCat.sphereWedge.{0} fun p : Σ t : ℕ, Fin (kEqualBetti k t (Fintype.card α)) =>
        Fintype.card α - 3 - p.1 * (k - 2)) := by
  obtain ⟨φ⟩ := IsCLLabeling.nonempty_homotopyEquiv_sphereWedge_Ioo
    (κ := ofArrowLabeling (⊥ : KEqualPartition α k) (edgeLabeling stepLabel))
    (z := (⊤ : KEqualPartition α k)) (r := .nil ⊥) (isCLLabeling_stepLabel (by omega)) trivial
  obtain ⟨e, he⟩ := exists_equiv_falling (α := α) hk
  obtain ⟨ψ⟩ := nonempty_sphereWedge_homeomorph e
    fun p => Fintype.card α - 3 - p.1 * (k - 2)
  have hd : (fun c => Fintype.card α - 3 - (e c).1 * (k - 2)) = fun c => c.1.1.length - 2 :=
    funext fun c => by
      have h := he c
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
      rw [show 3 + m - 2 = m + 1 by omega]
      have e' : (e c).1 * (3 + m) = (e c).1 * (m + 1) + 2 * (e c).1 := by ring
      omega
  rw [hd] at ψ
  exact ⟨φ.trans ψ.toHomotopyEquiv⟩

omit hk in
/-- **The Möbius function of the k-equal partition lattice** for `k ≥ 3`. -/
theorem mu_bot_top [LocallyFiniteOrder (KEqualPartition α k)] [DecidableEq (KEqualPartition α k)]
    (hk : 3 ≤ k) : IncidenceAlgebra.mu ℤ (⊥ : KEqualPartition α k) ⊤ =
      ∑ t ∈ range (Fintype.card α + 1),
        (-1) ^ (Fintype.card α + t * k + 1) * (kEqualBetti k t (Fintype.card α) : ℤ) := by
  obtain ⟨e, he⟩ := exists_equiv_falling (α := α) hk
  rw [IsCLLabeling.mu_eq_finsum (κ := ofArrowLabeling (⊥ : KEqualPartition α k)
    (edgeLabeling stepLabel)) (r := .nil ⊥) (isCLLabeling_stepLabel (by omega)) trivial bot_le,
    ← finsum_comp_equiv e.symm]
  have hterm : ∀ p : Σ t : ℕ, Fin (kEqualBetti k t (Fintype.card α)),
      (-1 : ℤ) ^ (e.symm p).1.1.length = (-1) ^ (Fintype.card α + p.1 * k + 1) := fun p => by
    have h := he (e.symm p)
    rw [e.apply_symm_apply] at h
    have h' : (-1 : ℤ) ^ ((e.symm p).1.1.length + 2 * (p.1 * k + 1)) =
        (-1) ^ (Fintype.card α + p.1 * k + 1 + 2 * p.1) := congrArg _ (by omega)
    rwa [pow_add, pow_add _ (Fintype.card α + p.1 * k + 1), pow_mul, pow_mul, neg_one_sq, one_pow,
      one_pow, mul_one, mul_one] at h'
  rw [finsum_congr hterm]
  have hzero : ∀ t, Fintype.card α < t → kEqualBetti k t (Fintype.card α) = 0 := fun t ht =>
    kEqualNumber_eq_zero (by omega) (by nlinarith) 0
  have hsupp : (Function.support fun p : Σ t : ℕ, Fin (kEqualBetti k t (Fintype.card α)) =>
      (-1 : ℤ) ^ (Fintype.card α + p.1 * k + 1)) ⊆
      ((range (Fintype.card α + 1)).sigma fun t => (univ : Finset (Fin (kEqualBetti k t
        (Fintype.card α)))) : Finset _) := fun p _ => by
    refine mem_coe.mpr (mem_sigma.mpr ⟨mem_range.mpr ?_, mem_univ _⟩)
    by_contra h
    exact Nat.not_lt_zero _ (p.2.isLt.trans_eq (hzero p.1 (by omega)))
  rw [finsum_eq_sum_of_support_subset _ hsupp, sum_sigma]
  refine sum_congr rfl fun t _ => ?_
  refine (sum_const ((-1 : ℤ) ^ (Fintype.card α + t * k + 1))).trans ?_
  rw [card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]

end KEqualPartition

end TopComb.LexShelling

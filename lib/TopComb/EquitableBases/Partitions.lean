module

public import TopComb.EquitableBases.Exchange
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.Floor.Semifield
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Data.Rat.Floor
public import Mathlib.Data.Set.Card.Arithmetic
public import Mathlib.Order.Preorder.Finite

/-! # Equitable partitions of a matroid into bases

If the ground set of a matroid is the disjoint union of `k` bases, then for every subset `S` there
is a partition into `k` bases each of which contains `⌊|S| / k⌋` or `⌈|S| / k⌉` elements of `S`
(`exists_partition_floor_le_ncard_inter_le_ceil`). For two disjoint sets `S₁` and `S₂` there is a
partition into `k` bases such that the numbers of elements in `S₁` differ by at most one and the
numbers of elements in `S₂` differ by at most two (`exists_partition_two_sets`), with a list of the
pairs of numbers that occur (`exists_pairs_of_abs_sub_le`) and a corollary for two bases
(`exists_two_bases_two_sets`).

Partitions into bases are described by families `B : ι → Set α` (`IsBasePartition`). The set that is
partitioned can be any union of disjoint bases.

## References

* H. Akrami, S. Liu, R. Raj, L. A. Végh, *Matroids are Equitable*, arXiv:2507.12100.
-/

@[expose] public section

namespace TopComb

namespace EquitableBases

open Set
open scoped symmDiff

variable {α ι : Type*} {M : Matroid α} {U : Set α} {B : ι → Set α}

/-- The sets `B i` are pairwise disjoint bases of the matroid `M`, and their union is `U`. -/
structure IsBasePartition (M : Matroid α) (U : Set α) (B : ι → Set α) : Prop where
  isBase : ∀ i, M.IsBase (B i)
  disjoint : Pairwise fun i j => Disjoint (B i) (B j)
  iUnion_eq : ⋃ i, B i = U

namespace IsBasePartition

theorem subset (h : IsBasePartition M U B) (i : ι) : B i ⊆ U :=
  h.iUnion_eq ▸ subset_iUnion B i

theorem eq_of_mem (h : IsBasePartition M U B) {i j : ι} {a : α} (hi : a ∈ B i) (hj : a ∈ B j) :
    i = j := by
  by_contra hij
  exact (h.disjoint hij).le_bot ⟨hi, hj⟩

theorem finite_ground [Finite ι] [M.RankFinite] (h : IsBasePartition M U B) : U.Finite :=
  h.iUnion_eq ▸ finite_iUnion fun i => (h.isBase i).finite

/-- There are finitely many partitions of a given set into a given finite number of bases. -/
theorem finite_partitions [Finite ι] [M.RankFinite] (h : IsBasePartition M U B) :
    {B' : ι → Set α | IsBasePartition M U B'}.Finite :=
  (Finite.pi' fun _ => h.finite_ground.finite_subsets).subset fun _ h' i => h'.subset i

/-- The numbers of elements in a set `S` add up. -/
theorem sum_ncard_inter [Fintype ι] [M.RankFinite] (h : IsBasePartition M U B) (S : Set α) :
    ∑ i, (B i ∩ S).ncard = (S ∩ U).ncard := by
  classical
  have h1 : S ∩ U = ⋃ i, B i ∩ S := by rw [← iUnion_inter, h.iUnion_eq, inter_comm]
  rw [h1, ncard_iUnion_of_finite (fun i => (h.isBase i).finite.inter_of_left S)
    fun i j hij => (h.disjoint hij).mono inter_subset_left inter_subset_left,
    finsum_eq_sum_of_fintype]

/-- **Exchange in a partition.** If `B j` has more elements in `S` than `B i`, then for some
`t ∈ B i \ S` there is another partition, which differs only in the sets with the indices `i` and
`j`, such that `t` moves from the `i`-th to the `j`-th set, all other elements outside of `S`
remain in their sets, and the `i`-th set gains one element of `S`. -/
theorem exists_exchange [M.RankFinite] (h : IsBasePartition M U B) {i j : ι} {S : Set α}
    (hS : (B i ∩ S).ncard < (B j ∩ S).ncard) :
    ∃ t ∈ B i \ S, ∃ B' : ι → Set α, IsBasePartition M U B' ∧ (∀ l, l ≠ i → l ≠ j → B' l = B l) ∧
      B' i \ S = (B i \ S) \ {t} ∧ B' j \ S = insert t (B j \ S) ∧
      (B' i ∩ S).ncard = (B i ∩ S).ncard + 1 ∧ (B j ∩ S).ncard = (B' j ∩ S).ncard + 1 := by
  classical
  have hij : i ≠ j := by rintro rfl; exact lt_irrefl _ hS
  have hd := h.disjoint hij
  obtain ⟨t, ht, X, htX, hXS, hXB, h1, h2⟩ :=
    exists_exchangeable_set (h.isBase i) (h.isBase j) hd hS
  let B' : ι → Set α := fun l => if l = i then B i ∆ X else if l = j then B j ∆ X else B l
  have hi : B' i = B i ∆ X := by simp [B']
  have hj : B' j = B j ∆ X := by simp [B', hij.symm]
  have hl (l : ι) (h3 : l ≠ i) (h4 : l ≠ j) : B' l = B l := by simp [B', h3, h4]
  have hXt {a : α} (ha : a ∉ S) : a ∈ X ↔ a = t :=
    ⟨fun h3 => (hXS h3).resolve_right ha, fun h3 => h3 ▸ htX⟩
  have hsub : B i ∆ X ∪ B j ∆ X = B i ∪ B j := by
    ext a
    have h3 := @hXB a
    have h4 : a ∈ B i → a ∉ B j := fun h5 h6 => hd.le_bot ⟨h5, h6⟩
    simp only [mem_union, mem_symmDiff] at h3 ⊢
    tauto
  have hdis : Disjoint (B i ∆ X) (B j ∆ X) := by
    rw [disjoint_left]
    intro a
    have h3 := @hXB a
    have h4 : a ∈ B i → a ∉ B j := fun h5 h6 => hd.le_bot ⟨h5, h6⟩
    simp only [mem_union, mem_symmDiff] at h3 ⊢
    tauto
  have hdl {l : ι} (h3 : l ≠ i) (h4 : l ≠ j) : Disjoint (B l) (B i ∆ X ∪ B j ∆ X) := by
    rw [hsub, disjoint_union_right]
    exact ⟨h.disjoint h3, h.disjoint h4⟩
  have hBi : B' i \ S = (B i \ S) \ {t} := by
    ext a
    rw [hi]
    by_cases ha : a ∈ S
    · simp [ha]
    · have h3 := ht.1
      simp only [mem_sdiff, mem_symmDiff, ha, hXt ha, mem_singleton_iff, not_false_eq_true,
        and_true]
      constructor
      · rintro (h4 | ⟨rfl, h4⟩)
        · exact h4
        · exact absurd h3 h4
      · exact Or.inl
  have htj : t ∉ B j := fun h3 => hd.le_bot ⟨ht.1, h3⟩
  have hBj : B' j \ S = insert t (B j \ S) := by
    ext a
    rw [hj]
    by_cases ha : a ∈ S
    · have : a ≠ t := fun h3 => ht.2 (h3 ▸ ha)
      simp [ha, this]
    · simp only [mem_sdiff, mem_symmDiff, ha, hXt ha, mem_insert_iff, not_false_eq_true, and_true]
      constructor
      · rintro (h4 | h4)
        · exact Or.inr h4.1
        · exact Or.inl h4.1
      · rintro (rfl | h4)
        · exact Or.inr ⟨rfl, htj⟩
        · exact Or.inl ⟨h4, fun h5 => htj (h5 ▸ h4)⟩
  have hfin (l : ι) := (h.isBase l).finite
  have hbi : M.IsBase (B' i) := hi ▸ h1
  have hbj : M.IsBase (B' j) := hj ▸ h2
  have hb (l : ι) : M.IsBase (B' l) := by
    by_cases h3 : l = i
    · exact h3 ▸ hbi
    · by_cases h4 : l = j
      · exact h4 ▸ hbj
      · exact hl l h3 h4 ▸ h.isBase l
  refine ⟨t, ht, B', ⟨hb, ?_, ?_⟩, hl, hBi, hBj, ?_, ?_⟩
  · intro l m hlm
    by_cases h3 : l = i
    · subst h3
      by_cases h4 : m = j
      · subst h4
        rwa [hi, hj]
      · rw [hi, hl m hlm.symm h4]
        exact ((hdl hlm.symm h4).mono_right subset_union_left).symm
    · by_cases h4 : l = j
      · subst h4
        by_cases h5 : m = i
        · subst h5
          rw [hi, hj]
          exact hdis.symm
        · rw [hj, hl m h5 hlm.symm]
          exact ((hdl h5 hlm.symm).mono_right subset_union_right).symm
      · rw [hl l h3 h4]
        by_cases h5 : m = i
        · subst h5
          rw [hi]
          exact (hdl h3 h4).mono_right subset_union_left
        · by_cases h6 : m = j
          · subst h6
            rw [hj]
            exact (hdl h3 h4).mono_right subset_union_right
          · rw [hl m h5 h6]
            exact h.disjoint hlm
  · rw [← h.iUnion_eq]
    ext a
    have h3 := Set.ext_iff.mp hsub a
    rw [mem_union, mem_union] at h3
    simp only [mem_iUnion]
    constructor
    · rintro ⟨l, hla⟩
      by_cases h4 : l = i
      · exact (h3.mp (Or.inl (hi ▸ h4 ▸ hla))).elim (fun h => ⟨i, h⟩) fun h => ⟨j, h⟩
      · by_cases h5 : l = j
        · exact (h3.mp (Or.inr (hj ▸ h5 ▸ hla))).elim (fun h => ⟨i, h⟩) fun h => ⟨j, h⟩
        · exact ⟨l, hl l h4 h5 ▸ hla⟩
    · rintro ⟨l, hla⟩
      by_cases h4 : l = i
      · exact (h3.mpr (Or.inl (h4 ▸ hla))).elim (fun h => ⟨i, hi ▸ h⟩) fun h => ⟨j, hj ▸ h⟩
      · by_cases h5 : l = j
        · exact (h3.mpr (Or.inr (h5 ▸ hla))).elim (fun h => ⟨i, hi ▸ h⟩) fun h => ⟨j, hj ▸ h⟩
        · exact ⟨l, (hl l h4 h5).symm ▸ hla⟩
  · have h3 := ncard_inter_add_ncard_sdiff_eq_ncard (B' i) S hbi.finite
    have h4 := ncard_inter_add_ncard_sdiff_eq_ncard (B i) S (hfin i)
    have h5 := ncard_sdiff_singleton_add_one ht (hfin i).sdiff
    rw [hBi, hbi.ncard_eq_ncard_of_isBase (h.isBase i)] at h3
    lia
  · have h3 := ncard_inter_add_ncard_sdiff_eq_ncard (B' j) S hbj.finite
    have h4 := ncard_inter_add_ncard_sdiff_eq_ncard (B j) S (hfin j)
    have h5 := ncard_insert_of_notMem (fun h6 => htj h6.1 : t ∉ B j \ S) (hfin j).sdiff
    rw [hBj, hbj.ncard_eq_ncard_of_isBase (h.isBase j)] at h3
    lia

/-- The numbers of elements after an exchange as in `exists_exchange`, for a set `R` that is
disjoint from `S`. -/
theorem ncard_inter_of_exchange [M.RankFinite] (h : IsBasePartition M U B) {B' : ι → Set α}
    {i j : ι} {S R : Set α} {t : α} (hij : i ≠ j) (ht : t ∈ B i \ S) (hR : Disjoint R S)
    (hi : B' i \ S = (B i \ S) \ {t}) (hj : B' j \ S = insert t (B j \ S)) :
    (t ∈ R → (B i ∩ R).ncard = (B' i ∩ R).ncard + 1 ∧ (B' j ∩ R).ncard = (B j ∩ R).ncard + 1) ∧
      (t ∉ R → (B i ∩ R).ncard = (B' i ∩ R).ncard ∧ (B' j ∩ R).ncard = (B j ∩ R).ncard) := by
  have hr (A : Set α) : A ∩ R = (A \ S) ∩ R := by
    ext a
    have h1 : a ∈ R → a ∉ S := fun h2 h3 => hR.le_bot ⟨h2, h3⟩
    simp only [mem_inter_iff, mem_sdiff]
    tauto
  have htj : t ∉ B j := fun h1 => hij (h.eq_of_mem ht.1 h1)
  rw [hr (B' i), hr (B' j), hi, hj, sdiff_inter_right_comm, ← hr]
  constructor
  · intro htR
    refine ⟨(ncard_sdiff_singleton_add_one (show t ∈ B i ∩ R from ⟨ht.1, htR⟩)
      ((h.isBase i).finite.inter_of_left R)).symm, ?_⟩
    rw [insert_inter_of_mem htR, ← hr, ncard_insert_of_notMem (fun h1 : t ∈ B j ∩ R => htj h1.1)
      ((h.isBase j).finite.inter_of_left R)]
  · intro htR
    rw [insert_inter_of_notMem htR, ← hr,
      sdiff_singleton_eq_self fun h1 : t ∈ B i ∩ R => htR h1.2]
    exact ⟨rfl, rfl⟩

end IsBasePartition

/-- The change of a sum if only two of its terms change. -/
theorem sum_add_add_eq [Fintype ι] {β : Type*} [AddCommMonoid β] {f g : ι → β} {i j : ι}
    (hij : i ≠ j) (h : ∀ l, l ≠ i → l ≠ j → g l = f l) :
    ∑ l, g l + (f i + f j) = ∑ l, f l + (g i + g j) := by
  classical
  have h1 (u : ι → β) : ∑ l, u l = u i + u j + ∑ l ∈ (Finset.univ.erase i).erase j, u l := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩), add_assoc]
  rw [h1 g, h1 f, Finset.sum_congr rfl fun l hl => h l (Finset.mem_erase.mp
    (Finset.mem_erase.mp hl).2).1 (Finset.mem_erase.mp hl).1]
  ac_rfl

/-- Integers with sum `s` that differ by at most one lie between `⌊s / n⌋` and `⌈s / n⌉`. -/
theorem floor_le_and_le_ceil [Fintype ι] {a : ι → ℕ} (h : ∀ i j, a j ≤ a i + 1) (i : ι) :
    ⌊((∑ l, a l : ℕ) : ℚ) / Fintype.card ι⌋₊ ≤ a i ∧
      a i ≤ ⌈((∑ l, a l : ℕ) : ℚ) / Fintype.card ι⌉₊ := by
  classical
  have hn : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i⟩
  have hn' : (0 : ℚ) < Fintype.card ι := by exact_mod_cast hn
  constructor
  · refine Nat.lt_succ_iff.mp ((Nat.floor_lt (by positivity)).mpr ?_)
    rw [div_lt_iff₀ hn']
    have h1 : ∑ l, a l < ∑ _l : ι, (a i + 1) :=
      Finset.sum_lt_sum (fun l _ => h i l) ⟨i, Finset.mem_univ i, Nat.lt_succ_self _⟩
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm] at h1
    exact_mod_cast h1
  · by_contra! h1
    have h2 : ((∑ l, a l : ℕ) : ℚ) / Fintype.card ι ≤ (a i - 1 : ℕ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_sub_one_of_lt h1)
    rw [div_le_iff₀ hn'] at h2
    have h3 : ∑ _l : ι, (a i - 1) < ∑ l, a l :=
      Finset.sum_lt_sum (fun l _ => Nat.sub_le_iff_le_add.mpr (h l i))
        ⟨i, Finset.mem_univ i, by lia⟩
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm] at h3
    exact absurd h3 (not_lt.mpr (by exact_mod_cast h2))

/-- The sum of the squares of the numbers of elements of `S` in the sets of a family. -/
noncomputable def squareSum [Fintype ι] (S : Set α) (B : ι → Set α) : ℕ :=
  ∑ l, (B l ∩ S).ncard ^ 2

/-- The change of `squareSum` if one element of `S` moves from the `j`-th to the `i`-th set. -/
theorem squareSum_of_move [Fintype ι] {S : Set α} {B B' : ι → Set α} {i j : ι} (hij : i ≠ j)
    (hl : ∀ l, l ≠ i → l ≠ j → B' l = B l) (hi : (B' i ∩ S).ncard = (B i ∩ S).ncard + 1)
    (hj : (B j ∩ S).ncard = (B' j ∩ S).ncard + 1) :
    squareSum S B' + 2 * (B j ∩ S).ncard = squareSum S B + 2 * (B i ∩ S).ncard + 2 := by
  have h := sum_add_add_eq (f := fun l => (B l ∩ S).ncard ^ 2)
    (g := fun l => (B' l ∩ S).ncard ^ 2) hij fun l h2 h3 => by rw [hl l h2 h3]
  rw [hi, hj] at h
  rw [hj]
  unfold squareSum
  linarith

/-- `squareSum` does not change if the numbers do not change. -/
theorem squareSum_of_eq [Fintype ι] {S : Set α} {B B' : ι → Set α} {i j : ι}
    (hl : ∀ l, l ≠ i → l ≠ j → B' l = B l) (hi : (B' i ∩ S).ncard = (B i ∩ S).ncard)
    (hj : (B' j ∩ S).ncard = (B j ∩ S).ncard) : squareSum S B' = squareSum S B := by
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases h1 : l = i
  · rw [h1, hi]
  · by_cases h2 : l = j
    · rw [h2, hj]
    · rw [hl l h1 h2]

/-- For every set `S` some partition into bases has the property that the numbers of elements of
`S` in its sets differ by at most one. -/
theorem IsBasePartition.exists_ncard_inter_le_add_one [Finite ι] [M.RankFinite]
    (h : IsBasePartition M U B) (S : Set α) :
    ∃ B' : ι → Set α, IsBasePartition M U B' ∧
      ∀ i j, (B' j ∩ S).ncard ≤ (B' i ∩ S).ncard + 1 := by
  have : Fintype ι := Fintype.ofFinite ι
  obtain ⟨B', hB', hmin⟩ := h.finite_partitions.exists_minimalFor (squareSum S) _ ⟨B, h⟩
  have hB' : IsBasePartition M U B' := hB'
  refine ⟨B', hB', fun i j => ?_⟩
  by_contra! hij
  obtain ⟨t, -, B'', hB'', hl, -, -, hi, hj⟩ := hB'.exists_exchange (i := i) (j := j) (S := S)
    (by lia)
  have hne : i ≠ j := by rintro rfl; lia
  have h1 := squareSum_of_move hne hl hi hj
  have h2 := hmin hB'' (by lia)
  lia

/-- **Matroids are equitable**, for any union `U` of disjoint bases. If `U` is the disjoint union
of `k` bases, then for every set `S ⊆ U` there is a partition of `U` into `k` bases each of which
contains at least `⌊|S| / k⌋` and at most `⌈|S| / k⌉` elements of `S`. -/
theorem IsBasePartition.exists_floor_le_ncard_inter_le_ceil [Fintype ι] [M.RankFinite]
    (h : IsBasePartition M U B) {S : Set α} (hS : S ⊆ U) :
    ∃ B' : ι → Set α, IsBasePartition M U B' ∧ ∀ i,
      ⌊(S.ncard : ℚ) / Fintype.card ι⌋₊ ≤ (B' i ∩ S).ncard ∧
        (B' i ∩ S).ncard ≤ ⌈(S.ncard : ℚ) / Fintype.card ι⌉₊ := by
  obtain ⟨B', hB', h1⟩ := h.exists_ncard_inter_le_add_one S
  refine ⟨B', hB', fun i => ?_⟩
  have h2 := floor_le_and_le_ceil h1 i
  rwa [hB'.sum_ncard_inter S, inter_eq_left.mpr hS] at h2

/-- **Matroids are equitable.** If the ground set of a matroid is the disjoint union of `k` bases
and `S` is a subset of the ground set, then there is a partition of the ground set into `k` bases
`B' 0, …, B' (k - 1)` with `⌊|S| / k⌋ ≤ |B' i ∩ S| ≤ ⌈|S| / k⌉` for all `i`. Theorem 1.1 of
arXiv:2507.12100 (H. Akrami, S. Liu, R. Raj, L. A. Végh), conjectured by Z. Fekete and
J. Szabó. -/
theorem exists_partition_floor_le_ncard_inter_le_ceil (M : Matroid α) [M.RankFinite] {k : ℕ}
    {B : Fin k → Set α} (h : IsBasePartition M M.E B) {S : Set α} (hS : S ⊆ M.E) :
    ∃ B' : Fin k → Set α, IsBasePartition M M.E B' ∧ ∀ i,
      ⌊(S.ncard : ℚ) / k⌋₊ ≤ (B' i ∩ S).ncard ∧ (B' i ∩ S).ncard ≤ ⌈(S.ncard : ℚ) / k⌉₊ := by
  simpa using h.exists_floor_le_ncard_inter_le_ceil hS

/-- A partition into bases that minimizes first the sum of the squares of the numbers of elements
in `S₁` and in `S₂`, then the sum of the squares of the numbers of elements in `S₁ ∪ S₂`, and then
the sum of the squares of the numbers of elements in `S₁`. -/
def IsTwoSetMinimal [Fintype ι] (M : Matroid α) (U S₁ S₂ : Set α) (B : ι → Set α) : Prop :=
  ∀ B' : ι → Set α, IsBasePartition M U B' →
    squareSum S₁ B + squareSum S₂ B ≤ squareSum S₁ B' + squareSum S₂ B' ∧
      (squareSum S₁ B' + squareSum S₂ B' = squareSum S₁ B + squareSum S₂ B →
        squareSum (S₁ ∪ S₂) B ≤ squareSum (S₁ ∪ S₂) B' ∧
          (squareSum (S₁ ∪ S₂) B' = squareSum (S₁ ∪ S₂) B → squareSum S₁ B ≤ squareSum S₁ B'))

theorem IsBasePartition.exists_isTwoSetMinimal [Fintype ι] [M.RankFinite]
    (h : IsBasePartition M U B) (S₁ S₂ : Set α) :
    ∃ B' : ι → Set α, IsBasePartition M U B' ∧ IsTwoSetMinimal M U S₁ S₂ B' := by
  let pot : (ι → Set α) → ℕ ×ₗ ℕ ×ₗ ℕ := fun B =>
    toLex (squareSum S₁ B + squareSum S₂ B, toLex (squareSum (S₁ ∪ S₂) B, squareSum S₁ B))
  obtain ⟨B', hB', hmin⟩ := h.finite_partitions.exists_minimalFor pot _ ⟨B, h⟩
  refine ⟨B', hB', fun B'' h2 => ?_⟩
  have h3 : ¬ pot B'' < pot B' := fun h3 => absurd (hmin h2 h3.le) (not_le.mpr h3)
  simp only [pot, Prod.Lex.toLex_lt_toLex, not_or, not_and] at h3
  refine ⟨not_lt.mp h3.1, fun h4 => ⟨not_lt.mp (h3.2 h4).1, fun h5 => ?_⟩⟩
  exact not_lt.mp ((h3.2 h4).2 h5)

section TwoSets

variable {S₁ S₂ : Set α}

theorem ncard_inter_union (hd : Disjoint S₁ S₂) {A : Set α} (hA : A.Finite) :
    (A ∩ (S₁ ∪ S₂)).ncard = (A ∩ S₁).ncard + (A ∩ S₂).ncard := by
  rw [inter_union_distrib_left]
  exact ncard_union_eq (hd.mono inter_subset_right inter_subset_right)
    (hA.inter_of_left _) (hA.inter_of_left _)

variable [Fintype ι] [M.RankFinite]

/-- In a minimal partition the two numbers do not both increase. Claim 4.2 of arXiv:2507.12100
(H. Akrami, S. Liu, R. Raj, L. A. Végh). -/
theorem IsTwoSetMinimal.ncard_inter_le (h : IsBasePartition M U B)
    (hmin : IsTwoSetMinimal M U S₁ S₂ B) (hd : Disjoint S₁ S₂) {i j : ι}
    (h1 : (B i ∩ S₁).ncard < (B j ∩ S₁).ncard) : (B j ∩ S₂).ncard ≤ (B i ∩ S₂).ncard := by
  by_contra! h2
  have hfin (l : ι) := (h.isBase l).finite
  have hij : j ≠ i := by rintro rfl; exact lt_irrefl _ h1
  have h3 := ncard_inter_add_ncard_sdiff_eq_ncard (B i) (S₁ ∪ S₂) (hfin i)
  have h4 := ncard_inter_add_ncard_sdiff_eq_ncard (B j) (S₁ ∪ S₂) (hfin j)
  rw [ncard_inter_union hd (hfin _), sdiff_eq] at h3 h4
  have h5 := (h.isBase i).ncard_eq_ncard_of_isBase (h.isBase j)
  obtain ⟨t, ht, B', hB', hl, hi, hj, -, -⟩ :=
    h.exists_exchange (i := j) (j := i) (S := (S₁ ∪ S₂)ᶜ) (by lia)
  have hfin' (l : ι) := (hB'.isBase l).finite
  have e1 := h.ncard_inter_of_exchange hij ht
    (disjoint_compl_right.mono_left (subset_union_left (s := S₁) (t := S₂))) hi hj
  have e2 := h.ncard_inter_of_exchange hij ht
    (disjoint_compl_right.mono_left (subset_union_right (s := S₁) (t := S₂))) hi hj
  have u1 := ncard_inter_union hd (hfin i)
  have u2 := ncard_inter_union hd (hfin j)
  have u3 := ncard_inter_union hd (hfin' i)
  have u4 := ncard_inter_union hd (hfin' j)
  have hl' : ∀ l, l ≠ i → l ≠ j → B' l = B l := fun l h6 h7 => hl l h7 h6
  obtain ⟨m1, m2⟩ := hmin B' hB'
  rcases not_not.mp ht.2 with ht1 | ht2
  · obtain ⟨a1, a2⟩ := e1.1 ht1
    obtain ⟨a3, a4⟩ := e2.2 fun h5 => hd.le_bot ⟨ht1, h5⟩
    have g1 := squareSum_of_move hij.symm hl' a2 a1
    have g2 := squareSum_of_eq hl' a4 a3.symm
    have g3 := squareSum_of_move (S := S₁ ∪ S₂) hij.symm hl' (by lia) (by lia)
    lia
  · obtain ⟨a1, a2⟩ := e2.1 ht2
    obtain ⟨a3, a4⟩ := e1.2 fun h5 => hd.le_bot ⟨h5, ht2⟩
    have g1 := squareSum_of_move hij.symm hl' a2 a1
    have g2 := squareSum_of_eq hl' a4 a3.symm
    have g3 := squareSum_of_move (S := S₁ ∪ S₂) hij.symm hl' (by lia) (by lia)
    lia

/-- In a minimal partition the numbers of elements of `S₁` differ by at most one. -/
theorem IsTwoSetMinimal.ncard_inter_left_le (h : IsBasePartition M U B)
    (hmin : IsTwoSetMinimal M U S₁ S₂ B) (hd : Disjoint S₁ S₂) (i j : ι) :
    (B j ∩ S₁).ncard ≤ (B i ∩ S₁).ncard + 1 := by
  by_contra! h1
  have hfin (l : ι) := (h.isBase l).finite
  have hij : i ≠ j := by rintro rfl; lia
  have h2 := hmin.ncard_inter_le h hd (i := i) (j := j) (by lia)
  obtain ⟨t, ht, B', hB', hl, hi, hj, b1, b2⟩ :=
    h.exists_exchange (i := i) (j := j) (S := S₁) (by lia)
  have hfin' (l : ι) := (hB'.isBase l).finite
  have e2 := h.ncard_inter_of_exchange hij ht hd.symm hi hj
  have u1 := ncard_inter_union hd (hfin i)
  have u2 := ncard_inter_union hd (hfin j)
  have u3 := ncard_inter_union hd (hfin' i)
  have u4 := ncard_inter_union hd (hfin' j)
  have hl' : ∀ l, l ≠ j → l ≠ i → B' l = B l := fun l h6 h7 => hl l h7 h6
  obtain ⟨m1, m2⟩ := hmin B' hB'
  have g1 := squareSum_of_move hij hl b1 b2
  by_cases ht2 : t ∈ S₂
  · obtain ⟨a1, a2⟩ := e2.1 ht2
    have g2 := squareSum_of_move hij.symm hl' a2 a1
    have g3 := squareSum_of_eq (S := S₁ ∪ S₂) hl (by lia) (by lia)
    lia
  · obtain ⟨a1, a2⟩ := e2.2 ht2
    have g2 := squareSum_of_eq hl a1.symm a2
    lia

/-- In a minimal partition the numbers of elements of `S₂` differ by at most two, and if they
differ by two for some indices, then the numbers of elements of `S₁` agree. -/
theorem IsTwoSetMinimal.ncard_inter_right (h : IsBasePartition M U B)
    (hmin : IsTwoSetMinimal M U S₁ S₂ B) (hd : Disjoint S₁ S₂) {i j : ι}
    (h1 : (B i ∩ S₂).ncard + 2 ≤ (B j ∩ S₂).ncard) :
    (B j ∩ S₂).ncard = (B i ∩ S₂).ncard + 2 ∧ (B i ∩ S₁).ncard = (B j ∩ S₁).ncard := by
  have hij : i ≠ j := by rintro rfl; lia
  have h2 : (B j ∩ S₁).ncard ≤ (B i ∩ S₁).ncard := by
    by_contra! h3
    have := hmin.ncard_inter_le h hd h3
    lia
  obtain ⟨t, ht, B', hB', hl, hi, hj, b1, b2⟩ :=
    h.exists_exchange (i := i) (j := j) (S := S₂) (by lia)
  have e2 := h.ncard_inter_of_exchange hij ht hd hi hj
  have hl' : ∀ l, l ≠ j → l ≠ i → B' l = B l := fun l h6 h7 => hl l h7 h6
  obtain ⟨m1, -⟩ := hmin B' hB'
  have g1 := squareSum_of_move hij hl b1 b2
  by_cases ht2 : t ∈ S₁
  · obtain ⟨a1, a2⟩ := e2.1 ht2
    have g2 := squareSum_of_move hij.symm hl' a2 a1
    lia
  · obtain ⟨a1, a2⟩ := e2.2 ht2
    have g2 := squareSum_of_eq hl a1.symm a2
    lia

end TwoSets

/-- **Two sets.** If the ground set (or any set `U`) is the disjoint union of finitely many bases
and `S₁`, `S₂` are disjoint sets, then there is a partition into the same number of bases such that
for any two of its bases the numbers of elements in `S₁` differ by at most one, the differences for
`S₁` and for `S₂` add up to at most two, and the difference for `S₁ ∪ S₂` is at most the larger one
of the differences for `S₁` and `S₂`. Theorem 4.1 of arXiv:2507.12100 (H. Akrami, S. Liu, R. Raj,
L. A. Végh). -/
theorem exists_partition_two_sets [Finite ι] [M.RankFinite] (h : IsBasePartition M U B)
    {S₁ S₂ : Set α} (hd : Disjoint S₁ S₂) :
    ∃ B' : ι → Set α, IsBasePartition M U B' ∧ ∀ i j,
      |((S₁ ∩ B' i).ncard : ℤ) - (S₁ ∩ B' j).ncard| ≤ 1 ∧
      |((S₁ ∩ B' i).ncard : ℤ) - (S₁ ∩ B' j).ncard| +
        |((S₂ ∩ B' i).ncard : ℤ) - (S₂ ∩ B' j).ncard| ≤ 2 ∧
      |(((S₁ ∪ S₂) ∩ B' i).ncard : ℤ) - ((S₁ ∪ S₂) ∩ B' j).ncard| ≤
        max |((S₁ ∩ B' i).ncard : ℤ) - (S₁ ∩ B' j).ncard|
          |((S₂ ∩ B' i).ncard : ℤ) - (S₂ ∩ B' j).ncard| := by
  have : Fintype ι := Fintype.ofFinite ι
  obtain ⟨B', hB', hmin⟩ := h.exists_isTwoSetMinimal S₁ S₂
  refine ⟨B', hB', fun i j => ?_⟩
  simp only [inter_comm _ (B' _)]
  have hfin (l : ι) := (hB'.isBase l).finite
  rw [ncard_inter_union hd (hfin i), ncard_inter_union hd (hfin j)]
  have c1 := hmin.ncard_inter_le hB' hd (i := i) (j := j)
  have c2 := hmin.ncard_inter_le hB' hd (i := j) (j := i)
  have o1 := hmin.ncard_inter_left_le hB' hd i j
  have o2 := hmin.ncard_inter_left_le hB' hd j i
  have t1 := hmin.ncard_inter_right hB' hd (i := i) (j := j)
  have t2 := hmin.ncard_inter_right hB' hd (i := j) (j := i)
  generalize (B' i ∩ S₁).ncard = a at *
  generalize (B' j ∩ S₁).ncard = b at *
  generalize (B' i ∩ S₂).ncard = c at *
  generalize (B' j ∩ S₂).ncard = d at *
  clear * - c1 c2 o1 o2 t1 t2
  refine ⟨by rw [abs_le]; lia, ?_, ?_⟩
  · rcases abs_cases ((a : ℤ) - b) with h1 | h1 <;> rcases abs_cases ((c : ℤ) - d) with h2 | h2 <;>
      lia
  · rw [le_max_iff, abs_le, abs_le]
    push_cast
    rcases abs_cases ((a : ℤ) - b) with h1 | h1 <;> rcases abs_cases ((c : ℤ) - d) with h2 | h2 <;>
      lia

/-- **The pairs of numbers for two sets.** If families of integers `b₁` and `b₂` satisfy the three
conditions in `exists_partition_two_sets`, then either all pairs `(b₁ i, b₂ i)` are among
`(h, l)`, `(h, l + 1)`, `(h, l + 2)`, or all pairs are among `(h, l)`, `(h, l + 1)`,
`(h + 1, l - 1)`, `(h + 1, l)`, for some integers `h` and `l`. Second part of Theorem 4.1 of
arXiv:2507.12100 (H. Akrami, S. Liu, R. Raj, L. A. Végh). -/
theorem exists_pairs_of_abs_sub_le [Finite ι] {b₁ b₂ : ι → ℤ} (h₁ : ∀ i j, |b₁ i - b₁ j| ≤ 1)
    (h₂ : ∀ i j, |b₁ i - b₁ j| + |b₂ i - b₂ j| ≤ 2)
    (h₃ : ∀ i j, |b₁ i + b₂ i - (b₁ j + b₂ j)| ≤ max |b₁ i - b₁ j| |b₂ i - b₂ j|) :
    ∃ h l : ℤ,
      (∀ i, (b₁ i, b₂ i) ∈ ({(h, l), (h, l + 1), (h, l + 2)} : Set (ℤ × ℤ))) ∨
      ∀ i, (b₁ i, b₂ i) ∈
        ({(h, l), (h, l + 1), (h + 1, l - 1), (h + 1, l)} : Set (ℤ × ℤ)) := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨0, 0, Or.inl fun i => (IsEmpty.false i).elim⟩
  obtain ⟨i₀, -, hi₀⟩ := Finset.univ.exists_min_image b₁ Finset.univ_nonempty
  have hi₀ (i : ι) : b₁ i₀ ≤ b₁ i := hi₀ i (Finset.mem_univ i)
  obtain ⟨i₁, hi₁, hmin⟩ := (Finset.univ.filter fun i => b₁ i = b₁ i₀).exists_min_image b₂
    ⟨i₀, by simp⟩
  have hi₁ : b₁ i₁ = b₁ i₀ := (Finset.mem_filter.mp hi₁).2
  have hmin (i : ι) (hi : b₁ i = b₁ i₀) : b₂ i₁ ≤ b₂ i :=
    hmin i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
  have hcase (i : ι) : b₁ i = b₁ i₀ ∨ b₁ i = b₁ i₀ + 1 := by
    have := abs_le.mp (h₁ i i₀)
    have := hi₀ i
    lia
  -- the second numbers of two indices with different first numbers
  have hcross (i j : ι) (hi : b₁ i = b₁ i₀) (hj : b₁ j = b₁ i₀ + 1) :
      b₂ j = b₂ i ∨ b₂ j = b₂ i - 1 := by
    have h4 := h₂ j i
    have h5 := h₃ j i
    have h6 : |b₁ j - b₁ i| = 1 := by rw [hi, hj]; norm_num
    rw [h6] at h4 h5
    rw [max_eq_left (by lia), abs_le] at h5
    have h7 := abs_le.mp (show |b₂ j - b₂ i| ≤ 1 by lia)
    lia
  refine ⟨b₁ i₀, b₂ i₁, ?_⟩
  simp only [mem_insert_iff, mem_singleton_iff, Prod.mk.injEq]
  by_cases hex : ∃ j, b₁ j = b₁ i₀ + 1
  · obtain ⟨j, hj⟩ := hex
    refine Or.inr fun i => ?_
    rcases hcase i with hi | hi
    · have := hmin i hi
      have := hcross i j hi hj
      have := hcross i₁ j hi₁ hj
      lia
    · have := hcross i₁ i hi₁ hi
      lia
  · refine Or.inl fun i => ?_
    have hi := (hcase i).resolve_right fun h => hex ⟨i, h⟩
    have h4 := h₂ i i₁
    have h5 := hmin i hi
    rw [hi, hi₁, sub_self, abs_zero, zero_add, abs_le] at h4
    lia

/-- Two disjoint bases form a partition of their union. -/
theorem isBasePartition_pair {A₁ A₂ : Set α} (h₁ : M.IsBase A₁) (h₂ : M.IsBase A₂)
    (hd : Disjoint A₁ A₂) : IsBasePartition M (A₁ ∪ A₂) ![A₁, A₂] := by
  refine ⟨fun i => ?_, fun i j hij => ?_, ?_⟩
  · fin_cases i
    · exact h₁
    · exact h₂
  · fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact hd
    · exact hd.symm
    · exact absurd rfl hij
  · ext a
    simp [Fin.exists_fin_two]

/-- **Two bases and two sets.** Let the ground set of a matroid be the disjoint union of two bases
and let `S₁`, `S₂` be disjoint subsets of the ground set. There is a partition of the ground set
into two bases `B₁`, `B₂` such that: if `|S₁|` and `|S₂|` are odd, then
`|B₁ ∩ S₁| = ⌊|S₁| / 2⌋` and `|B₁ ∩ S₂| = ⌈|S₂| / 2⌉`; if `|S₁|` is even and `|S₂|` is odd, then
`|B₁ ∩ S₁| = |S₁| / 2` and `|B₁ ∩ S₂| = ⌊|S₂| / 2⌋`; if both are even, then
`|B₁ ∩ S₁| = |S₁| / 2` and `|S₂| / 2 - 1 ≤ |B₁ ∩ S₂| ≤ |S₂| / 2 + 1`. Corollary 1.2 of
arXiv:2507.12100 (H. Akrami, S. Liu, R. Raj, L. A. Végh). -/
theorem exists_two_bases_two_sets [M.RankFinite] {A₁ A₂ : Set α} (h₁ : M.IsBase A₁)
    (h₂ : M.IsBase A₂) (hd : Disjoint A₁ A₂) (hE : A₁ ∪ A₂ = M.E) {S₁ S₂ : Set α}
    (hS₁ : S₁ ⊆ M.E) (hS₂ : S₂ ⊆ M.E) (hS : Disjoint S₁ S₂) :
    ∃ B₁ B₂ : Set α, M.IsBase B₁ ∧ M.IsBase B₂ ∧ Disjoint B₁ B₂ ∧ B₁ ∪ B₂ = M.E ∧
      (Odd S₁.ncard → Odd S₂.ncard →
        (B₁ ∩ S₁).ncard = ⌊(S₁.ncard : ℚ) / 2⌋₊ ∧ (B₁ ∩ S₂).ncard = ⌈(S₂.ncard : ℚ) / 2⌉₊) ∧
      (Even S₁.ncard → Odd S₂.ncard →
        ((B₁ ∩ S₁).ncard : ℚ) = S₁.ncard / 2 ∧ (B₁ ∩ S₂).ncard = ⌊(S₂.ncard : ℚ) / 2⌋₊) ∧
      (Even S₁.ncard → Even S₂.ncard →
        ((B₁ ∩ S₁).ncard : ℚ) = S₁.ncard / 2 ∧
          ((B₁ ∩ S₂).ncard : ℚ) ∈ Icc ((S₂.ncard : ℚ) / 2 - 1) (S₂.ncard / 2 + 1)) := by
  have hpart : IsBasePartition M M.E ![A₁, A₂] := hE ▸ isBasePartition_pair h₁ h₂ hd
  obtain ⟨B, hB, hdiff⟩ := exists_partition_two_sets hpart hS
  have hu : B 0 ∪ B 1 = M.E := by
    rw [← hB.iUnion_eq]
    ext a
    simp [Fin.exists_fin_two]
  have s1 := hB.sum_ncard_inter S₁
  have s2 := hB.sum_ncard_inter S₂
  rw [Fin.sum_univ_two, inter_eq_left.mpr hS₁] at s1
  rw [Fin.sum_univ_two, inter_eq_left.mpr hS₂] at s2
  have hf0 := (hB.isBase 0).finite
  have hf1 := (hB.isBase 1).finite
  have h3 := hdiff 0 1
  simp only [inter_comm _ (B _)] at h3
  rw [ncard_inter_union hS hf0, ncard_inter_union hS hf1] at h3
  have hfloor (n : ℕ) : ⌊(n : ℚ) / 2⌋₊ = n / 2 := by
    rw [Nat.floor_div_ofNat, Nat.floor_natCast]
  have hceil {n : ℕ} (hn : Odd n) : ⌈(n : ℚ) / 2⌉₊ = n / 2 + 1 := by
    obtain ⟨m, rfl⟩ := hn
    rw [Nat.ceil_eq_iff (by lia)]
    have h4 : (2 * m + 1) / 2 = m := by lia
    rw [h4]
    push_cast
    constructor <;> linarith
  have hhalf {x n : ℕ} (h4 : 2 * x = n) : (x : ℚ) = n / 2 := by
    rw [← h4]
    push_cast
    ring
  have hbound {x n : ℕ} (h4 : n ≤ 2 * x + 2) (h5 : 2 * x ≤ n + 2) :
      (x : ℚ) ∈ Icc ((n : ℚ) / 2 - 1) (n / 2 + 1) := by
    have h4' : (n : ℚ) ≤ 2 * x + 2 := by exact_mod_cast h4
    have h5' : (2 * x : ℚ) ≤ n + 2 := by exact_mod_cast h5
    constructor <;> linarith
  obtain ⟨h4, h5, h6⟩ := h3
  push_cast at h6
  rw [le_max_iff, abs_le, abs_le] at h6
  -- one of the two bases has the required numbers of elements
  have key : ∃ i j : Fin 2, i ≠ j ∧
      (Odd S₁.ncard → Odd S₂.ncard →
        (B i ∩ S₁).ncard = S₁.ncard / 2 ∧ (B i ∩ S₂).ncard = S₂.ncard / 2 + 1) ∧
      (Even S₁.ncard → Odd S₂.ncard →
        2 * (B i ∩ S₁).ncard = S₁.ncard ∧ (B i ∩ S₂).ncard = S₂.ncard / 2) ∧
      (Even S₁.ncard → Even S₂.ncard → 2 * (B i ∩ S₁).ncard = S₁.ncard ∧
        S₂.ncard ≤ 2 * (B i ∩ S₂).ncard + 2 ∧ 2 * (B i ∩ S₂).ncard ≤ S₂.ncard + 2) := by
    simp only [← s1, ← s2, Nat.odd_iff, Nat.even_iff]
    have h0 : (0 : Fin 2) ≠ 1 := by decide
    rw [abs_le] at h4
    by_cases hac : (B 0 ∩ S₁).ncard < (B 1 ∩ S₁).ncard ∨
        (B 0 ∩ S₁).ncard = (B 1 ∩ S₁).ncard ∧ (B 0 ∩ S₂).ncard ≤ (B 1 ∩ S₂).ncard
    · refine ⟨0, 1, h0, ?_⟩
      generalize (B 0 ∩ S₁).ncard = a at *
      generalize (B 1 ∩ S₁).ncard = b at *
      generalize (B 0 ∩ S₂).ncard = c at *
      generalize (B 1 ∩ S₂).ncard = d at *
      clear * - h4 h5 h6 hac
      rcases abs_cases ((a : ℤ) - b) with h1 | h1 <;>
        rcases abs_cases ((c : ℤ) - d) with h2 | h2 <;> lia
    · refine ⟨1, 0, h0.symm, ?_⟩
      generalize (B 0 ∩ S₁).ncard = a at *
      generalize (B 1 ∩ S₁).ncard = b at *
      generalize (B 0 ∩ S₂).ncard = c at *
      generalize (B 1 ∩ S₂).ncard = d at *
      clear * - h4 h5 h6 hac
      rcases abs_cases ((a : ℤ) - b) with h1 | h1 <;>
        rcases abs_cases ((c : ℤ) - d) with h2 | h2 <;> lia
  obtain ⟨i, j, hij, k1, k2, k3⟩ := key
  refine ⟨B i, B j, hB.isBase i, hB.isBase j, hB.disjoint hij, ?_, fun o1 o2 => ?_,
    fun o1 o2 => ?_, fun o1 o2 => ?_⟩
  · rw [← hu]
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · rfl
    · exact union_comm _ _
    · exact absurd rfl hij
  · rw [hfloor, hceil o2]
    exact k1 o1 o2
  · rw [hfloor]
    exact ⟨hhalf (k2 o1 o2).1, (k2 o1 o2).2⟩
  · obtain ⟨k4, k5, k6⟩ := k3 o1 o2
    exact ⟨hhalf k4, hbound k5 k6⟩

end EquitableBases

end TopComb

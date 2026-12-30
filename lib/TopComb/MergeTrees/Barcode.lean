module

public import TopComb.MergeTrees.LeftInversion
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.WithBot
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Linarith

/-!
# Strict barcodes, their index, permutation type and left inversion vector

Definitions of J. Curry, J. DeSha, A. Garin, K. Hess, L. Kanari, B. Mallery, *From trees to
barcodes and back again II*, arXiv:2107.11212 ([CDGHKM]), Sections 2.2 to 3.2, and of L. Kanari,
A. Garin, K. Hess, *From trees to barcodes and back again*, arXiv:2010.11620 ([KGH]), Section 2.2.

* `StrictBarcode n`: a strict barcode with one essential bar `[b₀, ∞)` and `n` finite bars
  `[bᵢ, dᵢ)`, `b₀ < b₁ < ⋯ < bₙ`, pairwise distinct deaths and `bᵢ < dᵢ` ([CDGHKM] Definition
  2.18). Bar `0` is the essential bar and bar `i.succ` is the finite bar with death `death i`.
  `toMultiset` is the barcode as a multiset of pairs (birth, death), the death in `WithTop ℝ`.
* `index B k`: the number of other bars whose interval contains the interval of bar `k`
  (the index `μ(I_k)` of [CDGHKM] Proposition 2.20 and [KGH] Section 3.2), with
  `index_eq_card` (`#{m | b_m < b_k, d_k < d_m}`, the formula of [KGH]).
* `rankPerm f`: the permutation sending `i` to the rank of `f i`; `permType B` is the
  permutation type of [CDGHKM] Definition 2.23 (birth order to death order: `permType B i` is the
  rank of the death of the finite bar `i.succ`). `CombEquiv` is [CDGHKM] Definition 2.24, which is
  the relation `∼_bar` of [KGH] Section 2.2 (`combEquiv_iff`).
* `leftInvVector B i`: the left inversion vector of [CDGHKM] Definition 3.1, in the reading with
  `j < i` (the bar `j = 0` included), which is the one of Example 3.2; `index_succ_eq_leftInv`
  shows `index B i.succ = leftInvVector B i = l_i(σ(B))`.
* `standard σ`: the barcode in standard form of [CDGHKM] Definition 3.9, of type `σ`
  (`permType_standard`).
* [CDGHKM] Lemmas 3.5 and 3.6: `smul`, `add` (strict when the types agree), `birth_add_strictMono`
  (distinct births in general), `convexComb` and `permType_convexComb`.
-/

@[expose] public section

open Finset Equiv

namespace TopComb.MergeTrees

/-- The permutation of `Fin n` sending `i` to the rank of `f i` among the values of `f`. -/
noncomputable def rank {α : Type*} [LinearOrder α] {n : ℕ} (f : Fin n → α) (i : Fin n) : Fin n :=
  ⟨#{j | f j < f i}, (card_lt_card (filter_ssubset.2 ⟨i, mem_univ i, lt_irrefl (f i)⟩ :
    ({j | f j < f i} : Finset (Fin n)) ⊂ univ)).trans_eq (by simp)⟩

section Rank

variable {α : Type*} [LinearOrder α] {n : ℕ} {f : Fin n → α}

lemma rank_le_rank {i j : Fin n} (h : f i ≤ f j) : rank f i ≤ rank f j :=
  Fin.mk_le_mk.2 (card_le_card fun k hk => by
    rw [mem_filter] at hk ⊢; exact ⟨hk.1, hk.2.trans_le h⟩)

lemma rank_lt_rank {i j : Fin n} (h : f i < f j) : rank f i < rank f j := by
  refine Fin.mk_lt_mk.2 (card_lt_card ((ssubset_iff_of_subset fun k hk => ?_).2 ⟨i, ?_, ?_⟩))
  · rw [mem_filter] at hk ⊢; exact ⟨hk.1, hk.2.trans h⟩
  · simpa using h
  · simp

lemma rank_lt_rank_iff {i j : Fin n} : rank f i < rank f j ↔ f i < f j :=
  ⟨fun h => lt_of_not_ge fun h' => (rank_le_rank h').not_gt h, rank_lt_rank⟩

lemma rank_injective (hf : Function.Injective f) : Function.Injective (rank f) := by
  intro i j h
  rcases lt_trichotomy (f i) (f j) with hij | hij | hij
  · exact absurd h (rank_lt_rank hij).ne
  · exact hf hij
  · exact absurd h (rank_lt_rank hij).ne'

/-- `rank f` as a permutation, for injective `f`. -/
noncomputable def rankPerm (f : Fin n → α) (hf : Function.Injective f) : Perm (Fin n) :=
  Equiv.ofBijective (rank f) (Finite.injective_iff_bijective.1 (rank_injective hf))

lemma rankPerm_apply (hf : Function.Injective f) (i : Fin n) : rankPerm f hf i = rank f i := rfl

lemma rankPerm_lt_iff (hf : Function.Injective f) {i j : Fin n} :
    rankPerm f hf i < rankPerm f hf j ↔ f i < f j := rank_lt_rank_iff

/-- Two injective families have the same rank permutation iff they are in the same order. -/
lemma rankPerm_eq_iff {β : Type*} [LinearOrder β] {g : Fin n → β} (hf : Function.Injective f)
    (hg : Function.Injective g) : rankPerm f hf = rankPerm g hg ↔ ∀ i j, f i < f j ↔ g i < g j := by
  constructor
  · intro h i j; rw [← rankPerm_lt_iff hf, ← rankPerm_lt_iff hg, h]
  · intro h
    refine Equiv.ext fun i => Fin.ext ?_
    rw [rankPerm_apply, rankPerm_apply]; unfold rank; dsimp only
    congr 1; ext k; simp [h k i]

/-- The rank permutation of a permutation (as a family of values) is itself. -/
lemma rankPerm_perm (σ : Perm (Fin n)) : rankPerm (⇑σ) σ.injective = σ := by
  refine Equiv.ext fun i => Fin.ext ?_
  rw [rankPerm_apply]; unfold rank; dsimp only
  rw [← Fin.card_Iio (σ i)]
  exact card_bij (fun j _ => σ j) (fun a ha => by simpa using ha)
    (fun a _ b _ h => σ.injective h) (fun b hb => ⟨σ.symm b, by simpa using hb, by simp⟩)

end Rank

/-- A strict barcode ([CDGHKM] Definition 2.18) with one essential bar `[birth 0, ∞)` and `n`
finite bars `[birth i.succ, death i)`, the births strictly increasing, the deaths pairwise
distinct, and every finite bar a nonempty interval. -/
structure StrictBarcode (n : ℕ) where
  /-- The births `b₀ < b₁ < ⋯ < bₙ`; `b₀` is the birth of the essential bar. -/
  birth : Fin (n + 1) → ℝ
  /-- The death of the finite bar `i.succ`. -/
  death : Fin n → ℝ
  strictMono_birth : StrictMono birth
  injective_death : Function.Injective death
  birth_lt_death : ∀ i, birth i.succ < death i

namespace StrictBarcode

variable {n : ℕ} (B : StrictBarcode n)

/-- The death of bar `k` in `WithTop ℝ`: `⊤` for the essential bar `k = 0`. -/
def deathTop (k : Fin (n + 1)) : WithTop ℝ := Fin.cases ⊤ (fun i => (B.death i : WithTop ℝ)) k

@[simp] lemma deathTop_zero : B.deathTop 0 = ⊤ := rfl

@[simp] lemma deathTop_succ (i : Fin n) : B.deathTop i.succ = B.death i := rfl

lemma deathTop_injective : Function.Injective B.deathTop := by
  intro k m h
  induction k using Fin.cases <;> induction m using Fin.cases <;>
    simp_all [B.injective_death.eq_iff]

lemma birth_lt_deathTop (k : Fin (n + 1)) : (B.birth k : WithTop ℝ) < B.deathTop k := by
  induction k using Fin.cases
  · simp
  · simpa using B.birth_lt_death _

/-- Bar `k` as a pair (birth, death). -/
def bar (k : Fin (n + 1)) : ℝ × WithTop ℝ := (B.birth k, B.deathTop k)

/-- The barcode as a multiset of pairs (birth, death). -/
def toMultiset : Multiset (ℝ × WithTop ℝ) := (List.ofFn B.bar : Multiset (ℝ × WithTop ℝ))

/-- The finite bars as a multiset of pairs of real numbers. -/
def finiteBars : Multiset (ℝ × ℝ) := (List.ofFn fun i => (B.birth i.succ, B.death i) :)

lemma toMultiset_eq : B.toMultiset = (B.birth 0, ⊤) ::ₘ
    B.finiteBars.map (fun p => (p.1, (p.2 : WithTop ℝ))) := by
  simp [toMultiset, finiteBars, List.ofFn_succ, bar, List.map_ofFn, Function.comp_def]

/-- The interval `[b_k, d_k)` of bar `k`, as a subset of `ℝ`. -/
def interval (k : Fin (n + 1)) : Set ℝ := {x | B.birth k ≤ x ∧ (x : WithTop ℝ) < B.deathTop k}

lemma interval_subset_iff (k m : Fin (n + 1)) :
    B.interval k ⊆ B.interval m ↔ B.birth m ≤ B.birth k ∧ B.deathTop k ≤ B.deathTop m := by
  constructor
  · intro h
    have hk : B.birth k ∈ B.interval k := ⟨le_rfl, B.birth_lt_deathTop k⟩
    refine ⟨(h hk).1, le_of_not_gt fun hlt => ?_⟩
    obtain ⟨e, he⟩ := WithTop.ne_top_iff_exists.1 (hlt.trans_le le_top).ne
    have hx : max (B.birth k) e ∈ B.interval k := by
      refine ⟨le_max_left _ _, ?_⟩
      rcases max_choice (B.birth k) e with h' | h' <;> rw [h']
      · exact B.birth_lt_deathTop k
      · rw [he]; exact hlt
    have := (h hx).2
    rw [← he] at this
    exact (WithTop.coe_le_coe.2 (le_max_right _ e)).not_gt this
  · rintro ⟨h1, h2⟩ x ⟨hx1, hx2⟩
    exact ⟨h1.trans hx1, hx2.trans_le h2⟩

/-- The index of bar `k`: the number of other bars, including the essential one, whose interval
contains the interval of bar `k` ([CDGHKM] Proposition 2.20). -/
noncomputable def index (k : Fin (n + 1)) : ℕ :=
  Nat.card {m // m ≠ k ∧ B.interval k ⊆ B.interval m}

/-- The index as in [KGH] Section 3.2: `#{m | b_m < b_k < d_k < d_m}`. -/
lemma index_eq_card (k : Fin (n + 1)) :
    B.index k = #{m | B.birth m < B.birth k ∧ B.deathTop k < B.deathTop m} := by
  classical
  rw [index, Nat.card_eq_fintype_card, Fintype.card_subtype]; congr 1; ext m
  simp only [mem_filter, mem_univ, true_and, interval_subset_iff]
  constructor
  · rintro ⟨hne, h1, h2⟩
    exact ⟨h1.lt_of_ne fun h => hne (B.strictMono_birth.injective h),
      h2.lt_of_ne fun h => hne (B.deathTop_injective h).symm⟩
  · rintro ⟨h1, h2⟩; exact ⟨fun h => by subst h; exact lt_irrefl _ h1, h1.le, h2.le⟩

@[simp] lemma index_zero : B.index 0 = 0 := by
  rw [index_eq_card, card_eq_zero, filter_eq_empty_iff]; simp

/-- The permutation type of a strict barcode ([CDGHKM] Definition 2.23): the finite bar
`i.succ` has the `permType B i`-th smallest death (counted from `0`). -/
noncomputable def permType : Perm (Fin n) := rankPerm B.death B.injective_death

lemma permType_lt_iff {i j : Fin n} : B.permType i < B.permType j ↔ B.death i < B.death j :=
  rankPerm_lt_iff _

/-- Combinatorial equivalence of strict barcodes ([CDGHKM] Definition 2.24): equal permutation
types. -/
def CombEquiv {n : ℕ} (B B' : StrictBarcode n) : Prop := B.permType = B'.permType

/-- Combinatorial equivalence is the relation `∼_bar` of [KGH] Section 2.2: the deaths occur in
the same order. -/
lemma combEquiv_iff {B' : StrictBarcode n} :
    B.CombEquiv B' ↔ ∀ i j, B.death i < B.death j ↔ B'.death i < B'.death j :=
  rankPerm_eq_iff _ _

/-- The left inversion vector of a strict barcode ([CDGHKM] Definition 3.1, in the reading of
Example 3.2): the number of bars `j < i`, the essential bar included, with `d_j ≥ d_i`. -/
noncomputable def leftInvVector (i : Fin n) : ℕ :=
  #{k : Fin (n + 1) | k < i.succ ∧ B.deathTop i.succ ≤ B.deathTop k}

lemma leftInvVector_eq_index (i : Fin n) : B.leftInvVector i = B.index i.succ := by
  rw [index_eq_card, leftInvVector]; congr 1; ext k
  simp only [mem_filter, mem_univ, true_and, B.strictMono_birth.lt_iff_lt]
  exact and_congr_right fun hk => (le_iff_lt_or_eq.trans (or_iff_left fun h =>
    hk.ne (B.deathTop_injective h).symm))

/-- [CDGHKM] Lemma 3.4, the barcode form: the index of a finite bar is the corresponding entry
of the left inversion vector of the permutation type. -/
theorem index_succ_eq_leftInv (i : Fin n) : B.index i.succ = leftInv B.permType i := by
  have h0 : B.birth 0 < B.birth i.succ ∧ B.deathTop i.succ < B.deathTop 0 :=
    ⟨B.strictMono_birth (Fin.succ_pos i), by simp⟩
  rw [index_eq_card, Fin.card_filter_univ_succ', leftInv]
  simp only [h0, and_self, ↓reduceIte]
  have : univ.filter (fun j => j ≤ i ∧ B.permType i ≤ B.permType j) =
      insert i (univ.filter fun j => j < i ∧ B.permType i < B.permType j) := by
    ext j
    simp only [mem_insert, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩
      rcases h1.lt_or_eq with h1 | rfl
      · exact Or.inr ⟨h1, h2.lt_of_ne fun h => h1.ne (B.permType.injective h).symm⟩
      · exact Or.inl rfl
    · rintro (rfl | ⟨h1, h2⟩)
      · exact ⟨le_rfl, le_rfl⟩
      · exact ⟨h1.le, h2.le⟩
  rw [this, card_insert_of_notMem (by simp), add_comm]
  congr 2; ext j
  simp [B.strictMono_birth.lt_iff_lt, B.permType_lt_iff]

/-- The barcode `B` without its last finite bar (the bar with the largest birth). -/
@[simps] def init (B : StrictBarcode (n + 1)) : StrictBarcode n where
  birth := B.birth ∘ Fin.castSucc
  death := B.death ∘ Fin.castSucc
  strictMono_birth := B.strictMono_birth.comp (Fin.strictMono_castSucc)
  injective_death := B.injective_death.comp (Fin.castSucc_injective _)
  birth_lt_death i := B.birth_lt_death i.castSucc

lemma finiteBars_succ (B : StrictBarcode (n + 1)) :
    B.finiteBars = (B.birth (Fin.last _), B.death (Fin.last _)) ::ₘ B.init.finiteBars := by
  rw [finiteBars, finiteBars, List.ofFn_succ', List.concat_eq_append, ← Multiset.coe_add,
    Multiset.coe_singleton, add_comm, Multiset.singleton_add]
  rfl

/-- The barcode in standard form of a permutation ([CDGHKM] Definition 3.9): births
`0, 1, …, n` and the finite bar `i.succ` dies at `σ(i) + n` (paper indices). -/
noncomputable def standard (σ : Perm (Fin n)) : StrictBarcode n where
  birth k := (k : ℕ)
  death i := (σ i : ℕ) + 1 + n
  strictMono_birth := fun a b h => Nat.cast_lt.2 (Fin.lt_def.1 h)
  injective_death := fun a b h => by
    have : ((σ a : ℕ) : ℝ) = σ b := by linarith
    exact σ.injective (Fin.ext (by exact_mod_cast this))
  birth_lt_death i := by
    have h1 : ((i : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast i.isLt
    have h2 : (0 : ℝ) ≤ (σ i : ℕ) := Nat.cast_nonneg _
    simp only [Fin.val_succ]; push_cast; linarith

lemma permType_standard (σ : Perm (Fin n)) : (standard σ).permType = σ := by
  have : (standard σ).permType = rankPerm (fun i => σ i) σ.injective :=
    (rankPerm_eq_iff _ _).2 fun i j => by
      change ((σ i : ℕ) : ℝ) + 1 + n < (σ j : ℕ) + 1 + n ↔ _
      rw [add_lt_add_iff_right, add_lt_add_iff_right, Nat.cast_lt, Fin.val_fin_lt]
  rw [this, rankPerm_perm]

/-- [CDGHKM] Lemma 3.5 (1): a positive multiple of a strict barcode is strict. -/
@[simps] def smul (c : ℝ) (hc : 0 < c) : StrictBarcode n where
  birth k := c * B.birth k
  death i := c * B.death i
  strictMono_birth := fun _ _ h => mul_lt_mul_of_pos_left (B.strictMono_birth h) hc
  injective_death := fun _ _ h => B.injective_death (mul_left_cancel₀ hc.ne' h)
  birth_lt_death i := mul_lt_mul_of_pos_left (B.birth_lt_death i) hc

lemma permType_smul (c : ℝ) (hc : 0 < c) : (B.smul c hc).permType = B.permType :=
  (rankPerm_eq_iff _ _).2 fun i j => by simp [mul_lt_mul_iff_of_pos_left hc]

/-- [CDGHKM] Lemma 3.5 (2), first part: the sum of two barcodes has distinct births. -/
lemma birth_add_strictMono (B' : StrictBarcode n) : StrictMono (B.birth + B'.birth) :=
  B.strictMono_birth.add B'.strictMono_birth

/-- [CDGHKM] Lemma 3.5 (2): the sum of two strict barcodes of the same permutation type is a
strict barcode. -/
@[simps] def add (B' : StrictBarcode n) (h : B.CombEquiv B') : StrictBarcode n where
  birth := B.birth + B'.birth
  death := B.death + B'.death
  strictMono_birth := B.birth_add_strictMono B'
  injective_death := by
    intro i j hij
    rcases lt_trichotomy (B.death i) (B.death j) with hl | hl | hl
    · have := (B.combEquiv_iff.1 h i j).1 hl
      simp only [Pi.add_apply] at hij; linarith
    · exact B.injective_death hl
    · have := (B.combEquiv_iff.1 h j i).1 hl
      simp only [Pi.add_apply] at hij; linarith
  birth_lt_death i := by
    simp only [Pi.add_apply]; linarith [B.birth_lt_death i, B'.birth_lt_death i]

/-- The convex combination `t B + (1 - t) B'` of two strict barcodes of the same type. -/
@[simps] def convexComb (B' : StrictBarcode n) (h : B.CombEquiv B') (t : ℝ) (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) : StrictBarcode n where
  birth k := t * B.birth k + (1 - t) * B'.birth k
  death i := t * B.death i + (1 - t) * B'.death i
  strictMono_birth := fun a b hab => by
    have h1 := B.strictMono_birth hab; have h2 := B'.strictMono_birth hab
    rcases ht0.lt_or_eq with ht | rfl
    · nlinarith [mul_le_mul_of_nonneg_left h2.le (sub_nonneg.2 ht1)]
    · simpa using h2
  injective_death := by
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne (B.injective_death.ne hne) with hl | hl
    · have h' := (B.combEquiv_iff.1 h _ _).1 hl
      rcases ht0.lt_or_eq with ht | rfl
      · nlinarith [mul_le_mul_of_nonneg_left h'.le (sub_nonneg.2 ht1)]
      · simp at hij; exact h'.ne hij
    · have h' := (B.combEquiv_iff.1 h _ _).1 hl
      rcases ht0.lt_or_eq with ht | rfl
      · nlinarith [mul_le_mul_of_nonneg_left h'.le (sub_nonneg.2 ht1)]
      · simp at hij; exact h'.ne' hij
  birth_lt_death i := by
    have h1 := B.birth_lt_death i; have h2 := B'.birth_lt_death i
    rcases ht0.lt_or_eq with ht | rfl
    · nlinarith [mul_le_mul_of_nonneg_left h2.le (sub_nonneg.2 ht1)]
    · simpa using h2

/-- [CDGHKM] Lemma 3.6: the strict barcodes of a fixed permutation type form a convex set. -/
theorem permType_convexComb (B' : StrictBarcode n) (h : B.CombEquiv B') (t : ℝ) (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) : (B.convexComb B' h t ht0 ht1).permType = B.permType := by
  refine (rankPerm_eq_iff _ _).2 fun i j => ?_
  simp only [convexComb_death]
  have hij := B.combEquiv_iff.1 h i j
  constructor
  · intro hlt
    by_contra hge
    have hle : B.death j ≤ B.death i := le_of_not_gt hge
    have hle' : B'.death j ≤ B'.death i := by
      by_contra h'; exact hge (hij.2 (lt_of_not_ge h') |>.trans_le' le_rfl)
    nlinarith [mul_le_mul_of_nonneg_left hle ht0, mul_le_mul_of_nonneg_left hle'
      (sub_nonneg.2 ht1)]
  · intro hlt
    have h' := hij.1 hlt
    rcases ht0.lt_or_eq with ht | rfl
    · nlinarith [mul_le_mul_of_nonneg_left h'.le (sub_nonneg.2 ht1)]
    · simpa using h'

end StrictBarcode

end TopComb.MergeTrees

module

public import Mathlib.Data.Fin.FlagRange
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Order.Grade
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.Partition.Finpartition
public import Mathlib.Order.SuccPred.Nat
public import Mathlib.Order.WellFounded
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Maximal chains in the lattice of partitions

The lattice of partitions of `{0, …, n}`, ordered by refinement, is
`Finpartition (univ : Finset (Fin (n + 1)))`, and its maximal chains are `Flag`s. This file
proves that their number is `∏_{k=2}^{n+1} binom(k, 2) = (n + 1)! n! / 2^n` (P. Erdős and
J. W. Moon; the count used in J. Curry, J. DeSha, A. Garin, K. Hess, L. Kanari, B. Mallery,
*From trees to barcodes and back again II*, arXiv:2107.11212, proof of Theorem 3.19).

* `IsCoverSeq a f`: `a = f 0 ⋖ f 1 ⋖ ⋯ ⋖ f L = ⊤`, a saturated chain from `a` to the top.
* `card_flag_eq_card_coverSeqs`: in a finite bounded order in which all saturated chains from `⊥`
  to `⊤` have the same length `N`, flags correspond to these chains (via their ranges).
* `Finpartition.merge P t`: the partition obtained by merging the parts in `t ⊆ P.parts`;
  `Finpartition.covBy_iff`: `P ⋖ Q` if and only if `Q` merges two parts of `P`;
  `Finpartition.card_covBy`: a partition with `k` parts is covered by `binom(k, 2)` partitions.
* `card_coverSeqs_finpartition`: a partition with `k` parts starts `∏_{j=2}^{k} binom(j, 2)`
  saturated chains to the top.
* `card_flag_finpartition`: the number of maximal chains of the lattice of partitions of
  `{0, …, n}` is `∏_{k=2}^{n+1} binom(k, 2) = (n + 1)! n! / 2^n`.
-/

@[expose] public section

open Finset
open scoped Nat

namespace TopComb.MergeTrees

/-! ### Flags and saturated chains -/

section Flags

variable {α : Type*} [PartialOrder α] [BoundedOrder α]

/-- `f` is a saturated chain `a = f 0 ⋖ f 1 ⋖ ⋯ ⋖ f L = ⊤`. -/
def IsCoverSeq (a : α) {L : ℕ} (f : Fin (L + 1) → α) : Prop :=
  f 0 = a ∧ f (Fin.last L) = ⊤ ∧ ∀ k : Fin L, f k.castSucc ⋖ f k.succ

lemma IsCoverSeq.strictMono {a : α} {L : ℕ} {f : Fin (L + 1) → α} (hf : IsCoverSeq a f) :
    StrictMono f :=
  Fin.strictMono_iff_lt_succ.2 fun k => (hf.2.2 k).lt

lemma IsCoverSeq.isMaxChain {L : ℕ} {f : Fin (L + 1) → α} (hf : IsCoverSeq ⊥ f) :
    IsMaxChain (· ≤ ·) (Set.range f) :=
  IsMaxChain.range_fin_of_covBy hf.1 hf.2.1 fun k => (hf.2.2 k).wcovBy

variable [Finite α]

/-- Every flag of a finite bounded order is the range of a saturated chain from `⊥` to `⊤`. -/
theorem Flag.exists_isCoverSeq (s : Flag α) :
    ∃ L, ∃ f : Fin (L + 1) → α, IsCoverSeq ⊥ f ∧ Set.range f = s := by
  classical
  have : Fintype s := Fintype.ofFinite s
  have hne : 0 < Fintype.card s := Fintype.card_pos_iff.2 ⟨⟨⊥, s.bot_mem⟩⟩
  let e := Fintype.orderIsoFinOfCardEq s (k := Fintype.card s - 1 + 1) (by omega)
  refine ⟨Fintype.card s - 1, fun k => (e k : α), ⟨?_, ?_, fun k => ?_⟩, ?_⟩
  · have h : e 0 ≤ ⟨⊥, s.bot_mem⟩ := by
      rw [← e.apply_symm_apply ⟨⊥, s.bot_mem⟩]
      exact e.monotone (Fin.zero_le _)
    exact le_bot_iff.1 h
  · have h : (⟨⊤, s.top_mem⟩ : s) ≤ e (Fin.last _) := by
      rw [← e.apply_symm_apply ⟨⊤, s.top_mem⟩]
      exact e.monotone (Fin.le_last _)
    exact top_le_iff.1 h
  · have hk : k.castSucc ⋖ k.succ := by simp [Fin.covBy_iff]
    exact Flag.coe_covBy_coe.2 ((apply_covBy_apply_iff e).2 hk)
  · ext x
    refine ⟨?_, fun hx => ⟨e.symm ⟨x, hx⟩, by simp⟩⟩
    rintro ⟨k, rfl⟩
    exact (e k).2

/-- In a finite bounded order in which every saturated chain from `⊥` to `⊤` has length `N`,
the flags are in bijection with these chains, by taking ranges. -/
noncomputable def coverSeqEquivFlag (N : ℕ)
    (hN : ∀ L (f : Fin (L + 1) → α), IsCoverSeq ⊥ f → L = N) :
    {f : Fin (N + 1) → α // IsCoverSeq ⊥ f} ≃ Flag α :=
  Equiv.ofBijective (fun f => Flag.ofIsMaxChain _ f.2.isMaxChain) <| by
    refine ⟨fun f f' h => ?_, fun s => ?_⟩
    · have h' : Set.range f.1 = Set.range f'.1 := congrArg (fun s : Flag α => (s : Set α)) h
      exact Subtype.ext ((f.2.strictMono.range_inj_of_wellFoundedLT f'.2.strictMono).1 h')
    · obtain ⟨L, f, hf, hfs⟩ := Flag.exists_isCoverSeq s
      obtain rfl := hN L f hf
      exact ⟨⟨f, hf⟩, SetLike.coe_injective hfs⟩

@[simp] lemma coe_coverSeqEquivFlag (N : ℕ)
    (hN : ∀ L (f : Fin (L + 1) → α), IsCoverSeq ⊥ f → L = N)
    (f : {f : Fin (N + 1) → α // IsCoverSeq ⊥ f}) :
    (coverSeqEquivFlag N hN f : Set α) = Set.range f.1 := rfl

/-- In a finite bounded order in which every saturated chain from `⊥` to `⊤` has length `N`,
the flags are in bijection with these chains. -/
theorem card_flag_eq_card_coverSeqs (N : ℕ)
    (hN : ∀ L (f : Fin (L + 1) → α), IsCoverSeq ⊥ f → L = N) :
    Nat.card (Flag α) = Nat.card {f : Fin (N + 1) → α // IsCoverSeq ⊥ f} :=
  (Nat.card_congr (coverSeqEquivFlag N hN)).symm

end Flags

/-! ### Counting saturated chains -/

section Count

variable {α : Type*} [PartialOrder α] [BoundedOrder α] [Fintype α]

open Classical in
/-- The saturated chains of length `L` from `a` to `⊤`. -/
noncomputable def coverSeqs (a : α) (L : ℕ) : Finset (Fin (L + 1) → α) :=
  {f | IsCoverSeq a f}

lemma mem_coverSeqs {a : α} {L : ℕ} {f : Fin (L + 1) → α} :
    f ∈ coverSeqs a L ↔ IsCoverSeq a f := by
  classical
  simp [coverSeqs]

open Classical in
lemma card_coverSeqs_zero (a : α) : #(coverSeqs a 0) = if a = ⊤ then 1 else 0 := by
  split_ifs with h
  · refine card_eq_one.2 ⟨fun _ => a, ext fun f => ?_⟩
    simp only [mem_coverSeqs, IsCoverSeq, Fin.last_zero, IsEmpty.forall_iff, and_true,
      mem_singleton]
    refine ⟨fun hf => funext fun i => by rw [Fin.fin_one_eq_zero i, hf.1], ?_⟩
    rintro rfl
    exact ⟨rfl, h⟩
  · refine card_eq_zero.2 (eq_empty_of_forall_notMem fun f hf => h ?_)
    rw [mem_coverSeqs] at hf
    rw [← hf.1, ← hf.2.1]
    rfl

open Classical in
lemma card_coverSeqs_succ (a : α) (L : ℕ) :
    #(coverSeqs a (L + 1)) = ∑ b ∈ {b | a ⋖ b}, #(coverSeqs b L) := by
  rw [card_eq_sum_card_fiberwise (f := fun f : Fin (L + 2) → α => f (Fin.succ 0))
    (t := {b | a ⋖ b})]
  · refine sum_congr rfl fun b hb => ?_
    rw [mem_filter] at hb
    refine card_nbij' Fin.tail (fun g : Fin (L + 1) → α => (Fin.cons a g : Fin (L + 2) → α))
      (fun f hf => ?_) (fun g hg => ?_)
      (fun f hf => ?_) (fun g _ => Fin.tail_cons (α := fun _ => α) _ _)
    · simp only [coe_filter, Set.mem_ofPred_eq, mem_coverSeqs] at hf
      simp only [mem_coe, mem_coverSeqs]
      refine ⟨hf.2, ?_, fun k => ?_⟩
      · simpa [Fin.tail] using hf.1.2.1
      · have := hf.1.2.2 k.succ
        rw [← Fin.succ_castSucc] at this
        exact this
    · simp only [mem_coe, mem_coverSeqs] at hg
      simp only [coe_filter, Set.mem_ofPred_eq, mem_coverSeqs, Fin.cons_succ, hg.1, and_true]
      refine ⟨rfl, ?_, fun k => ?_⟩
      · rw [← Fin.succ_last, Fin.cons_succ]
        exact hg.2.1
      · induction k using Fin.cases with
        | zero => simpa [hg.1] using hb.2
        | succ k => simpa [← Fin.succ_castSucc] using hg.2.2 k
    · simp only [coe_filter, Set.mem_ofPred_eq, mem_coverSeqs] at hf
      show Fin.cons a (Fin.tail f) = f
      rw [← hf.1.1]
      exact Fin.cons_self_tail f
  · intro f hf
    rw [mem_coe, mem_coverSeqs] at hf
    rw [mem_coe, mem_filter]
    exact ⟨mem_univ _, by simpa [hf.1] using hf.2.2 0⟩

end Count

/-! ### Covers in the lattice of partitions -/

section Finpartition

variable {α : Type*} [DecidableEq α] {s : Finset α}

/-- The partition lattice of a finset is a bounded order. -/
scoped instance finpartitionBoundedOrder : BoundedOrder (Finpartition s) where
  toOrderTop := inferInstance
  toOrderBot := inferInstance

lemma part_subset_of_le {P Q : Finpartition s} (hPQ : P ≤ Q) {c : Finset α} (hc : c ∈ Q.parts)
    {x : α} (hx : x ∈ c) : P.part x ⊆ c := by
  have hxs : x ∈ s := Q.subset hc hx
  obtain ⟨c', hc', hsub⟩ := hPQ (P.part_mem.2 hxs)
  rwa [Q.eq_of_mem_parts hc' hc (hsub (P.mem_part_self.2 hxs)) hx] at hsub

lemma eq_of_mem_of_subset_sup (P : Finpartition s) {t : Finset (Finset α)} (ht : t ⊆ P.parts)
    {b : Finset α} (hb : b ∈ P.parts) (hbt : b ⊆ t.sup id) : b ∈ t := by
  obtain ⟨x, hx⟩ := P.nonempty_of_mem_parts hb
  obtain ⟨v, hv, hxv⟩ := mem_sup.1 (hbt hx)
  rwa [P.eq_of_mem_parts hb (ht hv) hx hxv]

/-- The parts of `P` with the parts in `t` merged into one form a partition. -/
lemma merge_aux (P : Finpartition s) {t : Finset (Finset α)} (h : t ⊆ P.parts ∧ t.Nonempty) :
    (∀ p ∈ insert (t.sup id) (P.parts \ t), p ⊆ s) ∧
      (∀ x ∈ s, ∃! u, u ∈ insert (t.sup id) (P.parts \ t) ∧ x ∈ u) ∧
      ∅ ∉ insert (t.sup id) (P.parts \ t) := by
  refine ⟨fun p hp => ?_, fun x hx => ?_, fun h0 => ?_⟩
  · rcases mem_insert.1 hp with rfl | hp
    · exact Finset.sup_le fun b hb => P.subset (h.1 hb)
    · exact P.subset (mem_sdiff.1 hp).1
  · have hp := P.part_mem.2 hx
    have hxp := P.mem_part_self.2 hx
    by_cases hpt : P.part x ∈ t
    · refine ⟨t.sup id, ⟨mem_insert_self _ _, mem_sup.2 ⟨_, hpt, hxp⟩⟩, ?_⟩
      rintro u ⟨hu, hxu⟩
      rcases mem_insert.1 hu with rfl | hu
      · rfl
      · rw [mem_sdiff] at hu
        exact (hu.2 (P.eq_of_mem_parts hp hu.1 hxp hxu ▸ hpt)).elim
    · refine ⟨P.part x, ⟨mem_insert_of_mem (mem_sdiff.2 ⟨hp, hpt⟩), hxp⟩, ?_⟩
      rintro u ⟨hu, hxu⟩
      rcases mem_insert.1 hu with rfl | hu
      · obtain ⟨v, hv, hxv⟩ := mem_sup.1 hxu
        exact (hpt (P.eq_of_mem_parts (h.1 hv) hp hxv hxp ▸ hv)).elim
      · exact P.eq_of_mem_parts (mem_sdiff.1 hu).1 hp hxu hxp
  · rcases mem_insert.1 h0 with h0 | h0
    · obtain ⟨v, hv⟩ := h.2
      obtain ⟨x, hx⟩ := P.nonempty_of_mem_parts (h.1 hv)
      have : x ∈ t.sup id := mem_sup.2 ⟨v, hv, hx⟩
      rw [← h0] at this
      exact notMem_empty x this
    · exact P.empty_notMem_parts (mem_sdiff.1 h0).1

/-- The partition obtained from `P` by merging the parts in `t` (and `P` itself unless `t` is a
nonempty set of parts of `P`). -/
def merge (P : Finpartition s) (t : Finset (Finset α)) : Finpartition s :=
  if h : t ⊆ P.parts ∧ t.Nonempty then
    Finpartition.ofExistsUnique _ (merge_aux P h).1 (merge_aux P h).2.1 (merge_aux P h).2.2
  else P

lemma merge_parts (P : Finpartition s) {t : Finset (Finset α)} (h : t ⊆ P.parts)
    (ht : t.Nonempty) : (merge P t).parts = insert (t.sup id) (P.parts \ t) := by
  simp [merge, h, ht]

lemma sup_notMem_parts (P : Finpartition s) {t : Finset (Finset α)} (h : t ⊆ P.parts)
    (ht : 1 < #t) : t.sup id ∉ P.parts := by
  intro hu
  refine (one_lt_card.1 ht).elim fun v hv => ?_
  obtain ⟨hv, w, hw, hvw⟩ := hv
  have key : ∀ b ∈ t, b = t.sup id := fun b hb => by
    obtain ⟨x, hx⟩ := P.nonempty_of_mem_parts (h hb)
    exact P.eq_of_mem_parts (h hb) hu hx (le_sup (f := id) hb hx)
  exact hvw ((key v hv).trans (key w hw).symm)

lemma card_merge (P : Finpartition s) {t : Finset (Finset α)} (h : t ⊆ P.parts)
    (ht : 1 < #t) : #(merge P t).parts + #t = #P.parts + 1 := by
  rw [merge_parts P h (card_pos.1 (by omega)), card_insert_of_notMem
    (fun hm => sup_notMem_parts P h ht (mem_sdiff.1 hm).1), card_sdiff_of_subset h]
  have := card_le_card h
  omega

lemma le_merge (P : Finpartition s) (t : Finset (Finset α)) : P ≤ merge P t := by
  by_cases h : t ⊆ P.parts ∧ t.Nonempty
  · intro b hb
    rw [merge_parts P h.1 h.2]
    by_cases hbt : b ∈ t
    · exact ⟨t.sup id, mem_insert_self _ _, le_sup (f := id) hbt⟩
    · exact ⟨b, mem_insert_of_mem (mem_sdiff.2 ⟨hb, hbt⟩), le_rfl⟩
  · simp only [merge, h, dite_false, le_rfl]

lemma merge_le {P Q : Finpartition s} (hPQ : P ≤ Q) (t : Finset (Finset α)) {c : Finset α}
    (hc : c ∈ Q.parts) (htc : ∀ b ∈ t, b ⊆ c) : merge P t ≤ Q := by
  by_cases h : t ⊆ P.parts ∧ t.Nonempty
  · intro u hu
    rw [merge_parts P h.1 h.2] at hu
    rcases mem_insert.1 hu with rfl | hu
    · exact ⟨c, hc, Finset.sup_le htc⟩
    · exact hPQ (mem_sdiff.1 hu).1
  · simpa only [merge, h, dite_false] using hPQ

/-- If `P < Q`, two different parts of `P` lie in the same part of `Q`. -/
lemma exists_pair_of_lt {P Q : Finpartition s} (hPQ : P < Q) :
    ∃ a ∈ P.parts, ∃ b ∈ P.parts, a ≠ b ∧ ∃ c ∈ Q.parts, a ⊆ c ∧ b ⊆ c := by
  by_contra hne
  simp only [not_exists, not_and] at hne
  refine hPQ.ne (le_antisymm hPQ.le fun c hc => ?_)
  obtain ⟨x, hx⟩ := Q.nonempty_of_mem_parts hc
  have hxs : x ∈ s := Q.subset hc hx
  refine ⟨P.part x, P.part_mem.2 hxs, fun y hy => ?_⟩
  have hys : y ∈ s := Q.subset hc hy
  have := hne (P.part x) (P.part_mem.2 hxs) (P.part y) (P.part_mem.2 hys)
  by_cases hxy : P.part x = P.part y
  · rw [hxy]
    exact P.mem_part_self.2 hys
  · exact (this hxy c hc (part_subset_of_le hPQ.le hc hx) (part_subset_of_le hPQ.le hc hy)).elim

lemma card_parts_lt_of_lt {P Q : Finpartition s} (hPQ : P < Q) : #Q.parts < #P.parts := by
  obtain ⟨a, ha, b, hb, hab, c, hc, hac, hbc⟩ := exists_pair_of_lt hPQ
  have hsub : ({a, b} : Finset (Finset α)) ⊆ P.parts := insert_subset ha (singleton_subset_iff.2 hb)
  have hM := card_merge P hsub (by rw [Finset.card_pair hab]; omega)
  have hle := Finpartition.card_mono (merge_le hPQ.le {a, b} hc (by simp [hac, hbc]))
  rw [Finset.card_pair hab] at hM
  omega

/-- `P ⋖ Q` in the lattice of partitions if and only if `P ≤ Q` and `Q` has one part less. -/
theorem covBy_iff {P Q : Finpartition s} : P ⋖ Q ↔ P ≤ Q ∧ #Q.parts + 1 = #P.parts := by
  constructor
  · intro hcov
    obtain ⟨a, ha, b, hb, hab, c, hc, hac, hbc⟩ := exists_pair_of_lt hcov.lt
    have hsub : ({a, b} : Finset (Finset α)) ⊆ P.parts :=
      insert_subset ha (singleton_subset_iff.2 hb)
    have hM := card_merge P hsub (by rw [Finset.card_pair hab]; omega)
    rw [Finset.card_pair hab] at hM
    have hMQ := merge_le hcov.le {a, b} hc (by simp [hac, hbc])
    have hPM : P < merge P {a, b} :=
      lt_of_le_of_ne (le_merge P _) fun h => by rw [← h] at hM; omega
    have hEq : merge P {a, b} = Q := by
      by_contra hne
      exact hcov.2 hPM (lt_of_le_of_ne hMQ hne)
    rw [← hEq]
    exact ⟨le_merge P _, by omega⟩
  · rintro ⟨hle, hcard⟩
    refine ⟨lt_of_le_of_ne hle fun h => by rw [h] at hcard; omega, fun R hPR hRQ => ?_⟩
    have := card_parts_lt_of_lt hPR
    have := card_parts_lt_of_lt hRQ
    omega

lemma merge_pair_covBy (P : Finpartition s) {t : Finset (Finset α)}
    (ht : t ∈ P.parts.powersetCard 2) : P ⋖ merge P t := by
  rw [mem_powersetCard] at ht
  have := card_merge P ht.1 (by omega)
  exact covBy_iff.2 ⟨le_merge P t, by omega⟩

lemma exists_merge_of_covBy {P Q : Finpartition s} (hcov : P ⋖ Q) :
    ∃ t ∈ P.parts.powersetCard 2, merge P t = Q := by
  obtain ⟨a, ha, b, hb, hab, c, hc, hac, hbc⟩ := exists_pair_of_lt hcov.lt
  have hsub : ({a, b} : Finset (Finset α)) ⊆ P.parts := insert_subset ha (singleton_subset_iff.2 hb)
  refine ⟨{a, b}, mem_powersetCard.2 ⟨hsub, Finset.card_pair hab⟩, ?_⟩
  have hPM := (merge_pair_covBy P (mem_powersetCard.2 ⟨hsub, Finset.card_pair hab⟩)).lt
  by_contra hne
  exact hcov.2 hPM (lt_of_le_of_ne (merge_le hcov.le {a, b} hc (by simp [hac, hbc])) hne)

lemma merge_injOn (P : Finpartition s) :
    Set.InjOn (merge P) (P.parts.powersetCard 2 : Set (Finset (Finset α))) := by
  intro t ht t' ht' h
  rw [mem_coe, mem_powersetCard] at ht ht'
  have hne : t.Nonempty := card_pos.1 (by omega)
  have hne' : t'.Nonempty := card_pos.1 (by omega)
  have hp := congrArg Finpartition.parts h
  rw [merge_parts P ht.1 hne, merge_parts P ht'.1 hne'] at hp
  have hsup : t.sup id = t'.sup id := by
    have hmem : t.sup id ∈ insert (t'.sup id) (P.parts \ t') := hp ▸ mem_insert_self _ _
    rcases mem_insert.1 hmem with h1 | h1
    · exact h1
    · exact (sup_notMem_parts P ht.1 (by omega) (mem_sdiff.1 h1).1).elim
  ext b
  constructor
  · intro hb
    exact eq_of_mem_of_subset_sup P ht'.1 (ht.1 hb) (hsup ▸ le_sup (f := id) hb)
  · intro hb
    exact eq_of_mem_of_subset_sup P ht.1 (ht'.1 hb) (hsup ▸ le_sup (f := id) hb)

open Classical in
/-- A partition with `k` parts is covered by exactly `binom(k, 2)` partitions. -/
theorem card_covBy (P : Finpartition s) : #{Q | P ⋖ Q} = (#P.parts).choose 2 := by
  have : ({Q | P ⋖ Q} : Finset (Finpartition s)) = (P.parts.powersetCard 2).image (merge P) := by
    ext Q
    simp only [mem_filter, mem_univ, true_and, mem_image]
    exact ⟨exists_merge_of_covBy, fun ⟨t, ht, hQ⟩ => hQ ▸ merge_pair_covBy P ht⟩
  rw [this, card_image_of_injOn (merge_injOn P), card_powersetCard]

lemma top_parts (hs : s.Nonempty) : (⊤ : Finpartition s).parts = {s} := by
  refine (subset_singleton_iff.1 (Finpartition.parts_top_subset s)).resolve_left fun h => ?_
  exact (Finpartition.parts_nonempty (⊤ : Finpartition s) hs.ne_empty).ne_empty h

lemma eq_top_iff_card_parts (hs : s.Nonempty) (P : Finpartition s) :
    P = ⊤ ↔ #P.parts = 1 := by
  constructor
  · rintro rfl
    rw [top_parts hs, card_singleton]
  · intro h
    obtain ⟨c, hc⟩ := card_eq_one.1 h
    have hcs : c = s := by
      have := P.sup_parts
      rwa [hc, sup_singleton, id] at this
    ext u
    rw [top_parts hs, hc, hcs]

end Finpartition

/-! ### The number of maximal chains of the lattice of partitions -/

section Count

variable {α : Type*} [DecidableEq α] {s : Finset α}

/-- A partition with `k` parts is the start of `∏_{j=2}^{k} binom(j, 2)` saturated chains to the
top (and of saturated chains of length `k - 1` only). -/
theorem card_coverSeqs_finpartition (hs : s.Nonempty) (L : ℕ) (P : Finpartition s) :
    #(coverSeqs P L) = if #P.parts = L + 1 then ∏ k ∈ range L, (k + 2).choose 2 else 0 := by
  classical
  induction L generalizing P with
  | zero =>
    rw [card_coverSeqs_zero]
    simp [eq_top_iff_card_parts hs]
  | succ L ih =>
    rw [card_coverSeqs_succ]
    have hterm : ∀ Q ∈ ({Q | P ⋖ Q} : Finset (Finpartition s)), #(coverSeqs Q L) =
        if #P.parts = L + 2 then ∏ k ∈ range L, (k + 2).choose 2 else 0 := by
      intro Q hQ
      rw [mem_filter] at hQ
      have := (covBy_iff.1 hQ.2).2
      rw [ih Q]
      congr 1
      exact propext ⟨fun h => by omega, fun h => by omega⟩
    rw [sum_congr rfl hterm, sum_const, card_covBy, nsmul_eq_mul, Nat.cast_id, prod_range_succ]
    split_ifs with h
    · rw [h]
      ring
    · simp

lemma two_mul_choose_two (k : ℕ) : 2 * (k + 2).choose 2 = (k + 2) * (k + 1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show k + 1 + 2 = (k + 2) + 1 by ring, Nat.choose_succ_succ', Nat.choose_one_right,
      mul_add, ih]
    ring

lemma prod_range_choose_two (n : ℕ) :
    ∏ k ∈ range n, (k + 2).choose 2 = ∏ k ∈ Icc 2 (n + 1), k.choose 2 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [prod_range_succ, ih, ← prod_Icc_succ_top (show 2 ≤ n + 1 + 1 by omega)]

lemma two_pow_mul_prod_range_choose_two (n : ℕ) :
    2 ^ n * ∏ k ∈ range n, (k + 2).choose 2 = (n + 1)! * n ! := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [prod_range_succ, pow_succ,
      show 2 ^ n * 2 * ((∏ k ∈ range n, (k + 2).choose 2) * (n + 2).choose 2) =
        (2 ^ n * ∏ k ∈ range n, (k + 2).choose 2) * (2 * (n + 2).choose 2) by ring,
      ih, two_mul_choose_two, Nat.factorial_succ (n + 1), Nat.factorial_succ n]
    ring

/-- Every saturated chain from `⊥` to `⊤` in the lattice of partitions of `{0, …, n}` has
length `n`. -/
lemma isCoverSeq_length (n : ℕ) (L : ℕ)
    (f : Fin (L + 1) → Finpartition (univ : Finset (Fin (n + 1)))) (hf : IsCoverSeq ⊥ f) :
    L = n := by
  have h := card_coverSeqs_finpartition (univ_nonempty (α := Fin (n + 1))) L ⊥
  have hpos : 0 < #(coverSeqs (⊥ : Finpartition (univ : Finset (Fin (n + 1)))) L) :=
    card_pos.2 ⟨f, mem_coverSeqs.2 hf⟩
  rw [Finpartition.card_bot, card_univ, Fintype.card_fin] at h
  split_ifs at h with hL
  · omega
  · omega

/-- The number of maximal chains of the lattice of partitions of `{0, …, n}` is
`∏_{k=2}^{n+1} binom(k, 2) = (n + 1)! n! / 2^n` (Erdős–Moon; [CDGHKM], proof of Theorem 3.19,
arXiv:2107.11212). -/
theorem card_flag_finpartition (n : ℕ) :
    Nat.card (Flag (Finpartition (univ : Finset (Fin (n + 1))))) =
        ∏ k ∈ Icc 2 (n + 1), k.choose 2 ∧
      Nat.card (Flag (Finpartition (univ : Finset (Fin (n + 1))))) = (n + 1)! * n ! / 2 ^ n := by
  have hs : (univ : Finset (Fin (n + 1))).Nonempty := univ_nonempty
  have hbot : #(⊥ : Finpartition (univ : Finset (Fin (n + 1)))).parts = n + 1 := by
    rw [Finpartition.card_bot, card_univ, Fintype.card_fin]
  have hcard : Nat.card (Flag (Finpartition (univ : Finset (Fin (n + 1))))) =
      ∏ k ∈ range n, (k + 2).choose 2 := by
    rw [card_flag_eq_card_coverSeqs n (isCoverSeq_length n),
      ← Nat.card_congr (Equiv.subtypeEquivRight fun f => mem_coverSeqs (a := ⊥) (L := n)),
      Nat.card_eq_finsetCard, card_coverSeqs_finpartition hs]
    simp only [hbot, ↓reduceIte]
  refine ⟨hcard.trans (prod_range_choose_two n), ?_⟩
  rw [hcard, ← two_pow_mul_prod_range_choose_two, Nat.mul_div_cancel_left _ (by positivity)]

/-- [CDGHKM] Example 3.22 (arXiv:2107.11212): for `n = 3` there are `18` maximal chains, i.e.
combinatorial classes of merge trees with four leaves, while `(2n - 1)!! = 15`. -/
theorem card_flag_finpartition_four :
    Nat.card (Flag (Finpartition (univ : Finset (Fin 4)))) = 18 ∧ (2 * 3 - 1)‼ = 15 := by
  refine ⟨?_, by decide⟩
  rw [(card_flag_finpartition 3).2]
  decide

end Count

end TopComb.MergeTrees

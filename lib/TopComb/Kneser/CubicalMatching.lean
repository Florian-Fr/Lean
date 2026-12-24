module

public import Mathlib.Data.Finset.Grade
public import Mathlib.Data.Finset.SymmDiff
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Order.Prod.Lex.Basic
public import TopComb.Morse.Involution

/-!
# A matching on pairs of disjoint sets

`KneserPair n k` is the poset of the pairs `(A, B)` of disjoint subsets of `Fin n` with at least `k`
elements, ordered by inclusion of both sets. The dual poset is the poset of the cells of the cubical
Kneser complex (`TopComb.Kneser.CubicalComplex`): the smaller the sets, the larger the cell. This
file has an acyclic matching on it.

Let `m` be the largest element that is not in `B`, and let `t` be the largest element less than `m`
that is not in `A`. The matching has two stages.

1. If `A ∖ {m}` has at least `k` elements, the pairs `(A ∪ {m}, B)` and `(A ∖ {m}, B)` are matched.
2. Otherwise, if `t` exists and `B ∖ {t}` has at least `k` elements, the pairs `(A, B ∪ {t})` and
   `(A, B ∖ {t})` are matched.

* `KneserPair.lastFree B = {m}`, `KneserPair.nextFree A B = {t}` (or `∅`, if `t` does not exist),
  `KneserPair.flip`: the exchange of the partners.
* `KneserPair.matching`, `KneserPair.isAcyclic_matching`: the matching; it is acyclic for `k ≥ 1`.
* `KneserPair.mem_critical_matching`: `(A, B)` is critical if and only if it is the pair
  `({0, …, k - 1}, {k, …, n - 1})` or `A` and `B` have exactly `k` elements, `m ∈ A`, and `t` exists
  and belongs to `B`.

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008: Section 17.3.4, pp. 305–306.
-/

@[expose] public section

open Finset OrderDual
open scoped symmDiff

namespace TopComb

variable {n k : ℕ}

variable (n k) in
/-- The pairs of disjoint subsets of `Fin n` with at least `k` elements, ordered by inclusion. -/
abbrev KneserPair : Type :=
  {p : Finset (Fin n) × Finset (Fin n) // k ≤ #p.1 ∧ k ≤ #p.2 ∧ Disjoint p.1 p.2}

namespace KneserPair

/-! ### The elements `m` and `t` -/

/-- The set `{m}`, where `m` is the largest element that is not in `B`, or `∅` if all elements are
in `B`. -/
def lastFree (B : Finset (Fin n)) : Finset (Fin n) :=
  univ.filter fun i => i ∉ B ∧ ∀ j, j ∉ B → j ≤ i

/-- The set `{t}`, where `t` is the largest element that is not in `A` and less than the element `m`
of `lastFree B`, or `∅` if there is no such element. -/
def nextFree (A B : Finset (Fin n)) : Finset (Fin n) :=
  univ.filter fun i => (i ∉ A ∧ ∃ m ∈ lastFree B, i < m) ∧
    ∀ j, (j ∉ A ∧ ∃ m ∈ lastFree B, j < m) → j ≤ i

variable {A B : Finset (Fin n)} {i j : Fin n}

theorem mem_lastFree : i ∈ lastFree B ↔ i ∉ B ∧ ∀ j, j ∉ B → j ≤ i := by simp [lastFree]

theorem mem_nextFree : i ∈ nextFree A B ↔ (i ∉ A ∧ ∃ m ∈ lastFree B, i < m) ∧
    ∀ j, (j ∉ A ∧ ∃ m ∈ lastFree B, j < m) → j ≤ i := by simp [nextFree]

theorem eq_of_mem_lastFree (hi : i ∈ lastFree B) (hj : j ∈ lastFree B) : i = j :=
  le_antisymm ((mem_lastFree.mp hj).2 i (mem_lastFree.mp hi).1)
    ((mem_lastFree.mp hi).2 j (mem_lastFree.mp hj).1)

theorem eq_of_mem_nextFree (hi : i ∈ nextFree A B) (hj : j ∈ nextFree A B) : i = j :=
  le_antisymm ((mem_nextFree.mp hj).2 i (mem_nextFree.mp hi).1)
    ((mem_nextFree.mp hi).2 j (mem_nextFree.mp hj).1)

theorem lastFree_eq_singleton (hi : i ∈ lastFree B) : lastFree B = {i} :=
  eq_singleton_iff_unique_mem.mpr ⟨hi, fun _ hj => eq_of_mem_lastFree hj hi⟩

theorem nextFree_eq_singleton (hi : i ∈ nextFree A B) : nextFree A B = {i} :=
  eq_singleton_iff_unique_mem.mpr ⟨hi, fun _ hj => eq_of_mem_nextFree hj hi⟩

/-- The element `t`, in terms of the element `m`. -/
theorem mem_nextFree_iff {m : Fin n} (hm : m ∈ lastFree B) :
    i ∈ nextFree A B ↔ (i ∉ A ∧ i < m) ∧ ∀ j, j ∉ A → j < m → j ≤ i := by
  rw [mem_nextFree, lastFree_eq_singleton hm]
  simp only [mem_singleton, exists_eq_left, and_imp]

theorem exists_mem_lastFree (hB : B ≠ univ) : ∃ m, m ∈ lastFree B := by
  have h : (Bᶜ).Nonempty := by rwa [nonempty_iff_ne_empty, ne_eq, compl_eq_empty_iff]
  exact ⟨Bᶜ.max' h, mem_lastFree.mpr ⟨mem_compl.mp (max'_mem _ h),
    fun j hj => le_max' _ _ (mem_compl.mpr hj)⟩⟩

theorem exists_mem_nextFree {m : Fin n} (hm : m ∈ lastFree B) (hj : j ∉ A) (hjm : j < m) :
    ∃ t, t ∈ nextFree A B := by
  have h : (univ.filter fun i => i ∉ A ∧ i < m).Nonempty :=
    ⟨j, mem_filter.mpr ⟨mem_univ j, hj, hjm⟩⟩
  refine ⟨max' _ h, (mem_nextFree_iff hm).mpr ⟨(mem_filter.mp (max'_mem _ h)).2, ?_⟩⟩
  exact fun i hi him => le_max' _ _ (mem_filter.mpr ⟨mem_univ i, hi, him⟩)

theorem disjoint_lastFree : Disjoint (lastFree B) B :=
  disjoint_left.mpr fun _ hi => (mem_lastFree.mp hi).1

theorem disjoint_nextFree : Disjoint A (nextFree A B) :=
  disjoint_right.mpr fun _ hi => (mem_nextFree.mp hi).1.1

/-- The element `m` does not change if `t` is added to `B` or removed from `B`. -/
theorem lastFree_symmDiff_nextFree : lastFree (B ∆ nextFree A B) = lastFree B := by
  rcases (nextFree A B).eq_empty_or_nonempty with h | ⟨t, ht⟩
  · rw [h, ← bot_eq_empty, symmDiff_bot]
  · obtain ⟨m, hm, htm⟩ := (mem_nextFree.mp ht).1.2
    rw [nextFree_eq_singleton ht, lastFree_eq_singleton hm]
    refine lastFree_eq_singleton (mem_lastFree.mpr ⟨?_, fun j hj => ?_⟩)
    · rw [mem_symmDiff, mem_singleton]
      have := (mem_lastFree.mp hm).1
      rintro (h | h)
      exacts [this h.1, htm.ne' h.1]
    · rw [mem_symmDiff, mem_singleton, not_or, not_and, not_not] at hj
      by_cases hjB : j ∈ B
      · exact (hj.1 hjB).le.trans htm.le
      · exact (mem_lastFree.mp hm).2 j hjB

theorem nextFree_symmDiff_nextFree : nextFree A (B ∆ nextFree A B) = nextFree A B := by
  rw [nextFree, lastFree_symmDiff_nextFree, ← nextFree]

theorem symmDiff_sdiff_right (S T : Finset (Fin n)) : (S ∆ T) \ T = S \ T := by
  ext i
  simp only [mem_sdiff, mem_symmDiff]
  tauto

theorem card_le_card_symmDiff {S T : Finset (Fin n)} (h : k ≤ #(S \ T)) : k ≤ #(S ∆ T) :=
  h.trans (card_le_card fun _ hi => mem_symmDiff.mpr (Or.inl (mem_sdiff.mp hi)))

/-! ### The exchange of the partners -/

/-- The partner of a pair `(A, B)` in the matching; critical pairs are not changed. -/
def flip (p : KneserPair n k) : KneserPair n k :=
  if h : k ≤ #(p.1.1 \ lastFree p.1.2) then
    ⟨(p.1.1 ∆ lastFree p.1.2, p.1.2), card_le_card_symmDiff h, p.2.2.1,
      (disjoint_union_left.mpr ⟨p.2.2.2, disjoint_lastFree⟩).mono_left symmDiff_le_sup⟩
  else if h : k ≤ #(p.1.2 \ nextFree p.1.1 p.1.2) then
    ⟨(p.1.1, p.1.2 ∆ nextFree p.1.1 p.1.2), p.2.1, card_le_card_symmDiff h,
      (disjoint_union_right.mpr ⟨p.2.2.2, disjoint_nextFree⟩).mono_right symmDiff_le_sup⟩
  else p

theorem coe_flip_of_le {p : KneserPair n k} (h : k ≤ #(p.1.1 \ lastFree p.1.2)) :
    (flip p).1 = (p.1.1 ∆ lastFree p.1.2, p.1.2) := by rw [flip, dite_eq_left h]

theorem coe_flip_of_le' {p : KneserPair n k} (h : ¬ k ≤ #(p.1.1 \ lastFree p.1.2))
    (h' : k ≤ #(p.1.2 \ nextFree p.1.1 p.1.2)) :
    (flip p).1 = (p.1.1, p.1.2 ∆ nextFree p.1.1 p.1.2) := by
  rw [flip, dite_eq_right h, dite_eq_left h']

theorem flip_of_not_le {p : KneserPair n k} (h : ¬ k ≤ #(p.1.1 \ lastFree p.1.2))
    (h' : ¬ k ≤ #(p.1.2 \ nextFree p.1.1 p.1.2)) : flip p = p := by
  rw [flip, dite_eq_right h, dite_eq_right h']

theorem involutive_flip : Function.Involutive (flip : KneserPair n k → KneserPair n k) := by
  intro p
  apply Subtype.ext
  by_cases h : k ≤ #(p.1.1 \ lastFree p.1.2)
  · have e := coe_flip_of_le h
    have h' : k ≤ #((flip p).1.1 \ lastFree (flip p).1.2) := by
      rw [e]
      dsimp only
      rwa [symmDiff_sdiff_right]
    rw [coe_flip_of_le h', e]
    dsimp only
    rw [symmDiff_symmDiff_cancel_right]
  · by_cases h₂ : k ≤ #(p.1.2 \ nextFree p.1.1 p.1.2)
    · have e := coe_flip_of_le' h h₂
      have h' : ¬ k ≤ #((flip p).1.1 \ lastFree (flip p).1.2) := by
        rw [e]
        dsimp only
        rwa [lastFree_symmDiff_nextFree]
      have h₂' : k ≤ #((flip p).1.2 \ nextFree (flip p).1.1 (flip p).1.2) := by
        rw [e]
        dsimp only
        rwa [nextFree_symmDiff_nextFree, symmDiff_sdiff_right]
      rw [coe_flip_of_le' h' h₂', e]
      dsimp only
      rw [nextFree_symmDiff_nextFree, symmDiff_symmDiff_cancel_right]
    · rw [flip_of_not_le h h₂, flip_of_not_le h h₂]

/-- Adding or removing one element gives a set that covers the given one or is covered by it. -/
theorem eq_or_covBy_symmDiff_singleton (S : Finset (Fin n)) (i : Fin n) :
    S ⋖ S ∆ {i} ∨ S ∆ {i} ⋖ S := by
  by_cases h : i ∈ S
  · right
    have e : S ∆ {i} = S.erase i := by
      ext j
      rw [mem_symmDiff, mem_singleton, mem_erase]
      constructor
      · rintro (h' | ⟨rfl, h'⟩)
        exacts [⟨h'.2, h'.1⟩, (h' h).elim]
      · exact fun h' => Or.inl ⟨h'.2, h'.1⟩
    rw [e]
    exact erase_covBy h
  · left
    have e : S ∆ {i} = insert i S := by
      ext j
      rw [mem_symmDiff, mem_singleton, mem_insert]
      constructor
      · rintro (h' | h')
        exacts [Or.inr h'.1, Or.inl h'.1]
      · rintro (rfl | h')
        exacts [Or.inr ⟨rfl, h⟩, Or.inl ⟨h', fun e => h (e ▸ h')⟩]
    rw [e]
    exact covBy_insert h

/-- The partners are equal or one covers the other one. -/
theorem flip_eq_or_covBy (p : KneserPair n k) : flip p = p ∨ p ⋖ flip p ∨ flip p ⋖ p := by
  have cov {p q : KneserPair n k} (h : p.1 ⋖ q.1) : p ⋖ q :=
    ⟨h.lt, fun c hc hc' => h.2 (c := c.1) hc hc'⟩
  by_cases h : k ≤ #(p.1.1 \ lastFree p.1.2)
  · have e := coe_flip_of_le h
    rcases (lastFree p.1.2).eq_empty_or_nonempty with h₀ | ⟨m, hm⟩
    · left
      refine Subtype.ext (e.trans ?_)
      rw [h₀, ← bot_eq_empty, symmDiff_bot]
    · right
      rw [lastFree_eq_singleton hm] at e
      refine (eq_or_covBy_symmDiff_singleton p.1.1 m).imp (fun h => cov ?_) fun h => cov ?_
      · rw [e]
        exact Prod.mk_covBy_mk_iff_left.mpr h
      · rw [e]
        exact Prod.mk_covBy_mk_iff_left.mpr h
  · by_cases h' : k ≤ #(p.1.2 \ nextFree p.1.1 p.1.2)
    · have e := coe_flip_of_le' h h'
      rcases (nextFree p.1.1 p.1.2).eq_empty_or_nonempty with h₀ | ⟨m, hm⟩
      · left
        refine Subtype.ext (e.trans ?_)
        rw [h₀, ← bot_eq_empty, symmDiff_bot]
      · right
        rw [nextFree_eq_singleton hm] at e
        refine (eq_or_covBy_symmDiff_singleton p.1.2 m).imp (fun h => cov ?_) fun h => cov ?_
        · rw [e]
          exact Prod.mk_covBy_mk_iff_right.mpr h
        · rw [e]
          exact Prod.mk_covBy_mk_iff_right.mpr h
    · exact Or.inl (flip_of_not_le h h')

/-! ### The matching -/

variable (n k) in
/-- **The matching** on the dual of the poset of pairs, the poset of the cells of the cubical Kneser
complex. -/
noncomputable def matching : PosetMatching (KneserPair n k)ᵒᵈ :=
  .ofInvolution (fun p => toDual (flip (ofDual p))) fun p => congrArg toDual (involutive_flip p)

theorem toDual_flip_eq_or_covBy (p : KneserPair n k) :
    toDual (flip p) = toDual p ∨ toDual p ⋖ toDual (flip p) ∨ toDual (flip p) ⋖ toDual p :=
  (flip_eq_or_covBy p).imp (congrArg toDual) fun h => h.symm.imp CovBy.toDual CovBy.toDual

theorem mem_lower_matching {p : KneserPair n k} :
    toDual p ∈ (matching n k).lower ↔ flip p < p := by
  have h₀ : toDual p ∈ (matching n k).lower ↔ toDual p ⋖ toDual (flip p) :=
    PosetMatching.mem_lower_ofInvolution
  refine h₀.trans ⟨fun h => toDual_lt_toDual.mp h.lt, fun h => ?_⟩
  rcases toDual_flip_eq_or_covBy p with h' | h' | h'
  · exact (h.ne (congrArg ofDual h')).elim
  · exact h'
  · exact (h.not_gt (toDual_lt_toDual.mp h'.lt)).elim

/-- The partner of `(A, B)` is `(A ∖ {m}, B)` or `(A, B ∖ {t})`. -/
theorem up_matching {p : KneserPair n k} (hp : toDual p ∈ (matching n k).lower) :
    (matching n k).up (toDual p) = toDual (flip p) := PosetMatching.up_ofInvolution hp

theorem mem_critical_matching_iff_flip {p : KneserPair n k} :
    toDual p ∈ (matching n k).critical ↔ flip p = p :=
  (PosetMatching.mem_critical_ofInvolution (toDual_flip_eq_or_covBy p)).trans toDual_inj

/-- For `k ≥ 1` the element `m` exists. -/
theorem exists_mem_lastFree_of_pos (hk : 1 ≤ k) (p : KneserPair n k) : ∃ m, m ∈ lastFree p.1.2 := by
  refine exists_mem_lastFree fun h => ?_
  obtain ⟨i, hi⟩ := card_pos.mp (hk.trans p.2.1)
  exact disjoint_left.mp p.2.2.2 hi (h ▸ mem_univ i)

/-- The lower elements of the pairs of the first stage: `m` belongs to `A`. -/
theorem lastFree_subset_of_flip_lt {p : KneserPair n k} (h : flip p < p) :
    lastFree p.1.2 ⊆ p.1.1 := by
  by_cases h₁ : k ≤ #(p.1.1 \ lastFree p.1.2)
  · have hle : (flip p).1.1 ⊆ p.1.1 := h.le.1
    rw [coe_flip_of_le h₁] at hle
    intro i hi
    by_contra hiA
    exact hiA (hle (mem_symmDiff.mpr (Or.inr ⟨hi, hiA⟩)))
  · intro i hi
    by_contra hiA
    refine h₁ (p.2.1.trans_eq (congrArg card ?_))
    rw [lastFree_eq_singleton hi, sdiff_singleton_eq_erase, erase_eq_of_notMem hiA]

/-- The lower elements of the pairs of the second stage: `t` belongs to `B`. -/
theorem nextFree_subset_of_flip_lt {p : KneserPair n k} (h : flip p < p)
    (h₁ : ¬ k ≤ #(p.1.1 \ lastFree p.1.2)) : nextFree p.1.1 p.1.2 ⊆ p.1.2 := by
  by_cases h₂ : k ≤ #(p.1.2 \ nextFree p.1.1 p.1.2)
  · have hle : (flip p).1.2 ⊆ p.1.2 := h.le.2
    rw [coe_flip_of_le' h₁ h₂] at hle
    intro i hi
    by_contra hiA
    exact hiA (hle (mem_symmDiff.mpr (Or.inr ⟨hi, hiA⟩)))
  · exact (h.ne (flip_of_not_le h₁ h₂)).elim

theorem subset_of_symmDiff_subset {S T U : Finset (Fin n)} (h : S ∆ T ⊆ U) (hT : T ⊆ U) :
    S ⊆ U := fun i hi => by
  by_cases h' : i ∈ T
  exacts [hT h', h (mem_symmDiff.mpr (Or.inl ⟨hi, h'⟩))]

/-- **The matching is acyclic.** Along a step the element `m` becomes smaller, or it stays the same
and the pair changes from the second stage to the first one, or the stage stays the same as well and
the dimension of the cell becomes smaller. -/
theorem isAcyclic_matching (hk : 1 ≤ k) : (matching n k).IsAcyclic := by
  classical
  let mu (p : KneserPair n k) : ℕ ×ₗ ℕ ×ₗ ℕᵒᵈ :=
    toLex ((lastFree p.1.2).sup Fin.val, toLex (if k ≤ #(p.1.1 \ lastFree p.1.2) then 0 else 1,
      toDual (#p.1.1 + #p.1.2)))
  refine PosetMatching.isAcyclic_of_strictMono_step (fun p => mu (ofDual p)) ?_
  intro p' p hs
  induction p' using OrderDual.rec with | _ p'
  induction p using OrderDual.rec with | _ p
  obtain ⟨hp', hp, hne, hlt⟩ := hs
  rw [up_matching hp] at hlt
  have hlt : flip p < p' := hlt
  have hne : p' ≠ p := fun h => hne (congrArg toDual h)
  have h' := mem_lower_matching.mp hp'
  have h := mem_lower_matching.mp hp
  change mu p' < mu p
  obtain ⟨m, hm⟩ := exists_mem_lastFree_of_pos hk p
  obtain ⟨m', hm'⟩ := exists_mem_lastFree_of_pos hk p'
  have hmA : m ∈ p.1.1 := lastFree_subset_of_flip_lt h hm
  have hmA' : m' ∈ p'.1.1 := lastFree_subset_of_flip_lt h' hm'
  have hflip : lastFree (flip p).1.2 = lastFree p.1.2 := by
    by_cases h₁ : k ≤ #(p.1.1 \ lastFree p.1.2)
    · rw [coe_flip_of_le h₁]
    · by_cases h₂ : k ≤ #(p.1.2 \ nextFree p.1.1 p.1.2)
      · rw [coe_flip_of_le' h₁ h₂]
        exact lastFree_symmDiff_nextFree
      · rw [flip_of_not_le h₁ h₂]
  have hle : m' ≤ m := (mem_lastFree.mp (hflip ▸ hm)).2 m' fun hc =>
    (mem_lastFree.mp hm').1 (hlt.le.2 hc)
  have key : p.1 ≤ p'.1 → #p.1.1 + #p.1.2 < #p'.1.1 + #p'.1.2 := fun hpp => by
    have h₁ := card_le_card hpp.1
    have h₂ := card_le_card hpp.2
    by_contra hc
    refine hne (Subtype.ext (Prod.ext ?_ ?_))
    · exact (eq_of_subset_of_card_le hpp.1 (by omega)).symm
    · exact (eq_of_subset_of_card_le hpp.2 (by omega)).symm
  rw [Prod.Lex.toLex_lt_toLex, Prod.Lex.toLex_lt_toLex]
  dsimp only
  rw [toDual_lt_toDual, lastFree_eq_singleton hm, lastFree_eq_singleton hm', sup_singleton,
    sup_singleton]
  rcases hle.lt_or_eq with hlt' | rfl
  · exact Or.inl hlt'
  refine Or.inr ⟨rfl, ?_⟩
  have hM : lastFree p'.1.2 = {m'} := lastFree_eq_singleton hm'
  have hM' : lastFree p.1.2 = {m'} := lastFree_eq_singleton hm
  have hsub {q : KneserPair n k} (hq : m' ∈ q.1.1) (hc : ¬ k ≤ #(q.1.1 \ {m'})) : #q.1.1 = k := by
    rw [sdiff_singleton_eq_erase, card_erase_of_mem hq] at hc
    have := q.2.1
    omega
  by_cases h₁ : k ≤ #(p.1.1 \ {m'})
  · -- The pair of `p` belongs to the first stage.
    have h₁' : k ≤ #(p.1.1 \ lastFree p.1.2) := hM' ▸ h₁
    have hle := hlt.le
    rw [← Subtype.coe_le_coe, coe_flip_of_le h₁', hM'] at hle
    have hpp : p.1 ≤ p'.1 :=
      ⟨subset_of_symmDiff_subset hle.1 (singleton_subset_iff.mpr hmA'), hle.2⟩
    have h₂ : k ≤ #(p'.1.1 \ {m'}) := h₁.trans (card_le_card (sdiff_subset_sdiff hpp.1 le_rfl))
    rw [ite_eq_left h₁, ite_eq_left h₂]
    exact Or.inr ⟨rfl, key hpp⟩
  · rw [ite_eq_right h₁]
    by_cases h₂ : k ≤ #(p'.1.1 \ {m'})
    · rw [ite_eq_left h₂]
      exact Or.inl Nat.zero_lt_one
    · -- Both pairs belong to the second stage.
      rw [ite_eq_right h₂]
      have h₁' : ¬ k ≤ #(p.1.1 \ lastFree p.1.2) := hM' ▸ h₁
      have h₂' : ¬ k ≤ #(p'.1.1 \ lastFree p'.1.2) := hM ▸ h₂
      have h₃ : k ≤ #(p.1.2 \ nextFree p.1.1 p.1.2) := by
        by_contra h₃
        exact h.ne (flip_of_not_le h₁' h₃)
      have hle := hlt.le
      rw [← Subtype.coe_le_coe, coe_flip_of_le' h₁' h₃] at hle
      have hA : p.1.1 = p'.1.1 :=
        eq_of_subset_of_card_le hle.1 (by rw [hsub hmA h₁, hsub hmA' h₂])
      have ht : nextFree p.1.1 p.1.2 = nextFree p'.1.1 p'.1.2 := by
        rw [nextFree, nextFree, hM, hM', hA]
      have hpp : p.1 ≤ p'.1 := ⟨hle.1, subset_of_symmDiff_subset hle.2
        (ht ▸ nextFree_subset_of_flip_lt h' h₂')⟩
      exact Or.inr ⟨rfl, key hpp⟩

/-! ### The critical cells -/

/-- The pair `({0, …, k - 1}, {k, …, n - 1})`. -/
def base (h : 2 * k ≤ n) : KneserPair n k :=
  ⟨(univ.filter fun i => (i : ℕ) < k, univ.filter fun i => k ≤ (i : ℕ)), by
    have h₁ : #(univ.filter fun i : Fin n => (i : ℕ) < k) = k := by
      rw [Fin.card_filter_val_lt, min_eq_right (by omega)]
    have h₂ := card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
      fun i => (i : ℕ) < k
    simp only [not_lt, card_univ, Fintype.card_fin] at h₂
    exact ⟨h₁.ge, by dsimp only; omega, disjoint_filter.mpr fun i _ hi => not_le.mpr hi⟩⟩

/-- The pairs `(A, B)` with exactly `k` elements in both sets such that `m ∈ A`, and `t` exists and
belongs to `B`. -/
def IsCriticalPair (p : KneserPair n k) : Prop :=
  #p.1.1 = k ∧ #p.1.2 = k ∧ lastFree p.1.2 ⊆ p.1.1 ∧ (nextFree p.1.1 p.1.2).Nonempty ∧
    nextFree p.1.1 p.1.2 ⊆ p.1.2

instance : DecidablePred (IsCriticalPair (n := n) (k := k)) := fun _ =>
  inferInstanceAs (Decidable (_ ∧ _))

/-- The critical pairs of the second kind in terms of the elements `m` and `t`. -/
theorem isCriticalPair_iff {p : KneserPair n k} : IsCriticalPair p ↔ #p.1.1 = k ∧ #p.1.2 = k ∧
    ∃ m ∈ p.1.1, ∃ t ∈ p.1.2, t < m ∧ (∀ i, m < i → i ∈ p.1.2) ∧
      ∀ i, t < i → i < m → i ∈ p.1.1 := by
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · rintro ⟨hM, ⟨t, ht⟩, hT⟩
    obtain ⟨m, hm, htm⟩ := (mem_nextFree.mp ht).1.2
    refine ⟨m, hM hm, t, hT ht, htm, fun i hi => ?_, fun i hi hi' => ?_⟩
    · by_contra h
      exact hi.not_ge ((mem_lastFree.mp hm).2 i h)
    · by_contra h
      exact hi.not_ge (((mem_nextFree_iff hm).mp ht).2 i h hi')
  · rintro ⟨m, hm, t, ht, htm, h₁, h₂⟩
    have hm' : m ∈ lastFree p.1.2 := mem_lastFree.mpr ⟨disjoint_left.mp p.2.2.2 hm,
      fun j hj => not_lt.mp fun h => hj (h₁ j h)⟩
    have ht' : t ∈ nextFree p.1.1 p.1.2 := (mem_nextFree_iff hm').mpr
      ⟨⟨disjoint_right.mp p.2.2.2 ht, htm⟩, fun j hj hjm => not_lt.mp fun h => hj (h₂ j h hjm)⟩
    refine ⟨?_, ⟨t, ht'⟩, ?_⟩
    · rw [lastFree_eq_singleton hm']
      exact singleton_subset_iff.mpr hm
    · rw [nextFree_eq_singleton ht']
      exact singleton_subset_iff.mpr ht

/-- If `(A, B)` is critical and `t` does not exist, then `A = {0, …, k - 1}` and
`B = {k, …, n - 1}`. -/
theorem eq_base {p : KneserPair n k} (h : 2 * k ≤ n) {m : Fin n} (hm : m ∈ lastFree p.1.2)
    (hA : #p.1.1 = k) (hmA : m ∈ p.1.1) (ht : nextFree p.1.1 p.1.2 = ∅) : p = base h := by
  have h₁ : ∀ i, i ∈ p.1.1 ↔ i ≤ m := fun i => by
    constructor
    · intro hi
      by_contra hc
      exact hc ((mem_lastFree.mp hm).2 i (disjoint_left.mp p.2.2.2 hi))
    · intro hi
      rcases hi.eq_or_lt with rfl | hi
      · exact hmA
      · by_contra hc
        obtain ⟨t, ht'⟩ := exists_mem_nextFree hm hc hi
        exact notMem_empty t (ht ▸ ht')
  have h₂ : ∀ i, i ∈ p.1.2 ↔ m < i := fun i => by
    constructor
    · intro hi
      by_contra hc
      exact disjoint_left.mp p.2.2.2 ((h₁ i).mpr (not_lt.mp hc)) hi
    · intro hi
      by_contra hc
      exact hi.not_ge ((mem_lastFree.mp hm).2 i hc)
  have hmk : (m : ℕ) + 1 = k := by
    rw [← hA, show p.1.1 = Finset.Iic m from Finset.ext fun i => (h₁ i).trans mem_Iic.symm,
      Fin.card_Iic]
  refine Subtype.ext (Prod.ext (Finset.ext fun i => ?_) (Finset.ext fun i => ?_))
  · rw [h₁, base, mem_filter, Fin.le_def]
    simp only [mem_univ, true_and]
    omega
  · rw [h₂, base, mem_filter, Fin.lt_def]
    simp only [mem_univ, true_and]
    omega

theorem mem_lastFree_base (hk : 1 ≤ k) (h : 2 * k ≤ n) :
    (⟨k - 1, by omega⟩ : Fin n) ∈ lastFree (base h).1.2 := by
  refine mem_lastFree.mpr ⟨fun hc => ?_, fun j hj => ?_⟩
  · have hc : k ≤ k - 1 := (mem_filter.mp hc).2
    omega
  · have hj : ¬ k ≤ (j : ℕ) := fun hc => hj (mem_filter.mpr ⟨mem_univ j, hc⟩)
    exact Fin.le_def.mpr (by dsimp only; omega)

theorem nextFree_base (hk : 1 ≤ k) (h : 2 * k ≤ n) :
    nextFree (base h).1.1 (base h).1.2 = ∅ := by
  refine eq_empty_of_forall_notMem fun i hi => ?_
  obtain ⟨⟨hi, hi'⟩, -⟩ := (mem_nextFree_iff (mem_lastFree_base hk h)).mp hi
  have hi' : (i : ℕ) < k - 1 := hi'
  exact hi (mem_filter.mpr ⟨mem_univ i, by omega⟩)

theorem card_base_fst (h : 2 * k ≤ n) : #(base h).1.1 = k := by
  change #(univ.filter fun i : Fin n => (i : ℕ) < k) = k
  rw [Fin.card_filter_val_lt, min_eq_right (by omega)]

theorem card_base_snd (h : 2 * k ≤ n) : #(base h).1.2 = n - k := by
  have h₂ := card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) fun i => (i : ℕ) < k
  rw [show #(univ.filter fun i : Fin n => (i : ℕ) < k) = k from card_base_fst h] at h₂
  simp only [not_lt, card_univ, Fintype.card_fin] at h₂
  exact Nat.eq_sub_of_add_eq' h₂

theorem not_isCriticalPair_base (hk : 1 ≤ k) (h : 2 * k ≤ n) : ¬ IsCriticalPair (base h) :=
  fun hc => hc.2.2.2.1.ne_empty (nextFree_base hk h)

/-- **The critical cells.** For `n ≥ 2k ≥ 2`, the critical pairs of the matching are the pair
`({0, …, k - 1}, {k, …, n - 1})` and the pairs `(A, B)` of `k`-element sets such that the largest
element `m ∉ B` belongs to `A` and the largest element `t < m` with `t ∉ A` exists and belongs to
`B`. -/
theorem mem_critical_matching (hk : 1 ≤ k) (h : 2 * k ≤ n) {p : KneserPair n k} :
    toDual p ∈ (matching n k).critical ↔ p = base h ∨ IsCriticalPair p := by
  rw [mem_critical_matching_iff_flip]
  have hcard {S T : Finset (Fin n)} {i : Fin n} (hT : T = {i}) (hS : k ≤ #S) :
      ¬ k ≤ #(S \ T) ↔ #S = k ∧ T ⊆ S := by
    rw [hT, sdiff_singleton_eq_erase, singleton_subset_iff]
    by_cases hi : i ∈ S
    · rw [card_erase_of_mem hi]
      have := card_pos.mpr ⟨i, hi⟩
      exact ⟨fun _ => ⟨by omega, hi⟩, fun h => by omega⟩
    · rw [erase_eq_of_notMem hi]
      exact iff_of_false (not_not_intro hS) fun h => hi h.2
  obtain ⟨m, hm⟩ := exists_mem_lastFree_of_pos hk p
  have hm' := lastFree_eq_singleton hm
  constructor
  · intro hp
    have h₁ : ¬ k ≤ #(p.1.1 \ lastFree p.1.2) := fun h₁ => by
      have e := (congrArg (fun q : KneserPair n k => q.1.1) hp).symm.trans
        (congrArg Prod.fst (coe_flip_of_le h₁))
      have e : p.1.1 = p.1.1 ∆ lastFree p.1.2 := e
      exact singleton_ne_empty m (hm'.symm.trans (symmDiff_eq_left.mp e.symm))
    obtain ⟨hA, hMA⟩ := (hcard hm' p.2.1).mp h₁
    rcases (nextFree p.1.1 p.1.2).eq_empty_or_nonempty with ht | ⟨t, ht⟩
    · exact Or.inl (eq_base h hm hA (hMA hm) ht)
    · have ht' := nextFree_eq_singleton ht
      have h₂ : ¬ k ≤ #(p.1.2 \ nextFree p.1.1 p.1.2) := fun h₂ => by
        have e := (congrArg (fun q : KneserPair n k => q.1.2) hp).symm.trans
          (congrArg Prod.snd (coe_flip_of_le' h₁ h₂))
        have e : p.1.2 = p.1.2 ∆ nextFree p.1.1 p.1.2 := e
        exact singleton_ne_empty t (ht'.symm.trans (symmDiff_eq_left.mp e.symm))
      obtain ⟨hB, hTB⟩ := (hcard ht' p.2.2.1).mp h₂
      exact Or.inr ⟨hA, hB, hMA, ⟨t, ht⟩, hTB⟩
  · rintro (rfl | ⟨hA, hB, hMA, ⟨t, ht⟩, hTB⟩)
    · have h₁ : ¬ k ≤ #((base h).1.1 \ lastFree (base h).1.2) := by
        rw [hcard (lastFree_eq_singleton (mem_lastFree_base hk h)) (base h).2.1]
        refine ⟨card_base_fst h, ?_⟩
        rw [lastFree_eq_singleton (mem_lastFree_base hk h), singleton_subset_iff]
        exact mem_filter.mpr ⟨mem_univ _, by dsimp only; omega⟩
      have h₂ : k ≤ #((base h).1.2 \ nextFree (base h).1.1 (base h).1.2) := by
        rw [nextFree_base hk h, sdiff_empty]
        exact (base h).2.2.1
      refine Subtype.ext ((coe_flip_of_le' h₁ h₂).trans ?_)
      rw [nextFree_base hk h, ← bot_eq_empty, symmDiff_bot]
    · exact flip_of_not_le ((hcard hm' p.2.1).mpr ⟨hA, hMA⟩)
        ((hcard (nextFree_eq_singleton ht) p.2.2.1).mpr ⟨hB, hTB⟩)

end KneserPair

end TopComb

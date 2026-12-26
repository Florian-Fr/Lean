module

public import Mathlib.GroupTheory.Perm.Centralizer
public import Mathlib.Order.Hom.CompleteLattice

/-!
# Automorphisms of the proper part of a finite Boolean lattice

Let `α` be a finite set with `n` elements. The proper part of the Boolean lattice of the subsets of
`α` is the poset of the subsets that are different from `∅` and `α`. Every order automorphism of the
proper part is given by a permutation of `α`, and it has no fixed points if and only if the
permutation is a cycle of length `n`.

* `TopComb.booleanProperPartEquiv`: the bijection between the permutations of `α` and the order
  automorphisms of the proper part.
* `TopComb.card_fixedPointFree_orderIso_booleanProperPart`: **the proper part has exactly `(n - 1)!`
  automorphisms without fixed points.**

The poset that arises from the proper part by removing one element has the fixed point property, see
`TopComb.exists_apply_eq_of_monotone_booleanAlgebra_diff_singleton`.

## References

* A. Björner, *Topological methods*, in: Handbook of Combinatorics (R. L. Graham, M. Grötschel,
  L. Lovász, eds.), Elsevier, 1995, pp. 1819–1872, Section 3.
-/

@[expose] public section

open Equiv

namespace TopComb

/-- The proper part of the Boolean lattice of the subsets of `α`: the subsets that are different
from the empty set and from `α`. -/
abbrev BooleanProperPart (α : Type*) := {s : Set α // s ≠ ⊥ ∧ s ≠ ⊤}

variable {α : Type*}

theorem image_ne_bot_and_ne_top (σ : Perm α) {s : Set α} (hs : s ≠ ⊥ ∧ s ≠ ⊤) :
    σ '' s ≠ ⊥ ∧ σ '' s ≠ ⊤ := by
  refine ⟨fun h => hs.1 (Set.image_eq_empty.1 h), fun h => hs.2 ?_⟩
  exact σ.injective.image_injective (h.trans (Set.image_univ_of_surjective σ.surjective).symm)

/-- The automorphism `s ↦ σ(s)` of the proper part of a Boolean lattice for a permutation `σ`. -/
def booleanProperPartIso (σ : Perm α) : BooleanProperPart α ≃o BooleanProperPart α where
  toFun s := ⟨σ '' s, image_ne_bot_and_ne_top σ s.2⟩
  invFun s := ⟨σ.symm '' s, image_ne_bot_and_ne_top σ.symm s.2⟩
  left_inv s := Subtype.ext (σ.symm_image_image s)
  right_inv s := Subtype.ext (σ.image_symm_image s)
  map_rel_iff' := Set.image_subset_image_iff σ.injective

@[simp]
theorem coe_booleanProperPartIso_apply (σ : Perm α) (s : BooleanProperPart α) :
    (booleanProperPartIso σ s : Set α) = σ '' s := rfl

section Nontrivial

variable [Nontrivial α]

/-- The one-element subsets are proper. -/
def booleanSingleton (a : α) : BooleanProperPart α :=
  ⟨{a}, Set.singleton_ne_empty a, Set.singleton_ne_univ a⟩

theorem booleanSingleton_le_iff {a : α} {s : BooleanProperPart α} :
    booleanSingleton a ≤ s ↔ a ∈ (s : Set α) := Set.singleton_subset_iff

theorem booleanSingleton_injective : Function.Injective (booleanSingleton (α := α)) :=
  fun _ _ h => Set.singleton_injective (congrArg Subtype.val h)

/-- An automorphism of the proper part maps one-element sets to one-element sets. -/
theorem exists_apply_booleanSingleton_eq (e : BooleanProperPart α ≃o BooleanProperPart α) (a : α) :
    ∃ b, e (booleanSingleton a) = booleanSingleton b := by
  obtain ⟨b, hb⟩ := Set.nonempty_iff_ne_empty.2 (e (booleanSingleton a)).2.1
  have hb' : booleanSingleton b ≤ e (booleanSingleton a) := booleanSingleton_le_iff.2 hb
  refine ⟨b, le_antisymm ?_ hb'⟩
  rw [← e.le_symm_apply]
  obtain ⟨c, hc⟩ := Set.nonempty_iff_ne_empty.2 (e.symm (booleanSingleton b)).2.1
  have h : c = a := booleanSingleton_le_iff.1 ((booleanSingleton_le_iff.2 hc).trans
    (e.symm_apply_le.2 hb'))
  exact booleanSingleton_le_iff.2 (h ▸ hc)

theorem bijective_booleanProperPartIso :
    Function.Bijective (booleanProperPartIso (α := α)) := by
  constructor
  · intro σ τ h
    refine Equiv.ext fun a => Set.singleton_injective ?_
    have := congrArg Subtype.val (DFunLike.congr_fun h (booleanSingleton a))
    simpa [booleanSingleton] using this
  · intro e
    choose f hf using exists_apply_booleanSingleton_eq e
    choose g hg using exists_apply_booleanSingleton_eq e.symm
    let σ : Perm α := ⟨f, g, fun a => booleanSingleton_injective (by
      rw [← hg, ← hf, e.symm_apply_apply]), fun a => booleanSingleton_injective (by
      rw [← hf, ← hg, e.apply_symm_apply])⟩
    refine ⟨σ, DFunLike.ext _ _ fun s => Subtype.ext (Set.ext fun x => ?_)⟩
    rw [coe_booleanProperPartIso_apply, σ.image_eq_preimage_symm, Set.mem_preimage,
      ← booleanSingleton_le_iff, ← booleanSingleton_le_iff, ← e.symm_apply_le, hg]
    rfl

end Nontrivial

variable (α) in
/-- **The automorphisms of the proper part of a Boolean lattice** are the maps `s ↦ σ(s)` for the
permutations `σ`. -/
noncomputable def booleanProperPartEquiv [Nontrivial α] :
    Perm α ≃ (BooleanProperPart α ≃o BooleanProperPart α) :=
  Equiv.ofBijective _ bijective_booleanProperPartIso

/-- The automorphism of the proper part of a Boolean lattice that is given by `σ` has no fixed
points if and only if `σ` is a cycle that moves all elements. -/
theorem forall_booleanProperPartIso_apply_ne_iff [Nontrivial α] [Fintype α] [DecidableEq α]
    (σ : Perm α) :
    (∀ s, booleanProperPartIso σ s ≠ s) ↔ σ.cycleType = {Fintype.card α} := by
  constructor
  · intro h
    have hne : ∀ a, σ a ≠ a := fun a ha => h (booleanSingleton a) (Subtype.ext (by
      simp [booleanSingleton, ha]))
    obtain ⟨a⟩ : Nonempty α := inferInstance
    have hsame : ∀ b, σ.SameCycle a b := by
      by_contra! hb
      obtain ⟨b, hb⟩ := hb
      refine h ⟨{x | σ.SameCycle a x}, fun h => ?_, fun h => ?_⟩ (Subtype.ext ?_)
      · exact (h.subset (Perm.SameCycle.refl σ a) : a ∈ (∅ : Set α))
      · exact hb (h.superset (Set.mem_univ b))
      · rw [coe_booleanProperPartIso_apply, σ.image_eq_preimage_symm]
        ext x
        exact Perm.sameCycle_symm_apply_right (f := σ)
    have hcyc : σ.IsCycle := (Perm.isCycle_iff_sameCycle (hne a)).2 fun {y} =>
      iff_of_true (hsame y) (hne y)
    have hsupp : σ.support = Finset.univ := Finset.eq_univ_iff_forall.2 fun a =>
      Perm.mem_support.2 (hne a)
    rw [hcyc.cycleType, hsupp, Finset.card_univ]
  · intro h s hs
    have hcyc : σ.IsCycle := Perm.card_cycleType_eq_one.1 (by rw [h, Multiset.card_singleton])
    have hsupp : σ.support = Finset.univ := by
      rw [hcyc.cycleType, Multiset.singleton_inj] at h
      exact Finset.card_eq_iff_eq_univ _ |>.1 h
    have hne : ∀ a, σ a ≠ a := fun a => Perm.mem_support.1 (hsupp ▸ Finset.mem_univ a)
    obtain ⟨a, ha⟩ := Set.nonempty_iff_ne_empty.2 s.2.1
    refine s.2.2 (Set.eq_univ_of_forall fun b => ?_)
    obtain ⟨i, hi⟩ := hcyc.exists_pow_eq (hne a) (hne b)
    have hs' : σ '' (s : Set α) = s := congrArg Subtype.val hs
    have key : ∀ i : ℕ, (σ ^ i) a ∈ (s : Set α) := by
      intro i
      induction i with
      | zero => exact ha
      | succ i ih =>
        rw [pow_succ', Perm.mul_apply, ← hs']
        exact Set.mem_image_of_mem σ ih
    exact hi ▸ key i

open Nat in
/-- **The automorphisms without fixed points of the proper part of a Boolean lattice** (Björner,
*Topological methods*, Section 3). If `α` has `n` elements, then the poset of the subsets of `α`
that are different from `∅` and `α` has exactly `(n - 1)!` order automorphisms without fixed
points. -/
theorem card_fixedPointFree_orderIso_booleanProperPart (α : Type*) [Finite α] :
    Nat.card {e : BooleanProperPart α ≃o BooleanProperPart α // ∀ s, e s ≠ s} =
      (Nat.card α - 1)! := by
  classical
  have := Fintype.ofFinite α
  rcases subsingleton_or_nontrivial α with hα | hα
  · have : IsEmpty (BooleanProperPart α) := ⟨fun s => by
      obtain ⟨a, ha⟩ := Set.nonempty_iff_ne_empty.2 s.2.1
      exact s.2.2 (Set.eq_univ_of_forall fun b => Subsingleton.elim a b ▸ ha)⟩
    have : Subsingleton (BooleanProperPart α ≃o BooleanProperPart α) :=
      ⟨fun e f => DFunLike.ext _ _ fun s => isEmptyElim s⟩
    have : Nonempty {e : BooleanProperPart α ≃o BooleanProperPart α // ∀ s, e s ≠ s} :=
      ⟨⟨OrderIso.refl _, fun s => isEmptyElim s⟩⟩
    have h : Nat.card α ≤ 1 := Finite.card_le_one_iff_subsingleton.2 hα
    rw [Nat.card_unique, Nat.sub_eq_zero_of_le h, Nat.factorial_zero]
  · have h₁ : Nat.card {e : BooleanProperPart α ≃o BooleanProperPart α // ∀ s, e s ≠ s} =
        Nat.card {σ : Perm α // σ.cycleType = {Fintype.card α}} :=
      (Nat.card_congr ((booleanProperPartEquiv α).subtypeEquiv fun σ =>
        (forall_booleanProperPartIso_apply_ne_iff σ).symm)).symm
    have hn : 2 ≤ Fintype.card α := Fintype.one_lt_card
    rw [h₁, Nat.card_eq_fintype_card, Fintype.card_subtype, Perm.card_of_cycleType,
      ite_eq_left ⟨by simp, by simpa using hn⟩, Nat.card_eq_fintype_card]
    obtain ⟨n, hn'⟩ : ∃ n, Fintype.card α = n + 1 := ⟨_, (Nat.sub_add_cancel (by omega)).symm⟩
    simp [hn', Nat.factorial_succ]

end TopComb

module

public import TopComb.Evasive.Lattice
public import TopComb.Evasive.DecisionTree
public import TauCeti.AlgebraicTopology.SimplicialComplex.Collapse.Sequence

/-!
# Order complexes of noncomplemented lattices are nonevasive

D. N. Kozlov, *Order complexes of noncomplemented lattices are nonevasive*, arXiv:math/9704225.

Let `L` be a finite lattice, let `x` be an element different from `⊥` and `⊤`, and let `P` be the
poset `L` without the complements of `x`. The proper part of `P` consists of the elements different
from `⊥` and `⊤`.

* `TopComb.Nerve.isNonevasive_orderComplex_not_isCompl`: the order complex of the proper part of `P`
  is nonevasive.
* `TopComb.Nerve.collapsible_orderComplex_not_isCompl`: it is collapsible.
* `TopComb.Nerve.decidedWithin_isChain_not_isCompl`: there is a strategy that decides whether an
  unknown subset `A` of the proper part of `P` is a chain, by questions "is `y` in `A`?", and that
  never asks about all elements.
* `TopComb.Nerve.isNonevasive_orderComplex_of_forall_not_isCompl`,
  `TopComb.Nerve.collapsible_orderComplex_of_forall_not_isCompl`,
  `TopComb.Nerve.contractibleSpace_orderComplex_of_forall_not_isCompl`: the case that `x` has no
  complement, that is, the proper part of a noncomplemented lattice.
-/

@[expose] public section

open PreAbstractSimplicialComplex AbstractSimplicialComplex TauCeti.AbstractSimplicialComplex

namespace TopComb.Nerve

variable {L : Type*} [Lattice L] [BoundedOrder L] [Finite L] {x : L}

/-- **Lattices without the complements of an element**: D. N. Kozlov, *Order complexes of
noncomplemented lattices are nonevasive*, Theorem 2.4 (arXiv:math/9704225). Let `x` be an element of
a finite lattice, different from `⊥` and `⊤`. The order complex of the poset of all elements that
are different from `⊥` and `⊤` and are not complements of `x` is nonevasive. -/
theorem isNonevasive_orderComplex_not_isCompl (hbot : x ≠ ⊥) (htop : x ≠ ⊤) :
    IsNonevasive
      (orderComplex {y : L | y ≠ ⊥ ∧ y ≠ ⊤ ∧ ¬ IsCompl x y}).toPreAbstractSimplicialComplex :=
  isNonevasive_orderComplex_coe_iff.2 <|
    isNonevasive_fullSub_of_sup_eq_top (B := {y | IsCompl x y}) hbot htop (fun _ hy => hy)
      fun _ hy => hy.sup_eq_top

/-- D. N. Kozlov, *Order complexes of noncomplemented lattices are nonevasive*, Theorem 2.4, last
clause (arXiv:math/9704225): the order complex of the elements that are different from `⊥` and `⊤`
and are not complements of `x` is collapsible. -/
theorem collapsible_orderComplex_not_isCompl (hbot : x ≠ ⊥) (htop : x ≠ ⊤) :
    Collapsible
      (orderComplex {y : L | y ≠ ⊥ ∧ y ≠ ⊤ ∧ ¬ IsCompl x y}).toPreAbstractSimplicialComplex := by
  classical exact (isNonevasive_orderComplex_not_isCompl hbot htop).collapsible

/-- **The algorithmic form of the theorem**: D. N. Kozlov, *Order complexes of noncomplemented
lattices are nonevasive*, note after Theorem 2.4 (arXiv:math/9704225). Let `P'` be the set of the
elements of a finite lattice that are different from `⊥` and `⊤` and are not complements of `x`. A
strategy with at most `|P'| - 1` questions of the form "is `y` in `A`?" decides whether the subset
`A` of `P'` is a chain. -/
theorem decidedWithin_isChain_not_isCompl (hbot : x ≠ ⊥) (htop : x ≠ ⊤) :
    DecidedWithin askFinset
      {A : Finset {y : L | y ≠ ⊥ ∧ y ≠ ⊤ ∧ ¬ IsCompl x y} |
        IsChain (· ≤ ·) (A : Set {y : L | y ≠ ⊥ ∧ y ≠ ⊤ ∧ ¬ IsCompl x y})}
      (Nat.card {y : L | y ≠ ⊥ ∧ y ≠ ⊤ ∧ ¬ IsCompl x y} - 1) := by
  classical
  have : Nonempty {y : L | y ≠ ⊥ ∧ y ≠ ⊤ ∧ ¬ IsCompl x y} :=
    ⟨⟨x, hbot, htop, fun h => hbot (by simpa using h.inf_eq_bot)⟩⟩
  have h := isNonevasive_iff_decidedWithin.1 (isNonevasive_orderComplex_not_isCompl hbot htop)
  convert h using 1
  ext A
  rw [mem_simplexFamily]
  refine ⟨fun hA => A.eq_empty_or_nonempty.imp_right fun hne =>
    mem_orderComplex_iff.2 ⟨hne, hA⟩, ?_⟩
  rintro (rfl | hA)
  · simp
  · exact (mem_orderComplex_iff.1 hA).2

/-- **Noncomplemented lattices are nonevasive**: D. N. Kozlov, *Order complexes of noncomplemented
lattices are nonevasive* (arXiv:math/9704225), abstract. If an element `x` of a finite lattice has
no complement (so that `x` is different from `⊥` and `⊤`), then the order complex of the poset of
all elements different from `⊥` and `⊤` is nonevasive. -/
theorem isNonevasive_orderComplex_of_forall_not_isCompl (h : ∀ y, ¬ IsCompl x y) :
    IsNonevasive (orderComplex {y : L | y ≠ ⊥ ∧ y ≠ ⊤}).toPreAbstractSimplicialComplex :=
  isNonevasive_orderComplex_coe_iff.2 <| isNonevasive_fullSub_of_forall_not_isCompl
    (fun e => h ⊤ (by rw [e]; exact isCompl_bot_top))
    (fun e => h ⊥ (by rw [e]; exact isCompl_top_bot)) h

/-- **Noncomplemented lattices are collapsible**: D. N. Kozlov, *Order complexes of noncomplemented
lattices are nonevasive* (arXiv:math/9704225), abstract. -/
theorem collapsible_orderComplex_of_forall_not_isCompl (h : ∀ y, ¬ IsCompl x y) :
    Collapsible (orderComplex {y : L | y ≠ ⊥ ∧ y ≠ ⊤}).toPreAbstractSimplicialComplex := by
  classical exact (isNonevasive_orderComplex_of_forall_not_isCompl h).collapsible

/-- **Noncomplemented lattices are contractible**: a theorem of A. Björner, see D. N. Kozlov, *Order
complexes of noncomplemented lattices are nonevasive* (arXiv:math/9704225), Section 1. -/
theorem contractibleSpace_orderComplex_of_forall_not_isCompl (h : ∀ y, ¬ IsCompl x y) :
    ContractibleSpace (Realization (orderComplex {y : L | y ≠ ⊥ ∧ y ≠ ⊤})) :=
  (collapsible_orderComplex_of_forall_not_isCompl h).contractibleSpace_realization

end TopComb.Nerve

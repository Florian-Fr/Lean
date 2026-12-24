module

public import Mathlib.Data.Finset.Grade
public import TopComb.Combinatorics.RankSelected
public import TopComb.Shelling.RankSelection

@[expose] public section

/-!
# Rank selections of the Boolean lattice

Rank selection (`TopComb.IsNonpureShellable.rankSelection`), applied to the Boolean lattice of the
subsets of `Fin n`, shows that the order complex of the poset of the subsets whose number of
elements lies in `R` is shellable for every set `R` of numbers
(`TopComb.isNonpureShellable_orderComplex_card_mem`). For an interval `R = {a, …, b}` this is
`TopComb.RankSelected.isShellable`, which is proved there with an explicit order of the facets; the
Boolean lattice itself is the case `a = 0`, `b = n`.

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008: Proposition 12.6, p. 215.
-/

namespace TopComb

open TauCeti.AbstractSimplicialComplex

/-- The order complex of the Boolean lattice of the subsets of `Fin n` is shellable. -/
theorem isNonpureShellable_orderComplex_finset (n : ℕ) :
    IsNonpureShellable (orderComplex (Finset (Fin n))).toPreAbstractSimplicialComplex := by
  have h := RankSelected.isShellable (n := n) (a := 0) (d := n) (Nat.zero_add n).le
  rw [AbstractSimplicialComplex.isShellable_def] at h
  let e : RankSelected.Layer n 0 (0 + n) ≃o Finset (Fin n) :=
    { toFun := Subtype.val
      invFun := fun U => ⟨U, Nat.zero_le _, by
        rw [Nat.zero_add]
        exact (Finset.card_le_univ U).trans_eq (Fintype.card_fin n)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }
  exact (isNonpureShellable_orderComplex_congr e).mp (isShellable_iff_isNonpureShellable.mp h).1

/-- **Rank selections of the Boolean lattice are shellable**: for every set `R` of numbers the order
complex of the poset of the subsets of `Fin n` whose number of elements lies in `R` is shellable. -/
theorem isNonpureShellable_orderComplex_card_mem (n : ℕ) (R : Set ℕ) : IsNonpureShellable
    (orderComplex {U : Finset (Fin n) // U.card ∈ R}).toPreAbstractSimplicialComplex := by
  have h := (isNonpureShellable_orderComplex_finset n).rankSelection
    (r := fun U : Finset (Fin n) => (U.card : ℤ))
    (fun U W h => by
      have := Order.succ_eq_of_covBy h.card_finset
      rw [← this]
      exact Nat.cast_succ _) (Nat.cast '' R)
  exact (isNonpureShellable_orderComplex_congr
    ⟨Equiv.subtypeEquivRight fun _ => Nat.cast_injective.mem_set_image, Iff.rfl⟩).mp h

end TopComb

module

public import TopComb.SupersolvableGroups.Basic
public import TopComb.SupersolvableGroups.Examples
public import TopComb.SupersolvableGroups.Iwasawa
public import TopComb.SupersolvableGroups.NormalPComplement
public import TopComb.SupersolvableGroups.PrimeIndices

/-!
# Supersolvable groups

Entry point for `TopComb.SupersolvableGroups`. A group is *supersolvable* if it has a finite series
of normal subgroups with cyclic quotients.

* `TopComb.SupersolvableGroups.Basic`: the definition; subgroups, quotients, extensions; finite
  supersolvable groups have a series of normal subgroups with quotients of prime order, and their
  maximal subgroups have prime index;
* `TopComb.SupersolvableGroups.NormalPComplement`: normal `p`-complements, the criterion of
  Frobenius, and normal `p`-complements of supersolvable groups for the smallest prime number `p`;
* `TopComb.SupersolvableGroups.PrimeIndices`: a finite group is supersolvable if and only if `A` has
  prime index in `B` whenever `B` covers `A` in the lattice of the subgroups;
* `TopComb.SupersolvableGroups.Iwasawa`: **Iwasawa's theorem**, a finite group is supersolvable if
  and only if the lattice of its subgroups is graded;
* `TopComb.SupersolvableGroups.Examples`: the symmetric group `S₃` is supersolvable, the alternating
  group `A₄` is not.

The lattices of the subgroups are studied further in `TopComb.ShellableLattices`.
-/

public section

open Equiv

namespace TopComb

/-- Every maximal subgroup of the symmetric group `S₃` has prime index. -/
example (M : Subgroup (Perm (Fin 3))) (hM : IsCoatom M) : M.index.Prime :=
  isSupersolvable_perm_fin_three.prime_index_of_isCoatom hM

/-- The lattice of the subgroups of the alternating group `A₄` has no rank function. -/
example : ¬ ∃ r : Subgroup (alternatingGroup (Fin 4)) → ℕ, ∀ A B, A ⋖ B → r B = r A + 1 :=
  fun h => not_isSupersolvable_alternatingGroup_fin_four (isSupersolvable_iff_exists_rank.2 h)

end TopComb

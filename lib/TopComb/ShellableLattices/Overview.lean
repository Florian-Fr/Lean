module

public import TopComb.ShellableLattices.GeometricFilter
public import TopComb.ShellableLattices.GradedPosets
public import TopComb.ShellableLattices.LeftModular
public import TopComb.ShellableLattices.SubgroupLattices
import TopComb.SupersolvableGroups.Examples

/-!
# Shellable lattices and posets

Entry point for `TopComb.ShellableLattices`. The folder contains three classes of examples of
lexicographic shellability.

* `TopComb.ShellableLattices.GradedPosets`: pure posets and rank functions; the least and the
  greatest element of a poset do not matter for purity and shellability;
* `TopComb.ShellableLattices.LeftModular`: a finite lattice with a maximal chain of left modular
  elements has an EL-labeling;
* `TopComb.ShellableLattices.SubgroupLattices`: **Björner's theorem**, the lattice of the subgroups
  of a finite group is shellable, or Cohen–Macaulay, if and only if the group is supersolvable. The
  group theory, in particular Iwasawa's theorem, is in `TopComb.SupersolvableGroups`;
* `TopComb.ShellableLattices.GeometricFilter`: **the theorem of Wachs and Walker**, a finite
  geometric lattice stays shellable if the elements `y ≥ x` are removed, where `x ≠ ⊥`.

The examples are the lattices of the subgroups of the symmetric group `S₃` and of the alternating
group `A₄`, and the geometric lattices without their greatest element.

## References

* A. Björner, *Topological methods*, in: Handbook of Combinatorics, Elsevier (1995), 1819–1872,
  Section 11.
-/

public section

open TauCeti TauCeti.AbstractSimplicialComplex Equiv

namespace TopComb.ShellableLattices

/-- The lattice of the subgroups of the symmetric group `S₃` is shellable of dimension two. -/
example : (orderComplex (Subgroup (Perm (Fin 3)))).toPreAbstractSimplicialComplex.IsShellable 2 :=
  by
  have h := isShellable_subgroups isSupersolvable_perm_fin_three
  have h₆ : Nat.card (Perm (Fin 3)) = 2 * 3 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]; rfl
  rwa [h₆, ArithmeticFunction.cardFactors_mul two_ne_zero three_ne_zero,
    ArithmeticFunction.cardFactors_apply_prime Nat.prime_two,
    ArithmeticFunction.cardFactors_apply_prime Nat.prime_three] at h

/-- The lattice of the subgroups of the alternating group `A₄` is not shellable. -/
example (d : ℕ) : ¬ (orderComplex
    (Subgroup (alternatingGroup (Fin 4)))).toPreAbstractSimplicialComplex.IsShellable d := fun h =>
  not_isSupersolvable_alternatingGroup_fin_four (isSupersolvable_iff_isShellable.2 ⟨d, h⟩)

/-- A finite geometric lattice of rank `d + 1` without its greatest element is shellable of
dimension `d`. -/
example {L : Type*} [Lattice L] [BoundedOrder L] [Finite L] [IsUpperModularLattice L]
    [IsAtomistic L] {d : ℕ} (hd : Order.height (⊤ : L) = (d + 1 : ℕ)) :
    (orderComplex {y : L // ¬ ⊤ ≤ y}).toPreAbstractSimplicialComplex.IsShellable d :=
  isShellable_filterComplement (fun h => by rw [h, Order.height_bot] at hd; norm_cast at hd) hd

end TopComb.ShellableLattices

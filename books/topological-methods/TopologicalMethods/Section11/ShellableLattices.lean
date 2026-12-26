module

public import TopComb.ShellableLattices.GeometricFilter
public import TopComb.ShellableLattices.SubgroupLattices

/-!
# Section 11: geometric lattices without a principal filter, lattices of subgroups

A. Björner, *Topological methods*, item 11.10 (iv) and (vi), p. 1857. For the proofs see
`TopComb.ShellableLattices` and `TopComb.SupersolvableGroups`.
-/

@[expose] public section

open PreAbstractSimplicialComplex TauCeti TauCeti.AbstractSimplicialComplex TopComb
  TopComb.ShellableLattices
open scoped ArithmeticFunction.Omega

namespace TopologicalMethods

/-! ### Geometric lattices -/

section Lattices

variable {L : Type*} [Lattice L] [BoundedOrder L] [Finite L] [IsUpperModularLattice L]
  [IsAtomistic L] {x : L} {d : ℕ}

/-- **11.10 (iv)** (p. 1857), the theorem of Wachs and Walker: let `L` be a finite geometric lattice
of rank `d + 1`, and let `x ≠ 0̂`. The poset `L ∖ [x, 1̂]` is shellable of dimension `d`. Geometric
lattices are the atomistic semimodular lattices. -/
theorem item_11_10_iv_filter (hx : x ≠ ⊥) (hd : Order.height (⊤ : L) = (d + 1 : ℕ)) :
    (orderComplex {y : L // ¬ y ∈ Set.Icc x ⊤}).toPreAbstractSimplicialComplex.IsShellable d := by
  have key : ∀ p : L → Prop, p = (fun y => ¬ x ≤ y) →
      (orderComplex (Subtype p)).toPreAbstractSimplicialComplex.IsShellable d := by
    rintro _ rfl
    exact isShellable_filterComplement hx hd
  exact key _ (funext fun y => by simp)

/-- **11.10 (iv)** (p. 1857), the theorem of Wachs and Walker for the poset `L ∖ [x, 1̂]` without
its least element `0̂`, where the rank of `L` is `d + 2`. -/
theorem item_11_10_iv_filter_proper (hx : x ≠ ⊥) (hd : Order.height (⊤ : L) = (d + 2 : ℕ)) :
    (orderComplex {y : L // y ≠ ⊥ ∧ ¬ y ∈ Set.Icc x ⊤}).toPreAbstractSimplicialComplex.IsShellable
      d := by
  have key : ∀ p : L → Prop, p = (fun y => y ≠ ⊥ ∧ ¬ x ≤ y) →
      (orderComplex (Subtype p)).toPreAbstractSimplicialComplex.IsShellable d := by
    rintro _ rfl
    exact isShellable_filterComplement_bot hx hd
  exact key _ (funext fun y => by simp)

end Lattices

/-! ### Lattices of subgroups -/

section Subgroups

variable (G : Type*) [Group G] [Finite G]

/-- **11.10 (vi)** (p. 1857), Björner's theorem: the lattice of all subgroups of a finite group `G`
is shellable if and only if `G` is supersolvable. -/
theorem item_11_10_vi_shellable :
    (∃ d, (orderComplex (Subgroup G)).toPreAbstractSimplicialComplex.IsShellable d) ↔
      IsSupersolvable G :=
  isSupersolvable_iff_isShellable.symm

/-- **11.10 (vi)** (p. 1857), Björner's theorem: the lattice of all subgroups of a finite group `G`
is CM over the nontrivial commutative ring `R` if and only if `G` is supersolvable. -/
theorem item_11_10_vi_cohenMacaulay [DecidableEq (Subgroup G)] (R : Type*) [CommRing R]
    [Nontrivial R] :
    IsCohenMacaulay R (orderComplex (Subgroup G)).toPreAbstractSimplicialComplex ↔
      IsSupersolvable G :=
  (isSupersolvable_iff_isCohenMacaulay R).symm

/-- **11.10 (vi)** (p. 1857), Björner's theorem: the lattice of all subgroups of a finite group `G`
is homotopy-CM if and only if `G` is supersolvable. -/
theorem item_11_10_vi_homotopyCM [DecidableEq (Subgroup G)] :
    IsHomotopyCohenMacaulay (orderComplex (Subgroup G)).toPreAbstractSimplicialComplex ↔
      IsSupersolvable G :=
  isSupersolvable_iff_isHomotopyCohenMacaulay.symm

/-- **11.10 (vi)** (p. 1857), Björner's theorem for the subgroups different from `1` and `G`: this
poset is shellable if and only if `G` is supersolvable. -/
theorem item_11_10_vi_shellable_proper :
    (∃ d, (orderComplex
      {H : Subgroup G // H ≠ ⊥ ∧ H ≠ ⊤}).toPreAbstractSimplicialComplex.IsShellable d) ↔
      IsSupersolvable G :=
  isSupersolvable_iff_isShellable_proper.symm

/-- **11.10 (vi)** (p. 1857), Björner's theorem for the subgroups different from `1` and `G`: this
poset is CM over the nontrivial commutative ring `R` if and only if `G` is supersolvable. -/
theorem item_11_10_vi_cohenMacaulay_proper [DecidableEq (Subgroup G)] (R : Type*) [CommRing R]
    [Nontrivial R] :
    IsCohenMacaulay R (orderComplex
      {H : Subgroup G // H ≠ ⊥ ∧ H ≠ ⊤}).toPreAbstractSimplicialComplex ↔ IsSupersolvable G :=
  (isSupersolvable_iff_isCohenMacaulay_proper R).symm

variable {G}

/-- **11.10 (vi)** (p. 1857), the dimension: if the finite group `G` is supersolvable, the lattice of
its subgroups is shellable, and the dimension is the number of the prime factors of the order of
`G`, counted with multiplicity. -/
theorem item_11_10_vi_dimension (h : IsSupersolvable G) :
    (orderComplex (Subgroup G)).toPreAbstractSimplicialComplex.IsShellable (Ω (Nat.card G)) :=
  isShellable_subgroups h

/-- **11.10 (vi)** (p. 1857), Iwasawa's theorem, used for the converse direction: a finite
group is supersolvable if and only if all maximal chains of subgroups have the same length. -/
theorem item_11_10_vi_iwasawa :
    IsSupersolvable G ↔ ∃ d, SimplicialTopology.IsPureOfRank (Subgroup G) d :=
  isSupersolvable_iff_isPureOfRank

end Subgroups

end TopologicalMethods

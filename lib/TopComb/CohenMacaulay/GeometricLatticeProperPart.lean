module

public import TopComb.CohenMacaulay.GeometricLattice
public import TopComb.CohenMacaulay.Shellable
public import TopComb.CohenMacaulay.SubspaceLattice
public import TopComb.Combinatorics.PartitionLattice
public import TopComb.Evasive.Disconnected

/-!
# Geometric lattices are Cohen–Macaulay

Let `L` be a finite geometric lattice, i.e. a finite atomistic semimodular lattice.

* `TopComb.isShellable_orderComplex_geometricLattice`: if `L` has rank `d + 2`, the order complex of
  the proper part of `L` is shellable of dimension `d`; in particular it is pure.
* `TopComb.isHomotopyCohenMacaulay_orderComplex_geometricLattice`,
  `TopComb.isCohenMacaulay_orderComplex_geometricLattice`: **the proper part of `L` is homotopy
  Cohen–Macaulay, hence Cohen–Macaulay over every ring.**
* `TopComb.isHomotopyCohenMacaulay_orderComplex_submodule`: the example of the lattice of the
  subspaces of a finite-dimensional vector space over a finite field.
* `TopComb.isUpperModularLattice_setoid`: the partition lattice of a set is semimodular. It is also
  atomistic, see `TopComb.isAtomistic_setoid` in `TopComb.Evasive.Disconnected`.
* `TopComb.isShellable_orderComplex_properPartition`,
  `TopComb.isHomotopyCohenMacaulay_orderComplex_properPartition`: the example of the partition
  lattice of a finite set. Its number of spheres is `(n - 1)!`, see
  `TopComb.nonempty_homotopyEquiv_sphereBouquet_properPartition` in `TopComb.Morse.PartitionLattice`.

The number of spheres for a geometric lattice is in
`TopComb.nonempty_homotopyEquiv_sphereWedge_geometricLattice`.

## References

* A. Björner, *Shellable and Cohen–Macaulay partially ordered sets*, Trans. Amer. Math. Soc. 260
  (1980), 159–183.
* J. Folkman, *The homology groups of a lattice*, J. Math. Mech. 15 (1966), 631–636.
* M. L. Wachs, *Poset topology: tools and applications*, arXiv:math/0602226.
-/

@[expose] public section

open Finset TauCeti TauCeti.PreAbstractSimplicialComplex PreAbstractSimplicialComplex
  TauCeti.AbstractSimplicialComplex Module

universe u

namespace TopComb

open AcyclicCat ArrowChain CategoryTheory

/-! ### The proper part of a geometric lattice -/

section Geometric

variable {L : Type u} [Lattice L] [BoundedOrder L] [Finite L] [IsUpperModularLattice L]

variable (L) in
/-- The order complex of the proper part of a finite semimodular lattice of rank `d + 2` is pure of
dimension `d`. -/
theorem isPure_orderComplex_of_isUpperModularLattice {d : ℕ}
    (hn : Order.height (⊤ : L) = (d + 2 : ℕ)) :
    IsPure (orderComplex {x : L // x ≠ ⊥ ∧ x ≠ ⊤}).toPreAbstractSimplicialComplex d := by
  rcases isEmpty_or_nonempty {x : L // x ≠ ⊥ ∧ x ≠ ⊤} with hE | hE
  · refine isPure_iff.2 fun σ hσ => ?_
    obtain ⟨x, -⟩ := (PreAbstractSimplicialComplex.isRelLowerSet_faces _ hσ).1
    exact hE.elim x
  refine isPure_iff.2 fun σ hσ => ?_
  obtain ⟨τ, hle, hτ⟩ := Finite.exists_le_maximal (p := fun _ => True)
    (a := (⟨σ, hσ⟩ : SetLike.Face (orderComplex {x : L // x ≠ ⊥ ∧ x ≠ ⊤}).toPreAbstractSimplicialComplex))
    trivial
  have hmax : IsMax τ := fun ρ hρ => hτ.2 trivial hρ
  obtain ⟨c, rfl⟩ := (isMax_iff_exists_chainFace (ι := OrderEmbedding.subtype _)
    exists_eq_subtype_iff).1 hmax
  refine ⟨_, (chainFace _ c).2, hle, ?_⟩
  have h₁ := card_chainFace (ι := OrderEmbedding.subtype fun x : L => x ≠ ⊥ ∧ x ≠ ⊤)
    exists_eq_subtype_iff c
  have h₂ := height_eq_length c.2
  rw [hn, ← h₁] at h₂
  exact (Nat.succ_injective (by exact_mod_cast h₂)).symm

variable [IsAtomistic L]

variable (L) in
/-- **The proper part of a finite geometric lattice of rank `d + 2` is shellable of dimension `d`.**
-/
theorem isShellable_orderComplex_geometricLattice {d : ℕ}
    (hn : Order.height (⊤ : L) = (d + 2 : ℕ)) :
    (orderComplex {x : L // x ≠ ⊥ ∧ x ≠ ⊤}).toPreAbstractSimplicialComplex.IsShellable d := by
  have hne : Nonempty {x : L // x ≠ ⊥ ∧ x ≠ ⊤} := by
    obtain ⟨x, -, hx⟩ := Order.coe_lt_height_iff (x := (⊤ : L)) (n := 1)
      (by rw [hn]; exact ENat.natCast_lt_top _) |>.1 (by rw [hn]; norm_cast; omega)
    refine ⟨x, ?_, ?_⟩
    · rintro rfl
      simp at hx
    · rintro rfl
      rw [hn] at hx
      norm_cast at hx
      omega
  exact isShellable_iff_isNonpureShellable.2
    ⟨isNonpureShellable_orderComplex_geometricLattice L,
      isPure_orderComplex_of_isUpperModularLattice L hn⟩

variable (L) in
/-- **Geometric lattices are homotopy Cohen–Macaulay**: this holds for the order complex of the
proper part of a finite geometric lattice. -/
theorem isHomotopyCohenMacaulay_orderComplex_geometricLattice [DecidableEq L] :
    IsHomotopyCohenMacaulay
      (orderComplex {x : L // x ≠ ⊥ ∧ x ≠ ⊤}).toPreAbstractSimplicialComplex := by
  obtain ⟨c, hc, -⟩ := exists_isSaturated (homOfLE (bot_le : (⊥ : L) ≤ ⊤))
  have hn := height_eq_length hc
  rcases isEmpty_or_nonempty {x : L // x ≠ ⊥ ∧ x ≠ ⊤} with hE | ⟨⟨x, hx₀, hx₁⟩⟩
  · have h : (orderComplex {x : L // x ≠ ⊥ ∧ x ≠ ⊤}).toPreAbstractSimplicialComplex = ⊥ := by
      refine eq_bot_iff.2 fun σ hσ => ?_
      obtain ⟨x, -⟩ := (PreAbstractSimplicialComplex.isRelLowerSet_faces _ hσ).1
      exact hE.elim x
    rw [h]
    exact isHomotopyCohenMacaulay_bot
  · have h₁ : (1 : ℕ∞) ≤ Order.height x := Order.one_le_iff_pos.2
      (pos_iff_ne_zero.2 fun h => hx₀ (Order.height_eq_zero.1 h).eq_bot)
    have h₂ : Order.height x + 1 ≤ Order.height (⊤ : L) :=
      Order.height_add_one_le (lt_top_iff_ne_top.2 hx₁)
    have h₃ : ((2 : ℕ) : ℕ∞) ≤ c.length := by
      rw [← hn]
      exact (add_le_add_left h₁ 1).trans h₂
    refine isHomotopyCohenMacaulay_of_isShellable
      (isShellable_orderComplex_geometricLattice L (d := c.length - 2) ?_)
    rw [hn, Nat.sub_add_cancel (by exact_mod_cast h₃)]

variable (L) in
/-- **Geometric lattices are Cohen–Macaulay** over every ring: this holds for the order complex of
the proper part of a finite geometric lattice. -/
theorem isCohenMacaulay_orderComplex_geometricLattice [DecidableEq L] (R : Type*) [CommRing R] :
    IsCohenMacaulay R (orderComplex {x : L // x ≠ ⊥ ∧ x ≠ ⊤}).toPreAbstractSimplicialComplex :=
  (isHomotopyCohenMacaulay_orderComplex_geometricLattice L).isCohenMacaulay

end Geometric

/-! ### Subspaces -/

section Submodule

variable (K : Type*) (V : Type*) [Field K] [Finite K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V]

/-- The poset of the subspaces `W` with `0 ≠ W ≠ V` of a vector space of dimension `d + 2` over a
finite field is shellable of dimension `d`. -/
theorem isShellable_orderComplex_submodule {d : ℕ} (hd : finrank K V = d + 2) :
    (orderComplex {W : Submodule K V // W ≠ ⊥ ∧ W ≠ ⊤}).toPreAbstractSimplicialComplex.IsShellable
      d :=
  isShellable_orderComplex_geometricLattice (Submodule K V) (by
    rw [height_submodule, finrank_top, hd])

/-- The poset of the subspaces `W` with `0 ≠ W ≠ V` of a finite-dimensional vector space over a
finite field is homotopy Cohen–Macaulay. -/
theorem isHomotopyCohenMacaulay_orderComplex_submodule [DecidableEq (Submodule K V)] :
    IsHomotopyCohenMacaulay
      (orderComplex {W : Submodule K V // W ≠ ⊥ ∧ W ≠ ⊤}).toPreAbstractSimplicialComplex :=
  isHomotopyCohenMacaulay_orderComplex_geometricLattice (Submodule K V)

end Submodule

/-! ### Partitions -/

section Partitions

variable {V : Type*}

/-- The partition lattice is semimodular. -/
instance isUpperModularLattice_setoid : IsUpperModularLattice (Setoid V) where
  covBy_sup_of_inf_covBy {r s} h := by
    obtain ⟨x, y, hxy, he⟩ := covBy_iff_exists_mergeBlocks.1 h
    have hr : r x y := he ▸ mergeBlocks_rel (r ⊓ s) x y
    have hs : ¬ s x y := fun hs => hxy ⟨hr, hs⟩
    have : r ⊔ s = mergeBlocks s x y := by
      refine le_antisymm (sup_le ?_ (le_mergeBlocks s x y)) (mergeBlocks_le_iff.2
        ⟨le_sup_right, (le_sup_left : r ≤ r ⊔ s) hr⟩)
      calc r = mergeBlocks (r ⊓ s) x y := he
        _ ≤ mergeBlocks s x y := mergeBlocks_le_iff.2
          ⟨inf_le_right.trans (le_mergeBlocks s x y), mergeBlocks_rel s x y⟩
    rw [this]
    exact covBy_mergeBlocks hs

variable (V)

/-- The poset of the partitions of a finite set `V` that are different from the partition into
points and the partition with one block is homotopy Cohen–Macaulay. -/
theorem isHomotopyCohenMacaulay_orderComplex_properPartition [Finite V] [DecidableEq (Setoid V)] :
    IsHomotopyCohenMacaulay (orderComplex (ProperPartition V)).toPreAbstractSimplicialComplex :=
  have := isAtomistic_setoid (V := V)
  isHomotopyCohenMacaulay_orderComplex_geometricLattice (Setoid V)

variable {V}

/-- The height of a partition `r` of a finite set is the number of points minus the number of blocks
of `r`. -/
theorem height_setoid [Finite V] (r : Setoid V) : Order.height r = partitionRank r := by
  induction r using WellFoundedLT.induction with
  | _ r ih =>
    rcases eq_or_ne r ⊥ with rfl | hr
    · simp
    · obtain ⟨s, -, hs⟩ := exists_le_covBy_of_lt (bot_lt_iff_ne_bot.2 hr)
      rw [height_covBy hs, ih s hs.lt, ((covBy_iff_partitionRank).1 hs).2]
      norm_cast

variable (V) in
/-- The poset of the partitions of a set `V` with `d + 3` elements that are different from the
partition into points and the partition with one block is shellable of dimension `d`. -/
theorem isShellable_orderComplex_properPartition {d : ℕ} (hV : Nat.card V = d + 3) :
    (orderComplex (ProperPartition V)).toPreAbstractSimplicialComplex.IsShellable d := by
  have : Finite V := Nat.finite_of_card_ne_zero (by omega)
  have : Nonempty V := (Nat.card_pos_iff.1 (by omega)).1
  have := isAtomistic_setoid (V := V)
  exact isShellable_orderComplex_geometricLattice (Setoid V) (by
    rw [height_setoid, partitionRank_top, hV]
    rfl)

end Partitions

end TopComb

module

public import Mathlib.FieldTheory.Finiteness
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.RingTheory.Length
public import TopComb.CohenMacaulay.GeometricLattice
public import TopComb.Morse.Wedge

/-!
# The lattice of subspaces of a vector space over a finite field

Let `V` be a vector space of dimension `n` over a field `K` with `q` elements. The lattice of the
subspaces of `V` is modular and atomistic, so it is a geometric lattice.

* `TopComb.natCard_isCompl`: a subspace `P` has `q ^ (dim P * dim Q)` complements, where `Q` is one
  of them.
* `TopComb.mu_bot_submodule`: `μ ⊥ W = (-1) ^ k * q ^ (k choose 2)` for a subspace `W` of dimension
  `k`.
* `TopComb.nonempty_homotopyEquiv_sphereWedge_submodule` and, for `V : Type`,
  `TopComb.nonempty_homotopyEquiv_sphereBouquet_submodule`: for `n ≥ 2` **the order complex of the
  poset of the subspaces different from `0` and `V` is homotopy equivalent to a wedge of
  `q ^ (n choose 2)` spheres of dimension `n - 2`**. This is the Solomon–Tits theorem for the
  general linear group.
* `TopComb.isNonpureShellable_orderComplex_submodule`: this order complex is shellable.

## References

* A. Björner, *Shellable and Cohen–Macaulay partially ordered sets*, Trans. Amer. Math. Soc. 260
  (1980), 159–183.
* L. Solomon, *The Steinberg character of a finite group with BN-pair*, in: Theory of Finite Groups,
  Benjamin, 1969, 213–221.
* M. L. Wachs, *Poset topology: tools and applications*, arXiv:math/0602226.
-/

@[expose] public section

open TauCeti.AbstractSimplicialComplex Module
open scoped ContinuousMap

universe u

namespace TopComb

variable {K : Type*} [Field K] {V : Type u} [AddCommGroup V] [Module K V]

/-! ### Complements of a subspace -/

/-- The complements of a subspace `P` correspond to the linear maps from one complement to `P`. -/
noncomputable def isComplEquivLinearMap {P Q : Submodule K V} (h : IsCompl P Q) :
    {Q' : Submodule K V // IsCompl P Q'} ≃ (Q →ₗ[K] P) :=
  P.isComplEquivProj.trans
    { toFun := fun f => f.1.domRestrict Q
      invFun := fun g => ⟨LinearMap.ofIsCompl h .id g, fun x => by simp⟩
      left_inv := fun f => Subtype.ext <| LinearMap.ofIsCompl_eq h (fun x => (f.2 x).symm)
        fun _ => rfl
      right_inv := fun g => by ext x; simp }

/-- Over a field with `q` elements a subspace `P` of a finite-dimensional space has
`q ^ (dim P * dim Q)` complements, where `Q` is one of them. -/
theorem natCard_isCompl [FiniteDimensional K V] {P Q : Submodule K V}
    (h : IsCompl P Q) :
    Nat.card {Q' : Submodule K V // IsCompl P Q'} = Nat.card K ^ (finrank K P * finrank K Q) := by
  rw [Nat.card_congr (isComplEquivLinearMap h), natCard_eq_pow_finrank (K := K), finrank_linearMap,
    mul_comm]

/-- The elements `Q ⋖ W` of the lattice of subspaces that do not contain a given line `P ≤ W`
correspond to the complements of `P` in `W`. -/
noncomputable def covByEquivIsCompl {P W : Submodule K V} (hP : IsAtom P) (hW : P ≤ W) :
    {Q : Submodule K V // Q ⋖ W ∧ ¬ P ≤ Q} ≃
      {Q : Submodule K W // IsCompl (P.comap W.subtype) Q} := by
  have key : ∀ Q : Set.Iic W, (Q.1 ⋖ W ∧ ¬ P ≤ Q.1) ↔ IsCompl (⟨P, hW⟩ : Set.Iic W) Q := by
    rintro ⟨Q, hQ⟩
    have hQ : Q ≤ W := hQ
    rw [Set.Iic.isCompl_iff, hP.not_le_iff_disjoint]
    refine ⟨fun ⟨h, h'⟩ => ⟨h', ?_⟩, fun ⟨h, h'⟩ => ⟨?_, h⟩⟩
    · refine (h.eq_or_eq le_sup_right (sup_le hW hQ)).resolve_left fun h₀ => ?_
      exact hP.not_le_iff_disjoint.2 h' (sup_eq_right.1 h₀)
    · have h₁ := covBy_sup_of_isAtom hP (hP.not_le_iff_disjoint.2 h)
      rwa [sup_comm, h'] at h₁
  refine Equiv.trans (β := {Q : Set.Iic W // IsCompl (⟨P, hW⟩ : Set.Iic W) Q})
    ⟨fun Q => ⟨⟨Q.1, Q.2.1.le⟩, (key _).1 Q.2⟩, fun Q => ⟨Q.1.1, (key _).2 Q.2⟩, fun _ => rfl,
      fun _ => rfl⟩ (Equiv.subtypeEquiv W.mapIic.symm.toEquiv fun Q => ?_)
  exact W.mapIic.symm.isCompl_iff

/-- In a space over a field with `q` elements, a subspace `W` of dimension `n + 1` has `q ^ n`
subspaces of dimension `n` that do not contain a given line `P ≤ W`. -/
theorem natCard_covBy_not_le [FiniteDimensional K V] {P W : Submodule K V}
    (hP : IsAtom P) (hW : P ≤ W) {n : ℕ} (hn : finrank K W = n + 1) :
    Nat.card {Q : Submodule K V // Q ⋖ W ∧ ¬ P ≤ Q} = Nat.card K ^ n := by
  obtain ⟨Q, hQ⟩ := exists_isCompl (P.comap W.subtype)
  have h₁ : finrank K (P.comap W.subtype) = 1 := by
    rw [← Submodule.isAtom_iff_finrank_eq_one.1 hP]
    exact (Submodule.comapSubtypeEquivOfLe hW).finrank_eq
  have h₂ := Submodule.finrank_add_eq_of_isCompl hQ
  rw [Nat.card_congr (covByEquivIsCompl hP hW), natCard_isCompl hQ, h₁, one_mul]
  congr 1
  omega

/-! ### The Möbius function -/

/-- The height of a subspace in the lattice of subspaces is its dimension. -/
theorem height_submodule [FiniteDimensional K V] (W : Submodule K V) :
    Order.height W = finrank K W := by
  rw [← Module.length_submodule, Module.length_eq_finrank]

instance finite_submodule_of_finite [Finite K] [FiniteDimensional K V] :
    Finite (Submodule K V) :=
  have : Finite V := Module.finite_of_finite K
  inferInstance

/-- **The Möbius function of the lattice of subspaces** of a space over a field with `q` elements:
`μ ⊥ W = (-1) ^ k * q ^ (k choose 2)`, where `k` is the dimension of `W`. -/
theorem mu_bot_submodule (R : Type*) [Ring R] [Finite K] [FiniteDimensional K V]
    [LocallyFiniteOrder (Submodule K V)] [DecidableEq (Submodule K V)] (W : Submodule K V) :
    IncidenceAlgebra.mu R ⊥ W =
      (-1) ^ finrank K W * (Nat.card K : R) ^ (finrank K W).choose 2 := by
  classical
  induction hn : finrank K W generalizing W with
  | zero =>
    obtain rfl : W = ⊥ := Submodule.finrank_eq_zero.1 hn
    simp
  | succ n ih =>
    have hW : ¬ W ≤ ⊥ := fun h => by
      rw [le_bot_iff.1 h, finrank_bot] at hn
      omega
    obtain ⟨P, hP, hPW, -⟩ := exists_isAtom_le_not_le hW
    have hc := natCard_covBy_not_le hP hPW hn
    rw [mu_bot_eq_neg_sum_covBy R hP hPW, Finset.sum_congr rfl fun Q hQ => ih Q ?_,
      Finset.sum_const, nsmul_eq_mul]
    · have : ((Finset.Icc ⊥ W).filter fun Q => Q ⋖ W ∧ ¬ P ≤ Q).card = Nat.card K ^ n := by
        rw [← hc, ← Nat.card_eq_finsetCard]
        refine Nat.card_congr (Equiv.subtypeEquivRight fun Q => ?_)
        simp only [Finset.mem_filter, Finset.mem_Icc, bot_le, true_and]
        exact and_iff_right_of_imp fun h => h.1.le
      rw [this, Nat.choose_succ_succ' n 1, Nat.choose_one_right,
        pow_succ (-1 : R), mul_neg_one, neg_mul, pow_add, Nat.cast_pow]
      congr 1
      rw [← mul_assoc, ← mul_assoc, ((Commute.neg_one_left _).pow_left n).eq]
    · have h := height_covBy (Finset.mem_filter.1 hQ).2.1
      rw [height_submodule, height_submodule, hn] at h
      exact (Nat.succ_injective (by exact_mod_cast h)).symm

/-! ### The homotopy type -/

variable (K V)

theorem nonempty_proper_submodule [FiniteDimensional K V] (hn : 2 ≤ finrank K V) :
    Nonempty {W : Submodule K V // W ≠ ⊥ ∧ W ≠ ⊤} := by
  have : Nontrivial V := finrank_pos_iff.1 (by omega : 0 < finrank K V)
  obtain ⟨P, hP⟩ := IsAtomic.exists_atom (Submodule K V)
  refine ⟨P, hP.1, fun h => ?_⟩
  have h₁ := Submodule.isAtom_iff_finrank_eq_one.1 hP
  rw [h, finrank_top] at h₁
  omega

variable [Finite K] [FiniteDimensional K V]

/-- **The poset of proper subspaces is shellable**: the order complex of the poset of the subspaces
different from `0` and `V` is shellable, if `V` has dimension at least `2` over a finite field. -/
theorem isNonpureShellable_orderComplex_submodule (hn : 2 ≤ finrank K V) :
    IsNonpureShellable
      (orderComplex {W : Submodule K V // W ≠ ⊥ ∧ W ≠ ⊤}).toPreAbstractSimplicialComplex :=
  have := nonempty_proper_submodule K V hn
  isNonpureShellable_orderComplex_geometricLattice _

/-- **The homotopy type of the poset of proper subspaces** (the Solomon–Tits theorem for the general
linear group). Let `V` be a vector space of dimension `n ≥ 2` over a field with `q` elements. The
order complex of the poset of the subspaces different from `0` and `V` is homotopy equivalent to a
wedge of `q ^ (n choose 2)` spheres of dimension `n - 2`. -/
theorem nonempty_homotopyEquiv_sphereWedge_submodule (hn : 2 ≤ finrank K V) :
    Nonempty (Nerve.Poly
      (orderComplex {W : Submodule K V // W ≠ ⊥ ∧ W ≠ ⊤}).toPreAbstractSimplicialComplex ≃ₕ
        TopCat.sphereWedge.{u} fun _ : ULift.{u} (Fin (Nat.card K ^ (finrank K V).choose 2)) =>
          finrank K V - 2) := by
  classical
  have := nonempty_proper_submodule K V hn
  have := Fintype.ofFinite (Submodule K V)
  let _ : LocallyFiniteOrder (Submodule K V) := Fintype.toLocallyFiniteOrder
  have h := nonempty_homotopyEquiv_sphereWedge_geometricLattice (L := Submodule K V)
    (n := finrank K V) (by rw [height_submodule, finrank_top])
  rwa [mu_bot_submodule, finrank_top, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_neg,
    Int.natAbs_one, one_pow, one_mul, Int.natAbs_pow, Int.natAbs_natCast] at h

/-- The homotopy type of the poset of proper subspaces for `V : Type`, with the realization of the
order complex and the bouquet `TopCat.sphereBouquet`. -/
theorem nonempty_homotopyEquiv_sphereBouquet_submodule (V : Type) [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (hn : 2 ≤ finrank K V) :
    Nonempty ((orderComplex {W : Submodule K V // W ≠ ⊥ ∧ W ≠ ⊤}).Realization ≃ₕ
      TopCat.sphereBouquet (Nat.card K ^ (finrank K V).choose 2) (finrank K V - 2)) := by
  obtain ⟨φ⟩ := nonempty_homotopyEquiv_sphereWedge_submodule K V hn
  obtain ⟨ψ⟩ := nonempty_homeomorph_sphereBouquet
    (ULift.{0} (Fin (Nat.card K ^ (finrank K V).choose 2))) (finrank K V - 2)
  rw [Nat.card_congr Equiv.ulift, Nat.card_fin] at ψ
  exact ⟨(Nerve.realizationHomeomorph _).toHomotopyEquiv.trans (φ.trans ψ.toHomotopyEquiv)⟩

end TopComb

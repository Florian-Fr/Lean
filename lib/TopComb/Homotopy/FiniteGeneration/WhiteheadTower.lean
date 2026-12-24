module

public import TauCeti.AlgebraicTopology.Homotopy.NConnectedCover
import TauCeti.AlgebraicTopology.Homotopy.CWApproximation.Basic

/-!
# Induction along the Whitehead tower

Let `P` be a property of spaces and `Q` a property of groups. Suppose that `P` is invariant under
weak homotopy equivalences, that `πₙ₊₂(X)` has `Q` for every `(n + 1)`-connected space `X` with `P`,
and that then the `(n + 2)`-connected cover of `X` has `P` again. Then all homotopy groups of a
simply connected space with `P` have `Q` (`TopComb.WhiteheadInduction.homotopyGroup`). The
statement is given in a range of degrees.
-/

@[expose] public section

open CategoryTheory TauCeti
open scoped Topology Topology.Homotopy

namespace TopComb

variable (P : TopCat.{0} → Prop) (Q : ∀ (G : Type) [Group G], Prop) (N : ℕ)

/-- The conditions for an induction along the Whitehead tower in degrees at most `N`. -/
structure WhiteheadInduction : Prop where
  /-- `Q` is invariant under isomorphisms. -/
  congr : ∀ {G H : Type} [Group G] [Group H], G ≃* H → Q G → Q H
  /-- `P` passes to a space with a weak homotopy equivalence to a space with `P`. -/
  of_weakEquiv : ∀ {X Z : TopCat.{0}} (f : X ⟶ Z), f.hom.IsWeakHomotopyEquivalence → P Z → P X
  /-- The first possibly nontrivial homotopy group of a space with `P` has `Q`. -/
  first : ∀ (Z : TopCat.{0}) [PathConnectedSpace Z] (z : Z) (n : ℕ), n + 2 ≤ N →
    (∀ k, k ≠ 0 → k < n + 2 → Subsingleton (π_ k Z z)) → P Z → Q (π_ (n + 2) Z z)
  /-- `P` passes to the cover which kills the first possibly nontrivial homotopy group. -/
  cover : ∀ (X : TopCat.{0}) [T2Space X] [PathConnectedSpace X] (x : X) (n : ℕ), n + 2 ≤ N →
    (∀ k, k ≠ 0 → k < n + 2 → Subsingleton (π_ k X x)) → P X → Q (π_ (n + 2) X x) →
      P (nConnectedCover (n + 2) X x)

variable {P Q N}

namespace WhiteheadInduction

variable (h : WhiteheadInduction P Q N)
include h

/-- The induction for an `(n + 1)`-connected space. -/
theorem homotopyGroup_add (d : ℕ) : ∀ (n : ℕ) (Z : TopCat.{0}) [PathConnectedSpace Z] (z : Z),
    (∀ k, k ≠ 0 → k < n + 2 → Subsingleton (π_ k Z z)) → P Z →
      ∀ M, M = n + d → M + 2 ≤ N → Q (π_ (M + 2) Z z) := by
  induction d with
  | zero =>
    intro n Z _ z hZ hP M hM hMN
    rw [hM]
    exact h.first Z z n (by omega) hZ hP
  | succ d ih =>
    intro n Z _ z hZ hP M hM hMN
    rw [hM]
    -- Replace `Z` by its CW approximation `X`, which is Hausdorff.
    let X := cwApproximation Z z
    let f := cwApproximationMap Z z
    let x₀ := cwApproximationBasepoint Z z
    have hf : f.hom.IsWeakHomotopyEquivalence := isWeakHomotopyEquivalence_cwApproximationMap Z z
    let e (k : ℕ) [NeZero k] : π_ k X x₀ ≃* π_ k Z z :=
      MulEquiv.ofBijective
        (HomotopyGroup.mapHom f.hom (cwApproximationMap_cwApproximationBasepoint Z z))
        ((HomotopyGroup.bijective_map_congr rfl rfl _).1 (hf.bijective k x₀))
    have hX : ∀ k, k ≠ 0 → k < n + 2 → Subsingleton (π_ k X x₀) := fun k hk0 hk ↦ by
      have : NeZero k := ⟨hk0⟩
      have := hZ k hk0 hk
      exact (e k).toEquiv.subsingleton
    have hPX : P X := h.of_weakEquiv f hf hP
    have hC : ∀ k, k ≠ 0 → k < n + 1 + 2 → Subsingleton (π_ k (nConnectedCover (n + 2) X x₀)
        (nConnectedCoverBasepoint (n + 2) X x₀)) := fun k _ hk ↦
      subsingleton_homotopyGroup_nConnectedCover_of_pathConnectedSpace (n + 2) X x₀ _ (by omega)
    have hCπ := ih (n + 1) (nConnectedCover (n + 2) X x₀) (nConnectedCoverBasepoint (n + 2) X x₀)
      hC (h.cover X x₀ n (by omega) hX hPX (h.first X x₀ n (by omega) hX hPX)) (n + (d + 1))
        (by omega) (by omega)
    exact h.congr ((nConnectedCoverHomotopyGroupMulEquiv (n + 2) X x₀ (n + (d + 1) + 2)
      (by omega)).trans (e _)) hCπ

/-- **Induction along the Whitehead tower**: the homotopy groups of a simply connected space with
the property `P` have the property `Q`. -/
theorem homotopyGroup (Y : Type) [TopologicalSpace Y] [SimplyConnectedSpace Y] (y : Y)
    (hY : P (TopCat.of Y)) (n : ℕ) (hn : n + 2 ≤ N) : Q (π_ (n + 2) Y y) := by
  refine h.homotopyGroup_add n 0 (TopCat.of Y) y (fun k hk0 hk ↦ ?_) hY n (Nat.zero_add n).symm hn
  obtain rfl : k = 1 := by omega
  exact HomotopyGroup.pi1MulEquivFundamentalGroup.toEquiv.subsingleton

end WhiteheadInduction

end TopComb

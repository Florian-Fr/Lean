module

public import PaperLib.AlgebraicTopology.Duality.HurewiczWhitehead
public import PaperLib.AlgebraicTopology.SimplicialComplex.GroupComplexity
public import TauCeti.AlgebraicTopology.Singular.Contractible

/-!
# Connectivity and integral homology

Bridges between the connectivity predicate `TopologicalSpace.IsConnBelow` (`IsConnBelow m X`: `X`
is nonempty and `π_k(X, x)` is trivial for all `k < m` and all `x`, that is `conn X ≥ m - 1`) and
the vanishing of integral singular homology.

* `TopComb.isConnBelow_succ_iff_isNConnected'`: `IsConnBelow (n + 1) X ↔ IsNConnected n X`.
* `TopComb.IsConnBelow.isZero_reducedHomology`: the reduced homology of an `IsConnBelow (k + 1)`
  space vanishes in degrees `≤ k`.
* `TopComb.isConnBelow_add_two_of_homology` and `TopComb.isConnBelow_add_two_of_reducedHomology`:
  the Hurewicz assembly. A simply connected space whose integral homology vanishes in degrees
  `2, …, n + 1` is `IsConnBelow (n + 2)`.

The spaces live in `Type`, as in the Hurewicz criterion
`TopologicalSpace.isNConnected_iff_forall_isZero_singularHomology_of_simplyConnectedSpace`.
-/

@[expose] public section

noncomputable section

open CategoryTheory TopologicalSpace

namespace TopComb

/-- `IsConnBelow (n + 1)` is `n`-connectedness. -/
theorem isConnBelow_succ_iff_isNConnected' {n : ℕ} {X : Type*} [TopologicalSpace X] :
    IsConnBelow (n + 1) X ↔ IsNConnected n X := by
  rw [isConnBelow_iff, isNConnected_iff]
  exact and_congr Iff.rfl ⟨fun h k hk x ↦ h x k (Nat.lt_succ_of_le hk),
    fun h x k hk ↦ h k (Nat.lt_succ_iff.mp hk) x⟩

/-- The integral homology of an `IsConnBelow (k + 1)` space vanishes in degrees `1, …, k`. -/
theorem IsConnBelow.isZero_homology {X : Type} [TopologicalSpace X] {k j : ℕ}
    (h : IsConnBelow (k + 1) X) (hj₁ : 1 ≤ j) (hj : j ≤ k) :
    Limits.IsZero (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) j).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of X)) :=
  (isConnBelow_succ_iff_isNConnected'.1 h).isZero_singularHomology ℤ hj₁ hj

/-- The reduced integral homology of an `IsConnBelow (k + 1)` space vanishes in degrees `≤ k`. -/
theorem IsConnBelow.isZero_reducedHomology {X : Type} [TopologicalSpace X] {k j : ℕ}
    (h : IsConnBelow (k + 1) X) (hj : j ≤ k) :
    Limits.IsZero ((TauCeti.reducedSingularHomologyFunctor (ModuleCat.of ℤ ℤ) j).obj
      (TopCat.of X)) := by
  cases j with
  | zero =>
    have : PathConnectedSpace X :=
      ((isConnBelow_one_iff X).1 (h.mono (by omega))).2
    exact TauCeti.isZero_reducedSingularHomologyFunctor_zero _ (TopCat.of X)
  | succ r =>
    exact (IsConnBelow.isZero_homology h (by omega) hj).of_iso
      ((TauCeti.reducedSingularHomologySuccIso (ModuleCat.of ℤ ℤ) r).app (TopCat.of X))

/-- **Hurewicz assembly**: a simply connected space whose integral homology vanishes in degrees
`2, …, n + 1` is `IsConnBelow (n + 2)`, that is `(n + 1)`-connected. -/
theorem isConnBelow_add_two_of_homology {X : Type} [TopologicalSpace X] [SimplyConnectedSpace X]
    {n : ℕ} (h : ∀ j, 2 ≤ j → j ≤ n + 1 → Limits.IsZero
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) j).obj
        (ModuleCat.of ℤ ℤ)).obj (TopCat.of X))) :
    IsConnBelow (n + 2) X :=
  isConnBelow_succ_iff_isNConnected'.2
    ((isNConnected_iff_forall_isZero_singularHomology_of_simplyConnectedSpace (by omega)).2 h)

/-- The Hurewicz assembly with reduced homology: a simply connected space whose reduced integral
homology vanishes in degrees `≤ n + 1` is `IsConnBelow (n + 2)`. -/
theorem isConnBelow_add_two_of_reducedHomology {X : Type} [TopologicalSpace X]
    [SimplyConnectedSpace X] {n : ℕ}
    (h : ∀ j ≤ n + 1, Limits.IsZero
      ((TauCeti.reducedSingularHomologyFunctor (ModuleCat.of ℤ ℤ) j).obj (TopCat.of X))) :
    IsConnBelow (n + 2) X :=
  isConnBelow_add_two_of_homology fun j hj₂ hj => by
    obtain ⟨r, rfl⟩ : ∃ r, j = r + 1 := ⟨j - 1, by omega⟩
    exact (h (r + 1) hj).of_iso
      ((TauCeti.reducedSingularHomologySuccIso (ModuleCat.of ℤ ℤ) r).app (TopCat.of X)).symm

/-- The `IsNConnected` form of the Hurewicz assembly. -/
theorem isNConnected_add_one_of_homology {X : Type} [TopologicalSpace X] [SimplyConnectedSpace X]
    {n : ℕ} (h : ∀ j, 2 ≤ j → j ≤ n + 1 → Limits.IsZero
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) j).obj
        (ModuleCat.of ℤ ℤ)).obj (TopCat.of X))) :
    IsNConnected (n + 1) X :=
  isConnBelow_succ_iff_isNConnected'.1 (isConnBelow_add_two_of_homology h)

end TopComb

module

public import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient.Field
public import TauCeti.AlgebraicTopology.Singular.Reduced
import TauCeti.AlgebraicTopology.Singular.BettiNumber

/-!
# Singular acyclicity over a field

The field universal coefficient equivalence transfers cohomology vanishing to homology
vanishing without any finite-dimensionality assumption. For a nonempty space, the reduced
condition in degree zero is equivalent to having one-dimensional ordinary cohomology in that
degree.
-/

public section

noncomputable section

open AlgebraicTopology CategoryTheory CategoryTheory.Limits Module TauCeti

universe u

namespace TopComb.Volovikov

variable (k : Type u) [Field k] (X : TopCat.{u})

/-- Over a field, singular homology vanishes exactly when singular cohomology in the same degree
vanishes. The algebraic dual detects nonzero vectors even in infinite dimension. -/
theorem isZero_singularHomology_iff_subsingleton_singularCohomology (j : ℕ) :
    IsZero (((singularHomologyFunctor (ModuleCat.{u} k) j).obj (ModuleCat.of k k)).obj X) ↔
      Subsingleton (X.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) j) := by
  rw [ModuleCat.isZero_iff_subsingleton]
  exact ((X.singularCohomologyDualEquiv (k := k) j).toEquiv.subsingleton_congr.trans
    (Module.subsingleton_dual_iff k)).symm

/-- Vanishing of singular cohomology over a field implies vanishing of singular homology. -/
theorem isZero_singularHomology_of_subsingleton_singularCohomology (j : ℕ)
    (h : Subsingleton (X.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) j)) :
    IsZero (((singularHomologyFunctor (ModuleCat.{u} k) j).obj (ModuleCat.of k k)).obj X) :=
  (isZero_singularHomology_iff_subsingleton_singularCohomology k X j).mpr h

/-- A space is path-connected exactly when its zeroth singular cohomology over the field has
finite rank one. In particular, the rank one condition guarantees nonemptiness. -/
theorem pathConnectedSpace_iff_finrank_singularCohomology_zero_eq_one :
    PathConnectedSpace X ↔
      finrank k (X.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) 0) = 1 := by
  have hb : finrank k
      (((singularHomologyFunctor (ModuleCat.{u} k) 0).obj (ModuleCat.of k k)).obj X) =
      Nat.card (ZerothHomotopy X) := by
    simpa only [bettiNumber_def, TopCat.of_carrier] using bettiNumber_zero k X
  rw [TopCat.finrank_singularCohomology, hb, Nat.card_eq_one_iff_unique,
    pathConnectedSpace_iff_zerothHomotopy]
  exact and_comm

/-- Rank one in zeroth singular cohomology implies path-connectedness. -/
theorem pathConnectedSpace_of_finrank_singularCohomology_zero_eq_one
    (h : finrank k (X.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) 0) = 1) :
    PathConnectedSpace X :=
  (pathConnectedSpace_iff_finrank_singularCohomology_zero_eq_one k X).mpr h

/-- On a nonempty space, vanishing reduced singular homology in degree zero is equivalent to
path-connectedness. -/
theorem isZero_reducedSingularHomology_zero_iff_pathConnectedSpace [Nonempty X] :
    IsZero ((reducedSingularHomologyFunctor (ModuleCat.of k k) 0).obj X) ↔
      PathConnectedSpace X := by
  refine ⟨pathConnectedSpace_of_isZero_reducedSingularHomologyFunctor_zero, fun h ↦ ?_⟩
  let : PathConnectedSpace X := h
  exact isZero_reducedSingularHomologyFunctor_zero (ModuleCat.of k k) X

/-- On a nonempty space, reduced singular homology vanishes in degree zero exactly when ordinary
singular cohomology over the same field has dimension one in degree zero. -/
theorem isZero_reducedSingularHomology_zero_iff_finrank_singularCohomology_zero_eq_one
    [Nonempty X] :
    IsZero ((reducedSingularHomologyFunctor (ModuleCat.of k k) 0).obj X) ↔
      finrank k (X.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) 0) = 1 :=
  (isZero_reducedSingularHomology_zero_iff_pathConnectedSpace k X).trans
    (pathConnectedSpace_iff_finrank_singularCohomology_zero_eq_one k X)

/-- In positive degrees, reduced singular homology over a field vanishes exactly when ordinary
singular cohomology over that field vanishes. -/
theorem isZero_reducedSingularHomology_succ_iff_subsingleton_singularCohomology (j : ℕ) :
    IsZero ((reducedSingularHomologyFunctor (ModuleCat.of k k) (j + 1)).obj X) ↔
      Subsingleton (X.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) (j + 1)) := by
  rw [← isZero_singularHomology_iff_subsingleton_singularCohomology]
  let e := (reducedSingularHomologySuccIso (ModuleCat.of k k) j).app X
  exact ⟨fun h ↦ h.of_iso e.symm, fun h ↦ h.of_iso e⟩

/-- Reduced acyclicity through degree `n` on a nonempty space is equivalent to the singular
cohomology of a point through degree `n`. -/
theorem isZero_reducedSingularHomology_through_iff (n : ℕ) :
    (Nonempty X ∧ ∀ j ≤ n, IsZero ((reducedSingularHomologyFunctor (ModuleCat.of k k) j).obj X)) ↔
      (finrank k (X.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) 0) = 1 ∧
        ∀ j, 0 < j → j ≤ n →
          Subsingleton (X.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) j)) := by
  constructor
  · rintro ⟨hne, hz⟩
    have := hne
    refine ⟨(isZero_reducedSingularHomology_zero_iff_finrank_singularCohomology_zero_eq_one k X).mp
      (hz 0 (Nat.zero_le n)), ?_⟩
    intro j hj hji
    cases j with
    | zero => exact (Nat.lt_irrefl 0 hj).elim
    | succ j =>
      exact (isZero_reducedSingularHomology_succ_iff_subsingleton_singularCohomology k X j).mp
        (hz (j + 1) hji)
  · rintro ⟨h₀, h⟩
    let : PathConnectedSpace X := pathConnectedSpace_of_finrank_singularCohomology_zero_eq_one k X h₀
    refine ⟨inferInstance, fun j hj ↦ ?_⟩
    cases j with
    | zero => exact isZero_reducedSingularHomologyFunctor_zero (ModuleCat.of k k) X
    | succ j =>
      exact (isZero_reducedSingularHomology_succ_iff_subsingleton_singularCohomology k X j).mpr
        (h (j + 1) (Nat.succ_pos j) hj)

end TopComb.Volovikov

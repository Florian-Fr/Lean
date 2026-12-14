module

public import NerveArcs.MetricModels

/-!
# Homotopy types of the standard models

The classifications in Theorems 3.6 and 8.2 of arXiv:1410.4336 give three possibilities:
a contractible space, an odd-dimensional sphere, or a nonempty finite wedge of
even-dimensional spheres. This module includes the full-simplex regimes and makes
the classification invariant under homotopy equivalence for use in Section 9.
-/

@[expose] public section

noncomputable section

open AbstractSimplicialComplex PreAbstractSimplicialComplex ContinuousMap
open TopComb TopComb.Nerve TopComb.Nerve.Circular

namespace NerveArcs

/-- The three homotopy types in Theorem 9.4 of arXiv:1410.4336. -/
def HasArcHomotopyType (X : Type*) [TopologicalSpace X] : Prop :=
  ContractibleSpace X ∨
  (∃ l : ℕ, Nonempty (X ≃ₕ Examples.Sphere (2 * l + 1))) ∨
  ∃ l m : ℕ, 1 ≤ m ∧ Nonempty (X ≃ₕ TopCat.sphereBouquet m (2 * l))

/-- The classification transports along a homotopy equivalence. -/
theorem HasArcHomotopyType.of_homotopyEquiv {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y]
    (h : HasArcHomotopyType Y) (e : X ≃ₕ Y) : HasArcHomotopyType X := by
  rcases h with h | ⟨l, ⟨f⟩⟩ | ⟨l, m, hm, ⟨f⟩⟩
  · let : ContractibleSpace Y := h
    exact Or.inl e.contractibleSpace
  · exact Or.inr (Or.inl ⟨l, ⟨e.trans f⟩⟩)
  · exact Or.inr (Or.inr ⟨l, m, hm, ⟨e.trans f⟩⟩)

theorem hasArcHomotopyType_iff_of_homotopyEquiv {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₕ Y) :
    HasArcHomotopyType X ↔ HasArcHomotopyType Y :=
  ⟨fun h => h.of_homotopyEquiv e.symm, fun h => h.of_homotopyEquiv e⟩

/-- The contractible regime after Definition 3.2 of arXiv:1410.4336. -/
theorem nerveModel_contractible {n k : ℕ} [NeZero n] (h : n ≤ k + 1) :
    ContractibleSpace (Realization (nerveComplex n k)) := by
  have : ContractibleSpace (Poly (nervePre n k)) := by
    rw [nervePre_eq_simplex h]
    exact contractibleSpace_simplex ⟨0, Finset.mem_univ _⟩
  exact (realizationHomeomorph _).contractibleSpace

/-- The contractible clique regime after Equation (3) of arXiv:1410.4336. -/
theorem cliqueModel_contractible {n k : ℕ} [NeZero n] (h : n / 2 ≤ k) :
    ContractibleSpace (Realization (cliqueComplex n k)) := by
  have : ContractibleSpace (Poly (cliquePre n k)) := by
    rw [cliqueModel_simplex h]
    exact contractibleSpace_simplex ⟨0, Finset.mem_univ _⟩
  exact (realizationHomeomorph _).contractibleSpace

/-- Theorem 3.6 of arXiv:1410.4336 and the simplex regime classify every standard nerve. -/
theorem nerveModel_hasArcHomotopyType (n k : ℕ) [NeZero n] :
    HasArcHomotopyType (Realization (nerveComplex n k)) := by
  by_cases hfull : n ≤ k + 1
  · exact Or.inl (nerveModel_contractible hfull)
  · obtain ⟨l, h | ⟨h₁, h₂⟩⟩ := theorem_3_6_regimes (n := n) (k := k) (by omega)
    · exact Or.inr (Or.inr ⟨l, n - k - 1, by omega, theorem_3_6_even l h⟩)
    · exact Or.inr (Or.inl ⟨l, theorem_3_6_odd l h₁ h₂⟩)

/-- Theorems 8.2 and 8.5 of arXiv:1410.4336 and the simplex regime classify every
standard circular clique complex. -/
theorem cliqueModel_hasArcHomotopyType (n k : ℕ) [NeZero n] :
    HasArcHomotopyType (Realization (cliqueComplex n k)) := by
  by_cases hfull : n / 2 ≤ k
  · exact Or.inl (cliqueModel_contractible hfull)
  · have hkn : k < n := by omega
    obtain ⟨m, rfl⟩ : ∃ m, n = m + k := ⟨n - k, by omega⟩
    have : NeZero m := ⟨by omega⟩
    obtain ⟨e, -⟩ := exists_homotopyEquiv_modMap m k
    exact (nerveModel_hasArcHomotopyType m k).of_homotopyEquiv e

end NerveArcs

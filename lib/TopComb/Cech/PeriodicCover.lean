module

public import TopComb.Cech.PeriodicHomeomorphism

/-! # A uniform open cover for periodic transformations -/

@[expose] public section

open Set MulAction

namespace TopComb.Cech

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ConnectedSpace M] {n : ℕ}
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]

include n in
/-- The same finite open cover of the one-point compactification works for all
nonidentity periodic homeomorphisms, independently of their periods. -/
theorem periodic_finite_cover :
    ∃ (ι : Type) (_ : Finite ι) (U : ι → Set (OnePoint M)), (∀ i, IsOpen (U i)) ∧
      (⋃ i, U i) = univ ∧ ∀ f : M ≃ₜ M, f ≠ 1 → (∃ k : ℕ, 0 < k ∧ f ^ k = 1) →
        ∃ x : M, ∀ i, ∃ j : ℕ, ((f ^ j) x : OnePoint M) ∉ U i := by
  obtain ⟨ι, hι, U, ho, hu, h⟩ :=
    exists_finite_covering_not_forall_orbit_subset (M := M) (n := n)
  refine ⟨ι, hι, U, ho, hu, fun f hne hper => ?_⟩
  obtain ⟨G, _, _, _, _, _, _, _, _, _, horb⟩ := periodicAction f hne hper
  by_contra! hs
  apply h G (TopologicalGroup.isFiniteDimRealLieGroup_of_discreteTopology G)
  intro x
  obtain ⟨i, hi⟩ := hs x
  refine ⟨i, ?_⟩
  rw [horb]
  rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
  exact hi j

include n in
/-- Pulling the cover back gives the same assertion on the manifold itself. -/
theorem periodic_finite_cover_manifold :
    ∃ (ι : Type) (_ : Finite ι) (U : ι → Set M), (∀ i, IsOpen (U i)) ∧
      (⋃ i, U i) = univ ∧ ∀ f : M ≃ₜ M, f ≠ 1 → (∃ k : ℕ, 0 < k ∧ f ^ k = 1) →
        ∃ x : M, ∀ i, ∃ j : ℕ, (f ^ j) x ∉ U i := by
  obtain ⟨ι, hι, U, ho, hu, h⟩ := periodic_finite_cover (M := M) (n := n)
  exact ⟨ι, hι, fun i => ((↑) : M → OnePoint M) ⁻¹' U i,
    fun i => (ho i).preimage OnePoint.continuous_coe,
    by rw [← preimage_iUnion, hu, preimage_univ], h⟩

end TopComb.Cech

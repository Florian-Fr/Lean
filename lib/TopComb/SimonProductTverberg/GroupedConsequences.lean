module

public import TopComb.SimonProductTverberg.Blocks
public import TopComb.SimonProductTverberg.Auxiliary
public import TopComb.SimonProductTverberg.Polytopes

@[expose] public section

/-!
# Consequences for arbitrary binary blocks
Simon, arXiv:2608.02979v2, Section 1.2 and Corollary 1.6.
-/

noncomputable section

open Set Finset TopComb.FadellHusseini

namespace TopComb.SimonProductTverberg

variable {k ell d : ℕ} {r n : Fin k → ℕ} {m : Fin ell → ℕ}

/-- The complete binary grouped criterion gives a tensor-hull partition in every factor. -/
theorem grouped_tensor_partition
    (e : (Σ j : Fin k, Fin (r j)) ≃ Fin ell) (hm : BinaryCriterion m d)
    (hn : ∀ j, n j + 1 = (∑ t : Fin (r j), m (e ⟨j,t⟩)) + 2 ^ r j)
    (a : (∀ i, Fin (n i + 1)) → Fin d → ℝ) :
    ∃ σ : ∀ j, E2 (r j) → Finset (Fin (n j + 1)),
      (∀ j b, (σ j b).Nonempty) ∧
      (∀ j b c, b ≠ c → Disjoint (σ j b) (σ j c)) ∧
      (∀ j v, ∃ b, v ∈ σ j b) ∧
      ∃ y, ∀ b : (∀ j, E2 (r j)), y ∈ tensorHull a (fun j => σ j (b j)) :=
  (admissible_grouped_binary e hm hn).tensor_partition_general a

/-- The complete binary grouped criterion gives a rectangular family of individual faces
of arbitrary polytopes of sufficient dimension. -/
theorem grouped_polytope_family
    (e : (Σ j : Fin k, Fin (r j)) ≃ Fin ell) (hm : BinaryCriterion m d)
    (hn : ∀ j, n j + 1 = (∑ t : Fin (r j), m (e ⟨j,t⟩)) + 2 ^ r j)
    {E : Fin k → Type} [∀ j, NormedAddCommGroup (E j)] [∀ j, NormedSpace ℝ (E j)]
    [∀ j, FiniteDimensional ℝ (E j)] {P : ∀ j, Set (E j)}
    (hP : ∀ j, Convex.IsPolytope (P j)) (hne : ∀ j, (P j).Nonempty)
    (hdim : ∀ j, n j ≤ Convex.affineDim (P j))
    {f : (∀ j, E j) → Fin d → ℝ} (hf : ContinuousOn f {x | ∀ j, x j ∈ P j}) :
    ∃ F : ∀ j, E2 (r j) → Set (E j),
      (∀ j a, Convex.IsFace (P j) (F j a)) ∧
      (∀ j a b, a ≠ b → Disjoint (F j a) (F j b)) ∧
      ∃ y, ∀ a : (∀ j, E2 (r j)), y ∈ f '' {x | ∀ j, x j ∈ F j (a j)} :=
  exists_polytope_family (exists_points_grouped_binary e hm hn) hP hne hdim hf

end TopComb.SimonProductTverberg

module

public import TopComb.SimonProductTverberg.OddDimensions
public import TopComb.SimonProductTverberg.GroupedConsequences

@[expose] public section

/-! # Tensor-hull partitions and polytopal faces for odd-prime blocks
Simon, arXiv:2608.02979v2, Section 1.2 and Corollary 1.6.
-/

noncomputable section

open Set Finset MvPolynomial

namespace TopComb.SimonProductTverberg

variable {p k ell d : ℕ} [Fact p.Prime] {r n : Fin k → ℕ} {m : Fin ell → ℕ}

/-- The odd-prime polynomial criterion gives a consistent rectangular point grid. -/
theorem exists_points_grouped_odd (hp : p ≠ 2)
    (e : (Σ j : Fin k, Fin (r j)) ≃ Fin ell)
    (hm : (oddEulerPolynomial p ell ^ d).coeff (Finsupp.equivFunOnFinite.symm m) ≠ 0)
    (hn : ∀ j, n j + 1 = (∑ t : Fin (r j), 2*m (e ⟨j,t⟩)) + p ^ r j)
    (f : Ambient n → Fin d → ℝ) (hf : ContinuousOn f (simplexProduct n)) :
    HasPoints (A := fun j => PrimeGroup p (r j)) f :=
  exists_points_grouped_prime_of_zeros e (primeGridZeros_of_odd_coeff hp hm) hn f hf

/-- The complete odd-prime coefficient criterion in the rectangular face formulation. -/
theorem admissible_grouped_odd (hp : p ≠ 2)
    (e : (Σ j : Fin k, Fin (r j)) ≃ Fin ell)
    (hm : (oddEulerPolynomial p ell ^ d).coeff (Finsupp.equivFunOnFinite.symm m) ≠ 0)
    (hn : ∀ j, n j + 1 = (∑ t : Fin (r j), 2*m (e ⟨j,t⟩)) + p ^ r j) :
    Admissible (fun j => PrimeGroup p (r j)) d n :=
  admissible_grouped_prime_of_zeros e (primeGridZeros_of_odd_coeff hp hm) hn

/-- Corollary 1.6 for any odd-prime tuple certified by the coefficient criterion. -/
theorem grouped_odd_tensor_partition (hp : p ≠ 2)
    (e : (Σ j : Fin k, Fin (r j)) ≃ Fin ell)
    (hm : (oddEulerPolynomial p ell ^ d).coeff (Finsupp.equivFunOnFinite.symm m) ≠ 0)
    (hn : ∀ j, n j + 1 = (∑ t : Fin (r j), 2*m (e ⟨j,t⟩)) + p ^ r j)
    (a : (∀ i, Fin (n i + 1)) → Fin d → ℝ) :
    ∃ σ : ∀ j, PrimeGroup p (r j) → Finset (Fin (n j + 1)),
      (∀ j b, (σ j b).Nonempty) ∧
      (∀ j b c, b ≠ c → Disjoint (σ j b) (σ j c)) ∧
      (∀ j v, ∃ b, v ∈ σ j b) ∧
      ∃ y, ∀ b : (∀ j, PrimeGroup p (r j)), y ∈ tensorHull a (fun j => σ j (b j)) :=
  (admissible_grouped_odd hp e hm hn).tensor_partition_general a

/-- Transfer of the odd-prime criterion to individual faces of arbitrary polytope factors. -/
theorem grouped_odd_polytope_family (hp : p ≠ 2)
    (e : (Σ j : Fin k, Fin (r j)) ≃ Fin ell)
    (hm : (oddEulerPolynomial p ell ^ d).coeff (Finsupp.equivFunOnFinite.symm m) ≠ 0)
    (hn : ∀ j, n j + 1 = (∑ t : Fin (r j), 2*m (e ⟨j,t⟩)) + p ^ r j)
    {E : Fin k → Type} [∀ j, NormedAddCommGroup (E j)] [∀ j, NormedSpace ℝ (E j)]
    [∀ j, FiniteDimensional ℝ (E j)] {P : ∀ j, Set (E j)}
    (hP : ∀ j, Convex.IsPolytope (P j)) (hne : ∀ j, (P j).Nonempty)
    (hdim : ∀ j, n j ≤ Convex.affineDim (P j))
    {f : (∀ j, E j) → Fin d → ℝ} (hf : ContinuousOn f {x | ∀ j, x j ∈ P j}) :
    ∃ F : ∀ j, PrimeGroup p (r j) → Set (E j),
      (∀ j a, Convex.IsFace (P j) (F j a)) ∧
      (∀ j a b, a ≠ b → Disjoint (F j a) (F j b)) ∧
      ∃ y, ∀ a : (∀ j, PrimeGroup p (r j)), y ∈ f '' {x | ∀ j, x j ∈ F j (a j)} :=
  exists_polytope_family (exists_points_grouped_odd hp e hm hn) hP hne hdim hf

end TopComb.SimonProductTverberg

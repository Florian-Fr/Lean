module

public import TopComb.SimonProductTverberg.OddConstraints

@[expose] public section

/-! # The odd-prime skeleton-constrained theorem in printed dimensions -/

noncomputable section

open Set MvPolynomial

namespace TopComb.SimonProductTverberg

variable {p k d : ℕ} [Fact p.Prime] {m n : Fin k → ℕ}

/-- Theorem 1.9 for odd primes, in its printed dimensions. Each original
dimension n_i = 2m_i+p−1 is enlarged by p−1, and the dimension of each face is
at most floor(n_i/p). -/
theorem exists_small_points_odd_printed (hp : p ≠ 2)
    (hc : (oddEulerPolynomial p k ^ d).coeff (Finsupp.equivFunOnFinite.symm m) ≠ 0)
    (hn : ∀ i, n i + 1 = 2*m i + p)
    (f : Ambient (fun i => n i + p - 1) → Fin d → ℝ)
    (hf : ContinuousOn f (simplexProduct (fun i => n i + p - 1))) :
    HasSmallPoints (A := fun _ => PrimeCyclic p) (fun i => n i/p) f := by
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).pos
  have hh : 2*((p-1)/2) = p-1 := by
    obtain ⟨s, hs⟩ := (Fact.out : p.Prime).odd_of_ne_two hp
    omega
  have hn' : ∀ i, (n i + p - 1) + 1 = 2*(m i+(p-1)/2)+p := by
    intro i
    have := hn i
    omega
  have he : (fun i => 2*(m i+(p-1)/2)/p) = (fun i => n i/p) := by
    funext i
    congr 1
    have := hn i
    omega
  rw [← he]
  exact exists_small_points_odd hp hc hn' f hf

/-- The rectangular face formulation of the odd-prime part of Theorem 1.9. -/
theorem small_family_odd (hp : p ≠ 2)
    (hc : (oddEulerPolynomial p k ^ d).coeff (Finsupp.equivFunOnFinite.symm m) ≠ 0)
    (hn : ∀ i, n i + 1 = 2*m i + p)
    (f : Ambient (fun i => n i + p - 1) → Fin d → ℝ)
    (hf : ContinuousOn f (simplexProduct (fun i => n i + p - 1))) :
    HasSmallFamily (A := fun _ => PrimeCyclic p) (fun i => n i/p) f :=
  (exists_small_points_odd_printed hp hc hn f hf).hasSmallFamily

/-- The odd-prime part of Theorem 1.9 for arbitrary polytopes of the indicated
dimensions, with a dimension bound on every individual face. -/
theorem small_polytope_family_odd (hp : p ≠ 2)
    (hc : (oddEulerPolynomial p k ^ d).coeff (Finsupp.equivFunOnFinite.symm m) ≠ 0)
    (hn : ∀ i, n i + 1 = 2*m i + p)
    {E : Fin k → Type} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    [∀ i, FiniteDimensional ℝ (E i)] {P : ∀ i, Set (E i)}
    (hP : ∀ i, Convex.IsPolytope (P i)) (hne : ∀ i, (P i).Nonempty)
    (hdim : ∀ i, Convex.affineDim (P i) = n i + p - 1)
    {f : (∀ i, E i) → Fin d → ℝ} (hf : ContinuousOn f {x | ∀ i, x i ∈ P i}) :
    ∃ F : ∀ i, PrimeCyclic p → Set (E i),
      (∀ i a, Convex.IsFace (P i) (F i a) ∧ Convex.affineDim (F i a) ≤ n i/p) ∧
      (∀ i a b, a ≠ b → Disjoint (F i a) (F i b)) ∧
      ∃ y, ∀ a : Fin k → PrimeCyclic p, y ∈ f '' {x | ∀ i, x i ∈ F i (a i)} :=
  exists_small_polytope_family (exists_small_points_odd_printed hp hc hn) hP hne hdim hf

end TopComb.SimonProductTverberg

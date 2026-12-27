module

public import TopComb.Piercing.RationalDuality

/-!
# Chapter 10: Duality of linear programming

J. Matoušek, *Lectures on Discrete Geometry*, Section 10.1, p. 233.
-/

public section

open Finset Matrix TopComb TopComb.Piercing

namespace LecturesOnDiscreteGeometry

/-- **Proposition 10.1.2** (p. 233), duality of linear programming. Let `A` be an `m × n` matrix,
`b` and `c` vectors, `P = {x | x ≥ 0, A x ≥ b}` and `D = {y | y ≥ 0, y A ≤ c}`. If `P` and `D` are
not empty, then the minimum of `c x` over `P` and the maximum of `y b` over `D` are attained, and
they are equal. This holds over every linearly ordered field `K`, in particular for the real and for
the rational numbers. -/
theorem proposition_10_1_2 {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) K) (b : Fin m → K) (c : Fin n → K)
    (hP : {x : Fin n → K | 0 ≤ x ∧ b ≤ A *ᵥ x}.Nonempty)
    (hD : {y : Fin m → K | 0 ≤ y ∧ y ᵥ* A ≤ c}.Nonempty) :
    ∃ v, IsLeast ((fun x => c ⬝ᵥ x) '' {x | 0 ≤ x ∧ b ≤ A *ᵥ x}) v ∧
      IsGreatest ((fun y => y ⬝ᵥ b) '' {y | 0 ≤ y ∧ y ᵥ* A ≤ c}) v :=
  LinearProgram.exists_isLeast_isGreatest hP hD

/-- **Theorem 10.1.1** (p. 233), the rational solutions. For finitely many nonempty sets `U i` the
number `ν* = τ*` is rational, and there are an optimal fractional transversal `w` and an optimal
fractional packing `y` with rational weights. The ground set may be infinite; `w` gives weights to
finitely many points. -/
theorem theorem_10_1_1_rational {ι X : Type*} [Fintype ι] {U : ι → Set X}
    (hU : ∀ i, (U i).Nonempty) :
    ∃ v : ℚ, fractionalMatchingNumber U = v ∧ fractionalTransversalNumber U = v ∧
      (∃ w : X →₀ ℚ, IsFractionalTransversal U (w.mapRange (Rat.cast : ℚ → ℝ) Rat.cast_zero) ∧
        ∑ x ∈ w.support, w x = v) ∧
      ∃ y : ι → ℚ, IsFractionalMatching U (fun i => (y i : ℝ)) ∧ ∑ i, y i = v := by
  obtain ⟨v, h1, h2, h3, h4⟩ := exists_rat_optimal hU
  exact ⟨v, h2, h1, h3, h4⟩

end LecturesOnDiscreteGeometry

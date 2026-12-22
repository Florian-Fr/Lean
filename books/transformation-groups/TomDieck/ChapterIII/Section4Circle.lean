module

public import TopComb.Cohomology.CircleBorelInvariants

/-!
# Chapter III, Section 4. The circle dimension bound

T. tom Dieck, *Transformation Groups*, p. 201. We use ordinary singular
cohomology of the Borel space formed with the countable Milnor join.
For single spaces the dimension estimate follows from the Thom exact
sequence of the associated complex line bundle.
-/

@[expose] public section

noncomputable section

namespace TomDieck

open TopComb.CircleBorel Module
open scoped DirectSum

variable {X k : Type} [TopologicalSpace X] [MulAction Circle X] [ContinuousSMul Circle X] [Field k]

/-- **Display (4.18)** for single spaces. The two upper bounds agree
because the circle acts trivially on ordinary cohomology. -/
theorem display_III_4_18 (hX : ∀ i, FiniteDimensional k (H k X i)) (n : ℕ) :
    finrank k (H k (Base X) n) ≤
      finrank k (⨁ i : Degrees n, ↥(invariants k X i.val)) ∧
    finrank k (⨁ i : Degrees n, ↥(invariants k X i.val)) =
      finrank k (⨁ i : Degrees n, ↥(H k X i.val)) :=
  dimension_sums hX n

/-- **Display (4.18)** as a sum of Betti numbers. Degreewise finiteness
on X suffices for the same finiteness on its Borel construction. -/
theorem display_III_4_18_sum (hX : ∀ i, FiniteDimensional k (H k X i)) (n : ℕ) :
    FiniteDimensional k (H k (Base X) n) ∧
    finrank k (H k (Base X) n) ≤
      ∑ i ∈ Finset.range (n + 1) with i % 2 = n % 2, finrank k (H k X i) :=
  dimension_borel hX n

end TomDieck

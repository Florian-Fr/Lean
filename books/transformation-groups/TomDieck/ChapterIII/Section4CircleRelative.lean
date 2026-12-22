module

public import TopComb.Cohomology.CircleRelativeFixed

/-!
# Chapter III, Section 4. The circle bound for pairs

T. tom Dieck, *Transformation Groups*, p. 201. For a circle space X and
any invariant subspace A, we form the pair of Borel constructions using
Milnor's countable join. The proof compares the long exact sequences of
the Thom pairs over these two bases. We use singular cohomology over
any field and require only degreewise finiteness for the ordinary
relative cohomology of (X,A). For a pair with trivial action, the
projection splits both Thom sequences compatibly. This proves the
equality for fixed pairs.
-/

@[expose] public section

noncomputable section

namespace TomDieck

open TopComb.CircleRelative Module
open TopComb.CircleBorel (Degrees)
open scoped DirectSum

variable {X k : Type} [TopologicalSpace X] [MulAction Circle X] [ContinuousSMul Circle X]
  [Field k] (A : SubMulAction Circle X)

/-- **Display (4.18)** for a pair. The two upper bounds agree by
homotopy invariance for the action on relative cohomology. -/
theorem display_III_4_18_pair (h : ∀ i, FiniteDimensional k (Coh k (underlying A) i)) (n : ℕ) :
    finrank k (Coh k (borel A) n) ≤
      finrank k (⨁ i : Degrees n, ↥(invariants k A i.val)) ∧
    finrank k (⨁ i : Degrees n, ↥(invariants k A i.val)) =
      finrank k (⨁ i : Degrees n, ↥(Coh k (underlying A) i.val)) :=
  dimension_sums A h n

/-- **Display (4.18)** including the resulting finiteness in every
degree of relative Borel cohomology. -/
theorem display_III_4_18_pair_sum (h : ∀ i, FiniteDimensional k (Coh k (underlying A) i)) (n : ℕ) :
    FiniteDimensional k (Coh k (borel A) n) ∧
      finrank k (Coh k (borel A) n) ≤
        ∑ i ∈ Finset.range (n+1) with i % 2 = n % 2, finrank k (Coh k (underlying A) i) :=
  dimension_borel_pair A h n

/-- **Display (4.19)** for a circle acting trivially on a pair. -/
theorem display_III_4_19_circle_trivial (hX : ∀ (g : Circle) (x : X), g • x = x)
    (h : ∀ i, FiniteDimensional k (Coh k (underlying A) i)) (n : ℕ) :
    finrank k (Coh k (borel A) n) =
      finrank k (⨁ i : Degrees n, ↥(Coh k (underlying A) i.val)) :=
  finrank_trivial A hX h n

/-- **Display (4.19)** for the pair of fixed spaces of a circle action. -/
theorem display_III_4_19_circle_pair
    (h : ∀ i, FiniteDimensional k (Coh k (underlying (fixed A)) i)) (n : ℕ) :
    finrank k (Coh k (borel (fixed A)) n) =
      finrank k (⨁ i : Degrees n, ↥(Coh k (underlying (fixed A)) i.val)) :=
  finrank_fixed A h n

end TomDieck

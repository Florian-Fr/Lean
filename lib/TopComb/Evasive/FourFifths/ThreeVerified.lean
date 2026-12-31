module

public import TopComb.Evasive.FourFifths.ThreeFraction
public import TopComb.Evasive.FourFifths.FiniteVerified

@[expose] public section

noncomputable section
open Set TopComb TopComb.Evasive.FiveBlocks
namespace TopComb.Evasive.FourFifths.Three

/-- The checked finite marked-graph certificate discharges the sole combinatorial input. -/
theorem finite_marked_obstruction : ∀ v:Value,¬MarkedAxioms v :=
  TopComb.Evasive.FiveBlocks.marked_no_solution

/-- Manuscript Theorem 2, with no hypothesis other than the finite prime-power decomposition. -/
theorem arithmetic_three_prime_powers
    {V:Type} [Fintype V] (f:GraphProperty V) {n a s c η k:ℕ}
    (hn:Fintype.card V=n) (hf:DecidesWithin f k)
    (ha:PrimePower a) (hs:PrimePower s) (hc:PrimePower c)
    (hN:n+η=a+s+c) (hη:η≤1) (ha5:5*a≤n) (ha6:n≤6*a) (hs5:5*s≤n) (hs6:n≤6*s) :
    min (10*a^2) (min (10*s^2) (W n c))≤k :=
  arithmetic_three_prime_powers_of_marked_obstruction finite_marked_obstruction f hn hf ha hs hc hN hη ha5 ha6 hs5 hs6

/-- The same theorem for a raw increasing or decreasing nonconstant permutation-invariant graph property. -/
theorem arithmetic_monotone
    {V:Type} [Fintype V] (g:Set (PotentialEdge V)→Bool)
    (hm:Monotone g ∨ Antitone g)
    (hi:∀ (e:Equiv.Perm V) (S:Set (PotentialEdge V)),g ((potentialEdgeEquiv e) '' S)=g S)
    (hnon:∃ S R,g S≠g R)
    (T:DecisionTree (PotentialEdge V) Bool) {n a s c η k:ℕ} (hk:T.depth≤k)
    (hT:∀ S,T.run S=g S)
    (hn:Fintype.card V=n)
    (ha:PrimePower a) (hs:PrimePower s) (hc:PrimePower c)
    (hN:n+η=a+s+c) (hη:η≤1) (ha5:5*a≤n) (ha6:n≤6*a) (hs5:5*s≤n) (hs6:n≤6*s) :
    min (10*a^2) (min (10*s^2) (W n c))≤k :=
  arithmetic_monotone_of_marked_obstruction finite_marked_obstruction g hm hi hnon T hk hT hn ha hs hc hN hη ha5 ha6 hs5 hs6

theorem prime_finite_bound : PrimeFiniteBound :=
  prime_finite_bound_of_marked_obstruction finite_marked_obstruction

/-- Generic conditional transfer: the only additional hypothesis is the quantified prime-window theorem. -/
theorem primeWindow_lower_bound {H:ℕ→ℕ} {α L:ℝ} (window:PrimeWindow H)
    (hα:0≤α) (hα':α<1) (hL:0≤L)
    (hH:∀ᶠ n in Filter.atTop, (H n:ℝ)≤L*(n:ℝ)^α) :
    ∀ᶠ n in Filter.atTop,∀ (V:Type) [Fintype V] (f:GraphProperty V) (k:ℕ),
      Fintype.card V=n → DecidesWithin f k →
      (2/5:ℝ)*(n:ℝ)^2-(4*L+1)*(n:ℝ)^(1+α)≤k :=
  primeWindow_lower_bound_of_marked_obstruction finite_marked_obstruction window hα hα' hL hH

theorem shortInterval_lower_bound {α:ℝ} (hα:0≤α) (hα':α<1)
    (hprime:SymmetricShortIntervals (ceilWindow α)) :
    ∀ᶠ n in Filter.atTop,∀ (V:Type) [Fintype V] (f:GraphProperty V) (k:ℕ),
      Fintype.card V=n → DecidesWithin f k →
      (2/5:ℝ)*(n:ℝ)^2-21*(n:ℝ)^(1+α)≤k :=
  shortInterval_lower_bound_of_marked_obstruction finite_marked_obstruction hα hα' hprime

/-- Manuscript Theorem 1, conditional only on the explicit cited analytic input, not on graph conjectures. -/
theorem mms_monotone (prime_input:MMSPrimeInput) {ε:ℝ} (hε:0<ε) :
    ∃ C:ℝ,0≤C ∧ ∀ (n:ℕ) (V:Type) [Fintype V] (g:Set (PotentialEdge V)→Bool),
      (Monotone g ∨ Antitone g) →
      (∀ (e:Equiv.Perm V) (S:Set (PotentialEdge V)),g ((potentialEdgeEquiv e) '' S)=g S) →
      (∃ S R,g S≠g R) →
      ∀ (T:DecisionTree (PotentialEdge V) Bool) (k:ℕ),T.depth≤k →
        (∀ S,T.run S=g S) → Fintype.card V=n →
        (2/5:ℝ)*(n:ℝ)^2-C*(n:ℝ)^((31/20:ℝ)+ε)≤k :=
  mms_monotone_of_marked_obstruction finite_marked_obstruction prime_input hε

/-- Headline asymptotic fraction of all unordered pairs queried, conditional only on MMSPrimeInput. -/
theorem mms_fraction_monotone (prime_input:MMSPrimeInput) :
    ∀ δ:ℝ,0<δ →
      ∀ᶠ n in Filter.atTop,∀ (V:Type) [Fintype V] (g:Set (PotentialEdge V)→Bool),
        (Monotone g ∨ Antitone g) →
        (∀ (e:Equiv.Perm V) (S:Set (PotentialEdge V)),g ((potentialEdgeEquiv e) '' S)=g S) →
        (∃ S R,g S≠g R) →
        ∀ (T:DecisionTree (PotentialEdge V) Bool) (k:ℕ),T.depth≤k →
          (∀ S,T.run S=g S) → Fintype.card V=n → ((4/5:ℝ)-δ)*(n.choose 2:ℝ)≤k :=
  mms_fraction_monotone_of_marked_obstruction finite_marked_obstruction prime_input

end TopComb.Evasive.FourFifths.Three
/-- info: 'TopComb.Evasive.FourFifths.Three.finite_marked_obstruction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.Three.finite_marked_obstruction
/-- info: 'TopComb.Evasive.FourFifths.Three.arithmetic_three_prime_powers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.Three.arithmetic_three_prime_powers
/-- info: 'TopComb.Evasive.FourFifths.Three.arithmetic_monotone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.Three.arithmetic_monotone
/-- info: 'TopComb.Evasive.FourFifths.Three.prime_finite_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.Three.prime_finite_bound
/-- info: 'TopComb.Evasive.FourFifths.Three.primeWindow_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.Three.primeWindow_lower_bound
/-- info: 'TopComb.Evasive.FourFifths.Three.shortInterval_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.Three.shortInterval_lower_bound
/-- info: 'TopComb.Evasive.FourFifths.Three.mms_monotone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.Three.mms_monotone
/-- info: 'TopComb.Evasive.FourFifths.Three.mms_fraction_monotone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.Three.mms_fraction_monotone

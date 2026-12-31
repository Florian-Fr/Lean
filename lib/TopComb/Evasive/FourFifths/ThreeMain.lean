module

public import TopComb.Evasive.FourFifths.ThreeAsymptotic
public import TopComb.Evasive.FourFifths.CutFive

@[expose] public section

noncomputable section
open Set TopComb TopComb.Evasive.FiveBlocks
namespace TopComb.Evasive.FourFifths.Three

/-- The finite graph theorem requires just the explicitly stated marked-graph obstruction. -/
theorem actual_cut_of_marked_obstruction (obstruction : ∀ v:Value,¬MarkedAxioms v) :
    CutFiveInput := by
  intro V _ f d q hf hq hn hn' hd T hT
  exact Blocks.cut_five_of_marked_obstruction obstruction f hf hq hn hn' hd T hT

theorem arithmetic_three_prime_powers_of_marked_obstruction
    (obstruction : ∀ v:Value,¬MarkedAxioms v)
    {V:Type} [Fintype V] (f:GraphProperty V) {n a s c η k:ℕ}
    (hn:Fintype.card V=n) (hf:DecidesWithin f k)
    (ha:PrimePower a) (hs:PrimePower s) (hc:PrimePower c)
    (hN:n+η=a+s+c) (hη:η≤1) (ha5:5*a≤n) (ha6:n≤6*a) (hs5:5*s≤n) (hs6:n≤6*s) :
    min (10*a^2) (min (10*s^2) (W n c))≤k :=
  arithmetic_three_prime_powers_of_five Blocks.equal_five_cards
    (actual_cut_of_marked_obstruction obstruction) f hn hf ha hs hc hN hη ha5 ha6 hs5 hs6

theorem prime_finite_bound_of_marked_obstruction (obstruction : ∀ v:Value,¬MarkedAxioms v) :
    PrimeFiniteBound :=
  prime_finite_bound_of_five Blocks.equal_five_cards (actual_cut_of_marked_obstruction obstruction)

theorem primeWindow_lower_bound_of_marked_obstruction (obstruction : ∀ v:Value,¬MarkedAxioms v)
    {H:ℕ→ℕ} {α L:ℝ} (window:PrimeWindow H) (hα:0≤α) (hα':α<1) (hL:0≤L)
    (hH:∀ᶠ n in Filter.atTop, (H n:ℝ)≤L*(n:ℝ)^α) :
    ∀ᶠ n in Filter.atTop,∀ (V:Type) [Fintype V] (f:GraphProperty V) (k:ℕ),
      Fintype.card V=n → DecidesWithin f k →
      (2/5:ℝ)*(n:ℝ)^2-(4*L+1)*(n:ℝ)^(1+α)≤k :=
  primeWindow_asymptotic (prime_finite_bound_of_marked_obstruction obstruction) window hα hα' hL hH

theorem shortInterval_lower_bound_of_marked_obstruction (obstruction : ∀ v:Value,¬MarkedAxioms v)
    {α:ℝ} (hα:0≤α) (hα':α<1) (hprime:SymmetricShortIntervals (ceilWindow α)) :
    ∀ᶠ n in Filter.atTop,∀ (V:Type) [Fintype V] (f:GraphProperty V) (k:ℕ),
      Fintype.card V=n → DecidesWithin f k →
      (2/5:ℝ)*(n:ℝ)^2-21*(n:ℝ)^(1+α)≤k :=
  shortInterval_asymptotic (prime_finite_bound_of_marked_obstruction obstruction) hα hα' hprime

theorem mms_lower_bound_of_marked_obstruction (obstruction : ∀ v:Value,¬MarkedAxioms v)
    (prime_input:MMSPrimeInput) {ε:ℝ} (hε:0<ε) :
    ∃ C:ℝ,0≤C ∧ ∀ (n:ℕ) (V:Type) [Fintype V] (f:GraphProperty V) (k:ℕ),
      Fintype.card V=n → DecidesWithin f k →
      (2/5:ℝ)*(n:ℝ)^2-C*(n:ℝ)^((31/20:ℝ)+ε)≤k :=
  mms_main_of_finite (prime_finite_bound_of_marked_obstruction obstruction) prime_input hε

/-- Complementing the output, not input graph, changes a decreasing property into an increasing one. -/
def negateOutputs {ι:Type} : DecisionTree ι Bool → DecisionTree ι Bool
  | .answer b => .answer (!b)
  | .query e no yes => .query e (negateOutputs no) (negateOutputs yes)

theorem negateOutputs_depth {ι:Type} (T:DecisionTree ι Bool) :
    (negateOutputs T).depth=T.depth := by
  induction T with
  | answer b => rfl
  | query e no yes hn hy => simp [negateOutputs,DecisionTree.depth,hn,hy]

theorem negateOutputs_run {ι:Type} (T:DecisionTree ι Bool) (S:Set ι) :
    (negateOutputs T).run S= !(T.run S) := by
  induction T with
  | answer b => rfl
  | query e no yes hn hy =>
    classical
    by_cases h:e∈S <;> simp [negateOutputs,DecisionTree.run,h,hn,hy]

theorem increasing_endpoints {V:Type} {g:Set (PotentialEdge V)→Bool} (hm:Monotone g)
    (hnon:∃ S T,g S≠g T) : g ∅=false ∧ g Set.univ=true := by
  have hne : g ∅≠g Set.univ := by
    intro he
    obtain ⟨S,T,hST⟩:=hnon
    have hR (R:Set (PotentialEdge V)) : g R=g ∅ := by
      apply le_antisymm
      · exact (hm (subset_univ R)).trans_eq he.symm
      · exact hm (empty_subset R)
    exact hST ((hR S).trans (hR T).symm)
  have hle:=hm (empty_subset (Set.univ:Set (PotentialEdge V)))
  cases he:g ∅ <;> cases hu:g Set.univ <;> simp_all
  exact False.elim ((by decide : ¬true≤false) hle)

theorem reduce_monotone {V:Type} (g:Set (PotentialEdge V)→Bool)
    (hm:Monotone g ∨ Antitone g)
    (hi:∀ (e:Equiv.Perm V) (S:Set (PotentialEdge V)),g ((potentialEdgeEquiv e) '' S)=g S)
    (hnon:∃ S T,g S≠g T)
    (T:DecisionTree (PotentialEdge V) Bool) {k:ℕ} (hk:T.depth≤k) (hT:∀ S,T.run S=g S) :
    ∃ f:GraphProperty V,DecidesWithin f k := by
  rcases hm with hm|hm
  · obtain ⟨h0,h1⟩:=increasing_endpoints hm hnon
    let f:GraphProperty V := ⟨g,hm,hi,h0,h1⟩
    exact ⟨f,T,hk,hT⟩
  · let gp := fun S:Set (PotentialEdge V) => !(g S)
    have hgp : Monotone gp := by
      intro S R hSR
      have h:=hm hSR
      dsimp [gp]
      cases hs:g S <;> cases hr:g R <;> simp_all
    have hn : ∃ S R,gp S≠gp R := by
      obtain ⟨S,R,hSR⟩:=hnon
      refine ⟨S,R,?_⟩
      dsimp [gp]
      cases hs:g S <;> cases hr:g R <;> simp_all
    obtain ⟨h0,h1⟩:=increasing_endpoints hgp hn
    let f:GraphProperty V := ⟨gp,hgp,fun e S=>congrArg Bool.not (hi e S),h0,h1⟩
    refine ⟨f,negateOutputs T,by rwa [negateOutputs_depth],?_⟩
    intro S
    rw [negateOutputs_run,hT]

theorem arithmetic_monotone_of_marked_obstruction
    (obstruction : ∀ v:Value,¬MarkedAxioms v)
    {V:Type} [Fintype V] (g:Set (PotentialEdge V)→Bool)
    (hm:Monotone g ∨ Antitone g)
    (hi:∀ (e:Equiv.Perm V) (S:Set (PotentialEdge V)),g ((potentialEdgeEquiv e) '' S)=g S)
    (hnon:∃ S R,g S≠g R)
    (T:DecisionTree (PotentialEdge V) Bool) {n a s c η k:ℕ} (hk:T.depth≤k)
    (hT:∀ S,T.run S=g S)
    (hn:Fintype.card V=n)
    (ha:PrimePower a) (hs:PrimePower s) (hc:PrimePower c)
    (hN:n+η=a+s+c) (hη:η≤1) (ha5:5*a≤n) (ha6:n≤6*a) (hs5:5*s≤n) (hs6:n≤6*s) :
    min (10*a^2) (min (10*s^2) (W n c))≤k := by
  obtain ⟨f,hf⟩:=reduce_monotone g hm hi hnon T hk hT
  exact arithmetic_three_prime_powers_of_marked_obstruction obstruction f hn hf ha hs hc hN hη ha5 ha6 hs5 hs6

theorem mms_monotone_of_marked_obstruction
    (obstruction : ∀ v:Value,¬MarkedAxioms v) (prime_input:MMSPrimeInput) {ε:ℝ} (hε:0<ε) :
    ∃ C:ℝ,0≤C ∧ ∀ (n:ℕ) (V:Type) [Fintype V] (g:Set (PotentialEdge V)→Bool),
      (Monotone g ∨ Antitone g) →
      (∀ (e:Equiv.Perm V) (S:Set (PotentialEdge V)),g ((potentialEdgeEquiv e) '' S)=g S) →
      (∃ S R,g S≠g R) →
      ∀ (T:DecisionTree (PotentialEdge V) Bool) (k:ℕ),T.depth≤k →
        (∀ S,T.run S=g S) → Fintype.card V=n →
        (2/5:ℝ)*(n:ℝ)^2-C*(n:ℝ)^((31/20:ℝ)+ε)≤k := by
  obtain ⟨C,hC,hineq⟩:=mms_lower_bound_of_marked_obstruction obstruction prime_input hε
  refine ⟨C,hC,?_⟩
  intro n V _ g hm hi hnon T k hk hT hn
  obtain ⟨f,hf⟩:=reduce_monotone g hm hi hnon T hk hT
  exact hineq n V f k hn hf

end TopComb.Evasive.FourFifths.Three
/-- info: 'TopComb.Evasive.FourFifths.Three.actual_cut_of_marked_obstruction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.Three.actual_cut_of_marked_obstruction
/-- info: 'TopComb.Evasive.FourFifths.Three.arithmetic_three_prime_powers_of_marked_obstruction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.Three.arithmetic_three_prime_powers_of_marked_obstruction
/-- info: 'TopComb.Evasive.FourFifths.Three.prime_finite_bound_of_marked_obstruction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.Three.prime_finite_bound_of_marked_obstruction
/-- info: 'TopComb.Evasive.FourFifths.Three.primeWindow_lower_bound_of_marked_obstruction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.Three.primeWindow_lower_bound_of_marked_obstruction
/-- info: 'TopComb.Evasive.FourFifths.Three.shortInterval_lower_bound_of_marked_obstruction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.Three.shortInterval_lower_bound_of_marked_obstruction
/-- info: 'TopComb.Evasive.FourFifths.Three.mms_lower_bound_of_marked_obstruction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.Three.mms_lower_bound_of_marked_obstruction
/-- info: 'TopComb.Evasive.FourFifths.Three.negateOutputs_depth' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.Three.negateOutputs_depth
/-- info: 'TopComb.Evasive.FourFifths.Three.negateOutputs_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.Three.negateOutputs_run
/-- info: 'TopComb.Evasive.FourFifths.Three.increasing_endpoints' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.Three.increasing_endpoints
/-- info: 'TopComb.Evasive.FourFifths.Three.reduce_monotone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.Three.reduce_monotone
/-- info: 'TopComb.Evasive.FourFifths.Three.arithmetic_monotone_of_marked_obstruction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.Three.arithmetic_monotone_of_marked_obstruction
/-- info: 'TopComb.Evasive.FourFifths.Three.mms_monotone_of_marked_obstruction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.Three.mms_monotone_of_marked_obstruction

import RandomThresholds

/-! # Audit: sharp thresholds for simple connectivity of random complexes

For each result listed in `README.md`: the statement, restated below and checked against the
declaration by `example`, the output of `#check`, and a guard on the axioms. -/

-- Definitions in the statements
#check @RandomThresholds.flagGraphLaw
#check @RandomThresholds.lmLaw
#check @TopComb.Expansion.linialMeshulam
#check @RandomThresholds.scaledParam
#check @RandomThresholds.flagCritical
#check @RandomThresholds.lmCritical
#check @SimpleGraph.cliqueComplex
#check @TopComb.LinialMeshulam.lmSimplicial
#check @AbstractSimplicialComplex.Realization
#check @AbstractSimplicialComplex.edgePathGroupMulEquivFundamentalGroup
#check @RandomThresholds.triangleRoots
#check @RandomThresholds.triangleEdgePath
#check @RandomThresholds.ActualNullTriangle
#check @RandomThresholds.lmNullRootCount
#check @RandomThresholds.squarePattern
#check @RandomThresholds.allSquareCopies
#check @RandomThresholds.FlagSquareData
#check @RandomThresholds.squareEdgePath
#check @RandomThresholds.ActualNullSquare
#check @RandomThresholds.flagNullRootCount
#check @RandomThresholds.CommonNeighborProperty
#check @RandomThresholds.edgePathClassMono

-- The statements, restated

namespace RandomThresholds
open Filter Topology MeasureTheory ProbabilityTheory
open scoped Classical

-- Theorems 2 and 3: the four threshold assertions.
example :
    (∀ c : ℝ,0<c→c<(4/27:ℝ)^(1/3:ℝ) →
      Tendsto (fun n : ℕ=>(flagGraphLaw n (scaledParam 3 c n)).real
        {G | SimplyConnectedSpace G.cliqueComplex.Realization}) atTop (𝓝 0)) ∧
    (∀ c : ℝ,(4/27:ℝ)^(1/3:ℝ)<c →
      Tendsto (fun n : ℕ=>(flagGraphLaw n (scaledParam 3 c n)).real
        {G | SimplyConnectedSpace G.cliqueComplex.Realization}) atTop (𝓝 1)) ∧
    (∀ c : ℝ,0<c→c<Real.sqrt 27/16 →
      Tendsto (fun n : ℕ=>(lmLaw n (scaledParam 2 c n)).real
        {Y | SimplyConnectedSpace (TopComb.LinialMeshulam.lmSimplicial 2 Y).Realization}) atTop (𝓝 0)) ∧
    (∀ c : ℝ,Real.sqrt 27/16<c →
      Tendsto (fun n : ℕ=>(lmLaw n (scaledParam 2 c n)).real
        {Y | SimplyConnectedSpace (TopComb.LinialMeshulam.lmSimplicial 2 Y).Realization}) atTop (𝓝 1)) :=
  sharp_random_simple_connectivity_thresholds

-- Theorem 3, supercritical assertion.
example : ∀ c : ℝ, flagCritical < c →
    Tendsto (fun n : ℕ => (flagGraphLaw n (scaledParam 3 c n)).real
      {G | SimplyConnectedSpace G.cliqueComplex.Realization}) atTop (𝓝 1) :=
  flag_sharp_upper

-- Theorem 2, supercritical assertion.
example : ∀ c : ℝ, lmCritical < c →
    Tendsto (fun n : ℕ => (lmLaw n (scaledParam 2 c n)).real
      {Y | SimplyConnectedSpace (TopComb.LinialMeshulam.lmSimplicial 2 Y).Realization}) atTop (𝓝 1) :=
  LMUpperExact.lm_sharp_upper

-- Theorem 3, subcritical assertion: a nontrivial fundamental group at some base point.
example : ∀ c : ℝ, 0 < c → c < flagCritical →
    Tendsto (fun n : ℕ => (flagGraphLaw n (scaledParam 3 c n)).real
      {G | ∃ x : G.cliqueComplex.Realization,
        Nontrivial (FundamentalGroup G.cliqueComplex.Realization x)}) atTop (𝓝 1) :=
  flag_sharp_lower

-- Theorem 2, subcritical assertion: a nontrivial fundamental group at some base point.
example : ∀ c : ℝ, 0 < c → c < lmCritical →
    Tendsto (fun n : ℕ => (lmLaw n (scaledParam 2 c n)).real
      {Y | ∃ x : (TopComb.LinialMeshulam.lmSimplicial 2 Y).Realization,
        Nontrivial (FundamentalGroup (TopComb.LinialMeshulam.lmSimplicial 2 Y).Realization x)})
      atTop (𝓝 1) :=
  lm_sharp_lower

-- Theorem 2, last assertion: all but `o(n³)` boundaries of absent triangles are not null.
example {c η : ℝ} (hc : 0<c) (hcrit : c<lmCritical) (hη : 0<η) :
    Tendsto (fun n => (lmLaw n (scaledParam 2 c n)).real
      {Y | η*(n:ℝ)^3 ≤ (lmNullRootCount Y:ℝ)}) atTop (𝓝 0) :=
  lm_all_but_negligible_triangles_nonnull hc hcrit hη

-- Theorem 3, last assertion: all but `o(n⁴p⁴)` chordless squares are not null.
example {c η : ℝ} (hc : 0<c) (hcrit : c<flagCritical) (hη : 0<η) :
    Tendsto (fun n => (flagGraphLaw n (scaledParam 3 c n)).real
      {G | η*((n:ℝ)^4*(scaledParam 3 c n:ℝ)^4) ≤ (flagNullRootCount G:ℝ)}) atTop (𝓝 0) :=
  flag_all_but_negligible_squares_nonnull hc hcrit hη

-- The remark after Theorem 3: surjection on edge-path classes.
example {n : ℕ} {G H : SimpleGraph (Fin n)} (h : G≤H) (hg : CommonNeighborProperty G)
    (u v : Fin n) :
    Function.Surjective (edgePathClassMono (SimpleGraph.cliqueComplex_mono h) (u:=u) (v:=v)) :=
  edgePathClassMono_surjective_commonNeighbor h hg u v

-- The remark after Theorem 3: simple connectivity is preserved.
example {n : ℕ} (hn : 0<n) {G H : SimpleGraph (Fin n)} (h : G≤H)
    (hg : SimplyConnectedSpace G.cliqueComplex.Realization ∧ CommonNeighborProperty G) :
    SimplyConnectedSpace H.cliqueComplex.Realization ∧ CommonNeighborProperty H :=
  simplyConnected_commonNeighbor_mono hn h hg

-- The remark after Theorem 3: common neighbors with high probability.
example {c : ℝ} (hc : 0<c) (hc1 : c≤1) :
    Tendsto (fun n => (flagGraphLaw n (scaledParam 3 c n)).real
      {G | ¬CommonNeighborProperty G}) atTop (𝓝 0) :=
  commonNeighbor_whp hc hc1

-- The extension of the supercritical assertion of Theorem 3 to all larger constants.
example {c C : ℝ} (hc : 0<c) (hc1 : c≤1) (hcc : c≤C)
    (hSC : Tendsto (fun n => (flagGraphLaw n (scaledParam 3 c n)).real
      {G | SimplyConnectedSpace G.cliqueComplex.Realization}) atTop (𝓝 1)) :
    Tendsto (fun n => (flagGraphLaw n (scaledParam 3 C n)).real
      {G | SimplyConnectedSpace G.cliqueComplex.Realization}) atTop (𝓝 1) :=
  flag_upper_monotone_commonNeighbor hc hc1 hcc hSC

end RandomThresholds

-- Declarations and transitive axioms

#check @RandomThresholds.sharp_random_simple_connectivity_thresholds
/-- info: 'RandomThresholds.sharp_random_simple_connectivity_thresholds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RandomThresholds.sharp_random_simple_connectivity_thresholds

#check @RandomThresholds.flag_sharp_upper
/-- info: 'RandomThresholds.flag_sharp_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RandomThresholds.flag_sharp_upper

#check @RandomThresholds.LMUpperExact.lm_sharp_upper
/-- info: 'RandomThresholds.LMUpperExact.lm_sharp_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RandomThresholds.LMUpperExact.lm_sharp_upper

#check @RandomThresholds.flag_sharp_lower
/-- info: 'RandomThresholds.flag_sharp_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RandomThresholds.flag_sharp_lower

#check @RandomThresholds.lm_sharp_lower
/-- info: 'RandomThresholds.lm_sharp_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RandomThresholds.lm_sharp_lower

#check @RandomThresholds.lm_all_but_negligible_triangles_nonnull
/-- info: 'RandomThresholds.lm_all_but_negligible_triangles_nonnull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RandomThresholds.lm_all_but_negligible_triangles_nonnull

#check @RandomThresholds.flag_all_but_negligible_squares_nonnull
/-- info: 'RandomThresholds.flag_all_but_negligible_squares_nonnull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RandomThresholds.flag_all_but_negligible_squares_nonnull

#check @RandomThresholds.edgePathClassMono_surjective_commonNeighbor
/-- info: 'RandomThresholds.edgePathClassMono_surjective_commonNeighbor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RandomThresholds.edgePathClassMono_surjective_commonNeighbor

#check @RandomThresholds.simplyConnected_commonNeighbor_mono
/-- info: 'RandomThresholds.simplyConnected_commonNeighbor_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RandomThresholds.simplyConnected_commonNeighbor_mono

#check @RandomThresholds.commonNeighbor_whp
/-- info: 'RandomThresholds.commonNeighbor_whp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RandomThresholds.commonNeighbor_whp

#check @RandomThresholds.flag_upper_monotone_commonNeighbor
/-- info: 'RandomThresholds.flag_upper_monotone_commonNeighbor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RandomThresholds.flag_upper_monotone_commonNeighbor

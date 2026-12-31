import RandomThresholds.LowerFinalMetric
set_option autoImplicit false
noncomputable section
open Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped Classical
namespace RandomThresholds
open TriComplex Pruning LocalGlobal AbstractSimplicialComplex TopComb.RandomGraph

theorem complement_probability_zero {Ω : ℕ→Type*} [∀ n,MeasurableSpace (Ω n)] [∀ n,Finite (Ω n)]
    [∀ n,MeasurableSingletonClass (Ω n)] (μ : ∀ n,Measure (Ω n)) [∀ n,IsProbabilityMeasure (μ n)]
    (A : ∀ n,Set (Ω n))
    (h : Tendsto (fun n=>(μ n).real (A n)) atTop (𝓝 1)) :
    Tendsto (fun n=>(μ n).real (A n)ᶜ) atTop (𝓝 0) := by
  have H := (tendsto_const_nhds (x:=(1:ℝ))).sub h
  simp only [sub_self] at H
  refine H.congr ?_
  intro n
  rw [probReal_compl_eq_one_sub (Set.toFinite _).measurableSet]

def FlagNearBad (β : ℝ) (a : LowerMetricParameters) (n : ℕ) : Set (SimpleGraph (Fin n)) :=
  {G | ∃ P, FlagGoodTerminal β G P ∧
    ¬FlagNearSurfaceCodeExcluded G P (localChartCutoff n) a.q0 a.R a.L a.ε}

def FlagSmallBad (β : ℝ) (a : LowerMetricParameters) (n : ℕ) : Set (SimpleGraph (Fin n)) :=
  {G | ∃ P, FlagGoodTerminal β G P ∧
    ¬FlagSmallBoundaryCodeExcluded G P (localChartCutoff n) a.B}

def LMNearBad (β : ℝ) (a : LowerMetricParameters) (n : ℕ) : Set (Set (Finset (Fin n))) :=
  {Y | ∃ P, LMGoodTerminal β Y P ∧
    ¬LMNearSurfaceCodeExcluded Y P (localChartCutoff n) a.q0 a.R a.ε}

def LMSmallBad (β : ℝ) (a : LowerMetricParameters) (n : ℕ) : Set (Set (Finset (Fin n))) :=
  {Y | ∃ P, LMGoodTerminal β Y P ∧
    ¬LMSmallBoundaryCodeExcluded Y P (localChartCutoff n) a.B}

/-- Actual chosen partition and all three stochastic exclusions imply the
flag lower threshold. No independence across the adaptive partition,
near-surface, small-boundary or rooted events is used. -/
theorem flag_lower_from_actual_code_events {c : ℝ} (hc : 0<c) (hc1 : c≤1)
    (β : ℝ) (a : ℕ→LowerMetricParameters)
    (hmetric : ∀ᶠ n in atTop,(a n).FlagOK (localChartCutoff n))
    (hterminal : Tendsto (fun n => (flagGraphLaw n (scaledParam 3 c n)).real
      {G | ∃ P,FlagGoodTerminal β G P}) atTop (𝓝 1))
    (hnear : Tendsto (fun n => (flagGraphLaw n (scaledParam 3 c n)).real (FlagNearBad β (a n) n)) atTop (𝓝 0))
    (hsmall : Tendsto (fun n => (flagGraphLaw n (scaledParam 3 c n)).real (FlagSmallBad β (a n) n)) atTop (𝓝 0))
    (hroot : Tendsto (fun n : ℕ => (flagGraphLaw n (scaledParam 3 c n)).real
      {G | (n : ℝ)^4*(scaledParam 3 c n : ℝ)^4/6144 ≤
        (realizedRoots (powersetCard 4 (univ : Finset (Fin n)))
          (flagActualRootEvent (fun n G=>flagMergerObstruction G (localChartCutoff n))
            (strictClassCutoff β) (fun n=>(a n).flagRootSize) n) G).card})
      atTop (𝓝 0)) :
    Tendsto (fun n => (flagGraphLaw n (scaledParam 3 c n)).real (FlagNontrivialPi1 n)) atTop (𝓝 1) := by
  let μ := fun n=>flagGraphLaw n (scaledParam 3 c n)
  let G0 (n : ℕ) : Set (SimpleGraph (Fin n)) := {G | ∃ P,FlagGoodTerminal β G P}
  let G1 (n : ℕ) : Set (SimpleGraph (Fin n)) := {G | ∃ P,FlagGoodTerminal β G P ∧
    FlagNearSurfaceCodeExcluded G P (localChartCutoff n) (a n).q0 (a n).R (a n).L (a n).ε}
  let G2 (n : ℕ) : Set (SimpleGraph (Fin n)) := {G | ∃ P,FlagGoodTerminal β G P ∧
    FlagNearSurfaceCodeExcluded G P (localChartCutoff n) (a n).q0 (a n).R (a n).L (a n).ε ∧
    FlagSmallBoundaryCodeExcluded G P (localChartCutoff n) (a n).B}
  have hG1 : Tendsto (fun n => (μ n).real (G1 n)) atTop (𝓝 1) := by
    apply good_of_negligible_bad μ G0 _ _ hterminal hnear
    filter_upwards with n
    intro G hG
    obtain ⟨P,hP⟩ := hG.1
    refine ⟨P,hP,?_⟩
    by_contra H
    exact hG.2 ⟨P,hP,H⟩
  have hG2 : Tendsto (fun n => (μ n).real (G2 n)) atTop (𝓝 1) := by
    apply good_of_negligible_bad μ G1 _ _ hG1 hsmall
    filter_upwards with n
    intro G hG
    obtain ⟨P,hP,hN⟩ := hG.1
    refine ⟨P,hP,hN,?_⟩
    by_contra H
    exact hG.2 ⟨P,hP,H⟩
  let E := flagActualRootEvent (fun n G=>flagMergerObstruction G (localChartCutoff n))
    (strictClassCutoff β) (fun n=>(a n).flagRootSize)
  let D (n : ℕ) : Set (SimpleGraph (Fin n)) := {G | ∀ U : Finset (Fin n),
    (U.card:ℝ)≤(n:ℝ)/10000000 → ∃ S∈squareCopies G,Disjoint S U ∧ G∉E n S}
  have hD : Tendsto (fun n=>(μ n).real (D n)) atTop (𝓝 1) :=
    flag_survivor_of_root_population hc hc1 E hroot
  apply good_of_negligible_bad μ G2 (fun n=>(D n)ᶜ) FlagNontrivialPi1 hG2
    (complement_probability_zero μ D hD)
  filter_upwards [hmetric] with n ha
  intro G hG
  obtain ⟨P,hP,hN,hS⟩ := hG.1
  have hd : G∈D n := Classical.not_not.mp hG.2
  obtain ⟨S,hSq,hDis,hNo⟩ := hd (partitionExceptionalLabels P) hP.1.2.2.2
  obtain ⟨C,hC⟩ := flag_root_squareData G hSq
  have hi := root_class_injective G.cliqueComplex P (C.cycle _) S hC hDis
  refine ⟨AbstractSimplicialComplex.vertex G.cliqueComplex (C.vertices 0),?_⟩
  apply flag_square_project_nontrivial G.cliqueComplex P.classLabel C hi
  intro hnull
  have hfill := flag_good_terminal_root_compress β G P hP (a n) ha hN hS C hi hnull
  have hcert := TriComplex.ActualCycle.smallCertificate_of_null_smallFill _ _ hnull hfill
  exact hNo ⟨hSq,P,hP.1.1,hP.1.2.1,hDis,C,hC,hi,hcert⟩

theorem lm_lower_from_actual_code_events {c : ℝ} (hc : 0<c) (hc1 : c≤1)
    (β : ℝ) (a : ℕ→LowerMetricParameters)
    (hmetric : ∀ᶠ n in atTop,(a n).LMOK (localChartCutoff n))
    (hterminal : Tendsto (fun n => (lmLaw n (scaledParam 2 c n)).real
      {Y | ∃ P,LMGoodTerminal β Y P}) atTop (𝓝 1))
    (hnear : Tendsto (fun n => (lmLaw n (scaledParam 2 c n)).real (LMNearBad β (a n) n)) atTop (𝓝 0))
    (hsmall : Tendsto (fun n => (lmLaw n (scaledParam 2 c n)).real (LMSmallBad β (a n) n)) atTop (𝓝 0))
    (hroot : Tendsto (fun n : ℕ => (lmLaw n (scaledParam 2 c n)).real
      {Y | (n : ℝ)^3/192 ≤
        (realizedRoots (triangleRoots n)
          (lmActualRootEvent (fun n Y=>lmMergerObstruction Y (localChartCutoff n) (fun _=>0))
            (strictClassCutoff β) (fun n=>(a n).lmRootSize) n) Y).card})
      atTop (𝓝 0)) :
    Tendsto (fun n => (lmLaw n (scaledParam 2 c n)).real (LMNontrivialPi1 n)) atTop (𝓝 1) := by
  let μ := fun n=>lmLaw n (scaledParam 2 c n)
  let G0 (n : ℕ) : Set (Set (Finset (Fin n))) := {Y | ∃ P,LMGoodTerminal β Y P}
  let G1 (n : ℕ) : Set (Set (Finset (Fin n))) := {Y | ∃ P,LMGoodTerminal β Y P ∧
    LMNearSurfaceCodeExcluded Y P (localChartCutoff n) (a n).q0 (a n).R (a n).ε}
  let G2 (n : ℕ) : Set (Set (Finset (Fin n))) := {Y | ∃ P,LMGoodTerminal β Y P ∧
    LMNearSurfaceCodeExcluded Y P (localChartCutoff n) (a n).q0 (a n).R (a n).ε ∧
    LMSmallBoundaryCodeExcluded Y P (localChartCutoff n) (a n).B}
  have hG1 : Tendsto (fun n => (μ n).real (G1 n)) atTop (𝓝 1) := by
    apply good_of_negligible_bad μ G0 _ _ hterminal hnear
    filter_upwards with n
    intro Y hY
    obtain ⟨P,hP⟩ := hY.1
    refine ⟨P,hP,?_⟩
    by_contra H
    exact hY.2 ⟨P,hP,H⟩
  have hG2 : Tendsto (fun n => (μ n).real (G2 n)) atTop (𝓝 1) := by
    apply good_of_negligible_bad μ G1 _ _ hG1 hsmall
    filter_upwards with n
    intro Y hY
    obtain ⟨P,hP,hN⟩ := hY.1
    refine ⟨P,hP,hN,?_⟩
    by_contra H
    exact hY.2 ⟨P,hP,H⟩
  let E := lmActualRootEvent (fun n Y=>lmMergerObstruction Y (localChartCutoff n) (fun _=>0))
    (strictClassCutoff β) (fun n=>(a n).lmRootSize)
  let D (n : ℕ) : Set (Set (Finset (Fin n))) := {Y | ∀ U : Finset (Fin n),
    (U.card:ℝ)≤(n:ℝ)/1000 → ∃ S∈triangleRoots n,S∉Y ∧ Disjoint S U ∧ Y∉E n S}
  have hD : Tendsto (fun n=>(μ n).real (D n)) atTop (𝓝 1) :=
    lm_survivor_of_root_population hc.le hc1 E hroot
  apply good_of_negligible_bad μ G2 (fun n=>(D n)ᶜ) LMNontrivialPi1 hG2
    (complement_probability_zero μ D hD)
  filter_upwards [hmetric] with n ha
  intro Y hY
  obtain ⟨P,hP,hN,hS⟩ := hY.1
  have hd : Y∈D n := Classical.not_not.mp hY.2
  obtain ⟨S,hTri,hAbsent,hDis,hNo⟩ := hd (partitionExceptionalLabels P) hP.1.2.2.2
  obtain ⟨C,hC⟩ := lm_root_actual_cycle Y hTri
  let K := TopComb.LinialMeshulam.lmSimplicial 2 Y
  have hi := root_class_injective K P C S hC hDis
  refine ⟨AbstractSimplicialComplex.vertex K C.base,?_⟩
  apply actual_root_nontrivial_of_no_certificate K C P hi (a n).lmRootSize
    (lm_good_terminal_root_compress β Y P hP (a n) ha hN hS C hi)
  intro hcert
  exact hNo ⟨hTri,hAbsent,P,hP.1.1,hP.1.2.1,hDis,C,hC,hi,hcert⟩

end RandomThresholds

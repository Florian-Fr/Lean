import RandomThresholds.TopologyFlagGridScales

/-! Every failure of the actual final near/small exclusion is covered
by one realized literal relative-code bin, with exact integer indices. -/
namespace RandomThresholds
open Finset Filter Topology MeasureTheory ProbabilityTheory Pruning LocalGlobal TriComplex
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3000000

theorem flag_good_terminal_realized_cover {n : ℕ} {β : ℝ} {G : SimpleGraph (Fin n)}
    {P : MergePartition (Fin n)} (hP : FlagGoodTerminal β G P) :
    ∀ V∈P.blocks,∃ a∈flagStrictAugmentedFamily β n,
      (flagStrictAugmentedCandidate n a).labels=V ∧
      ∀ t∈(flagStrictAugmentedCandidate n a).tests,t∈G.edgeSet := by
  intro V hV
  obtain ⟨a,ha,hv,_,_,hr⟩ := hP.2.1.2 V hV
  exact ⟨a,ha,hv,hr⟩

theorem flag_small_bad_subset_grid (β ρ ζ : ℝ) (A D n : ℕ) (hρ : 0<ρ) (hρ1 : ρ<1)
    (hB : 1 ≤ smallBoundaryCoefficient ρ (Real.log (n:ℝ))) :
    FlagSmallBad β (flagMetricParameters A D ρ ζ n) n⊆
      ⋃ q∈range (flagLocalGridQ n), ⋃ j∈range (flagLocalGridQ n), ⋃ H∈range (flagLocalGridH n),
        ⋃ x∈flagSmallGrid β ρ n q j H,
          {G : SimpleGraph (Fin n) | ∀ t∈flagSmallGridTests β n x,t∈G.edgeSet} := by
  intro G hG
  obtain ⟨P,hP,hbad⟩ := hG
  by_contra hNo
  apply hbad
  intro S j H hj hM hq hm hCode
  let q := flagSupportLabelCount G P S
  have hq' : q<flagLocalGridQ n := by unfold flagLocalGridQ q;omega
  have hB' : 1≤(flagMetricParameters A D ρ ζ n).B := hB
  have hj' : j<flagLocalGridQ n := by
    have h1 : j+1≤(flagMetricParameters A D ρ ζ n).B*(j+1) := by nlinarith
    unfold flagLocalGridQ
    omega
  have hmtest := flagActualTests_card_le_three_cube G P S
  change (flagActualTests G P S).card≤3*q^3 at hmtest
  have hqM : q≤localChartCutoff n+1 := by unfold q;omega
  have hjM : j≤localChartCutoff n+1 := by unfold flagLocalGridQ at hj';omega
  have hmC := Nat.pow_le_pow_left hqM 3
  have hP3 : localChartCutoff n+1≤(localChartCutoff n+1)^3 :=
    le_self_pow₀ (by omega) (by decide)
  have h3 : 1≤(localChartCutoff n+1)^3 := one_le_pow₀ (by omega)
  have hH : H<flagLocalGridH n := by
    unfold flagLocalGridH
    change ((flagActualTests G P S).card:ℤ)=3*(q:ℤ)-j-3+H at hm
    omega
  have hId : flagSmallGridR q j H=(flagActualTests G P S).card := by
    unfold flagSmallGridR
    change ((flagActualTests G P S).card:ℤ)=3*(q:ℤ)-j-3+H at hm
    omega
  have hact : smallBoundaryCut ρ (Real.log (n:ℝ)) q j ∧ j+3≤3*q+H := by
    refine ⟨smallBoundaryCut_of_size_violation hρ hρ1 hq,?_⟩
    change ((flagActualTests G P S).card:ℤ)=3*(q:ℤ)-j-3+H at hm
    omega
  obtain ⟨x,hx,hr⟩ := flag_small_boundary_relative_coverage
    (flagStrictAugmentedFamily β n) (flagStrictAugmentedCandidate n) G P S j H hCode
    (flag_good_terminal_realized_cover hP) hP.1.2.1 (flag_strict_augmented_internal β n)
  have hx' : x∈flagRelativeGood (flagStrictAugmentedFamily β n) (flagStrictAugmentedCandidate n)
      (flagSmallGridR q j H) := by rw [hId];exact hx
  apply hNo
  refine Set.mem_iUnion.mpr ⟨q,Set.mem_iUnion.mpr ⟨mem_range.mpr hq',
    Set.mem_iUnion.mpr ⟨j,Set.mem_iUnion.mpr ⟨mem_range.mpr hj',
      Set.mem_iUnion.mpr ⟨H,Set.mem_iUnion.mpr ⟨mem_range.mpr hH,?_⟩⟩⟩⟩⟩⟩
  let y := flagSmallGridInj β n q j H x
  refine Set.mem_iUnion.mpr ⟨y,Set.mem_iUnion.mpr ⟨?_,hr⟩⟩
  unfold flagSmallGrid
  rw [ite_eq_left hact]
  exact mem_map.mpr ⟨x,hx',rfl⟩

theorem flag_near_bad_subset_grid (β ρ ζ B : ℝ) (A D n : ℕ)
    (hB : B*Real.log (n:ℝ)≤(A*logarithmicLength n:ℕ)) :
    FlagNearBad β (flagMetricParameters A D ρ ζ n) n⊆
      ⋃ q∈range (flagLocalGridQ n), ⋃ H∈range (flagLocalGridH n),
        ⋃ x∈flagNearGrid β ζ B (A*logarithmicLength n) (metricMargin (8*A) n) (metricDisk D n) n q H,
          {G : SimpleGraph (Fin n) | ∀ t∈flagNearGridTests β ζ (metricMargin (8*A) n) (metricDisk D n) n x,t∈G.edgeSet} := by
  intro G hG
  obtain ⟨P,hP,hbad⟩ := hG
  by_contra hNo
  apply hbad
  intro S hM hq hden _ _ _ hCode
  let q := flagSupportLabelCount G P S
  let m := (flagActualTests G P S).card
  have hq' : q<flagLocalGridQ n := by unfold flagLocalGridQ q;omega
  have hq0 : A*logarithmicLength n≤q := by
    change A*logarithmicLength n<q at hq
    omega
  have hBq : B*Real.log (n:ℝ)≤(q:ℝ) := hB.trans (by exact_mod_cast hq0)
  have hbase : nearSurfaceBudget 3 ζ (Real.log (n:ℝ)) q≤m := by
    unfold nearSurfaceBudget
    apply Nat.ceil_le.mpr
    exact hden
  let H := m-nearSurfaceBudget 3 ζ (Real.log (n:ℝ)) q
  have hId : flagNearGridR ζ n q H=m := by unfold flagNearGridR H;omega
  have hmtest := flagActualTests_card_le_three_cube G P S
  change m≤3*q^3 at hmtest
  have hqM : q≤localChartCutoff n+1 := by unfold q;omega
  have hmC := Nat.pow_le_pow_left hqM 3
  have h3 : 1≤(localChartCutoff n+1)^3 := one_le_pow₀ (by omega)
  have hH : H<flagLocalGridH n := by
    have ht : H≤m := Nat.sub_le _ _
    unfold flagLocalGridH
    omega
  have hBudget : flagAtlasMarkLimit G P S (metricMargin (8*A) n) (metricDisk D n)=
      flagNearCodeBudget q (flagNearGridR ζ n q H) (metricMargin (8*A) n) (metricDisk D n) := by
    rw [flagAtlasMarkLimit_code,hId]
  have hW : ∃ x : FlagRelativeCodeTuple n q
      (flagNearCodeBudget q (flagNearGridR ζ n q H) (metricMargin (8*A) n) (metricDisk D n))
      (strictClassCutoff β n) 0 (FlagLocalChild n),
      x∈flagRelativeGood (flagStrictAugmentedFamily β n) (flagStrictAugmentedCandidate n) m ∧
      ∀ t∈flagRelativeCodeTests (flagStrictAugmentedCandidate n) x,t∈G.edgeSet := by
    rw [← hBudget]
    exact flag_near_surface_relative_coverage
      (flagStrictAugmentedFamily β n) (flagStrictAugmentedCandidate n) G P S
      (metricMargin (8*A) n) (metricDisk D n) hCode
      (flag_good_terminal_realized_cover hP) hP.1.2.1 (flag_strict_augmented_internal β n)
  obtain ⟨x,hx,hr⟩ := hW
  have hx' : x∈flagRelativeGood (flagStrictAugmentedFamily β n) (flagStrictAugmentedCandidate n)
      (flagNearGridR ζ n q H) := by
    obtain ⟨ha,hb,hc,hd,he,hf⟩ := (mem_flagRelativeGood _ _ _ x).mp hx
    exact (mem_flagRelativeGood _ _ _ x).mpr ⟨ha,hb,hc,hd,he,hf.trans hId.symm⟩
  apply hNo
  refine Set.mem_iUnion.mpr ⟨q,Set.mem_iUnion.mpr ⟨mem_range.mpr hq',
    Set.mem_iUnion.mpr ⟨H,Set.mem_iUnion.mpr ⟨mem_range.mpr hH,?_⟩⟩⟩⟩
  let y := flagNearGridInj β ζ (metricMargin (8*A) n) (metricDisk D n) n q H x
  refine Set.mem_iUnion.mpr ⟨y,Set.mem_iUnion.mpr ⟨?_,hr⟩⟩
  unfold flagNearGrid
  rw [ite_eq_left ⟨hBq,hq0⟩]
  exact mem_map.mpr ⟨x,hx',rfl⟩

end
end RandomThresholds

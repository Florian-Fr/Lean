import RandomThresholds.TopologyFlagBinCutoffs
import RandomThresholds.LowerFinalAssembly

/-! Actual near/small flag grids with exact spectral-arm metric scales. -/
namespace RandomThresholds
open Finset Filter Topology MeasureTheory ProbabilityTheory Pruning LocalGlobal TriComplex
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000

abbrev FlagLocalChild (n : ℕ) := Fin n ⊕ FlagStrictIndex n
def flagSmallGridR (q j H : ℕ) : ℕ := 3*q+H-(j+3)

abbrev FlagSmallGridIndex (β : ℝ) (n : ℕ) :=
  Σ q : ℕ, Σ j : ℕ, Σ H : ℕ,
    FlagRelativeCodeTuple n q (flagSmallCodeBudget q j H) (strictClassCutoff β n) 0 (FlagLocalChild n)

def flagSmallGridInj (β : ℝ) (n q j H : ℕ) :
    FlagRelativeCodeTuple n q (flagSmallCodeBudget q j H) (strictClassCutoff β n) 0 (FlagLocalChild n) ↪
      FlagSmallGridIndex β n :=
  ⟨fun x=>⟨q,j,H,x⟩,fun a b h=>by cases h; rfl⟩

def flagSmallGrid (β ρ : ℝ) (n q j H : ℕ) : Finset (FlagSmallGridIndex β n) :=
  if smallBoundaryCut ρ (Real.log (n:ℝ)) q j ∧ j+3≤3*q+H then
    (flagRelativeGood (flagStrictAugmentedFamily β n) (flagStrictAugmentedCandidate n)
      (flagSmallGridR q j H)).map (flagSmallGridInj β n q j H)
  else ∅

def flagSmallGridTests (β : ℝ) (n : ℕ) (x : FlagSmallGridIndex β n) : Finset (Sym2 (Fin n)) :=
  flagRelativeCodeTests (flagStrictAugmentedCandidate n) x.2.2.2

theorem flagSmallGrid_no_diag (β ρ : ℝ) (n q j H : ℕ)
    (x : FlagSmallGridIndex β n) (hx : x∈flagSmallGrid β ρ n q j H) :
    ∀ t∈flagSmallGridTests β n x,¬t.IsDiag := by
  unfold flagSmallGrid at hx
  split_ifs at hx
  · obtain ⟨y,hy,rfl⟩ := mem_map.mp hx
    exact flag_relative_good_no_diag (flagStrictAugmentedFamily β n) (flagStrictAugmentedCandidate n) _ y hy
  · simp at hx

def flagNearGridR (ζ : ℝ) (n q H : ℕ) := nearSurfaceBudget 3 ζ (Real.log (n:ℝ)) q+H

abbrev FlagNearGridIndex (β ζ : ℝ) (R L0 n : ℕ) :=
  Σ q : ℕ, Σ H : ℕ,
    FlagRelativeCodeTuple n q (flagNearCodeBudget q (flagNearGridR ζ n q H) R L0)
      (strictClassCutoff β n) 0 (FlagLocalChild n)

def flagNearGridInj (β ζ : ℝ) (R L0 n q H : ℕ) :
    FlagRelativeCodeTuple n q (flagNearCodeBudget q (flagNearGridR ζ n q H) R L0)
      (strictClassCutoff β n) 0 (FlagLocalChild n) ↪ FlagNearGridIndex β ζ R L0 n :=
  ⟨fun x=>⟨q,H,x⟩,fun _ _ h=>by cases h;rfl⟩

def flagNearGrid (β ζ B : ℝ) (qMin R L0 n q H : ℕ) : Finset (FlagNearGridIndex β ζ R L0 n) :=
  if B*Real.log (n:ℝ)≤q ∧ qMin≤q then
    (flagRelativeGood (flagStrictAugmentedFamily β n) (flagStrictAugmentedCandidate n)
      (flagNearGridR ζ n q H)).map (flagNearGridInj β ζ R L0 n q H)
  else ∅

def flagNearGridTests (β ζ : ℝ) (R L0 n : ℕ) (x : FlagNearGridIndex β ζ R L0 n) : Finset (Sym2 (Fin n)) :=
  flagRelativeCodeTests (flagStrictAugmentedCandidate n) x.2.2

theorem flagNearGrid_no_diag (β ζ B : ℝ) (qMin R L0 n q H : ℕ)
    (x : FlagNearGridIndex β ζ R L0 n) (hx : x∈flagNearGrid β ζ B qMin R L0 n q H) :
    ∀ t∈flagNearGridTests β ζ R L0 n x,¬t.IsDiag := by
  unfold flagNearGrid at hx
  split_ifs at hx
  · obtain ⟨y,hy,rfl⟩ := mem_map.mp hx
    exact flag_relative_good_no_diag (flagStrictAugmentedFamily β n) (flagStrictAugmentedCandidate n) _ y hy
  · simp at hx

/-- Direct supplied child mass, in the actual candidate family. -/
theorem flag_strict_firstRole_mass {β c ν ν' : ℝ} (hν : 0<ν) (hν' : ν<ν')
    (hmass : Tendsto (fun n : ℕ=> (∑ v : Fin n,rootCandidateWeight (scaledParam 3 c n)
      (flagStrictCodeSmall β n) (fun w=>w.2.2) v)/(n:ℝ)) atTop (𝓝 0)) :
    ∀ᶠ n in atTop,
      (∑ y∈firstRoleCandidates (flagStrictAugmentedFamily β n) (flagStrictAugmentedCandidate n),
        (scaledParam 3 c n:ℝ)^(firstRoleCandidate (flagStrictAugmentedCandidate n) y).tests.card)≤(ν'/ν)*n := by
  have hm := hmass
  simp_rw [rootCandidateWeight_sum_variable] at hm
  have h := augmented_firstRole_weight_eventually_le (scaledParam 3 c) (flagStrictCodeSmall β)
    (fun n w=>w.2.2) hν hν' hm
  exact h

end
end RandomThresholds

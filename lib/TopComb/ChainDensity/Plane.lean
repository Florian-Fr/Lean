module

public import TopComb.ChainDensity.Force

/-!
# A density selecting just one of the two length-two rank vectors

In dimensions (1,1,1), all maps are scalars. Both rank pairs
(1,0) and (0,1) maximize the dimension. A bounded continuous density
on the plane can give surface probability zero to the second pair.
-/

@[expose] public section

noncomputable section

open Set Module TopComb.ChainOpt TopComb.RealChains TopComb.RealChainMetric Filter
open MeasureTheory MeasureTheory.Measure Metric
open scoped MeasureTheory Topology ENNReal NNReal Classical

namespace TopComb.ChainDensity

variable {n : ℕ} {a r s : ℕ → ℕ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E]

/-- Unit dimension at all three vertices. -/
def ones : ℕ → ℕ := fun _ => 1

/-- Euclidean ambient space for the two real coefficients. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

theorem ambient_rank : finrank ℝ (Ambient 2 ones) = 2 := by
  unfold Ambient
  rw [finrank_pi_fintype]
  simp [ones]
  exact congrArg₂ Nat.add (entry_count 1 1) (entry_count 1 1)

/-- A linear identification of the pair of arrows with the Euclidean plane. -/
def planeCoords : Ambient 2 ones ≃L[ℝ] Plane :=
  ContinuousLinearEquiv.ofFinrankEq (ambient_rank.trans finrank_euclideanSpace_fin.symm)

theorem tied :
    Maximum 2 ones (pair 1 0) ∧ Maximum 2 ones (pair 0 1) ∧
      betti ones (pair 1 0) 0 = 0 ∧ betti ones (pair 1 0) 1 = 0 ∧ betti ones (pair 1 0) 2 = 1 ∧
      betti ones (pair 0 1) 0 = 1 ∧ betti ones (pair 0 1) 1 = 0 ∧ betti ones (pair 0 1) 2 = 0 := by
  have ht : Triangle ones := by unfold Triangle ones; decide
  have ho : surplus ones % 2 = 1 := by decide
  have h₀ := attain_odd ht ho 0 1 rfl (by decide) (by decide)
  have h₁ := attain_odd ht ho 1 0 rfl (by decide) (by decide)
  exact ⟨h₀.1,h₁.1,h₀.2.1,h₀.2.2.1,h₀.2.2.2,h₁.2⟩

variable (e : Ambient 2 ones ≃L[ℝ] Plane)

/-- Every linear coordinate system admits a continuous ambient probability
density of finite positive surface mass selecting only (1,0). -/
theorem single_pair :
    let _ := borel (Ambient 2 ones)
    let _ : BorelSpace (Ambient 2 ones) := ⟨rfl⟩
    ∃ g : Plane → ℝ, Selected e volume (pair 1 0) g ∧
      IsProbabilityMeasure (volume.withDensity (weightOf g)) ∧
      IsProbabilityMeasure (pulled e (weightOf g)) ∧
      pulled e (weightOf g) (stratum 2 ones (pair 1 0)) = 1 ∧
      pulled e (weightOf g) (stratum 2 ones (pair 0 1)) = 0 ∧
      ∀ᵐ d ∂pulled e (weightOf g), betti ones (ranks d) 0 = 0 ∧
        betti ones (ranks d) 1 = 0 ∧ betti ones (ranks d) 2 = 1 := by
  intro _ _
  obtain ⟨hr,_,h₀,h₁,h₂,hs,_⟩ := tied
  obtain ⟨g,hg⟩ := force e volume hr
  refine ⟨g,hg,hg.density.probability,hg.probability,hg.certain hr,
    hg.exclude (i := 0) (by decide) (by omega),?_⟩
  exact hg.ae.mono fun d hd =>
    ⟨(betti_of_mem hd (by decide : 0 ≤ 2)).trans h₀,
      (betti_of_mem hd (by decide : 1 ≤ 2)).trans h₁,
      (betti_of_mem hd (by decide : 2 ≤ 2)).trans h₂⟩

end TopComb.ChainDensity

import RandomThresholds.SplitRootMoments

open Finset Function MeasureTheory ProbabilityTheory unitInterval
open scoped BigOperators
noncomputable section

namespace RandomThresholds.RootProductMoments
open UpperPathMoments

variable {ι A B : Type*} [DecidableEq ι] [Finite ι] [Fintype A] [Fintype B]

omit [Finite ι] in
/-- A product of distinct candidate counts is an actual indicator sum
    over the union of the two Bernoulli test families. -/
theorem product_pathCounts (T : A → Finset ι) (U : B → Finset ι) (ω : Set ι) :
    pathCount T ω * pathCount U ω =
      ∑ fg : A × B, (testEvent (T fg.1 ∪ U fg.2)).indicator (1 : Set ι → ℝ) ω := by
  classical
  unfold pathCount
  rw [sum_mul]
  simp_rw [mul_sum]
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  rw [testEvent_union]
  by_cases h : ω∈testEvent (T a) <;> by_cases h' : ω∈testEvent (U b) <;>
    simp [Set.indicator_of_mem,Set.indicator_of_notMem,h,h']

/-- Exact cross-root product integral with actual Bernoulli edge tests
    unified before taking their probabilities. -/
theorem cross_moment (u : Set ι) (p : unitInterval) (T : A → Finset ι)
    (U : B → Finset ι) (hT : ∀ a, (↑(T a) : Set ι) ⊆ u)
    (hU : ∀ b, (↑(U b) : Set ι) ⊆ u) :
    (∫ ω, pathCount T ω * pathCount U ω ∂(setBernoulli u p)) =
      ∑ fg : A × B, (p : ℝ)^((T fg.1 ∪ U fg.2).card) := by
  classical
  simp_rw [product_pathCounts]
  rw [PaperLib.ProbabilityTheory.integral_sum_indicator_one _ _ _
    (fun _ _ => testEvent_measurable _)]
  apply sum_congr rfl
  intro fg _
  apply real_testEvent
  rw [Finset.coe_union]
  exact Set.union_subset (hT fg.1) (hU fg.2)

section Split

open ActualWitnessPaths SplitRootMoments WitnessTransport WitnessCounting
variable {K : Type*} [Fintype K] (typ : K → DiskType) (T : ∀ h, BalancedTemplate (typ h))

def splitPathTests (side : Bool) {k N A B D : ℕ} (f : Candidates typ k N A B D) :
    Finset (Sym2 (SplitPool N A B D)) :=
  splitCandidateTests typ (fun h => (T h).toTemplate) side f.1 f.2

/-- Exact actual two-root product moment for paths whose free state
    labels avoid both prescribed roots, not a formal surrogate sum. -/
theorem split_cross_moment (k N A B D : ℕ) (p : unitInterval) :
    (∫ ω, pathCount (splitPathTests typ T false (k:=k) (N:=N) (A:=A) (D:=D) (B:=B)) ω *
      pathCount (splitPathTests typ T true (k:=k) (N:=N) (A:=A) (B:=B) (D:=D)) ω
      ∂(setBernoulli Set.univ p)) =
      splitMomentSum typ T k N A B D p := by
  classical
  rw [cross_moment Set.univ p _ _ (fun _ => Set.subset_univ _) (fun _ => Set.subset_univ _)]
  let C := Candidates typ k N A B D
  let e : C × C ≃ Σ q : Fin k → K, Σ q' : Fin k → K,
      Labellings typ q N A B D 1 × Labellings typ q' N A B D 1 :=
    ⟨fun fg => ⟨fg.1.1,fg.2.1,fg.1.2,fg.2.2⟩,fun fg => ⟨⟨fg.1,fg.2.2.1⟩,⟨fg.2.1,fg.2.2.2⟩⟩,
      by rintro ⟨⟨_,_⟩,⟨_,_⟩⟩; rfl,by rintro ⟨_,_,_,_⟩; rfl⟩
  unfold splitMomentSum
  calc
    _ = ∑ fg : Σ q : Fin k → K, Σ q' : Fin k → K,
        Labellings typ q N A B D 1 × Labellings typ q' N A B D 1,
          (p : ℝ)^((splitCandidateTests typ (fun h => (T h).toTemplate) false fg.1 fg.2.2.1) ∪
            (splitCandidateTests typ (fun h => (T h).toTemplate) true fg.2.1 fg.2.2.2)).card :=
      Fintype.sum_equiv e _ _ fun _ => rfl
    _ = _ := by
      rw [Fintype.sum_sigma' (fun q (fg : Σ q' : Fin k → K,
        Labellings typ q N A B D 1 × Labellings typ q' N A B D 1) =>
          (p : ℝ)^((splitCandidateTests typ (fun h => (T h).toTemplate) false q fg.2.1) ∪
            (splitCandidateTests typ (fun h => (T h).toTemplate) true fg.1 fg.2.2)).card)]
      apply sum_congr rfl
      intro q _
      exact Fintype.sum_sigma' (fun q' (fg : Labellings typ q N A B D 1 ×
        Labellings typ q' N A B D 1) =>
          (p : ℝ)^((splitCandidateTests typ (fun h => (T h).toTemplate) false q fg.1) ∪
            (splitCandidateTests typ (fun h => (T h).toTemplate) true q' fg.2)).card)


open Filter Topology

theorem split_cross_moment_tendsto (k : ℕ)
    (N A B D : ℕ → ℕ) (p : ℕ → unitInterval) (y : ℝ)
    (hN : Tendsto N atTop atTop) (hA : Tendsto A atTop atTop)
    (hB : Tendsto B atTop atTop) (hD : Tendsto D atTop atTop)
    (hp : Tendsto (fun n => (p n : ℝ)) atTop (𝓝 0))
    (hNp : Tendsto (fun n => (N n : ℝ)*(p n : ℝ)) atTop (𝓝 y))
    (hAp : Tendsto (fun n => (A n : ℝ)*(p n : ℝ)^2) atTop (𝓝 y))
    (hBp : Tendsto (fun n => (B n : ℝ)*(p n : ℝ)^2) atTop (𝓝 y))
    (hDp : Tendsto (fun n => (D n : ℝ)*(p n : ℝ)^3) atTop (𝓝 y)) :
    Tendsto (fun n => ∫ ω,
      pathCount (splitPathTests typ T false (k:=k) (N:=N n) (A:=A n) (B:=B n) (D:=D n)) ω *
      pathCount (splitPathTests typ T true (k:=k) (N:=N n) (A:=A n) (B:=B n) (D:=D n)) ω
      ∂(setBernoulli Set.univ (p n))) atTop (𝓝 (splitLeadingLimit typ T k y)) := by
    simp_rw [split_cross_moment]
    exact splitMoment_tendsto typ T k N A B D (fun n => (p n : ℝ)) y hN hA hB hD hp hNp hAp hBp hDp

end Split

end RandomThresholds.RootProductMoments

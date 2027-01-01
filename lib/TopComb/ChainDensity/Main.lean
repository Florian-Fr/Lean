module

public import TopComb.ChainDensity.Plane

/-!
# Normalized laws of the rank alternatives

Choosing one point of positivity per largest stratum also ensures
that the surface mass is nonzero. Specializing the support criterion
to the identity coordinates gives the statement in the original norm.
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
variable [MeasurableSpace (Ambient n a)] [BorelSpace (Ambient n a)]
    (e : Ambient n a ≃L[ℝ] E) (f : E → ℝ≥0∞)

theorem Hits.probability (h : Hits e f) (hf : Continuous f) (ht : weight e f ≠ ⊤) :
    IsProbabilityMeasure (pulled e f) := by
  obtain ⟨s,hs⟩ := maximum_exists n a
  obtain ⟨x,hx,hp⟩ := h s hs
  exact RealChainMetric.probability e f (nonzero e f hf ht hs hx hp) ht

theorem Hits.positive_iff (h : Hits e f) (hf : Continuous f) (ht : weight e f ≠ ⊤) :
    0 < pulled e f (stratum n a r) ↔ Maximum n a r :=
  ⟨fun hp => ((criterion e f hf ht).mp hp).1,(choices e f hf ht).mp h _⟩

theorem original (g : Ambient n a → ℝ≥0∞) (hg : Continuous g) (ht : mass g ≠ ⊤) :
    0 < law g (stratum n a r) ↔ Maximum n a r ∧ ∃ x ∈ stratum n a r, 0 < g x := by
  let i := ContinuousLinearEquiv.refl ℝ (Ambient n a)
  have hu : area i = surface n a := by simp [area,surface,i]
  have hw : weight i g = mass g := by rw [weight,hu,RealChains.mass]
  have he := criterion (r := r) i g hg (hw.symm ▸ ht)
  rw [pulled_apply,weighted,hw,hu] at he
  rw [show i '' stratum n a r = stratum n a r by simp [i]] at he
  exact he

/-- Euclidean counterexample to the positive probability assertion
immediately following Theorem 3.2. -/
theorem counterexample :
    let _ := borel (Ambient 2 ones)
    let _ : BorelSpace (Ambient 2 ones) := ⟨rfl⟩
    ∃ g : Plane → ℝ, Density volume g ∧
      0 < weight planeCoords (weightOf g) ∧ weight planeCoords (weightOf g) < ⊤ ∧
      IsProbabilityMeasure (pulled planeCoords (weightOf g)) ∧
      pulled planeCoords (weightOf g) (stratum 2 ones (pair 1 0)) = 1 ∧
      pulled planeCoords (weightOf g) (stratum 2 ones (pair 0 1)) = 0 := by
  intro _ _
  obtain ⟨g,hg,_,hp,h₁,h₂,_⟩ := single_pair planeCoords
  exact ⟨g,hg.density,pos_iff_ne_zero.mpr hg.positive,lt_top_iff_ne_top.mpr hg.finite,
    hp,h₁,h₂⟩

end TopComb.ChainDensity

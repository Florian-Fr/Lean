module

public import TopComb.ChainDensity.Criterion

/-!
# Positive probability of the alternative Betti vectors

A single point of positivity on each largest stratum suffices for
all the alternatives after Theorems 3.2 and 4.3 of arXiv:2602.10783.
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

/-- Each largest stratum contains a point where the density is positive. -/
def Hits (e : Ambient n a ≃L[ℝ] E) (f : E → ℝ≥0∞) : Prop :=
  ∀ r, Maximum n a r → ∃ x ∈ stratum n a r, 0 < f (e x)

theorem choices [MeasurableSpace (Ambient n a)] [BorelSpace (Ambient n a)]
    (e : Ambient n a ≃L[ℝ] E) (f : E → ℝ≥0∞)
    (hf : Continuous f) (ht : weight e f ≠ ⊤) :
    Hits e f ↔ ∀ r, Maximum n a r → 0 < pulled e f (stratum n a r) := by
  constructor
  · exact fun h r hr => (criterion e f hf ht).mpr ⟨hr,h r hr⟩
  exact fun h r hr => ((criterion e f hf ht).mp (h r hr)).2

theorem two_alternatives [MeasurableSpace (Ambient 2 a)] [BorelSpace (Ambient 2 a)]
    (e : Ambient 2 a ≃L[ℝ] E) (f : E → ℝ≥0∞)
    (hf : Continuous f) (ht : weight e f ≠ ⊤) (hp : Hits e f)
    (ha : Triangle a) (ho : surplus a % 2 = 1) :
    ∃ r s, 0 < pulled e f (stratum 2 a r) ∧ 0 < pulled e f (stratum 2 a s) ∧
      betti a r 0 = surplus a / 2 ∧ betti a r 2 = (surplus a+1) / 2 ∧
      betti a s 0 = (surplus a+1) / 2 ∧ betti a s 2 = surplus a / 2 ∧
      betti a r 0 ≠ betti a s 0 := by
  obtain ⟨r,s,hr,hs,hb⟩ := odd_options ha ho
  have he := (choices e f hf ht).mp hp
  exact ⟨r,s,he _ hr,he _ hs,hb⟩

theorem even_alternatives {k m : ℕ}
    [MeasurableSpace (Ambient (2*k) a)] [BorelSpace (Ambient (2*k) a)]
    (e : Ambient (2*k) a ≃L[ℝ] E) (f : E → ℝ≥0∞)
    (hf : Continuous f) (ht : weight e f ≠ ⊤) (hp : Hits e f)
    (ha : ∀ i ≤ 2*k, a i = m) {b : ℕ → ℕ}
    (hb : (∑ i ∈ Finset.range (k+1), b i) = m)
    (hc : ∀ i ≤ k, b i = m/(k+1) ∨ b i = (m+k)/(k+1)) :
    ∃ s, 0 < pulled e f (stratum (2*k) a s) ∧
      (∀ i ≤ k, betti a s (2*i) = b i) ∧ (∀ i < k, betti a s (2*i+1) = 0) := by
  obtain ⟨s,hs,hb⟩ := all_options ha hb hc
  exact ⟨s,(choices e f hf ht).mp hp s hs,hb⟩

end TopComb.ChainDensity

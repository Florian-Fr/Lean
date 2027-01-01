module

public import TopComb.RealChains.Surface
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# The conditional surface law for real chain complexes

The density is restricted to the chain locus and integrated against its
intrinsic-dimensional Hausdorff measure. Normalization is valid when
the denominator of the surface formula is finite and nonzero.
-/

@[expose] public section

noncomputable section

open Set Module TopComb.ChainOpt Filter MeasureTheory
open scoped Topology ENNReal Classical

namespace TopComb.RealChains

open scoped MeasureTheory NNReal
open MeasureTheory.Measure

variable {n : ℕ} {a r : ℕ → ℕ}
variable [MeasurableSpace (Ambient n a)] [BorelSpace (Ambient n a)]

variable (f : Ambient n a → ℝ≥0∞)

/-- The denominator in the surface formula of §2.1. -/
def mass := (surface n a).withDensity f univ

/-- The conditional measure of Ababneh and Kahle, §2.1. -/
def law := (mass f)⁻¹ • (surface n a).withDensity f

theorem probability (hp : mass f ≠ 0) (hf : mass f ≠ ⊤) :
    IsProbabilityMeasure (law f) := by
  constructor
  exact ENNReal.inv_mul_cancel hp hf

theorem surface_formula {s : Set (Ambient n a)} (hs : MeasurableSet s) :
    law f s = (∫⁻ x in s, f x ∂surface n a) / ∫⁻ x, f x ∂surface n a := by
  change (mass f)⁻¹ * (surface n a).withDensity f s = _
  rw [mass,withDensity_apply _ hs,
    withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,div_eq_mul_inv,mul_comm]

theorem dominated : law f ≪ surface n a := by
  intro s hs
  change (mass f)⁻¹ * (surface n a).withDensity f s = 0
  rw [withDensity_absolutelyContinuous _ _ hs,mul_zero]

theorem support (hf : Measurable f) (hp : ∀ᵐ x ∂surface n a, f x ≠ 0) (ht : mass f ≠ ⊤) :
    surface n a ≪ law f := by
  intro s hs
  have h0 : ∀ᵐ x ∂law f, x ∉ s := by simpa [ae_iff] using hs
  rw [law,ae_ennreal_smul_measure_iff (by simpa using ht),ae_withDensity_iff hf] at h0
  have h1 : ∀ᵐ x ∂surface n a, x ∉ s := hp.mp h0
  simpa [ae_iff] using h1

theorem ae_maximal :
    ∀ᵐ d ∂law f, d ∈ locus n a ∧ Maximum n a (ranks d) :=
  (dominated f).ae_le (concentrated n a)

theorem positive_probability (hf : Measurable f) (hp : ∀ᵐ x ∂surface n a, f x ≠ 0)
    (ht : mass f ≠ ⊤) (h : Maximum n a r) :
    0 < law f (stratum n a r) :=
  pos_iff_ne_zero.mpr fun he => surface_positive h (support f hf hp ht he)

end TopComb.RealChains

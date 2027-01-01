module

public import TopComb.RealChainMetric.Surface
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace

/-!
# Conditioning after a change of coordinates

The density and normalizing constant are measured on the target
locus. Applying the inverse equivalence returns a law on sequences
of differentials. Its almost sure conclusions use the concentration
of the unweighted surface measure.
-/

@[expose] public section

noncomputable section

open Set Module TopComb.ChainOpt TopComb.RealChains Filter MeasureTheory MeasureTheory.Measure
open scoped MeasureTheory ENNReal NNReal Classical

namespace TopComb.RealChainMetric

variable {n : ℕ} {a r : ℕ → ℕ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : Ambient n a ≃L[ℝ] E)

variable [MeasurableSpace E] [BorelSpace E] (f : E → ℝ≥0∞)

/-- Normalizing integral over the image of the chain locus. -/
def weight := (area e).withDensity f univ

/-- Weighted, normalized surface measure in target coordinates. -/
def weighted := (weight e f)⁻¹ • (area e).withDensity f

theorem weighted_ac : weighted e f ≪ area e := by
  intro s hs
  change (weight e f)⁻¹ * (area e).withDensity f s = 0
  rw [withDensity_absolutelyContinuous _ _ hs,mul_zero]

variable [MeasurableSpace (Ambient n a)] [BorelSpace (Ambient n a)]

/-- Surface law in the target norm, expressed in the original chain coordinates. -/
def pulled := (weighted e f).map e.symm

theorem pulled_apply (s : Set (Ambient n a)) : pulled e f s = weighted e f (e '' s) := by
  have g : MeasurableEmbedding e.symm := e.symm.toHomeomorph.measurableEmbedding
  rw [pulled,g.map_apply,e.image_eq_preimage_symm]

theorem probability (hp : weight e f ≠ 0) (hf : weight e f ≠ ⊤) :
    IsProbabilityMeasure (pulled e f) := by
  constructor
  rw [pulled_apply,image_univ,e.surjective.range_eq]
  exact ENNReal.inv_mul_cancel hp hf

theorem formula {s : Set (Ambient n a)} (hs : MeasurableSet s) :
    pulled e f s = (∫⁻ y in e '' s, f y ∂area e) / (∫⁻ y, f y ∂area e) := by
  have g : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
  rw [pulled_apply]
  change (weight e f)⁻¹ * (area e).withDensity f (e '' s) = _
  rw [weight,withDensity_apply _ (g.measurableSet_image' hs),
    withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,div_eq_mul_inv,mul_comm]

theorem dominated : pulled e f ≪ surface n a := by
  intro s hs
  rw [pulled_apply]
  exact weighted_ac e f ((area_null e s).mpr hs)

theorem ae_maximal :
    ∀ᵐ d ∂pulled e f, d ∈ locus n a ∧ Maximum n a (ranks d) :=
  (dominated e f).ae_le (concentrated n a)

theorem support (hf : Measurable f) (hp : ∀ᵐ y ∂area e, f y ≠ 0) (ht : weight e f ≠ ⊤) :
    surface n a ≪ pulled e f := by
  intro s hs
  rw [pulled_apply] at hs
  let t := e '' s
  have hh : ∀ᵐ y ∂weighted e f, y ∉ t := by
    change weighted e f t = 0 at hs
    simpa [ae_iff] using hs
  rw [weighted,ae_ennreal_smul_measure_iff (by simpa using ht),ae_withDensity_iff hf] at hh
  apply (area_null e s).mp
  change area e t = 0
  simpa [ae_iff] using hp.mp hh

theorem positive_probability (hf : Measurable f) (hp : ∀ᵐ y ∂area e, f y ≠ 0)
    (ht : weight e f ≠ ⊤) (h : Maximum n a r) :
    0 < pulled e f (stratum n a r) :=
  pos_iff_ne_zero.mpr fun he => surface_positive h (support e f hf hp ht he)

/-- The normalized law for the ordinary Euclidean Hausdorff measure
has maximal dimension almost surely. -/
theorem euclidean (g : EuclideanSpace ℝ (Fin (finrank ℝ (Ambient n a))) → ℝ≥0∞)
    (hp : weight (coordinates n a) g ≠ 0) (hf : weight (coordinates n a) g ≠ ⊤) :
    IsProbabilityMeasure (pulled (coordinates n a) g) ∧
    ∀ᵐ d ∂pulled (coordinates n a) g, d ∈ locus n a ∧ Maximum n a (ranks d) :=
  ⟨probability _ _ hp hf,ae_maximal _ _⟩

end TopComb.RealChainMetric

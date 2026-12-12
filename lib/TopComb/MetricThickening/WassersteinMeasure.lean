module

public import TopComb.MetricThickening.FiniteMeasure
public import TopComb.MetricThickening.Wasserstein
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

@[expose] public section

/-!
# Finite transport and measure Wasserstein distance

Finite nonnegative coupling matrices correspond to all measure couplings of finite probability
laws: each such measure coupling is carried by the product of their finite supports. This
correspondence preserves the first transport cost. Consequently the primal finite Wasserstein
metric equals TauCeti's measure Wasserstein distance. Only measurable singletons are required;
no compatibility between the measurable structure and the metric topology is needed.

This identifies the metric of the thickenings in Section 2.3 of arXiv:2106.14677 with the
1-Wasserstein metric on measures.
-/

noncomputable section

open MeasureTheory Set Finsupp Finset
open scoped ENNReal

namespace TopComb.FiniteProbability

namespace Coupling

variable {X Y : Type*} {μ : FiniteProbability X} {ν : FiniteProbability Y}

/-- A finite coupling is itself a finite probability law on the product. -/
def toFiniteProbability (π : Coupling μ ν) : FiniteProbability (X × Y) :=
  ⟨⟨π.weights, π.nonneg, π.total⟩⟩

@[simp] theorem weights_toFiniteProbability (π : Coupling μ ν) :
    π.toFiniteProbability.weights = π.weights := rfl

@[simp] theorem map_fst_toFiniteProbability (π : Coupling μ ν) :
    FiniteProbability.map Prod.fst π.toFiniteProbability = μ :=
  FiniteProbability.ext π.fst_eq

@[simp] theorem map_snd_toFiniteProbability (π : Coupling μ ν) :
    FiniteProbability.map Prod.snd π.toFiniteProbability = ν :=
  FiniteProbability.ext π.snd_eq

variable [MeasurableSpace X] [MeasurableSpace Y]

/-- The atomic measure associated to a finite transport matrix. -/
def toMeasure (π : Coupling μ ν) : Measure (X × Y) := π.toFiniteProbability.toMeasure

instance (π : Coupling μ ν) : IsProbabilityMeasure π.toMeasure :=
  inferInstanceAs (IsProbabilityMeasure π.toFiniteProbability.toMeasure)

/-- Finite transport marginals are the marginals of the associated measure. -/
theorem isCoupling_toMeasure (π : Coupling μ ν) :
    TauCeti.IsCoupling π.toMeasure μ.toMeasure ν.toMeasure := by
  constructor
  · change π.toFiniteProbability.toMeasure.map Prod.fst = μ.toMeasure
    rw [← FiniteProbability.toMeasure_map _ _ measurable_fst, map_fst_toFiniteProbability]
  · change π.toFiniteProbability.toMeasure.map Prod.snd = ν.toMeasure
    rw [← FiniteProbability.toMeasure_map _ _ measurable_snd, map_snd_toFiniteProbability]

variable [MeasurableSingletonClass X] [MeasurableSingletonClass Y]

/-- Every measure coupling of two finite laws is carried by the product of their supports. -/
theorem ae_mem_support_product {P : Measure (X × Y)}
    (hP : TauCeti.IsCoupling P μ.toMeasure ν.toMeasure) :
    ∀ᵐ p ∂P, p ∈ μ.weights.support ×ˢ ν.weights.support := by
  filter_upwards [hP.measurePreserving_fst.quasiMeasurePreserving.ae μ.ae_mem_support,
    hP.measurePreserving_snd.quasiMeasurePreserving.ae ν.ae_mem_support] with p hp hq
  exact Finset.mem_product.mpr ⟨hp, hq⟩

/-- Recover the finite transport matrix of a measure coupling of finite laws. -/
def ofMeasure (P : Measure (X × Y)) (hP : TauCeti.IsCoupling P μ.toMeasure ν.toMeasure) :
    Coupling μ ν := by
  let := hP.isProbabilityMeasure
  let ρ := FiniteProbability.ofMeasure P (μ.weights.support ×ˢ ν.weights.support)
    (ae_mem_support_product hP)
  have hρ : ρ.toMeasure = P := FiniteProbability.toMeasure_ofMeasure _ _ _
  exact
    { weights := ρ.weights
      nonneg := ρ.nonneg
      fst_eq := by
        have he : (FiniteProbability.map Prod.fst ρ).toMeasure = μ.toMeasure := by
          rw [FiniteProbability.toMeasure_map _ _ measurable_fst, hρ]
          exact hP.fst_eq
        exact congrArg FiniteProbability.weights (FiniteProbability.toMeasure_injective he)
      snd_eq := by
        have he : (FiniteProbability.map Prod.snd ρ).toMeasure = ν.toMeasure := by
          rw [FiniteProbability.toMeasure_map _ _ measurable_snd, hρ]
          exact hP.snd_eq
        exact congrArg FiniteProbability.weights (FiniteProbability.toMeasure_injective he) }

/-- Passage from a measure coupling to its finite matrix preserves the measure. -/
@[simp] theorem toMeasure_ofMeasure (P : Measure (X × Y))
    (hP : TauCeti.IsCoupling P μ.toMeasure ν.toMeasure) : (ofMeasure P hP).toMeasure = P := by
  let := hP.isProbabilityMeasure
  exact FiniteProbability.toMeasure_ofMeasure P _ (ae_mem_support_product hP)

end Coupling

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [MeasurableSingletonClass X]

/-- The measure-theoretic first transport objective of a finite matrix is its finite cost. -/
theorem Coupling.eLpNorm_toMeasure {μ ν : FiniteProbability X} (π : Coupling μ ν) :
    eLpNorm (fun p : X × X => edist p.1 p.2) 1 π.toMeasure = ENNReal.ofReal π.cost := by
  rw [Coupling.toMeasure]
  rw [eLpNorm_one_eq_lintegral_eNorm (π.toFiniteProbability.aestronglyMeasurable _)]
  simp only [eNorm_eq_self]
  rw [lintegral_toMeasure, Coupling.weights_toFiniteProbability, Coupling.cost]
  simp only [Finsupp.sum]
  rw [ENNReal.ofReal_sum_of_nonneg (fun p _ => mul_nonneg (π.nonneg p) dist_nonneg)]
  apply Finset.sum_congr rfl
  intro p _
  simp only [edist_dist, ENNReal.ofReal_mul (π.nonneg p)]

/-- TauCeti's first Wasserstein distance is finite between finite probability laws. -/
theorem wassersteinEDist_toMeasure_ne_top (μ ν : FiniteProbability X) :
    TauCeti.wassersteinEDist 1 μ.toMeasure ν.toMeasure ≠ ∞ := by
  have h := TauCeti.wassersteinEDist_le (Coupling.prod μ ν).isCoupling_toMeasure 1
  rw [Coupling.eLpNorm_toMeasure] at h
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top h

/-- The finite primal first Wasserstein metric equals the measure first Wasserstein distance
(Section 2.3 of arXiv:2106.14677). -/
theorem wassersteinEDist_toMeasure (μ ν : FiniteProbability X) :
    TauCeti.wassersteinEDist 1 μ.toMeasure ν.toMeasure = ENNReal.ofReal (wasserstein1 μ ν) := by
  apply le_antisymm
  · apply (ENNReal.le_ofReal_iff_toReal_le (wassersteinEDist_toMeasure_ne_top μ ν)
      (wasserstein1_nonneg μ ν)).mpr
    apply le_wasserstein1
    intro π
    apply ENNReal.toReal_le_of_le_ofReal π.cost_nonneg
    exact (TauCeti.wassersteinEDist_le π.isCoupling_toMeasure 1).trans_eq π.eLpNorm_toMeasure
  · apply TauCeti.le_wassersteinEDist
    intro P hP
    let π := Coupling.ofMeasure P hP
    calc
      ENNReal.ofReal (wasserstein1 μ ν) ≤ ENNReal.ofReal π.cost :=
        ENNReal.ofReal_le_ofReal (wasserstein1_le_cost π)
      _ = eLpNorm (fun p : X × X => edist p.1 p.2) 1 π.toMeasure :=
        π.eLpNorm_toMeasure.symm
      _ = eLpNorm (fun p : X × X => edist p.1 p.2) 1 P := by
        rw [Coupling.toMeasure_ofMeasure]

/-- Distances of finite probability laws are the real first Wasserstein distances of their
associated measures (Section 2.3 of arXiv:2106.14677). -/
theorem dist_eq_wassersteinEDist (μ ν : FiniteProbability X) :
    dist μ ν = (TauCeti.wassersteinEDist 1 μ.toMeasure ν.toMeasure).toReal := by
  rw [wassersteinEDist_toMeasure, ENNReal.toReal_ofReal (wasserstein1_nonneg μ ν)]
  rfl

end TopComb.FiniteProbability

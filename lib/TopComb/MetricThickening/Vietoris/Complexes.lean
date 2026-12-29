module

public import TopComb.MetricThickening.Vietoris.Contractible
public import TopComb.MetricThickening.Vietoris.SmallHomotopy
public import TopComb.MetricThickening.Vietoris.VietorisRetract

@[expose] public section

/-!
# Metric thickenings of Vietoris complexes, Vietoris–Rips complexes and Čech complexes

Let `X` be a metric space. For the following simplicial complexes `K` with vertex set `X`, the
natural map from the realization of `K`, with the weak topology, to the metric thickening of `K` is
a homotopy equivalence, the metric thickening is an absolute neighborhood retract, and every point
of it has arbitrarily small open neighborhoods that contract to it within themselves, by a homotopy
that fixes the point:

* the Vietoris complex of an open cover of `X`, without a condition on the diameters of the members
  (`TopComb.vietorisComplex`);
* the Vietoris–Rips complex of the finite sets of diameter less than `r`, for `r > 0`
  (`TopComb.vietorisRipsLtComplex`);
* the Čech complex of the finite sets that lie in an open ball of radius `r` with center in `X`
  (`TopComb.cechLtComplex`);
* the Čech complex for centers in a metric space `Z` that contains `X`, or that receives a
  continuous map from `X` (`TopComb.ambientCechComplex`).

There is no condition on the space `X`, such as separability, completeness or finite dimension.

Source: new; see `new-results/metric-thickenings`.
-/

open Set Topology unitInterval
open scoped ContinuousMap

universe w v u

namespace TopComb

open ComplexThickening

variable {X : Type u} [MetricSpace X]

section Vietoris

variable {𝒰 : Set (Set X)} (h𝒰 : ⋃₀ 𝒰 = univ) (hopen : ∀ U ∈ 𝒰, IsOpen U)

include hopen

/-- The natural map from the Vietoris complex of an open cover of a metric space to its metric
thickening is a homotopy equivalence. -/
theorem exists_homotopyEquiv_vietorisComplex :
    ∃ e : (vietorisComplex 𝒰 h𝒰).Realization ≃ₕ ComplexThickening (vietorisComplex 𝒰 h𝒰),
      e.toFun = toThickening (vietorisComplex 𝒰 h𝒰) :=
  (hasOpenFaces_vietorisComplex h𝒰 hopen).exists_homotopyEquiv

/-- The metric thickening of the Vietoris complex of an open cover of a metric space is an absolute
neighborhood retract. -/
theorem isANR_vietorisComplex : IsANR.{v} (ComplexThickening (vietorisComplex 𝒰 h𝒰)) :=
  (hasOpenFaces_vietorisComplex h𝒰 hopen).isANR_complexThickening

/-- Every point of the metric thickening of the Vietoris complex of an open cover has arbitrarily
small open neighborhoods that contract to it within themselves, by a homotopy that fixes the
point. -/
theorem exists_contractible_nhds_vietorisComplex (μ : ComplexThickening (vietorisComplex 𝒰 h𝒰))
    {V : Set (ComplexThickening (vietorisComplex 𝒰 h𝒰))} (hV : V ∈ 𝓝 μ) :
    ∃ (N : Set (ComplexThickening (vietorisComplex 𝒰 h𝒰))) (hμ : μ ∈ N), IsOpen N ∧ N ⊆ V ∧
      ∃ H : I × N → N, Continuous H ∧ (∀ ν, H (0, ν) = ν) ∧ (∀ ν, H (1, ν) = ⟨μ, hμ⟩) ∧
        ∀ t, H (t, ⟨μ, hμ⟩) = ⟨μ, hμ⟩ :=
  (hasOpenFaces_vietorisComplex h𝒰 hopen).exists_contractible_nhds μ hV

end Vietoris

section Rips

variable {r : ℝ} (hr : 0 < r)

/-- The natural map from the Vietoris–Rips complex of a metric space to its metric thickening is a
homotopy equivalence, for every scale `r > 0`. -/
theorem exists_homotopyEquiv_vietorisRipsLtComplex :
    ∃ e : (vietorisRipsLtComplex X hr).Realization ≃ₕ
      ComplexThickening (vietorisRipsLtComplex X hr),
      e.toFun = toThickening (vietorisRipsLtComplex X hr) :=
  (hasOpenFaces_vietorisRipsLtComplex hr).exists_homotopyEquiv

/-- The Vietoris–Rips metric thickening of a metric space is an absolute neighborhood retract, for
every scale `r > 0`. -/
theorem isANR_vietorisRipsLtComplex : IsANR.{v} (ComplexThickening (vietorisRipsLtComplex X hr)) :=
  (hasOpenFaces_vietorisRipsLtComplex hr).isANR_complexThickening

/-- Every point of a Vietoris–Rips metric thickening has arbitrarily small open neighborhoods that
contract to it within themselves, by a homotopy that fixes the point. -/
theorem exists_contractible_nhds_vietorisRipsLtComplex
    (μ : ComplexThickening (vietorisRipsLtComplex X hr))
    {V : Set (ComplexThickening (vietorisRipsLtComplex X hr))} (hV : V ∈ 𝓝 μ) :
    ∃ (N : Set (ComplexThickening (vietorisRipsLtComplex X hr))) (hμ : μ ∈ N), IsOpen N ∧ N ⊆ V ∧
      ∃ H : I × N → N, Continuous H ∧ (∀ ν, H (0, ν) = ν) ∧ (∀ ν, H (1, ν) = ⟨μ, hμ⟩) ∧
        ∀ t, H (t, ⟨μ, hμ⟩) = ⟨μ, hμ⟩ :=
  (hasOpenFaces_vietorisRipsLtComplex hr).exists_contractible_nhds μ hV

end Rips

section Cech

variable {r : ℝ} (hr : 0 < r)

/-- The natural map from the Čech complex of a metric space to its metric thickening is a homotopy
equivalence, for every scale `r > 0`. -/
theorem exists_homotopyEquiv_cechLtComplex :
    ∃ e : (cechLtComplex X hr).Realization ≃ₕ ComplexThickening (cechLtComplex X hr),
      e.toFun = toThickening (cechLtComplex X hr) :=
  (hasOpenFaces_cechLtComplex hr).exists_homotopyEquiv

/-- The Čech metric thickening of a metric space is an absolute neighborhood retract, for every
scale `r > 0`. -/
theorem isANR_cechLtComplex : IsANR.{v} (ComplexThickening (cechLtComplex X hr)) :=
  (hasOpenFaces_cechLtComplex hr).isANR_complexThickening

/-- Every point of a Čech metric thickening has arbitrarily small open neighborhoods that contract
to it within themselves, by a homotopy that fixes the point. -/
theorem exists_contractible_nhds_cechLtComplex (μ : ComplexThickening (cechLtComplex X hr))
    {V : Set (ComplexThickening (cechLtComplex X hr))} (hV : V ∈ 𝓝 μ) :
    ∃ (N : Set (ComplexThickening (cechLtComplex X hr))) (hμ : μ ∈ N), IsOpen N ∧ N ⊆ V ∧
      ∃ H : I × N → N, Continuous H ∧ (∀ ν, H (0, ν) = ν) ∧ (∀ ν, H (1, ν) = ⟨μ, hμ⟩) ∧
        ∀ t, H (t, ⟨μ, hμ⟩) = ⟨μ, hμ⟩ :=
  (hasOpenFaces_cechLtComplex hr).exists_contractible_nhds μ hV

variable {Z : Type w} [MetricSpace Z] {e : X → Z} (he : Continuous e)

include he

/-- The natural map from the Čech complex of `X` with centers in `Z` to its metric thickening is a
homotopy equivalence, for every scale `r > 0`. -/
theorem exists_homotopyEquiv_ambientCechComplex :
    ∃ h : (ambientCechComplex e hr).Realization ≃ₕ ComplexThickening (ambientCechComplex e hr),
      h.toFun = toThickening (ambientCechComplex e hr) :=
  (hasOpenFaces_ambientCechComplex he hr).exists_homotopyEquiv

/-- The metric thickening of the Čech complex of `X` with centers in `Z` is an absolute neighborhood
retract, for every scale `r > 0`. -/
theorem isANR_ambientCechComplex : IsANR.{v} (ComplexThickening (ambientCechComplex e hr)) :=
  (hasOpenFaces_ambientCechComplex he hr).isANR_complexThickening

/-- Every point of the metric thickening of the Čech complex of `X` with centers in `Z` has
arbitrarily small open neighborhoods that contract to it within themselves, by a homotopy that fixes
the point. -/
theorem exists_contractible_nhds_ambientCechComplex
    (μ : ComplexThickening (ambientCechComplex e hr))
    {V : Set (ComplexThickening (ambientCechComplex e hr))} (hV : V ∈ 𝓝 μ) :
    ∃ (N : Set (ComplexThickening (ambientCechComplex e hr))) (hμ : μ ∈ N), IsOpen N ∧ N ⊆ V ∧
      ∃ H : I × N → N, Continuous H ∧ (∀ ν, H (0, ν) = ν) ∧ (∀ ν, H (1, ν) = ⟨μ, hμ⟩) ∧
        ∀ t, H (t, ⟨μ, hμ⟩) = ⟨μ, hμ⟩ :=
  (hasOpenFaces_ambientCechComplex he hr).exists_contractible_nhds μ hV

end Cech

end TopComb

module

public import MetricReconstruction.CompactConvexityRadius
public import MetricReconstruction.CompactCurvature
public import MetricReconstruction.KarcherRiemannian
public import MetricReconstruction.LatschevGeneralMetric

import MetricReconstruction.KarcherEndpointRanges

@[expose] public section

/-!
# Reconstruction scales on compact Riemannian manifolds

The compact curvature and convexity-radius bounds give a positive interval
of reconstruction scales for Rips, Čech, and small ball-cover thickenings.
-/

noncomputable section

open Bundle GromovHausdorff Metric Real Set TopComb TauCeti.Manifold
open scoped ContDiff ContinuousMap ENNReal Manifold

namespace MetricReconstruction

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [CompactSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [MeasurableSpace M] [BorelSpace M]

variable (I M) in
include I in
/-- For a compact Riemannian manifold there is a positive interval of scales on which
both Rips thickening conventions reconstruct from sufficiently close metric spaces. -/
theorem exists_openClosedRips_reconstruction_scale_of_compactSpace :
    ∃ R > 0, ∀ r ∈ Ioo (0 : ℝ) R, ∃ η > 0,
      ∀ (Y : Type*) [MetricSpace Y], correspondenceEGHDist M Y < ENNReal.ofReal η →
        Nonempty (ComplexThickening (vietorisRipsLt Y r) ≃ₕ M) ∧
        Nonempty (ComplexThickening (vietorisRipsLe Y r) ≃ₕ M) := by
  obtain ⟨κ, hκ, hK⟩ := exists_pos_sectionalCurvatureLE_of_compactSpace I M
  exact exists_openClosedRips_reconstruction_scale hκ hK
    (convexityRadius_pos_of_compactSpace_of_sectionalCurvatureLE hκ hK)

variable (I M) in
include I in
/-- Corollary 6.8 with the ordinary Gromov–Hausdorff distance between nonempty
compact metric spaces. -/
theorem exists_openClosedRips_reconstruction_scale_ghDist_of_compactSpace [Nonempty M] :
    ∃ R > 0, ∀ r ∈ Ioo (0 : ℝ) R, ∃ η > 0,
      ∀ (Y : Type*) [MetricSpace Y] [CompactSpace Y] [Nonempty Y], ghDist M Y < η →
        Nonempty (ComplexThickening (vietorisRipsLt Y r) ≃ₕ M) ∧
        Nonempty (ComplexThickening (vietorisRipsLe Y r) ≃ₕ M) := by
  obtain ⟨R, hR, hreconstruct⟩ := exists_openClosedRips_reconstruction_scale_of_compactSpace I M
  refine ⟨R, hR, fun r hr => ?_⟩
  obtain ⟨η, hη, h⟩ := hreconstruct r hr
  refine ⟨η, hη, fun Y _ _ _ hGH => h Y ?_⟩
  rw [correspondenceEGHDist_eq_ofReal_ghDist]
  exact (ENNReal.ofReal_lt_ofReal_iff hη).mpr hGH

variable (I M) in
include I in
/-- The Karcher mean gives a homotopy equivalence for both strict thickenings of a compact
Riemannian manifold at all sufficiently small positive scales. -/
theorem exists_karcherReconstruction_scale_of_compactSpace :
    ∃ R > 0, ∀ r ∈ Ioo (0 : ℝ) R,
      Nonempty (ComplexThickening (vietorisRipsLt M r) ≃ₕ M) ∧
      Nonempty (ComplexThickening (cechLt M r) ≃ₕ M) := by
  obtain ⟨κ, hκ, hK⟩ := exists_pos_sectionalCurvatureLE_of_compactSpace I M
  exact exists_karcherReconstruction_scale hκ hK
    (convexityRadius_pos_of_compactSpace_of_sectionalCurvatureLE hκ hK)

omit [MeasurableSpace M] [BorelSpace M] in
private theorem exists_karcher_scale_bounds_of_compactSpace :
    ∃ κ > 0, SectionalCurvatureLE I M κ ∧
      ∃ R > 0, ENNReal.ofReal (3 * R / 2) ≤ convexityRadius M ∧ √κ * (2 * R) ≤ π / 2 := by
  obtain ⟨κ, hκ, hK⟩ := exists_pos_sectionalCurvatureLE_of_compactSpace I M
  have hρ := convexityRadius_pos_of_compactSpace_of_sectionalCurvatureLE hκ hK
  obtain ⟨b, hb, hbρ⟩ := exists_between hρ
  have hbTop : b ≠ ⊤ := hbρ.ne_top
  have hbReal : 0 < b.toReal := ENNReal.toReal_pos (ne_of_gt hb) hbTop
  have hκsqrt : 0 < √κ := sqrt_pos.mpr hκ
  let R := min (b.toReal / 2) (π / (4 * √κ))
  refine ⟨κ, hκ, hK, R, lt_min (by positivity) (by positivity), ?_, ?_⟩
  · have hle : R ≤ b.toReal / 2 := min_le_left _ _
    have hbound : 3 * R / 2 ≤ b.toReal := by linarith
    exact (ENNReal.ofReal_le_ofReal hbound).trans
      ((ENNReal.ofReal_toReal hbTop).le.trans hbρ.le)
  · have hle : R ≤ π / (4 * √κ) := min_le_right _ _
    calc
      √κ * (2 * R) ≤ √κ * (2 * (π / (4 * √κ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle (by norm_num)) hκsqrt.le
      _ = π / 2 := by
        field_simp
        norm_num

variable (I M) in
include I in
/-- An open-ball cover of a compact Riemannian manifold reconstructs by the Karcher mean
whenever all its radii lie below a common positive threshold. -/
theorem exists_karcherBallCover_reconstruction_scale_of_compactSpace :
    ∃ R > 0, ∀ {ι : Type*} (c : ι → M) (rad : ι → ℝ), (∀ i, rad i ≤ R) →
      (∀ x, ∃ i, x ∈ ball (c i) (rad i)) →
        ∃ e : ComplexThickening (ballCoverComplex c rad) ≃ₕ M,
          (∀ μ, TauCeti.IsFrechetBarycenter 2 μ.1.toMeasure (e.toFun μ)) ∧
          ∀ x, (e.invFun x : FiniteProbability M) = FiniteProbability.dirac x := by
  obtain ⟨κ, hκ, hK, R, hR, hρ, hRκ⟩ :=
    exists_karcher_scale_bounds_of_compactSpace (I := I) (M := M)
  refine ⟨R, hR, fun c rad hrad hcover => ?_⟩
  exact karcherHomotopyEquiv_riemannian_ballCover_of_half_triple_le_convexityRadius
    c rad hκ hK hρ hRκ hrad hcover

variable (I M) in
include I in
/-- Open and closed Rips and Čech thickenings of a compact Riemannian manifold
all reconstruct by the Karcher mean on one positive interval of scales. -/
theorem exists_openClosed_karcherReconstruction_scale_of_compactSpace :
    ∃ R > 0, ∀ r ∈ Ioo (0 : ℝ) R,
      Nonempty (ComplexThickening (vietorisRipsLt M r) ≃ₕ M) ∧
      Nonempty (ComplexThickening (vietorisRipsLe M r) ≃ₕ M) ∧
      Nonempty (ComplexThickening (cechLt M r) ≃ₕ M) ∧
      Nonempty (ComplexThickening (cechLe M r) ≃ₕ M) := by
  obtain ⟨κ, hκ, hK, R, hR, hρ, hRκ⟩ :=
    exists_karcher_scale_bounds_of_compactSpace (I := I) (M := M)
  refine ⟨R, hR, fun r hr => ?_⟩
  have hcechρ : ENNReal.ofReal (3 * r / 2) ≤ convexityRadius M :=
    (ENNReal.ofReal_le_ofReal (by linarith [hr.2])).trans hρ
  have hripsρ : ENNReal.ofReal r ≤ convexityRadius M :=
    (ENNReal.ofReal_le_ofReal (by linarith [hr.1])).trans hcechρ
  have hrκ : √κ * (2 * r) ≤ π / 2 :=
    (mul_le_mul_of_nonneg_left (by linarith [hr.2]) (sqrt_nonneg κ)).trans hRκ
  obtain ⟨eRLt, -⟩ := karcherHomotopyEquiv_riemannian_vietorisRipsLt_of_le_convexityRadius
    hκ hr.1 hK hripsρ hrκ
  obtain ⟨eRLe, -⟩ := karcherHomotopyEquiv_riemannian_vietorisRipsLe_of_le_convexityRadius
    hκ hr.1.le hK hripsρ hrκ
  obtain ⟨eCLt, -⟩ := karcherHomotopyEquiv_riemannian_cechLt_of_half_triple_le_convexityRadius
    hκ hr.1 hK hcechρ hrκ
  obtain ⟨eCLe, -⟩ := karcherHomotopyEquiv_riemannian_cechLe_of_half_triple_le_convexityRadius
    hκ hr.1 hK hcechρ hrκ
  exact ⟨⟨eRLt⟩, ⟨eRLe⟩, ⟨eCLt⟩, ⟨eCLe⟩⟩

end MetricReconstruction

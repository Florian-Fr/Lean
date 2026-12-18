module

public import MetricReconstruction.LatschevCompact
public import MetricReconstruction.OpenRipsWeakEquivalence
public import TauCeti.Topology.CWComplex.Classical.CWType

import MetricReconstruction.OpenGeneralHomotopyEquivalence
import TauCeti.AlgebraicTopology.Homotopy.Whitehead
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.CWComplex.Basic

@[expose] public section

/-!
# Ordinary open complexes at Riemannian reconstruction scales

At sufficiently small scales a compact Riemannian manifold has CW type by
reconstruction from its own closed Rips realization. Whitehead's theorem then
turns the open Rips comparison of a metric approximant into a reconstruction
of the manifold from the approximant's ordinary open Rips realization.
-/

noncomputable section

open AbstractSimplicialComplex Bundle GromovHausdorff Metric Real Set TopComb TauCeti TauCeti.Manifold
open scoped ContDiff ContinuousMap ENNReal Manifold

namespace MetricReconstruction

private theorem realization_cwType {X : Type*} (K : AbstractSimplicialComplex X) :
    CWType K.Realization := by
  classical
  let : LinearOrder X := IsWellOrder.linearOrder WellOrderingRel
  let := realizationCWComplex K
  infer_instance

/-- An equivalence from an open metric thickening to a space of CW type gives an
equivalence from the corresponding ordinary realization along the barycentric map. -/
theorem nonempty_realizationHomotopyEquiv_of_thickening {X Y : Type*}
    [MetricSpace X] [TopologicalSpace Y] [CWType Y] {K : AbstractSimplicialComplex X}
    (h : (ComplexThickening.toThickening K).IsWeakHomotopyEquivalence)
    (e : ComplexThickening K ≃ₕ Y) :
    Nonempty (K.Realization ≃ₕ Y) := by
  let := realization_cwType K
  exact ⟨(e.isWeakHomotopyEquivalence.comp h).homotopyEquiv⟩

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [CompactSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [MeasurableSpace M] [BorelSpace M]

private theorem cwType_compactRiemannian_of_scale_bounds {κ r : ℝ}
    (hκ : 0 < κ) (hK : SectionalCurvatureLE I M κ) (hr : 0 < r)
    (hρ : ENNReal.ofReal (3 * r) < convexityRadius M) (hsmall : √κ * (2 * r) ≤ 1 / 2) :
    CWType M := by
  obtain ⟨ε, hε, hreconstruct⟩ := closedRips_realization_reconstruction hκ hK hr hρ hsmall
  obtain ⟨e⟩ := hreconstruct (r := r) (by linarith) le_rfl M isCorrespondence_diagonal
    (by simpa only [edistortion_diagonal] using ENNReal.ofReal_pos.mpr hε)
  let := realization_cwType (vietorisRipsLeComplex M hr.le)
  exact e.symm.cwType

variable (I M) in
include I in
/-- The ordinary Rips realization of a compact Riemannian manifold at a
sufficiently small scale gives the manifold a CW model. -/
theorem cwType_compactRiemannianSpace : CWType M := by
  obtain ⟨κ, hκ, hK⟩ := exists_pos_sectionalCurvatureLE_of_compactSpace I M
  have hρ := convexityRadius_pos_of_compactSpace_of_sectionalCurvatureLE hκ hK
  obtain ⟨b, hb, hbρ⟩ := exists_between hρ
  have hbTop : b ≠ ⊤ := hbρ.ne_top
  have hbReal : 0 < b.toReal := ENNReal.toReal_pos hb.ne' hbTop
  let r := min (b.toReal / 6) (1 / (4 * √κ))
  have hr : 0 < r := lt_min (by positivity) (by positivity)
  have hrb : 3 * r < b.toReal := by
    have := min_le_left (b.toReal / 6) (1 / (4 * √κ))
    linarith
  have hρr : ENNReal.ofReal (3 * r) < convexityRadius M := by
    calc
      _ < ENNReal.ofReal b.toReal := (ENNReal.ofReal_lt_ofReal_iff hbReal).mpr hrb
      _ = b := ENNReal.ofReal_toReal hbTop
      _ < _ := hbρ
  have hrκ : √κ * (2 * r) ≤ 1 / 2 := by
    have h := (le_div_iff₀ (show 0 < 4 * √κ by positivity)).mp
      (min_le_right (b.toReal / 6) (1 / (4 * √κ)))
    nlinarith
  exact cwType_compactRiemannian_of_scale_bounds hκ hK hr hρr hrκ

/-- At a Riemannian reconstruction scale, the ordinary open Rips realization of
an arbitrary sufficiently close metric approximant reconstructs the manifold. -/
theorem corollary_6_8_openRealization_of_correspondenceEGHDist {κ r : ℝ}
    (hκ : 0 < κ) (hK : SectionalCurvatureLE I M κ) (hr : 0 < r)
    (hρ : ENNReal.ofReal (3 * r) < convexityRadius M) (hsmall : √κ * (2 * r) ≤ 1 / 2) :
    ∃ η > 0, ∀ (Y : Type*) [MetricSpace Y], correspondenceEGHDist M Y < ENNReal.ofReal η →
      Nonempty ((vietorisRipsLtComplex Y hr).Realization ≃ₕ M) := by
  let := cwType_compactRiemannian_of_scale_bounds hκ hK hr hρ hsmall
  obtain ⟨η, hη, hreconstruct⟩ := corollary_6_8_of_correspondenceEGHDist hκ hK hr hρ hsmall
  refine ⟨η, hη, fun Y _ hd => ?_⟩
  obtain ⟨e⟩ := (hreconstruct Y hd).1
  exact nonempty_realizationHomotopyEquiv_of_thickening
    (toThickening_openRips_isWeakHomotopyEquivalence hr) e

variable (I M) in
include I in
/-- The ordinary open Rips realizations of sufficiently close metric spaces
reconstruct a compact Riemannian manifold on a positive interval of scales. -/
theorem exists_openRips_realization_reconstruction_scale_of_compactSpace :
    ∃ R > 0, ∀ r (hr : r ∈ Ioo (0 : ℝ) R), ∃ η > 0,
      ∀ (Y : Type*) [MetricSpace Y], correspondenceEGHDist M Y < ENNReal.ofReal η →
        Nonempty ((vietorisRipsLtComplex Y hr.1).Realization ≃ₕ M) := by
  let := cwType_compactRiemannianSpace I M
  obtain ⟨R, hR, hreconstruct⟩ := exists_openClosedRips_reconstruction_scale_of_compactSpace I M
  refine ⟨R, hR, fun r hr => ?_⟩
  obtain ⟨η, hη, h⟩ := hreconstruct r hr
  refine ⟨η, hη, fun Y _ hd => ?_⟩
  obtain ⟨e⟩ := (h Y hd).1
  exact nonempty_realizationHomotopyEquiv_of_thickening
    (toThickening_openRips_isWeakHomotopyEquivalence hr.1) e

variable (I M) in
include I in
/-- On a positive interval of scales for a compact Riemannian manifold, both
open barycentric maps are homotopy equivalences. -/
theorem exists_openBarycentric_homotopyEquiv_scale_of_compactSpace :
    ∃ R > 0, ∀ r (hr : r ∈ Ioo (0 : ℝ) R),
      (∃ e : (vietorisRipsLtComplex M hr.1).Realization ≃ₕ
          ComplexThickening (vietorisRipsLtComplex M hr.1),
        e.toFun = ComplexThickening.toThickening (vietorisRipsLtComplex M hr.1)) ∧
      (∃ e : (cechLtComplex M hr.1).Realization ≃ₕ ComplexThickening (cechLtComplex M hr.1),
        e.toFun = ComplexThickening.toThickening (cechLtComplex M hr.1)) := by
  let := cwType_compactRiemannianSpace I M
  obtain ⟨R, hR, hreconstruct⟩ := exists_karcherReconstruction_scale_of_compactSpace I M
  refine ⟨R, hR, fun r hr => ?_⟩
  obtain ⟨⟨eR⟩, ⟨eC⟩⟩ := hreconstruct r hr
  constructor
  · let := realization_cwType (vietorisRipsLtComplex M hr.1)
    let : CWType (ComplexThickening (vietorisRipsLtComplex M hr.1)) := eR.cwType
    have h := toThickening_openRips_isWeakHomotopyEquivalence (X := M) hr.1
    exact ⟨h.homotopyEquiv, h.homotopyEquiv_toFun⟩
  · let := realization_cwType (cechLtComplex M hr.1)
    let : CWType (ComplexThickening (cechLtComplex M hr.1)) := eC.cwType
    have h := toThickening_openCech_isWeakHomotopyEquivalence (X := M) hr.1
    exact ⟨h.homotopyEquiv, h.homotopyEquiv_toFun⟩

/-- The ordinary open Rips realization of an arbitrary metric space reconstructs a
compact Riemannian manifold at any positive scale below the convexity and hemisphere
radii when their extended Gromov–Hausdorff distance is sufficiently small. -/
theorem corollary_6_8_openRealization_of_correspondenceEGHDist_of_lt_hemisphereRadius
    {κ r : ℝ} (hκ : 0 < κ) (hK : SectionalCurvatureLE I M κ) (hr : 0 < r)
    (hρ : ENNReal.ofReal r < convexityRadius M) (hrκ : √κ * r < π / 2) :
    ∃ η : ℝ, 0 < η ∧ ∀ (Y : Type*) [MetricSpace Y],
      correspondenceEGHDist M Y < ENNReal.ofReal η →
        Nonempty ((vietorisRipsLtComplex Y hr).Realization ≃ₕ M) := by
  obtain ⟨η, hη, hrec⟩ :=
    corollary_6_8_of_correspondenceEGHDist_of_lt_hemisphereRadius hκ hK hr hρ hrκ
  refine ⟨η, hη, fun Y _ hGH => ?_⟩
  obtain ⟨e⟩ := (hrec Y hGH).1
  obtain ⟨c, -⟩ := toThickening_openRips_homotopyEquiv (X := Y) hr
  exact ⟨c.trans e⟩

/-- A nonempty compact approximant reconstructs a compact Riemannian manifold by its
ordinary open Rips realization below the convexity and hemisphere radii when their
Gromov–Hausdorff distance is sufficiently small. -/
theorem corollary_6_8_openRealization_of_ghDist_of_lt_hemisphereRadius
    [Nonempty M] {κ r : ℝ} (hκ : 0 < κ) (hK : SectionalCurvatureLE I M κ) (hr : 0 < r)
    (hρ : ENNReal.ofReal r < convexityRadius M) (hrκ : √κ * r < π / 2) :
    ∃ η : ℝ, 0 < η ∧ ∀ (Y : Type*) [MetricSpace Y] [CompactSpace Y] [Nonempty Y],
      ghDist M Y < η → Nonempty ((vietorisRipsLtComplex Y hr).Realization ≃ₕ M) := by
  obtain ⟨η, hη, hrec⟩ :=
    corollary_6_8_openRealization_of_correspondenceEGHDist_of_lt_hemisphereRadius
      hκ hK hr hρ hrκ
  refine ⟨η, hη, fun Y _ _ _ hGH => hrec Y ?_⟩
  rw [correspondenceEGHDist_eq_ofReal_ghDist]
  exact (ENNReal.ofReal_lt_ofReal_iff hη).mpr hGH

end MetricReconstruction

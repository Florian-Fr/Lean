module

public import PaperLib.Topology.MetricSpace.Correspondence

@[expose] public section

/-! # Lower bounds on the Gromov–Hausdorff distance from maps -/

namespace GHSpheres

open Metric GromovHausdorff
open scoped ENNReal

theorem mapEDistortion_le_of_graph {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {R : Set (X × Y)} (f : Y → X) (hf : ∀ y, (f y,y) ∈ R) :
    mapEDistortion f ≤ edistortion R := by
  apply mapEDistortion_le_iff.mpr
  intro y z
  rw [edist_comm]
  exact edist_dist_le_edistortion (hf y) (hf z)

/-- The correspondence definition of the extended Gromov–Hausdorff distance
as a lower bound on the distortion of every correspondence. -/
theorem le_two_corrDist {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {a : ℝ≥0∞} (h : ∀ R : Set (X × Y), IsCorrespondence R → a ≤ edistortion R) :
    a ≤ 2 * correspondenceEGHDist X Y := by
  rw [correspondenceEGHDist_def, mul_comm, ENNReal.div_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]
  exact le_iInf₂ h

/-- The extended correspondence distance between two nonempty bounded spaces is finite. -/
theorem correspondenceEGHDist_ne_top {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    [Nonempty X] [Nonempty Y] [BoundedSpace X] [BoundedSpace Y] :
    correspondenceEGHDist X Y ≠ ⊤ := by
  let R : Set (X × Y) := Set.univ
  have hR : IsCorrespondence R := by
    constructor
    · intro x
      exact ⟨Classical.arbitrary Y, Set.mem_univ _⟩
    · intro y
      exact ⟨Classical.arbitrary X, Set.mem_univ _⟩
  have hd : edistortion R ≤ ediam (Set.univ : Set X) + ediam (Set.univ : Set Y) := by
    apply edistortion_le_iff.mpr
    intro p _ q _
    refine (edist_triangle (dist p.1 q.1) 0 (dist p.2 q.2)).trans ?_
    have hx := edist_le_ediam_of_mem (Set.mem_univ p.1) (Set.mem_univ q.1)
    have hy := edist_le_ediam_of_mem (Set.mem_univ p.2) (Set.mem_univ q.2)
    rw [edist_comm (0 : ℝ), edist_dist, edist_dist,
      Real.dist_eq, Real.dist_eq, sub_zero, sub_zero,
      abs_of_nonneg dist_nonneg, abs_of_nonneg dist_nonneg]
    rw [edist_dist] at hx hy
    exact add_le_add hx hy
  rw [correspondenceEGHDist_def]
  exact ENNReal.div_ne_top (ne_top_of_le_ne_top
    (ENNReal.add_ne_top.mpr ⟨BoundedSpace.bounded_univ.ediam_ne_top,
      BoundedSpace.bounded_univ.ediam_ne_top⟩) ((iInf₂_le R hR).trans hd)) two_ne_zero

/-- Any lower bound on distortion of maps from the second space to the first
gives a bound on twice their real Gromov–Hausdorff distance. -/
theorem le_ofReal_two_ghDist_of_maps {X Y : Type*}
    [MetricSpace X] [CompactSpace X] [Nonempty X] [MetricSpace Y] [CompactSpace Y] [Nonempty Y]
    {a : ℝ≥0∞} (h : ∀ f : Y → X, a ≤ mapEDistortion f) :
    a ≤ ENNReal.ofReal (2 * ghDist X Y) := by
  classical
  let R := optimalCorrespondence X Y
  have hR : IsCorrespondence R := isCorrespondence_optimalCorrespondence X Y
  let f : Y → X := fun y => (hR.exists_left y).choose
  have hf (y : Y) : (f y,y) ∈ R := (hR.exists_left y).choose_spec
  exact (h f).trans ((mapEDistortion_le_of_graph f hf).trans_eq (edistortion_optimalCorrespondence X Y))

theorem two_ghDist_ge_of_maps {X Y : Type*}
    [MetricSpace X] [CompactSpace X] [Nonempty X] [MetricSpace Y] [CompactSpace Y] [Nonempty Y]
    {a : ℝ} (h : ∀ f : Y → X, ENNReal.ofReal a ≤ mapEDistortion f) :
    a ≤ 2 * ghDist X Y :=
  (ENNReal.ofReal_le_ofReal_iff (mul_nonneg zero_le_two (show 0 ≤ ghDist X Y from dist_nonneg))).mp (le_ofReal_two_ghDist_of_maps h)

end GHSpheres

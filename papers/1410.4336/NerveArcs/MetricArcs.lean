module

public import NerveArcs.Arcs
public import NerveArcs.MetricModels

/-!
# Closed Čech and Vietoris–Rips complexes of circle samples

Every closed metric ball on `ℝ/ℤ` is an arc. Two balls of radius `r` meet exactly
when their centers are at distance at most `2r`. Thus the closed Vietoris–Rips
complex is the clique complex of the closed Čech nerve at half its scale, as used
in Corollary 9.6 of arXiv:1410.4336. The results include zero and large radii.
-/

@[expose] public section

noncomputable section

open Set AbstractSimplicialComplex

namespace NerveArcs

/-- Closed balls of every nonnegative radius are arcs on the circle of circumference one. -/
theorem isArc_closedBall (c : UnitAddCircle) (r : ℝ) (hr : 0 ≤ r) :
    IsArc (Metric.closedBall c r) := by
  obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective c
  exact ⟨Icc (b - r) (b + r), nonempty_Icc.mpr (by linarith), ordConnected_Icc,
    closedBall_eq_image_Icc b r⟩

/-- Equal-radius closed balls on the circle meet exactly at the distance threshold `2r`. -/
theorem closedBall_inter_nonempty_iff_dist_le (c d : UnitAddCircle) (r : ℝ) :
    (Metric.closedBall c r ∩ Metric.closedBall d r).Nonempty ↔ dist c d ≤ 2 * r := by
  constructor
  · rintro ⟨y, hyc, hyd⟩
    have hcy : dist c y ≤ r := by simpa only [Metric.mem_closedBall, dist_comm] using hyc
    have hdy : dist y d ≤ r := hyd
    linarith [dist_triangle c y d]
  · intro hcd
    obtain ⟨a, ha, hdist⟩ := TopComb.AddCircle.exists_coe_eq_sub d c
    have habs : |a| / 2 ≤ r := by rw [hdist, dist_comm]; linarith
    let y : UnitAddCircle := c + ((a / 2 : ℝ) : UnitAddCircle)
    refine ⟨y, ?_, ?_⟩
    · change dist (c + ((a / 2 : ℝ) : UnitAddCircle)) c ≤ r
      rw [dist_eq_norm, add_sub_cancel_left]
      refine (TopComb.AddCircle.norm_coe_le_abs _).trans ?_
      simpa only [abs_div, abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)] using habs
    · have he : y - d = ((-a / 2 : ℝ) : UnitAddCircle) := by
        dsimp only [y]
        have hd : d = c + (a : UnitAddCircle) := by rw [ha]; abel
        rw [hd, add_sub_add_left_eq_sub, ← AddCircle.coe_sub]
        congr 1
        ring
      rw [Metric.mem_closedBall, dist_eq_norm, he]
      refine (TopComb.AddCircle.norm_coe_le_abs _).trans ?_
      simpa only [abs_div, abs_neg, abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)] using habs

/-- The closed Čech complex is the nerve of the closed-ball arc family. -/
theorem closedCechComplex_eq_nerve {ι : Type*} (p : ι → UnitAddCircle) (r : ℝ)
    (hr : 0 ≤ r) :
    closedCechComplex p r hr =
      nerve (fun i => Metric.closedBall (p i) r) (fun i => ⟨p i,
        Metric.mem_closedBall_self hr⟩) := rfl

theorem closedCech_oneSkeleton_adj {ι : Type*} [DecidableEq ι]
    (p : ι → UnitAddCircle) (r : ℝ) (hr : 0 ≤ r) (i j : ι) :
    (closedCechComplex p r hr).oneSkeleton.Adj i j ↔ i ≠ j ∧ dist (p i) (p j) ≤ 2 * r := by
  rw [AbstractSimplicialComplex.oneSkeleton_adj]
  refine and_congr_right fun _ => ?_
  have hinter : (⋂ l ∈ ({i, j} : Finset ι), Metric.closedBall (p l) r) =
      Metric.closedBall (p i) r ∩ Metric.closedBall (p j) r := by
    ext x
    simp
  change (({i, j} : Finset ι).Nonempty ∧
    (⋂ l ∈ ({i, j} : Finset ι), Metric.closedBall (p l) r).Nonempty) ↔ _
  rw [hinter]
  simp only [Finset.insert_nonempty, true_and, closedBall_inter_nonempty_iff_dist_le]

/-- The closed Vietoris–Rips complex on a circle sample is the clique complex of its
closed Čech nerve at half the scale, for Corollary 9.6 of arXiv:1410.4336. -/
theorem closedRipsComplex_eq_clique_closedCech {ι : Type*} [DecidableEq ι]
    (p : ι → UnitAddCircle) (r : ℝ) (hr : 0 ≤ r) :
    closedRipsComplex p r hr = (closedCechComplex p (r / 2) (by positivity)).flagClosure := by
  apply AbstractSimplicialComplex.ext
  ext σ
  change σ ∈ closedRipsComplex p r hr ↔
    σ ∈ (closedCechComplex p (r / 2) (by positivity)).oneSkeleton.cliqueComplex
  rw [SimpleGraph.mem_cliqueComplex_iff]
  change (σ.Nonempty ∧ ∀ i ∈ σ, ∀ j ∈ σ, dist (p i) (p j) ≤ r) ↔ _
  constructor
  · rintro ⟨hne, hdist⟩
    refine ⟨hne, fun i hi j hj hij => ?_⟩
    rw [closedCech_oneSkeleton_adj]
    exact ⟨hij, by linarith [hdist i hi j hj]⟩
  · rintro ⟨hne, hcl⟩
    refine ⟨hne, fun i hi j hj => ?_⟩
    rcases eq_or_ne i j with rfl | hij
    · simpa using hr
    · have h := (closedCech_oneSkeleton_adj p (r / 2) (by positivity) i j).mp
        (hcl hi hj hij)
      linarith [h.2]

end NerveArcs

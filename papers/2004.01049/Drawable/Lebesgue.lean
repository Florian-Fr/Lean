module

public import Drawable.Defs
public import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Module

/-! # Lebesgue measurability of closed-disk drawings

The distance-one level set of any subset of the plane has measure zero. The Lebesgue density
theorem then proves the measurability assertion in Theorem 1.3 of arXiv:2004.01049.
-/

@[expose] public section

noncomputable section

open Set Metric Filter MeasureTheory
open scoped ENNReal Topology

namespace Drawable

private theorem volume_real_closedBall (x : P) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (closedBall x r) = r ^ 2 * Real.pi := by
  simp [measureReal_def, EuclideanSpace.volume_closedBall_fin_two,
    ENNReal.toReal_ofReal hr, Real.pi_nonneg]

private theorem distance_level_hole {A : Set P} (hA : A.Nonempty) {z : P}
    (hz : infDist z A = 1) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    ∃ b : P, closedBall b (r / 4) ⊆ closedBall z r ∧
      Disjoint (closedBall b (r / 4)) {x | infDist x A = 1} := by
  obtain ⟨a, ha, hza⟩ := exists_mem_closure_infDist_eq_dist hA z
  have hd : dist z a = 1 := hza.symm.trans hz
  let b := z + (r / 2) • (a - z)
  have hbz : dist b z = r / 2 := by
    rw [dist_eq_norm]
    dsimp [b]
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      ← dist_eq_norm, dist_comm, hd, mul_one]
  have hba : dist b a = 1 - r / 2 := by
    have heq : b - a = (1 - r / 2) • (z - a) := by
      dsimp [b]
      module
    rw [dist_eq_norm, heq, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by linarith), ← dist_eq_norm, hd, mul_one]
  refine ⟨b, ?_, disjoint_left.2 ?_⟩
  · intro x hx
    have hxb : dist x b ≤ r / 4 := hx
    have := dist_triangle x b z
    rw [hbz] at this
    change dist x z ≤ r
    linarith
  · intro x hx hxZ
    have hxb : dist x b ≤ r / 4 := hx
    have hxa := dist_triangle x b a
    rw [hba] at hxa
    have hinf : infDist x A ≤ dist x a := by
      rw [← infDist_closure]
      exact infDist_le_dist_of_mem ha
    change infDist x A = 1 at hxZ
    linarith

private theorem distance_level_ratio {A : Set P} (hA : A.Nonempty) {z : P}
    (hz : infDist z A = 1) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    volume.real ({x | infDist x A = 1} ∩ closedBall z r) /
      volume.real (closedBall z r) ≤ 15 / 16 := by
  obtain ⟨b, hb, hd⟩ := distance_level_hole hA hz hr hr1
  have hfin : volume (closedBall z r) ≠ ∞ := measure_closedBall_lt_top.ne
  have hsub : ({x | infDist x A = 1} ∩ closedBall z r) ∪ closedBall b (r / 4) ⊆
      closedBall z r := union_subset inter_subset_right hb
  have hdis : Disjoint ({x | infDist x A = 1} ∩ closedBall z r)
      (closedBall b (r / 4)) := (hd.mono_right inter_subset_left).symm
  have hsum := measureReal_mono (μ := volume) hsub hfin
  rw [measureReal_union hdis isClosed_closedBall.measurableSet
    (measure_ne_top_of_subset inter_subset_right hfin) measure_closedBall_lt_top.ne] at hsum
  rw [volume_real_closedBall b (by positivity), volume_real_closedBall z hr.le] at hsum
  rw [volume_real_closedBall z hr.le]
  apply (div_le_iff₀ (mul_pos (sq_pos_of_pos hr) Real.pi_pos)).2
  nlinarith

/-- The distance-one level set used in the proof of Theorem 1.3 of arXiv:2004.01049
has Lebesgue measure zero. -/
theorem volume_distance_level_one (A : Set P) :
    volume {x : P | infDist x A = 1} = 0 := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp
  let Z := {x : P | infDist x A = 1}
  have hZ : MeasurableSet Z :=
    (isClosed_eq (continuous_infDist_pt A) continuous_const).measurableSet
  apply measure_eq_zero_iff_ae_notMem.2
  filter_upwards [Besicovitch.ae_tendsto_measure_inter_div_of_measurableSet volume hZ]
    with z hz
  intro hzin
  have hz1 : infDist z A = 1 := hzin
  have hlim : Tendsto (fun r => volume.real (Z ∩ closedBall z r) /
      volume.real (closedBall z r)) (𝓝[>] 0) (𝓝 (1 : ℝ)) := by
    have ht := (ENNReal.tendsto_toReal (by simp : (1 : ℝ≥0∞) ≠ ∞)).comp
      (by simpa only [indicator_of_mem (show z ∈ Z from hzin), Pi.one_apply] using hz)
    simpa only [Function.comp_def, ENNReal.toReal_div, ENNReal.toReal_one,
      measureReal_def] using ht
  have hbound : ∀ᶠ r : ℝ in 𝓝[>] 0,
      volume.real (Z ∩ closedBall z r) / volume.real (closedBall z r) ≤ 15 / 16 := by
    filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with r hr
    exact distance_level_ratio hA hz1 hr.1 hr.2
  have := le_of_tendsto hlim hbound
  norm_num at this

/-- The closed-disk neighborhood differs from the open-disk neighborhood only on the
distance-one level set, in the proof of Theorem 1.3 of arXiv:2004.01049. -/
theorem Nle_sdiff_N_subset (A : Set P) :
    Nle A \ N A ⊆ {x | infDist x A = 1} := by
  intro x hx
  obtain ⟨a, ha, hxa⟩ := mem_Nle.1 hx.1
  have hA : A.Nonempty := ⟨a, ha⟩
  have hupper : infDist x A ≤ 1 := (infDist_le_dist_of_mem ha).trans hxa
  have hlower : 1 ≤ infDist x A := by
    rw [le_infDist hA]
    intro y hy
    by_contra h
    exact hx.2 (mem_N.2 ⟨y, hy, lt_of_not_ge h⟩)
  exact le_antisymm hupper hlower

/-- An arbitrary union of closed unit disks is a Lebesgue set, as required for
Theorem 1.3 of arXiv:2004.01049. No measurability hypothesis on its centers is needed. -/
theorem nullMeasurableSet_Nle (A : Set P) : NullMeasurableSet (Nle A) volume := by
  have hN : IsOpen (N A) := isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_ball
  have hnull : volume (Nle A \ N A) = 0 :=
    measure_mono_null (Nle_sdiff_N_subset A) (volume_distance_level_one A)
  have hsub : N A ⊆ Nle A := by
    intro x hx
    obtain ⟨a, ha, hxa⟩ := mem_N.1 hx
    exact mem_Nle.2 ⟨a, ha, hxa.le⟩
  rw [← union_sdiff_cancel hsub]
  exact hN.measurableSet.nullMeasurableSet.union_null hnull

/-- Every intermediate closed-disk drawing is a Lebesgue set, as in the proof of
Theorem 1.3 of arXiv:2004.01049. -/
theorem nullMeasurableSet_stageLe (w : ℕ → Set P) (n : ℕ) :
    NullMeasurableSet (stageLe w n) volume := by
  induction n with
  | zero => exact nullMeasurableSet_empty
  | succ n ih =>
    simp only [stageLe, stageWith]
    split_ifs
    · exact ih.union (nullMeasurableSet_Nle (w n))
    · exact ih.diff (nullMeasurableSet_Nle (w n))

/-- The measurability assertion of Theorem 1.3 of arXiv:2004.01049. -/
theorem DrawableLe.nullMeasurableSet {D : Set P} (hD : DrawableLe D) :
    NullMeasurableSet D volume := by
  obtain ⟨n, _, w, rfl⟩ := hD
  exact nullMeasurableSet_stageLe w n

end Drawable

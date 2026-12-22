module

public import TopComb.TransformationGroups.TwistedJoin
public import Mathlib.Topology.Metrizable.Basic
import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-!
# Metrizability of the Milnor join

For a metrizable label space the countable join embeds into a countable product of
metric spaces. At each slot we record its weight and its label's truncated distance
function scaled by the weight. The scaled coordinate is continuous even at zero weight,
and division by a positive weight recovers the distance function on the label chart.
No separability of the label space is required.
-/

@[expose] public section

noncomputable section

open Topology TopologicalSpace Function Set Filter

namespace TopComb.MilnorJoin

section Coordinates

variable {L : Type*} [MetricSpace L]

private def profile (x : L) : BoundedContinuousFunction L ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun y => min (dist x y) 1) (by fun_prop) 1
    (fun y => by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min dist_nonneg zero_le_one)]
      exact min_le_right _ _)

private theorem profile_norm (x : L) : ‖profile x‖ ≤ 1 := by
  refine (BoundedContinuousFunction.norm_le zero_le_one).mpr fun y => ?_
  change ‖min (dist x y) (1 : ℝ)‖ ≤ 1
  rw [Real.norm_eq_abs, abs_of_nonneg (le_min dist_nonneg zero_le_one)]
  exact min_le_right _ _

private theorem profile_continuous : Continuous (profile (L := L)) := by
  apply LipschitzWith.continuous (K := 1)
  refine LipschitzWith.mk_one fun x y =>
    (BoundedContinuousFunction.dist_le dist_nonneg).mpr fun z => ?_
  change dist (min (dist x z) 1) (min (dist y z) 1) ≤ dist x y
  have h := abs_le.mp (abs_dist_sub_le x y z)
  rw [Real.dist_eq, abs_le]
  simp only [min_def]
  split_ifs <;> constructor <;> linarith

private theorem profile_bound (x y : L) :
    min (dist x y) 1 ≤ dist (profile x) (profile y) := by
  have h := BoundedContinuousFunction.dist_coe_le_dist (f := profile x) (g := profile y) y
  change dist (min (dist x y) 1) (min (dist y y) 1) ≤ _ at h
  rwa [dist_self, min_eq_left zero_le_one, Real.dist_eq, sub_zero,
    abs_of_nonneg (le_min dist_nonneg zero_le_one)] at h

private theorem profile_injective : Injective (profile (L := L)) := by
  intro x y he
  have h := profile_bound x y
  rw [he, dist_self] at h
  by_contra hne
  exact (lt_min (dist_pos.mpr hne) zero_lt_one).not_ge h

private theorem continuous_of_profile {X : Type*} [TopologicalSpace X] {f : X → L}
    (h : Continuous fun x => profile (f x)) : Continuous f := by
  refine continuous_iff_continuousAt.mpr fun x => Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [Metric.tendsto_nhds.mp (h.tendsto x) _ (lt_min hε zero_lt_one)] with y hy
  exact ((min_lt_iff.mp ((profile_bound _ _).trans_lt hy)).resolve_right
    (not_lt.mpr (min_le_right _ _))).trans_le (min_le_left _ _)

private def weighted (n : ℕ) (x : MilnorJoin L) : BoundedContinuousFunction L ℝ :=
  if h : 0 < x.weight n then x.weight n • profile (x.label n h) else 0

private theorem weighted_norm (n : ℕ) (x : MilnorJoin L) : ‖weighted n x‖ ≤ x.weight n := by
  unfold weighted
  split
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (x.nonneg n)]
    exact mul_le_of_le_one_right (x.nonneg n) (profile_norm _)
  · simpa using x.nonneg n

private theorem continuous_weighted (n : ℕ) : Continuous (weighted (L := L) n) := by
  have hw := continuous_weight (L := L) n
  refine continuous_iff_continuousAt.mpr fun x => ?_
  by_cases hx : 0 < x.weight n
  · have hu : IsOpen {y : MilnorJoin L | 0 < y.weight n} := isOpen_lt continuous_const hw
    refine hu.continuousOn_iff.mp (continuousOn_iff_continuous_domRestrict.mpr ?_) hx
    exact ((hw.comp continuous_subtype_val).smul
      (profile_continuous.comp (continuous_label n))).congr fun y => by
        change _ = weighted n y.val
        rw [weighted, dite_eq_left y.2]
        rfl
  · have hz : x.weight n = 0 := le_antisymm (not_lt.mp hx) (x.nonneg _)
    rw [ContinuousAt, show weighted n x = 0 from dite_eq_right hx, tendsto_iff_norm_sub_tendsto_zero]
    simp only [sub_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) (weighted_norm n) (hz ▸ hw.tendsto x)

private def coords (x : MilnorJoin L) (n : ℕ) : ℝ × BoundedContinuousFunction L ℝ :=
  (x.weight n, weighted n x)

private theorem coords_continuous : Continuous (coords (L := L)) :=
  continuous_pi fun n => (continuous_weight n).prodMk (continuous_weighted n)

private theorem coords_label (x : MilnorJoin L) (n : ℕ) (hx : 0 < x.weight n) :
    (coords x n).1⁻¹ • (coords x n).2 = profile (x.label n hx) := by
  change (x.weight n)⁻¹ • weighted n x = _
  rw [weighted, dite_eq_left hx, inv_smul_smul₀ hx.ne']

private theorem coords_injective : Injective (coords (L := L)) := by
  intro x y he
  refine ext (fun n => congrArg Prod.fst (congrFun he n)) fun n hx hy => profile_injective ?_
  rw [← coords_label x n hx, ← coords_label y n hy, he]

private theorem coords_embedding : IsEmbedding (coords (L := L)) := by
  let e := Equiv.ofInjective (coords (L := L)) coords_injective
  have hc : Continuous e := coords_continuous.subtype_mk _
  have hs : Continuous e.symm := by
    have he : Continuous (coords ∘ e.symm) := by
      refine continuous_subtype_val.congr fun z => ?_
      exact (congrArg Subtype.val (e.apply_symm_apply z)).symm
    apply MilnorJoin.continuous
    · exact fun n => ((continuous_apply n).comp he).fst
    · intro n
      apply continuous_of_profile
      have h := ((continuous_apply n).comp he).comp
        (continuous_subtype_val (p := fun z => 0 < (e.symm z).weight n))
      exact ((h.fst.inv₀ (fun z => z.2.ne')).smul h.snd).congr fun z =>
        coords_label _ _ z.2
  exact IsEmbedding.subtypeVal.comp (IsEmbedding.of_leftInverse e.left_inv hs hc)

end Coordinates

/-- The Milnor join of countably many copies of any metrizable space is metrizable. -/
theorem metrizableSpace (L : Type*) [TopologicalSpace L] [MetrizableSpace L] :
    MetrizableSpace (MilnorJoin L) := by
  let := metrizableSpaceMetric L
  exact coords_embedding.metrizableSpace

end TopComb.MilnorJoin

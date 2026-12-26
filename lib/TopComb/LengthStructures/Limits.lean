module

public import TopComb.LengthStructures.Criteria
public import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Completions and uniform limits of length spaces

A complete space that is approximated by length spaces is a length space
(`isLengthSpace_of_approx`). In particular, a complete space that contains a length space as a dense
subspace is a length space (`isLengthSpace_of_isometry_of_denseRange`), and a complete distance that
is a uniform limit of intrinsic distances is intrinsic (`isLengthSpace_of_forall_edist_le`,
`isLengthSpace_of_tendstoUniformly`). On a compact space the limit distance is complete without
further assumptions (`isLengthSpace_of_compactSpace`). The proof uses the criterion by approximate
midpoints.

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, AMS, 2001, Exercises 2.4.18
  and 2.4.19.
-/

@[expose] public section

open Set Filter TauCeti
open scoped Topology ENNReal NNReal

namespace TopComb.LengthStructures

universe u

/-- **Approximation by length spaces.** Let `Y` be a complete extended metric space such that for
every `ε > 0` there are a length space `X` and a map `f : X → Y` that changes distances by at most
`ε` and whose image is `ε`-dense in `Y`. Then `Y` is a length space. -/
theorem isLengthSpace_of_approx {Y : Type*} [EMetricSpace Y] [CompleteSpace Y]
    (h : ∀ ε : ℝ≥0∞, 0 < ε → ∃ (X : Type u) (_ : EMetricSpace X) (_ : IsLengthSpace X) (f : X → Y),
      (∀ x x', edist (f x) (f x') ≤ edist x x' + ε ∧ edist x x' ≤ edist (f x) (f x') + ε) ∧
        ∀ y, ∃ x, edist (f x) y ≤ ε) :
    IsLengthSpace Y := by
  refine isLengthSpace_of_exists_edist_approx_half fun y y' hfin ε hε => ?_
  obtain ⟨η, hη, hηε, hη1⟩ : ∃ η : ℝ≥0∞, 0 < η ∧ 8 * η ≤ ε ∧ η ≠ ∞ := by
    refine ⟨min (ε / 8) 1, lt_min (ENNReal.div_pos hε.ne' ENNReal.ofNat_ne_top) one_pos,
      (mul_le_mul_right (min_le_left _ _) 8).trans_eq
        (ENNReal.mul_div_cancel (by norm_num) ENNReal.ofNat_ne_top),
      ((min_le_right _ _).trans_lt ENNReal.one_lt_top).ne⟩
  obtain ⟨X, _, _, f, hf, hdense⟩ := h η hη
  obtain ⟨a, ha⟩ := hdense y
  obtain ⟨b, hb⟩ := hdense y'
  have hab : edist a b ≤ edist y y' + 3 * η := by
    calc edist a b ≤ edist (f a) (f b) + η := (hf a b).2
      _ ≤ (edist (f a) y + edist y y' + edist y' (f b)) + η :=
          add_le_add (edist_triangle4 _ _ _ _) le_rfl
      _ ≤ (η + edist y y' + η) + η := by
          rw [edist_comm y' (f b)]
          gcongr
      _ = edist y y' + 3 * η := by ring
  have hfin' : edist a b ≠ ∞ := ne_top_of_le_ne_top (by finiteness) hab
  obtain ⟨m, ⟨h1, -⟩, h2, -⟩ := exists_edist_approx_half hfin' hη
  refine ⟨f m, ?_, ?_⟩
  · calc 2 * edist y (f m) ≤ 2 * (edist (f a) y + (edist a m + η)) := by
          gcongr
          exact (edist_triangle_left _ _ _).trans (add_le_add le_rfl (hf a m).1)
      _ = 2 * edist (f a) y + 2 * edist a m + 2 * η := by ring
      _ ≤ 2 * η + ((edist y y' + 3 * η) + η) + 2 * η := by
          gcongr
          exact h1.trans (add_le_add hab le_rfl)
      _ = edist y y' + 8 * η := by ring
      _ ≤ edist y y' + ε := by gcongr
  · calc 2 * edist (f m) y' ≤ 2 * ((edist m b + η) + edist (f b) y') := by
          gcongr
          exact (edist_triangle _ _ _).trans (add_le_add (hf m b).1 le_rfl)
      _ = 2 * edist m b + 2 * edist (f b) y' + 2 * η := by ring
      _ ≤ ((edist y y' + 3 * η) + η) + 2 * η + 2 * η := by
          gcongr
          exact h2.trans (add_le_add hab le_rfl)
      _ = edist y y' + 8 * η := by ring
      _ ≤ edist y y' + ε := by gcongr

/-- **The completion of a length space is a length space** (D. Burago, Y. Burago, S. Ivanov,
*A Course in Metric Geometry*, 2001, Exercise 2.4.18): a complete extended metric space that
contains a length space isometrically as a dense subspace is a length space. -/
theorem isLengthSpace_of_isometry_of_denseRange {X : Type u} {Y : Type*} [EMetricSpace X]
    [IsLengthSpace X] [EMetricSpace Y] [CompleteSpace Y] {f : X → Y} (hf : Isometry f)
    (hd : DenseRange f) : IsLengthSpace Y := by
  refine isLengthSpace_of_approx fun ε hε => ⟨X, inferInstance, inferInstance, f, fun x x' => ?_,
    fun y => ?_⟩
  · rw [hf.edist_eq]
    exact ⟨le_self_add, le_self_add⟩
  · obtain ⟨x, hx⟩ := hd.exists_mem_open Metric.isOpen_eball ⟨y, Metric.mem_eball_self hε⟩
    exact ⟨x, hx.le⟩

/-- **Uniform limits of intrinsic distances.** A complete distance `d` on `X` that is approximated
uniformly by intrinsic distances `d'` on `X` is intrinsic. No relation between the topologies is
assumed. -/
theorem isLengthSpace_of_forall_edist_le {X : Type*} (d : EMetricSpace X)
    (hc : @CompleteSpace X d.toUniformSpace)
    (h : ∀ ε : ℝ≥0∞, 0 < ε → ∃ d' : EMetricSpace X, @IsLengthSpace X d'.toPseudoEMetricSpace ∧
      ∀ x y, d'.edist x y ≤ d.edist x y + ε ∧ d.edist x y ≤ d'.edist x y + ε) :
    @IsLengthSpace X d.toPseudoEMetricSpace := by
  refine @isLengthSpace_of_approx X d hc fun ε hε => ?_
  obtain ⟨d', hd', hε'⟩ := h ε hε
  refine ⟨X, d', hd', id, fun x y => ⟨(hε' x y).2, (hε' x y).1⟩, fun y => ⟨y, ?_⟩⟩
  exact (d.edist_self y).trans_le zero_le

/-- **Uniform limits on compact spaces** (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric
Geometry*, 2001, Exercise 2.4.19). Let `X` be a compact topological space and let `d` be an extended
metric on `X` that is approximated uniformly by intrinsic metrics `d'` which induce the topology of
`X`. Then `d` is intrinsic. -/
theorem isLengthSpace_of_compactSpace {X : Type*} [τ : TopologicalSpace X] [CompactSpace X]
    (d : EMetricSpace X)
    (h : ∀ ε : ℝ≥0∞, 0 < ε → ∃ d' : EMetricSpace X, d'.toUniformSpace.toTopologicalSpace = τ ∧
      @IsLengthSpace X d'.toPseudoEMetricSpace ∧
        ∀ x y, d'.edist x y ≤ d.edist x y + ε ∧ d.edist x y ≤ d'.edist x y + ε) :
    @IsLengthSpace X d.toPseudoEMetricSpace := by
  -- The identity from `X` to `X` with the distance `d` is continuous.
  have hcont : @Continuous X X τ d.toUniformSpace.toTopologicalSpace id := by
    refine (@continuous_iff_continuousAt X X τ d.toUniformSpace.toTopologicalSpace id).2 fun x => ?_
    refine (@EMetric.tendsto_nhds X X d.toPseudoEMetricSpace _ id x).2 fun ε hε => ?_
    obtain ⟨d', rfl, -, hd'⟩ := h (min (ε / 2) 1) (lt_min (ENNReal.half_pos hε.ne') one_pos)
    have h1 : min (ε / 2) 1 ≠ ∞ := ((min_le_right _ _).trans_lt ENNReal.one_lt_top).ne
    filter_upwards [@Metric.eball_mem_nhds X d'.toPseudoEMetricSpace x _
      (ENNReal.half_pos hε.ne')] with y hy
    have hy' : d'.edist y x < ε / 2 := hy
    calc d.edist y x ≤ d'.edist y x + min (ε / 2) 1 := (hd' y x).2
      _ < ε / 2 + min (ε / 2) 1 := ENNReal.add_lt_add_right h1 hy'
      _ ≤ ε / 2 + ε / 2 := add_le_add le_rfl (min_le_left _ _)
      _ = ε := ENNReal.add_halves ε
  have hcomp : @CompactSpace X d.toUniformSpace.toTopologicalSpace := by
    have := @IsCompact.image X X τ d.toUniformSpace.toTopologicalSpace univ id isCompact_univ hcont
    rw [image_id] at this
    exact @CompactSpace.mk X d.toUniformSpace.toTopologicalSpace this
  exact isLengthSpace_of_forall_edist_le d (@complete_of_compact X d.toUniformSpace hcomp)
    fun ε hε => (h ε hε).imp fun _ hd' => hd'.2

/-- Uniform convergence of metrics, as functions on `X × X`, gives approximation of the extended
distances. -/
theorem eventually_edist_le_of_tendstoUniformly {X ι : Type*} {l : Filter ι} (d : MetricSpace X)
    (d' : ι → MetricSpace X)
    (h : TendstoUniformly (fun i (p : X × X) => (d' i).dist p.1 p.2) (fun p => d.dist p.1 p.2) l)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ x y, (d' i).toEMetricSpace.edist x y ≤ d.toEMetricSpace.edist x y + ε ∧
      d.toEMetricSpace.edist x y ≤ (d' i).toEMetricSpace.edist x y + ε := by
  obtain ⟨r, hr, hrε⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hε
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  filter_upwards [Metric.tendstoUniformly_iff.1 h r hr0] with i hi x y
  have h1 := hi (x, y)
  rw [Real.dist_eq, abs_lt] at h1
  have key {a b : ℝ} (hb : 0 ≤ b) (hab : a ≤ b + (r : ℝ)) :
      ENNReal.ofReal a ≤ ENNReal.ofReal b + ε := by
    refine (ENNReal.ofReal_le_ofReal hab).trans ?_
    rw [ENNReal.ofReal_add hb r.coe_nonneg, ENNReal.ofReal_coe_nnreal]
    exact add_le_add le_rfl hrε.le
  have e1 : (d' i).toEMetricSpace.edist x y = ENNReal.ofReal ((d' i).dist x y) :=
    (d' i).edist_dist x y
  have e2 : d.toEMetricSpace.edist x y = ENNReal.ofReal (d.dist x y) := d.edist_dist x y
  rw [e1, e2]
  exact ⟨key (@dist_nonneg X d.toPseudoMetricSpace x y) (by linarith [h1.1]),
    key (@dist_nonneg X (d' i).toPseudoMetricSpace x y) (by linarith [h1.2])⟩

/-- If metrics `d' i` of length spaces on `X` converge uniformly to a complete metric `d`, then `d`
is the metric of a length space. -/
theorem isLengthSpace_of_tendstoUniformly {X ι : Type*} {l : Filter ι} [l.NeBot] (d : MetricSpace X)
    (hc : @CompleteSpace X d.toUniformSpace) (d' : ι → MetricSpace X)
    (hd' : ∀ᶠ i in l, @IsLengthSpace X (d' i).toPseudoMetricSpace.toPseudoEMetricSpace)
    (h : TendstoUniformly (fun i (p : X × X) => (d' i).dist p.1 p.2) (fun p => d.dist p.1 p.2) l) :
    @IsLengthSpace X d.toPseudoMetricSpace.toPseudoEMetricSpace := by
  refine isLengthSpace_of_forall_edist_le d.toEMetricSpace hc fun ε hε => ?_
  obtain ⟨i, hi, hi'⟩ := (hd'.and (eventually_edist_le_of_tendstoUniformly d d' h hε)).exists
  exact ⟨(d' i).toEMetricSpace, hi, hi'⟩

end TopComb.LengthStructures

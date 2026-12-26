module

public import TopComb.LengthStructures.Overview
public import TopComb.MetricGluing.DisjointUnion
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Instances.CantorSet
import TopComb.MetricCurves.FinslerLength
import TopComb.ModelSpaces.RemovedDiscs
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Topology.Separation.CompletelyRegular

/-!
# Chapter 2, Section 3: examples of induced intrinsic metrics

D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, Section 2.3, pp. 35–37.

The space with the induced intrinsic metric of `X` is `(ofMetric X).Space`, with the identity map
`(ofMetric X).toSpace`; its distance is `intrinsicEDist`.
-/

@[expose] public section

open Set Filter TauCeti TopComb.LengthStructures TopComb.MetricGluing
open scoped Topology ENNReal NNReal

namespace MetricGeometry

/-! ### The length is not continuous -/

/-- **Remark 2.3.5** (p. 35): the length is not continuous. The diagonal of the unit square is the
uniform limit of stairs of length `2`, with the same end points; its length is `√2`. -/
theorem remark_2_3_5 : ∃ σ : ℕ → ℝ → EuclideanSpace ℝ (Fin 2),
    (∀ n, ContinuousOn (σ n) (Icc 0 1) ∧ σ n 0 = 0 ∧ σ n 1 = !₂[1, 1] ∧
      eVariationOn (σ n) (Icc 0 1) = 2) ∧
    TendstoUniformlyOn σ (fun t => t • !₂[1, 1]) atTop (Icc 0 1) ∧
    eVariationOn (fun t : ℝ => t • (!₂[1, 1] : EuclideanSpace ℝ (Fin 2))) (Icc 0 1) =
      ENNReal.ofReal √2 := by
  obtain ⟨σ, hσ, h⟩ := TopComb.MetricCurves.exists_stairs
    (F := fun v : EuclideanSpace ℝ (Fin 2) => ‖v‖ₑ) (fun k v => eNorm_smul k v)
    (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) !₂[0, 1]
  have hsum : (!₂[1, 0] + !₂[0, 1] : EuclideanSpace ℝ (Fin 2)) = !₂[1, 1] := by
    ext i
    fin_cases i <;> simp
  have h1 : ‖(!₂[1, 0] : EuclideanSpace ℝ (Fin 2))‖ₑ = 1 := by
    rw [← ofReal_norm]
    simp [EuclideanSpace.norm_eq]
  have h2 : ‖(!₂[0, 1] : EuclideanSpace ℝ (Fin 2))‖ₑ = 1 := by
    rw [← ofReal_norm]
    simp [EuclideanSpace.norm_eq]
  rw [hsum] at h hσ
  refine ⟨σ, fun n => ⟨(hσ n).1.continuousOn, (hσ n).2.1, (hσ n).2.2.1, ?_⟩, h, ?_⟩
  · rw [(hσ n).1.eVariationOn_eq, (hσ n).2.2.2, h1, h2, one_add_one_eq_two]
  · have hadm : IsPiecewiseC1 (fun t : ℝ => t • (!₂[1, 1] : EuclideanSpace ℝ (Fin 2))) 0 1 :=
      .of zero_le_one (by fun_prop)
    rw [hadm.eVariationOn_eq]
    have hd (t : ℝ) : deriv (fun t : ℝ => t • (!₂[1, 1] : EuclideanSpace ℝ (Fin 2))) t =
        !₂[1, 1] := by
      have := ((hasDerivAt_id t).smul_const (!₂[1, 1] : EuclideanSpace ℝ (Fin 2))).deriv
      rwa [one_smul] at this
    simp only [hd]
    rw [MeasureTheory.setLIntegral_const, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one, mul_one,
      ← ofReal_norm]
    congr 1
    simp [EuclideanSpace.norm_eq, one_add_one_eq_two]

/-! ### Maps with a quadratic estimate are constant on rectifiable curves -/

/-- Let `γ` be a continuous curve of finite length. If the distances of the values of `h` are at
most a constant times the squares of the distances of the values of `γ`, then `h` has the same value
at the end points. -/
theorem eq_of_edist_le_mul_sq {X Y : Type*} [PseudoEMetricSpace X] [EMetricSpace Y] {γ : ℝ → X}
    {h : ℝ → Y} {a b : ℝ} (hab : a ≤ b) (hγ : ContinuousOn γ (Icc a b))
    (hlen : eVariationOn γ (Icc a b) ≠ ∞) {C : ℝ≥0}
    (hh : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, edist (h s) (h t) ≤ C * edist (γ s) (γ t) ^ 2) :
    h a = h b := by
  rw [← edist_eq_zero]
  refine nonpos_iff_eq_zero.1 (le_of_forall_pos_le_add fun ε hε => ?_)
  rw [zero_add]
  -- a small bound `r` for the steps
  obtain ⟨r, hr, hrε⟩ : ∃ r : ℝ≥0∞, 0 < r ∧ C * (r * eVariationOn γ (Icc a b)) ≤ ε := by
    have hK : (C : ℝ≥0∞) * eVariationOn γ (Icc a b) ≠ ∞ := ENNReal.mul_ne_top (by simp) hlen
    refine ⟨ε / (C * eVariationOn γ (Icc a b)), ENNReal.div_pos hε.ne' hK, ?_⟩
    rw [mul_left_comm, mul_comm]
    exact ENNReal.mul_div_le
  obtain ⟨δ, hδ, hδr⟩ := EMetric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous hγ) r hr
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ENNReal.ofReal ((b - a) / (n + 1)) < δ := by
    have h1 : Tendsto (fun n : ℕ => (b - a) * (1 / ((n : ℝ) + 1))) atTop (𝓝 ((b - a) * 0)) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.const_mul _
    have h2 := (ENNReal.continuous_ofReal.tendsto _).comp h1
    rw [mul_zero, ENNReal.ofReal_zero] at h2
    obtain ⟨n, hn⟩ := (h2.eventually_lt_const hδ).exists
    exact ⟨n, by simpa only [Function.comp, mul_one_div] using hn⟩
  let u : ℕ → ℝ := fun i => a + i * ((b - a) / (n + 1))
  have hstep : 0 ≤ (b - a) / (n + 1) := div_nonneg (sub_nonneg.2 hab) (by positivity)
  have hu : Monotone u := fun i j hij => by
    simp only [u]
    gcongr
  have hu0 : u 0 = a := by simp [u]
  have hun : u (n + 1) = b := by
    simp only [u]
    push_cast
    field_simp
    ring
  have hmem {i : ℕ} (hi : i ≤ n + 1) : u i ∈ Icc a b :=
    ⟨hu0 ▸ hu (Nat.zero_le i), hun ▸ hu hi⟩
  have hsum : ∑ i ∈ Finset.range (n + 1), edist (γ (u i)) (γ (u (i + 1))) ≤
      eVariationOn γ (Icc a b) := by
    simp only [edist_comm (γ (u _)) (γ (u (_ + 1)))]
    exact eVariationOn.sum_le_of_monotoneOn_Iic (hu.monotoneOn _) fun i hi => hmem hi
  calc edist (h a) (h b) = edist (h (u 0)) (h (u (n + 1))) := by rw [hu0, hun]
    _ ≤ ∑ i ∈ Finset.range (n + 1), edist (h (u i)) (h (u (i + 1))) :=
      edist_le_range_sum_edist (fun i => h (u i)) (n + 1)
    _ ≤ ∑ i ∈ Finset.range (n + 1), C * (r * edist (γ (u i)) (γ (u (i + 1)))) := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hi' := Finset.mem_range.1 hi
      refine (hh _ (hmem hi'.le) _ (hmem hi')).trans ?_
      gcongr
      rw [sq]
      gcongr
      refine (hδr (hmem hi'.le) (hmem hi') ?_).le
      rw [edist_dist, dist_comm, Real.dist_eq]
      have : u (i + 1) - u i = (b - a) / (n + 1) := by
        simp only [u]
        push_cast
        ring
      rwa [this, abs_of_nonneg hstep]
    _ ≤ C * (r * eVariationOn γ (Icc a b)) := by
      rw [← Finset.mul_sum, ← Finset.mul_sum]
      gcongr
    _ ≤ ε := hrε

/-! ### Exercise 2.3.7 -/

private theorem sqrt_add_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : √(a + b) ≤ √a + √b := by
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sqrt_nonneg a, Real.sqrt_nonneg b,
    mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)]

/-- The plane with the metric `|x₁ - x₂| + √|y₁ - y₂|` of Exercise 2.3.7. -/
@[ext]
structure SqrtPlane where
  /-- The first coordinate. -/
  x : ℝ
  /-- The second coordinate. -/
  y : ℝ

namespace SqrtPlane

noncomputable instance : MetricSpace SqrtPlane where
  dist p q := |p.x - q.x| + √|p.y - q.y|
  dist_self p := by simp
  dist_comm p q := by rw [abs_sub_comm p.x, abs_sub_comm p.y]
  dist_triangle p q r := by
    have h1 := abs_sub_le p.x q.x r.x
    have h2 : √|p.y - r.y| ≤ √|p.y - q.y| + √|q.y - r.y| :=
      (Real.sqrt_le_sqrt (abs_sub_le p.y q.y r.y)).trans
        (sqrt_add_le (abs_nonneg _) (abs_nonneg _))
    linarith
  eq_of_dist_eq_zero {p q} h := by
    have h1 := abs_nonneg (p.x - q.x)
    have h2 := Real.sqrt_nonneg |p.y - q.y|
    have h : |p.x - q.x| + √|p.y - q.y| = 0 := h
    refine SqrtPlane.ext (sub_eq_zero.1 (abs_eq_zero.1 (by linarith))) ?_
    have h3 : √|p.y - q.y| = 0 := by linarith
    rw [Real.sqrt_eq_zero (abs_nonneg _), abs_eq_zero] at h3
    exact sub_eq_zero.1 h3

theorem dist_def (p q : SqrtPlane) : dist p q = |p.x - q.x| + √|p.y - q.y| := rfl

/-- The horizontal lines are embedded isometrically. -/
theorem isometry_line (y : ℝ) : Isometry fun x : ℝ => SqrtPlane.mk x y :=
  Isometry.of_dist_eq fun s t => by simp [dist_def, Real.dist_eq]

end SqrtPlane

/-- **Exercise 2.3.7** (p. 36): the intrinsic metric induced by `|x₁ - x₂| + √|y₁ - y₂|` is
`|x₁ - x₂|` for points with `y₁ = y₂`, and infinite for the other pairs of points. -/
theorem exercise_2_3_7 (p q : SqrtPlane) :
    intrinsicEDist p q = if p.y = q.y then ENNReal.ofReal |p.x - q.x| else ∞ := by
  split_ifs with h
  · have hd : edist p q = ENNReal.ofReal |p.x - q.x| := by
      rw [edist_dist, SqrtPlane.dist_def, h]
      simp
    refine le_antisymm ?_ (hd ▸ edist_le_intrinsicEDist p q)
    have h1 := intrinsicEDist_le_of_lipschitzWith_one
      (SqrtPlane.isometry_line q.y).lipschitzWith p.x q.x
    have h2 : IsLengthSpace ℝ := inferInstance
    rw [← isLengthSpace_iff_edist_eq_intrinsicEDist.1 h2, edist_dist, Real.dist_eq] at h1
    have hp : p = ⟨p.x, q.y⟩ := SqrtPlane.ext rfl h
    rw [hp]
    exact h1
  · by_contra hfin
    obtain ⟨γ, hγ⟩ := intrinsicEDist_lt_iff.1 (lt_top_iff_ne_top.2 hfin)
    rw [← γ.eVariationOn_extend] at hγ
    refine h ?_
    have h1 := eq_of_edist_le_mul_sq (h := fun t => (γ.extend t).y) (C := 1) zero_le_one
      γ.continuous_extend.continuousOn hγ.ne fun s _ t _ => ?_
    · simpa using h1
    · rw [ENNReal.coe_one, one_mul, edist_dist, edist_dist, Real.dist_eq,
        ← ENNReal.ofReal_pow dist_nonneg, SqrtPlane.dist_def]
      refine ENNReal.ofReal_le_ofReal ?_
      nlinarith [Real.sq_sqrt (abs_nonneg ((γ.extend s).y - (γ.extend t).y)),
        Real.sqrt_nonneg |(γ.extend s).y - (γ.extend t).y|,
        abs_nonneg ((γ.extend s).x - (γ.extend t).x)]

/-- **Exercise 2.3.7** (p. 36), the answer: the space with the induced intrinsic metric is isometric
to the disjoint union of real lines, one for each `y : ℝ`, with infinite distances between points of
different lines. -/
noncomputable def exercise_2_3_7_lines :
    DisjointUnion (fun _ : ℝ => ℝ) ≃ᵢ (ofMetric SqrtPlane).Space where
  toFun p := (ofMetric SqrtPlane).toSpace ⟨p.2, p.1⟩
  invFun p := .mk ((ofMetric SqrtPlane).toSpace.symm p).y ((ofMetric SqrtPlane).toSpace.symm p).x
  left_inv _ := rfl
  right_inv _ := rfl
  isometry_toFun p q := by
    obtain ⟨y, x⟩ := p
    obtain ⟨y', x'⟩ := q
    change (ofMetric SqrtPlane).pathEDist ⟨x, y⟩ ⟨x', y'⟩ =
      edist (DisjointUnion.mk (X := fun _ : ℝ => ℝ) y x) (DisjointUnion.mk y' x')
    rw [pathEDist_ofMetric, exercise_2_3_7]
    by_cases h : y = y'
    · subst h
      rw [ite_eq_left rfl, DisjointUnion.edist_mk, edist_dist, Real.dist_eq]
    · rw [ite_eq_right h, DisjointUnion.edist_mk_of_ne h]

/-! ### Exercises 2.3.8 and 2.3.9: cones over totally disconnected sets -/

/-- The union of the segments from `(0, 1)` to the points `(t, 0)`, `t ∈ T`. -/
def segmentFan (T : Set ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  ⋃ t ∈ T, segment ℝ !₂[0, 1] !₂[t, 0]

/-- The point `(t, 0)` of the fan. -/
def segmentFan.base {T : Set ℝ} (t : T) : segmentFan T :=
  ⟨!₂[(t : ℝ), 0], mem_iUnion₂.2 ⟨t, t.2, right_mem_segment ℝ _ _⟩⟩

theorem segmentFan.apex_mem {T : Set ℝ} (hT : T.Nonempty) : !₂[0, 1] ∈ segmentFan T :=
  mem_iUnion₂.2 ⟨hT.some, hT.some_mem, left_mem_segment ℝ _ _⟩

theorem mem_segmentFan_iff {T : Set ℝ} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ segmentFan T ↔ ∃ t ∈ T, ∃ s ∈ Icc (0 : ℝ) 1, p 0 = s * t ∧ p 1 = 1 - s := by
  simp only [segmentFan, mem_iUnion₂, segment_eq_image', mem_image, exists_prop]
  refine exists_congr fun t => and_congr_right fun _ => exists_congr fun s =>
    and_congr_right fun _ => ⟨?_, fun ⟨h0, h1⟩ => ?_⟩
  · rintro rfl
    simp [sub_eq_add_neg]
  · ext i
    fin_cases i
    · simp [h0]
    · simp [h1, sub_eq_add_neg]

/-- A curve in the fan over a totally disconnected set that joins two different points `(s, 0)` and
`(t, 0)` passes through `(0, 1)`. -/
theorem segmentFan.exists_eq_apex {T : Set ℝ} (hT : IsTotallyDisconnected T) {s t : T} (hst : s ≠ t)
    {γ : ℝ → segmentFan T} (hγ : IsCurveJoining γ (base s) (base t)) :
    ∃ r ∈ Icc (0 : ℝ) 1, (γ r : EuclideanSpace ℝ (Fin 2)) = !₂[0, 1] := by
  by_contra! hne
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun p => p 0 / (1 - p 1)
  have hne' {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) : 1 - (γ r : EuclideanSpace ℝ (Fin 2)) 1 ≠ 0 := by
    intro h
    obtain ⟨u, -, v, -, h0, h1⟩ := mem_segmentFan_iff.1 (γ r).2
    refine hne r hr ?_
    have hv : v = 0 := by linarith
    ext i
    fin_cases i
    · simpa [hv] using h0
    · simpa [hv] using h1
  have hcont : ContinuousOn (fun r => (γ r : EuclideanSpace ℝ (Fin 2))) (Icc 0 1) :=
    continuous_subtype_val.comp_continuousOn hγ.continuousOn
  have hc0 (i : Fin 2) : ContinuousOn (fun r => (γ r : EuclideanSpace ℝ (Fin 2)) i) (Icc 0 1) :=
    (show Continuous fun p : EuclideanSpace ℝ (Fin 2) => p i by fun_prop).comp_continuousOn hcont
  have hf : ContinuousOn (fun r => f (γ r)) (Icc 0 1) :=
    (hc0 0).div (continuousOn_const.sub (hc0 1)) fun r hr => hne' hr
  have hsub : (fun r => f (γ r)) '' Icc 0 1 ⊆ T := by
    rintro _ ⟨r, hr, rfl⟩
    obtain ⟨u, hu, v, -, h0, h1⟩ := mem_segmentFan_iff.1 (γ r).2
    have hv : v ≠ 0 := by
      have := hne' hr
      rwa [h1, sub_sub_cancel] at this
    simp only [f]
    rwa [h0, h1, sub_sub_cancel, mul_div_cancel_left₀ _ hv]
  have h := hT _ hsub (isPreconnected_Icc.image _ hf)
    (mem_image_of_mem _ (left_mem_Icc.2 zero_le_one))
    (mem_image_of_mem _ (right_mem_Icc.2 zero_le_one))
  simp only [hγ.source, hγ.target] at h
  exact hst (Subtype.ext (by simpa [f, base] using h))

theorem edist_apex_base (t : ℝ) : 1 ≤ edist (!₂[0, 1] : EuclideanSpace ℝ (Fin 2)) !₂[t, 0] := by
  rw [edist_dist, ← ENNReal.ofReal_one]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  refine Real.le_sqrt_of_sq_le ?_
  simp [Real.dist_eq, sq_nonneg]

/-- The intrinsic distance of two different points `(s, 0)` and `(t, 0)` of the fan over a totally
disconnected set is at least `2`. -/
theorem segmentFan.two_le_intrinsicEDist {T : Set ℝ} (hT : IsTotallyDisconnected T) {s t : T}
    (hst : s ≠ t) : 2 ≤ intrinsicEDist (base s) (base t) := by
  rw [intrinsicEDist_eq_iInf_isCurveJoining]
  refine le_iInf₂ fun γ hγ => ?_
  obtain ⟨r, hr, h⟩ := exists_eq_apex hT hst hγ
  refine le_trans ?_ (edist_add_edist_le_eVariationOn hr)
  rw [Subtype.edist_eq, Subtype.edist_eq, h, hγ.source, hγ.target]
  refine one_add_one_eq_two.symm.trans_le (add_le_add ?_ (edist_apex_base _))
  rw [edist_comm]
  exact edist_apex_base _

/-- Each point of the fan has a finite intrinsic distance from `(0, 1)`. -/
theorem segmentFan.intrinsicEDist_apex_ne_top {T : Set ℝ} (hT : T.Nonempty) (p : segmentFan T) :
    intrinsicEDist ⟨!₂[0, 1], apex_mem hT⟩ p ≠ ∞ := by
  refine ((TopComb.ModelSpaces.intrinsicEDist_le_of_segment_subset ?_).trans_lt
    (edist_lt_top _ _)).ne
  obtain ⟨t, ht, hp⟩ := mem_iUnion₂.1 p.2
  exact ((convex_segment _ _).segment_subset (left_mem_segment ℝ _ _) hp).trans
    (subset_biUnion_of_mem (u := fun t => segment ℝ (!₂[0, 1] : EuclideanSpace ℝ (Fin 2)) !₂[t, 0])
      ht)

/-- The fan over a compact set is compact in the plane. -/
theorem segmentFan.isCompact {T : Set ℝ} (hT : IsCompact T) : IsCompact (segmentFan T) := by
  have h : segmentFan T =
      (fun p : ℝ × ℝ => (!₂[p.1 * p.2, 1 - p.1] : EuclideanSpace ℝ (Fin 2))) '' Icc 0 1 ×ˢ T := by
    ext p
    rw [mem_segmentFan_iff]
    constructor
    · rintro ⟨t, ht, s, hs, h0, h1⟩
      refine ⟨(s, t), ⟨hs, ht⟩, ?_⟩
      ext i
      fin_cases i
      · exact h0.symm
      · exact h1.symm
    · rintro ⟨⟨s, t⟩, ⟨hs, ht⟩, rfl⟩
      exact ⟨t, ht, s, hs, rfl, rfl⟩
  rw [h]
  exact (isCompact_Icc.prod hT).image (by fun_prop)

theorem segmentFan.isConnected {T : Set ℝ} (hT : T.Nonempty) : IsConnected (segmentFan T) := by
  have h : StarConvex ℝ !₂[0, 1] (segmentFan T) := starConvex_iUnion₂ fun t _ =>
    (convex_segment _ _).starConvex (left_mem_segment ℝ _ _)
  exact (h.isPathConnected (apex_mem hT)).isConnected

/-- For the induced intrinsic metric the fan is connected. -/
theorem segmentFan.connectedSpace {T : Set ℝ} (hT : T.Nonempty) :
    ConnectedSpace (ofMetric (segmentFan T)).Space := by
  let p := (ofMetric (segmentFan T)).toSpace ⟨!₂[0, 1], apex_mem hT⟩
  have h : Metric.eball p ∞ = univ := by
    refine eq_univ_of_forall fun q => ?_
    rw [Metric.mem_eball, edist_comm, lt_top_iff_ne_top]
    exact (pathEDist_ofMetric _ _).trans_ne (intrinsicEDist_apex_ne_top hT _)
  have := (isPathConnected_eball p ENNReal.zero_lt_top).isConnected
  rw [h] at this
  exact connectedSpace_iff_univ.2 this

/-- Infinitely many points of the fan with pairwise distances at least `2` do not converge. -/
theorem segmentFan.not_tendsto {T : Set ℝ} (hT : IsTotallyDisconnected T) {t : ℕ → T}
    (ht : Function.Injective t) (p : (ofMetric (segmentFan T)).Space) :
    ¬Tendsto (fun n => (ofMetric (segmentFan T)).toSpace (base (t n))) atTop (𝓝 p) := by
  intro h
  obtain ⟨N, hN⟩ := EMetric.cauchySeq_iff.1 h.cauchySeq 2 two_pos
  refine (hN N le_rfl (N + 1) (Nat.le_succ N)).not_ge ?_
  rw [LengthStructure.edist_toSpace, pathEDist_ofMetric]
  exact two_le_intrinsicEDist hT (ht.ne (Nat.succ_ne_self N).symm)

/-- For the induced intrinsic metric the fan over an infinite totally disconnected set is not
compact. -/
theorem segmentFan.not_compactSpace {T : Set ℝ} (hT : IsTotallyDisconnected T) (hinf : T.Infinite) :
    ¬CompactSpace (ofMetric (segmentFan T)).Space := by
  intro _
  have := hinf.to_subtype
  let t := Infinite.natEmbedding T
  obtain ⟨p, -, φ, hφ, hp⟩ := (isCompact_univ (X := (ofMetric (segmentFan T)).Space)).tendsto_subseq
    (x := fun n => (ofMetric (segmentFan T)).toSpace (base (t n))) fun n => mem_univ _
  exact not_tendsto hT (t := t ∘ φ) (t.injective.comp hφ.injective) p hp

/-- **Exercise 2.3.8** (p. 36): let `U` be the union of the segments from `(0, 1)` to `(1 / n, 0)`,
`n ≥ 1`, and to `(0, 0)`. The points `(1 / n, 0)` converge to `(0, 0)` in the plane; their pairwise
distances for the induced intrinsic metric are at least `2`, and they do not converge for this
metric. -/
theorem exercise_2_3_8 : ∃ (T : Set ℝ) (t : ℕ → T) (t₀ : T),
    segmentFan T = (⋃ n : ℕ, segment ℝ !₂[0, 1] !₂[1 / ((n : ℝ) + 1), 0]) ∪
      segment ℝ !₂[0, 1] !₂[0, 0] ∧
    (∀ n, (segmentFan.base (t n) : EuclideanSpace ℝ (Fin 2)) = !₂[1 / ((n : ℝ) + 1), 0]) ∧
    (segmentFan.base t₀ : EuclideanSpace ℝ (Fin 2)) = !₂[0, 0] ∧
    Tendsto (fun n => segmentFan.base (t n)) atTop (𝓝 (segmentFan.base t₀)) ∧
    (∀ m n, m ≠ n → 2 ≤ intrinsicEDist (segmentFan.base (t m)) (segmentFan.base (t n))) ∧
    ∀ p, ¬Tendsto (fun n => (ofMetric (segmentFan T)).toSpace (segmentFan.base (t n))) atTop
      (𝓝 p) := by
  let T : Set ℝ := range (fun n : ℕ => 1 / ((n : ℝ) + 1)) ∪ {0}
  have hT : IsTotallyDisconnected T :=
    ((countable_range _).union (countable_singleton _)).isTotallyDisconnected
  let t (n : ℕ) : T := ⟨1 / ((n : ℝ) + 1), .inl ⟨n, rfl⟩⟩
  have ht : Function.Injective t := fun m n h => by
    have h : 1 / ((m : ℝ) + 1) = 1 / ((n : ℝ) + 1) := congrArg Subtype.val h
    rw [one_div, one_div, inv_inj, add_left_inj] at h
    exact_mod_cast h
  refine ⟨T, t, ⟨0, .inr rfl⟩, ?_, fun n => rfl, rfl, ?_, fun m n h =>
    segmentFan.two_le_intrinsicEDist hT (ht.ne h), segmentFan.not_tendsto hT ht⟩
  · rw [segmentFan, biUnion_union, biUnion_range, biUnion_singleton]
  · refine tendsto_subtype_rng.2 ?_
    have h : Continuous fun x : ℝ => (!₂[x, 0] : EuclideanSpace ℝ (Fin 2)) := by fun_prop
    exact (h.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat

theorem isTotallyDisconnected_cantorSet : IsTotallyDisconnected cantorSet := by
  have : TotallyDisconnectedSpace cantorSet :=
    cantorSetHomeomorphNatToBool.symm.totallyDisconnectedSpace
  exact totallyDisconnectedSpace_subtype_iff.1 this

theorem infinite_cantorSet : cantorSet.Infinite :=
  infinite_coe_iff.1 (cantorSetHomeomorphNatToBool.toEquiv.symm.infinite_iff.1 inferInstance)

/-- **Exercise 2.3.9** (p. 36): the union of the segments from `(0, 1)` to the points `(t, 0)`,
where `t` belongs to the Cantor set, is compact and connected; for the induced intrinsic metric it
is connected and not compact. -/
theorem exercise_2_3_9 : IsCompact (segmentFan cantorSet) ∧ IsConnected (segmentFan cantorSet) ∧
    ¬CompactSpace (ofMetric (segmentFan cantorSet)).Space ∧
    ConnectedSpace (ofMetric (segmentFan cantorSet)).Space :=
  ⟨segmentFan.isCompact isCompact_cantorSet, segmentFan.isConnected ⟨0, zero_mem_cantorSet⟩,
    segmentFan.not_compactSpace isTotallyDisconnected_cantorSet infinite_cantorSet,
    segmentFan.connectedSpace ⟨0, zero_mem_cantorSet⟩⟩

end MetricGeometry

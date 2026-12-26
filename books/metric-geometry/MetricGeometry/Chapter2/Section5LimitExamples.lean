module

public import TopComb.MetricCurves.ShortestPaths
public import Mathlib.Topology.MetricSpace.Completion
import MetricGeometry.Chapter2.Section1NotLengthSpaces
import TopComb.MetricGraphs.Topology

/-!
# Chapter 2, Section 5: a limit of shortest paths, and a completion

D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, Exercises 2.5.18 and 2.5.26,
pp. 49, 51.
-/

@[expose] public section

open Set Filter TauCeti TopComb TopComb.MetricCurves TopComb.MetricGraphs TopComb.LengthStructures
open scoped Topology ENNReal NNReal UniformConvergence

namespace MetricGeometry

/-! ### Exercise 2.5.18 -/

/-- The two sides of the triangle with the vertices `(-1, 0)`, `(0, 2)`, `(1, 0)`, at the levels
`1 / (n + 1)` and `0`, and the third side at the level `0`. -/
private def roofs : Set (ℝ × ℝ × ℝ) :=
  {p | p.1 ∈ insert 0 (range fun n : ℕ => 1 / ((n : ℝ) + 1)) ∧ p.2.1 ∈ Icc (-1 : ℝ) 1 ∧
    (p.2.2 = 2 - 2 * |p.2.1| ∨ (p.1 = 0 ∧ p.2.2 = 0))}

private noncomputable def clamp (t : ℝ) : ℝ := max (-1) (min t 1)

private theorem clamp_mem (t : ℝ) : clamp t ∈ Icc (-1 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩

private theorem clamp_of_mem {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) : clamp t = t := by
  rw [clamp, min_eq_left ht.2, max_eq_right ht.1]

private theorem abs_clamp_sub_le (s t : ℝ) : |clamp s - clamp t| ≤ |s - t| := by
  rw [clamp, clamp, max_comm, max_comm (-1)]
  exact (abs_max_sub_max_le_abs _ _ _).trans ((abs_min_sub_min_le_max _ _ _ _).trans (by simp))

/-- The two sides of the triangle at the level `c`, as a curve. -/
private noncomputable def roof (c : ℝ) (hc : c ∈ insert 0 (range fun n : ℕ => 1 / ((n : ℝ) + 1)))
    (t : ℝ) : roofs := ⟨(c, clamp t, 2 - 2 * |clamp t|), hc, clamp_mem t, .inl rfl⟩

private theorem lipschitzWith_roof {c : ℝ}
    (hc : c ∈ insert 0 (range fun n : ℕ => 1 / ((n : ℝ) + 1))) : LipschitzWith 2 (roof c hc) := by
  refine LipschitzWith.of_dist_le_mul fun s t => ?_
  rw [Subtype.dist_eq, NNReal.coe_ofNat, Real.dist_eq]
  have h := abs_clamp_sub_le s t
  have h' := abs_abs_sub_abs_le_abs_sub (clamp s) (clamp t)
  have h0 := abs_nonneg (s - t)
  simp only [roof, Prod.dist_eq, Real.dist_eq]
  refine max_le (by simp) (max_le (by linarith) ?_)
  rw [show 2 - 2 * |clamp s| - (2 - 2 * |clamp t|) = -(2 * (|clamp s| - |clamp t|)) by ring,
    abs_neg, abs_mul, abs_two]
  linarith

private theorem eVariationOn_roof_le {c : ℝ}
    (hc : c ∈ insert 0 (range fun n : ℕ => 1 / ((n : ℝ) + 1))) :
    eVariationOn (roof c hc) (Icc (-1) 1) ≤ 4 := by
  have h := ((lipschitzWith_roof hc).lipschitzOnWith (s := Icc (-1) 1)).comp_eVariationOn_le
    (g := id) (s := Icc (-1) 1) fun _ ht => ht
  rw [eVariationOn_id_Icc] at h
  refine h.trans_eq ?_
  rw [show (1 : ℝ) - -1 = (2 : ℝ≥0) by norm_num, ENNReal.ofReal_coe_nnreal]
  norm_num

/-- A path in the space that joins the ends of a roof, on which the second coordinate `0` occurs at
the top only, has length at least `4`. -/
private theorem four_le_eVariationOn {c a b r : ℝ}
    (hc : c ∈ insert 0 (range fun n : ℕ => 1 / ((n : ℝ) + 1))) {δ : ℝ → roofs}
    (hr : r ∈ Icc a b) (ha : δ a = roof c hc (-1)) (hb : δ b = roof c hc 1)
    (h2 : (δ r : ℝ × ℝ × ℝ).2.2 = 2) : 4 ≤ eVariationOn δ (Icc a b) := by
  refine le_trans ?_ (edist_add_edist_le_eVariationOn hr)
  have key (t : ℝ) (ht : |t| = 1) (htm : t ∈ Icc (-1 : ℝ) 1) : 2 ≤ edist (roof c hc t) (δ r) := by
    rw [Subtype.edist_eq]
    refine le_trans ?_ ((le_max_right _ _).trans (le_max_right _ _))
    simp only [roof]
    rw [edist_dist, Real.dist_eq, h2, clamp_of_mem htm, ht]
    norm_num
  rw [ha, hb, edist_comm (δ r)]
  refine le_trans ?_ (add_le_add (key (-1) (by simp) (by simp)) (key 1 (by simp) (by simp)))
  norm_num

/-- **Exercise 2.5.18** (p. 49): a uniform limit of shortest paths that is not a shortest path. The
space is not a length space. -/
theorem exercise_2_5_18 : ∃ (X : Type) (_ : MetricSpace X) (σ : ℕ → ℝ → X) (γ : ℝ → X),
    (∀ n, IsShortestPath (σ n) (-1) 1) ∧ ContinuousOn γ (Icc (-1) 1) ∧
      TendstoUniformlyOn σ γ atTop (Icc (-1) 1) ∧ ¬IsShortestPath γ (-1) 1 := by
  have h0 : (0 : ℝ) ∈ insert 0 (range fun n : ℕ => 1 / ((n : ℝ) + 1)) := .inl rfl
  have hn (n : ℕ) : 1 / ((n : ℝ) + 1) ∈ insert 0 (range fun n : ℕ => 1 / ((n : ℝ) + 1)) :=
    .inr ⟨n, rfl⟩
  refine ⟨roofs, inferInstance, fun n => roof _ (hn n), roof 0 h0, fun n => ?_,
    (lipschitzWith_roof h0).continuous.continuousOn, ?_, fun h => ?_⟩
  · refine ⟨by norm_num, (lipschitzWith_roof _).continuous.continuousOn, fun δ a b hab hδ ha hb =>
      (eVariationOn_roof_le _).trans ?_⟩
    -- the level is constant along `δ`
    have hcoe : ContinuousOn (fun t => (δ t : ℝ × ℝ × ℝ)) (Icc a b) :=
      continuous_subtype_val.comp_continuousOn hδ
    have hlev (t : ℝ) (ht : t ∈ Icc a b) : (δ t : ℝ × ℝ × ℝ).1 = 1 / ((n : ℝ) + 1) := by
      have h := eq_of_isPreconnected_of_countable isPreconnected_Icc
        (f := fun t => (δ t : ℝ × ℝ × ℝ).1) (continuous_fst.comp_continuousOn hcoe)
        (((countable_range _).insert 0).mono (by
          rintro _ ⟨s, -, rfl⟩
          exact (δ s).2.1)) ht (left_mem_Icc.2 hab)
      rw [h, ha]
      rfl
    obtain ⟨r, hr, hr0⟩ : ∃ r ∈ Icc a b, (δ r : ℝ × ℝ × ℝ).2.1 = 0 := by
      have h := intermediate_value_Icc hab
        ((continuous_fst.comp continuous_snd).comp_continuousOn hcoe)
      refine h ?_
      simp only [Function.comp, ha, hb, roof]
      rw [clamp_of_mem (by simp), clamp_of_mem (by simp)]
      norm_num
    refine four_le_eVariationOn (hn n) hr ha hb ?_
    rcases (δ r).2.2.2 with h | h
    · rw [h, hr0]
      norm_num
    · refine absurd (h.1.symm.trans (hlev r hr)) ?_
      positivity
  · refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
    filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const hε] with n hn t _
    rw [Subtype.dist_eq]
    simp only [roof, Prod.dist_eq, dist_self, Real.dist_eq, zero_sub, abs_neg]
    rw [abs_of_nonneg (by positivity)]
    exact max_lt hn (max_lt hε hε) |>.trans_eq' (by simp)
  · -- the third side of the triangle is shorter
    let δ (t : ℝ) : roofs := ⟨(0, clamp t, 0), h0, clamp_mem t, .inr ⟨rfl, rfl⟩⟩
    have hδ : LipschitzWith 1 δ := LipschitzWith.of_dist_le_mul fun s t => by
      rw [Subtype.dist_eq, NNReal.coe_one, one_mul, Real.dist_eq]
      simp only [δ, Prod.dist_eq, Real.dist_eq]
      simpa using abs_clamp_sub_le s t
    have hend {t : ℝ} (ht : |t| = 1) (htm : t ∈ Icc (-1 : ℝ) 1) : δ t = roof 0 h0 t := by
      refine Subtype.ext ?_
      simp [δ, roof, clamp_of_mem htm, ht]
    have h1 := h.eVariationOn_le δ (-1) 1 (by norm_num) hδ.continuous.continuousOn
      (hend (by simp) (by simp)) (hend (by simp) (by simp))
    have h2 := (hδ.lipschitzOnWith (s := Icc (-1) 1)).comp_eVariationOn_le (g := id)
      (s := Icc (-1) 1) fun _ ht => ht
    rw [eVariationOn_id_Icc, ENNReal.coe_one, one_mul] at h2
    have h3 : 4 ≤ eVariationOn (roof 0 h0) (Icc (-1) 1) := by
      refine four_le_eVariationOn h0 (r := 0) (by norm_num) rfl rfl ?_
      simp only [roof]
      rw [clamp_of_mem (by norm_num)]
      norm_num
    have h4 := (h3.trans h1).trans h2
    rw [show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num,
      ENNReal.ofReal_le_ofReal_iff (by norm_num)] at h4
    norm_num at h4

/-! ### Exercise 2.5.26 -/

/-- The comb: the vertices `(n, false)`, joined to `(n + 1, false)` by the edges `(n, false)`, with
the teeth `(n, true)` from `(n, false)` to `(n, true)`. -/
private def comb : Multigraph (ℕ × Bool) (ℕ × Bool) where
  ends e b := if e.2 then (e.1, b) else (if b then e.1 + 1 else e.1, false)

/-- The teeth have length `1`, the other edges have the lengths `1 / 2 ^ n`. -/
private noncomputable def combLength (e : ℕ × Bool) : ℝ≥0 := if e.2 then 1 else 1 / 2 ^ e.1

private theorem combLength_pos (e : ℕ × Bool) : 0 < combLength e := by
  rw [combLength]
  split_ifs <;> positivity

private theorem isLocallyFinite_comb : IsLocallyFinite comb := by
  rintro ⟨n, c⟩
  refine ((finite_Iic n).prod finite_univ |>.prod finite_univ).subset ?_
  rintro ⟨⟨m, d⟩, b⟩ h
  refine ⟨⟨?_, mem_univ _⟩, mem_univ _⟩
  cases d <;> cases b <;> simp [comb] at h ⊢ <;> omega

private theorem exists_isWalk_comb (u v : ℕ × Bool) : ∃ L, IsWalk comb u L v := by
  have h1 (n : ℕ) : ∃ L, IsWalk comb (0, false) L (n, false) := by
    induction n with
    | zero => exact ⟨[], rfl⟩
    | succ n ih =>
      obtain ⟨L, hL⟩ := ih
      exact ⟨_, hL.append (isWalk_singleton (Γ := comb) (n, false) false)⟩
  have h2 (w : ℕ × Bool) : ∃ L, IsWalk comb (0, false) L w := by
    obtain ⟨n, b⟩ := w
    obtain ⟨L, hL⟩ := h1 n
    cases b
    · exact ⟨L, hL⟩
    · exact ⟨_, hL.append (isWalk_singleton (Γ := comb) (n, true) false)⟩
  obtain ⟨L, hL⟩ := h2 u
  obtain ⟨M, hM⟩ := h2 v
  exact ⟨_, hL.reverse.append hM⟩

/-- The point of the tooth `n` at the height `r`. -/
private noncomputable def toothPoint (n : ℕ) (r : ℝ) : MetricGraph comb combLength :=
  .point _ _ (n, true) r

private theorem le_edist_toothPoint {m n : ℕ} (h : m ≠ n) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    ENNReal.ofReal r ≤ edist (toothPoint m r) (toothPoint n r) := by
  -- the height over the tooth `m`
  let φ : MetricGraph comb combLength → ℝ := MetricGraph.lift comb combLength
    (fun v => if v = (m, true) then 1 else 0) (fun e t => if e = (m, true) then t else 0)
    (fun e => by
      split_ifs
      · exact LipschitzWith.id.lipschitzOnWith
      · exact (LipschitzWith.const' (0 : ℝ)).lipschitzOnWith.weaken zero_le)
    (fun ⟨k, d⟩ => by cases d <;> simp [comb])
    (fun ⟨k, d⟩ => by cases d <;> simp [comb, combLength])
  have hφ : LipschitzWith 1 φ := MetricGraph.lipschitzWith_lift
  have h1 := hφ (toothPoint m r) (toothPoint n r)
  have hr' (n : ℕ) : r ∈ Icc (0 : ℝ) (combLength (n, true)) := by simpa [combLength] using hr
  rw [ENNReal.coe_one, one_mul] at h1
  refine le_trans (le_of_eq ?_) h1
  simp only [φ, toothPoint]
  rw [MetricGraph.lift_point _ (hr' m), MetricGraph.lift_point _ (hr' n)]
  simp [h.symm, edist_dist, abs_of_nonneg hr.1]

/-- **Exercise 2.5.26** (p. 51): the completion of a locally compact length space need not be
locally compact. The example is a comb with teeth of length `1` at points that converge to an end of
the base that does not belong to the space. -/
theorem exercise_2_5_26 : ∃ (X : Type) (_ : MetricSpace X), IsLengthSpace X ∧
    LocallyCompactSpace X ∧ ¬LocallyCompactSpace (UniformSpace.Completion X) := by
  let _ : MetricSpace (MetricGraph comb combLength) :=
    EMetricSpace.toMetricSpace (MetricGraph.edist_ne_top exists_isWalk_comb)
  refine ⟨MetricGraph comb combLength, inferInstance, inferInstance,
    MetricGraph.locallyCompactSpace isLocallyFinite_comb combLength_pos, fun _ => ?_⟩
  have hcoe (x y : MetricGraph comb combLength) :
      edist (x : UniformSpace.Completion (MetricGraph comb combLength)) y = edist x y :=
    UniformSpace.Completion.coe_isometry x y
  let v (n : ℕ) : MetricGraph comb combLength := .vertex _ _ (n, false)
  have hv : CauchySeq v := by
    refine cauchySeq_of_edist_le_geometric_two 1 ENNReal.one_ne_top fun n => ?_
    have h := MetricGraph.lipschitzWith_point (Γ := comb) (ℓ := combLength) (n, false) 0
      (combLength (n, false))
    have h' : edist (0 : ℝ) (combLength (n, false) : ℝ) = combLength (n, false) := by
      rw [edist_dist, dist_zero_left, Real.norm_of_nonneg (NNReal.coe_nonneg _),
        ENNReal.ofReal_coe_nnreal]
    rw [MetricGraph.point_zero, MetricGraph.point_length, ENNReal.coe_one, one_mul, h'] at h
    refine h.trans_eq ?_
    simp only [combLength]
    rw [ite_eq_right (by simp), ENNReal.coe_div (by positivity)]
    simp
  obtain ⟨c, hc⟩ := cauchySeq_tendsto_of_complete
    ((UniformSpace.Completion.uniformContinuous_coe _).comp_cauchySeq hv)
  obtain ⟨K, hK, hKc⟩ := exists_compact_mem_nhds c
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hKc
  let r : ℝ := min (ε / 2) 1
  have hr0 : 0 < r := lt_min (by positivity) one_pos
  have hr1 : r ∈ Icc (0 : ℝ) 1 := ⟨hr0.le, min_le_right _ _⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 hc (ε / 2) (by positivity))
  let p (n : ℕ) : MetricGraph comb combLength := toothPoint (N + n) r
  have hp (n : ℕ) : (p n : UniformSpace.Completion (MetricGraph comb combLength)) ∈ K := by
    refine hball ?_
    have h1 : dist (p n) (v (N + n)) ≤ r := by
      have h := (MetricGraph.lipschitzWith_point (Γ := comb) (ℓ := combLength)
        (N + n, true)) r 0
      rw [MetricGraph.point_zero, ENNReal.coe_one, one_mul, edist_dist r, Real.dist_eq,
        sub_zero, abs_of_pos hr0] at h
      rw [dist_edist]
      exact ENNReal.toReal_le_of_le_ofReal hr0.le h
    have h2 : dist (v (N + n) : UniformSpace.Completion (MetricGraph comb combLength)) c < ε / 2 :=
      hN _ (Nat.le_add_right _ _)
    rw [Metric.mem_ball]
    refine (dist_triangle _ (v (N + n) : UniformSpace.Completion _) _).trans_lt ?_
    rw [UniformSpace.Completion.dist_eq]
    linarith [min_le_left (ε / 2) 1]
  obtain ⟨q, -, ψ, hψ, hq⟩ := hK.tendsto_subseq hp
  obtain ⟨M, hM⟩ := EMetric.cauchySeq_iff.1 hq.cauchySeq _ (ENNReal.ofReal_pos.2 hr0)
  refine (hM M le_rfl (M + 1) (Nat.le_succ M)).not_ge ?_
  simp only [Function.comp]
  rw [hcoe]
  refine le_edist_toothPoint (fun h => ?_) hr1
  exact (hψ (Nat.lt_succ_self M)).ne (Nat.add_left_cancel h)

end MetricGeometry

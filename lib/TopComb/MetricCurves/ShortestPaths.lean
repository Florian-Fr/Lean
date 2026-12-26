module

public import TopComb.MetricCurves.Convergence
public import TopComb.LengthSpaces.Geodesics
public import TauCeti.Topology.MetricSpace.Intrinsic.Basic
import TopComb.MetricGluing.IntrinsicSpace
import TopComb.LengthStructures.Criteria
import TauCeti.Topology.EMetricSpace.BoundedVariation
import TauCeti.Analysis.ConstantSpeed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Shortest paths

A path `γ` on `[a, b]` is a **shortest path** if no path with the same end points is shorter
(`IsShortestPath`). Its length is the inner distance `intrinsicEDist (γ a) (γ b)` of the end points,
and in a length space it is their distance.

## Main results

* `IsShortestPath.mono`: a piece of a shortest path of finite length is a shortest path.
* `isShortestPath_of_tendsto`: in a length space a limit of shortest paths is a shortest path.
* `isCompact_closure_setOf_intrinsicEDist_le`: in a complete locally compact space the points at
  inner distance at most `r` from a point form a precompact set.
* `exists_isShortestPath`: in a complete locally compact space two points that are joined by a path
  of finite length are joined by a shortest path. The space need not be a length space.
* `IsGeodesicOn`, `isGeodesicOn_iff_isLocalGeodesicOn`: geodesics, which are locally shortest paths;
  comparison with the geodesics parametrized by arc length of `TopComb.LengthSpaces`.

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, AMS, 2001, Sections 2.5.2, 2.5.3.
-/

@[expose] public section

open Set Filter TauCeti
open scoped Topology ENNReal NNReal

namespace TopComb.MetricCurves

/-! ### Shortest paths -/

section Basic

variable {X : Type*} [PseudoEMetricSpace X] {γ δ : ℝ → X} {a b c d : ℝ}

/-- The path `γ` on `[a, b]` is a **shortest path**: its length is minimal among the lengths of the
paths with the same end points (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*,
2001, Definition 2.5.15). -/
structure IsShortestPath (γ : ℝ → X) (a b : ℝ) : Prop where
  le : a ≤ b
  continuousOn : ContinuousOn γ (Icc a b)
  eVariationOn_le : ∀ (δ : ℝ → X) (c d : ℝ), c ≤ d → ContinuousOn δ (Icc c d) → δ c = γ a →
    δ d = γ b → eVariationOn γ (Icc a b) ≤ eVariationOn δ (Icc c d)

/-- **Shortest paths are the paths whose length is the inner distance of the end points.** -/
theorem isShortestPath_iff_eq_intrinsicEDist (hab : a ≤ b) (hγ : ContinuousOn γ (Icc a b)) :
    IsShortestPath γ a b ↔ eVariationOn γ (Icc a b) = intrinsicEDist (γ a) (γ b) := by
  refine ⟨fun h => le_antisymm ?_ (intrinsicEDist_le_eVariationOn_Icc hab hγ), fun h =>
    ⟨hab, hγ, fun δ c d hcd hδ hc hd => ?_⟩⟩
  · rw [intrinsicEDist_eq_iInf_isCurveJoining]
    exact le_iInf₂ fun δ hδ =>
      h.eVariationOn_le δ 0 1 zero_le_one hδ.continuousOn hδ.source hδ.target
  · rw [h, ← hc, ← hd]
    exact intrinsicEDist_le_eVariationOn_Icc hcd hδ

theorem IsShortestPath.eVariationOn_eq (h : IsShortestPath γ a b) :
    eVariationOn γ (Icc a b) = intrinsicEDist (γ a) (γ b) :=
  (isShortestPath_iff_eq_intrinsicEDist h.le h.continuousOn).1 h

/-- **A piece of a shortest path is a shortest path**, if the length is finite. -/
theorem IsShortestPath.mono (h : IsShortestPath γ a b) (hfin : eVariationOn γ (Icc a b) ≠ ∞)
    (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b) : IsShortestPath γ c d := by
  have hsub : Icc c d ⊆ Icc a b := Icc_subset_Icc hac hdb
  have hcont := h.continuousOn.mono hsub
  rw [isShortestPath_iff_eq_intrinsicEDist hcd hcont]
  refine le_antisymm ?_ (intrinsicEDist_le_eVariationOn_Icc hcd hcont)
  have e1 : eVariationOn γ (Icc a c) + eVariationOn γ (Icc c d) + eVariationOn γ (Icc d b) =
      eVariationOn γ (Icc a b) := by
    have h1 := eVariationOn.Icc_add_Icc γ hac hcd (mem_univ c)
    have h2 := eVariationOn.Icc_add_Icc γ (hac.trans hcd) hdb (mem_univ d)
    simp only [univ_inter] at h1 h2
    rw [h1, h2]
  have h1 := intrinsicEDist_le_eVariationOn_Icc hac
    (h.continuousOn.mono (Icc_subset_Icc_right (hcd.trans hdb)))
  have h2 := intrinsicEDist_le_eVariationOn_Icc hdb
    (h.continuousOn.mono (Icc_subset_Icc_left (hac.trans hcd)))
  have h3 : eVariationOn γ (Icc a c) + eVariationOn γ (Icc c d) + eVariationOn γ (Icc d b) ≤
      eVariationOn γ (Icc a c) + intrinsicEDist (γ c) (γ d) + eVariationOn γ (Icc d b) := by
    rw [e1, h.eVariationOn_eq]
    refine (intrinsicEDist_triangle _ (γ d) _).trans (add_le_add ?_ h2)
    exact (intrinsicEDist_triangle _ (γ c) _).trans (add_le_add h1 le_rfl)
  have f1 : eVariationOn γ (Icc a c) ≠ ∞ :=
    ne_top_of_le_ne_top hfin (eVariationOn.mono γ (Icc_subset_Icc_right (hcd.trans hdb)))
  have f2 : eVariationOn γ (Icc d b) ≠ ∞ :=
    ne_top_of_le_ne_top hfin (eVariationOn.mono γ (Icc_subset_Icc_left (hac.trans hcd)))
  exact (ENNReal.add_le_add_iff_left f1).1 ((ENNReal.add_le_add_iff_right f2).1 h3)

/-- **Shortest paths in length spaces**: the length is the distance of the end points. -/
theorem isShortestPath_iff_eq_edist [IsLengthSpace X] (hab : a ≤ b)
    (hγ : ContinuousOn γ (Icc a b)) :
    IsShortestPath γ a b ↔ eVariationOn γ (Icc a b) = edist (γ a) (γ b) := by
  rw [isShortestPath_iff_eq_intrinsicEDist hab hγ, isLengthSpace_iff_edist_eq_intrinsicEDist.1 ‹_›]

/-- In a length space shortest paths have finite length if the end points have finite distance,
which holds since they are joined by a path. -/
theorem IsShortestPath.eVariationOn_ne_top [IsLengthSpace X] (h : IsShortestPath γ a b) :
    eVariationOn γ (Icc a b) ≠ ∞ := by
  rw [(isShortestPath_iff_eq_edist h.le h.continuousOn).1 h]
  exact LengthStructures.edist_ne_top_of_isPreconnected
    (isPreconnected_Icc.image γ h.continuousOn) (mem_image_of_mem γ (left_mem_Icc.2 h.le))
    (mem_image_of_mem γ (right_mem_Icc.2 h.le))

/-- **Limits of shortest paths are shortest paths** in a length space (D. Burago, Y. Burago,
S. Ivanov, *A Course in Metric Geometry*, 2001, Proposition 2.5.17). Pointwise convergence on
`[a, b]` to a continuous path is enough. -/
theorem isShortestPath_of_tendsto [IsLengthSpace X] {ι : Type*} {l : Filter ι} [l.NeBot]
    {f : ι → ℝ → X} (hab : a ≤ b) (hf : ∀ᶠ i in l, IsShortestPath (f i) a b)
    (hγ : ContinuousOn γ (Icc a b)) (h : ∀ t ∈ Icc a b, Tendsto (fun i => f i t) l (𝓝 (γ t))) :
    IsShortestPath γ a b := by
  have ha := left_mem_Icc.2 hab
  have hb := right_mem_Icc.2 hab
  rw [isShortestPath_iff_eq_edist hab hγ]
  refine le_antisymm ?_ (eVariationOn.edist_le γ ha hb)
  refine (eVariationOn_le_liminf_of_eventually_le (l := l) (s := Icc a b)
    (u := fun i => edist (f i a) (f i b)) ?_ h).trans_eq ((h a ha).edist (h b hb)).liminf_eq
  filter_upwards [hf] with i hi using ((isShortestPath_iff_eq_edist hab hi.continuousOn).1 hi).le

/-- A nondecreasing change of variable preserves shortest paths. -/
theorem IsReparam.isShortestPath_iff (h : IsReparam γ (Icc a b) δ (Icc c d)) (hab : a ≤ b)
    (hγ : ContinuousOn γ (Icc a b)) (hδ : ContinuousOn δ (Icc c d)) :
    IsShortestPath γ a b ↔ IsShortestPath δ c d := by
  have hlen := h.eVariationOn_eq
  obtain ⟨φ, hφ, hm, hi, he⟩ := h
  have ha := left_mem_Icc.2 hab
  have hb := right_mem_Icc.2 hab
  rw [hφ.image_Icc_of_monotoneOn hab hm] at hi
  have hle : φ a ≤ φ b := hm ha hb hab
  obtain ⟨rfl, rfl⟩ := (Icc_eq_Icc_iff hle).1 hi
  rw [isShortestPath_iff_eq_intrinsicEDist hab hγ,
    isShortestPath_iff_eq_intrinsicEDist hle hδ, hlen,
    he ha, he hb]
  rfl

end Basic

/-! ### Existence -/

section Existence

variable {X : Type*} [EMetricSpace X]

/-- Division of a path: if the inner distance of `x` and `y` is less than `r + s`, then there is a
point `z` at inner distance less than `r` from `x` and less than `s` from `y`. -/
theorem exists_intrinsicEDist_lt_and_lt {x y : X} {r s : ℝ≥0∞} (hr : 0 < r) (hs : 0 < s)
    (h : intrinsicEDist x y < r + s) : ∃ z, intrinsicEDist x z < r ∧ intrinsicEDist z y < s := by
  rw [← MetricGluing.edist_toIntrinsicSpace] at h
  obtain ⟨z, h1, h2⟩ := LengthStructures.exists_edist_lt_and_edist_lt hr hs h
  obtain ⟨z, rfl⟩ := MetricGluing.toIntrinsicSpace.surjective z
  exact ⟨z, by simpa using h1, by simpa using h2⟩

/-- **Balls of the inner distance are precompact** in a complete locally compact space
(D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, hint to Exercise 2.5.25). The
closure is taken in the given distance. -/
theorem isCompact_closure_setOf_intrinsicEDist_le [CompleteSpace X] [LocallyCompactSpace X] (x : X)
    (r : ℝ≥0) : IsCompact (closure {y | intrinsicEDist x y ≤ r}) := by
  let B : ℝ → Set X := fun s => {y | intrinsicEDist x y ≤ ENNReal.ofReal s}
  have hBm {s t : ℝ} (hst : s ≤ t) : B s ⊆ B t := fun y (hy : _ ≤ _) =>
    hy.trans (ENNReal.ofReal_le_ofReal hst)
  let S : Set ℝ := {s | IsCompact (closure (B s))}
  have hSm {s t : ℝ} (hst : s ≤ t) (ht : t ∈ S) : s ∈ S :=
    IsCompact.of_isClosed_subset ht isClosed_closure (closure_mono (hBm hst))
  have h0 : (0 : ℝ) ∈ S := by
    have : B 0 = {x} := by
      ext y
      simp only [B, ENNReal.ofReal_zero, nonpos_iff_eq_zero, mem_ofPred_eq, mem_singleton_iff]
      refine ⟨fun h => ?_, fun h => h ▸ intrinsicEDist_self x⟩
      exact (edist_eq_zero.1 (nonpos_iff_eq_zero.1
        ((edist_le_intrinsicEDist x y).trans_eq h))).symm
    change IsCompact (closure (B 0))
    rw [this, closure_singleton]
    exact isCompact_singleton
  -- The set `S` is closed.
  have hSc : IsClosed S := by
    refine isClosed_of_closure_subset fun s hs => ?_
    by_cases hex : ∃ t ∈ S, s ≤ t
    · obtain ⟨t, ht, hst⟩ := hex
      exact hSm hst ht
    push Not at hex
    refine isCompact_iff_totallyBounded_isComplete.2
      ⟨TotallyBounded.closure ?_, isClosed_closure.isComplete⟩
    refine EMetric.totallyBounded_iff.2 fun ε hε => ?_
    obtain ⟨η, hη0, hηε⟩ : ∃ η : ℝ≥0, 0 < η ∧ (η : ℝ≥0∞) < ε / 2 :=
      ENNReal.lt_iff_exists_nnreal_btwn.1 (ENNReal.half_pos hε.ne') |>.imp fun η h =>
        ⟨ENNReal.coe_pos.1 h.1, h.2⟩
    obtain ⟨t, htS, hts⟩ := Metric.mem_closure_iff.1 hs η (NNReal.coe_pos.2 hη0)
    have hlt := hex t htS
    rw [Real.dist_eq, abs_of_pos (sub_pos.2 hlt)] at hts
    obtain ⟨F, hF, hFc⟩ := EMetric.totallyBounded_iff.1
      (IsCompact.totallyBounded (show IsCompact (closure (B (max t 0))) by
        rcases le_total t 0 with h | h
        · rwa [max_eq_right h]
        · rwa [max_eq_left h])) (ε / 2) (ENNReal.half_pos hε.ne')
    refine ⟨F, hF, fun y hy => ?_⟩
    obtain ⟨z, hz, hzy⟩ : ∃ z ∈ B (max t 0), edist y z < ε / 2 := by
      rcases le_or_gt t 0 with ht0 | ht0
      · refine ⟨x, ?_, ?_⟩
        · change intrinsicEDist x x ≤ _
          rw [intrinsicEDist_self]
          exact zero_le
        · rw [edist_comm]
          refine (edist_le_intrinsicEDist x y).trans_lt (lt_of_le_of_lt ?_ hηε)
          refine le_trans (show intrinsicEDist x y ≤ ENNReal.ofReal s from hy) ?_
          rw [← ENNReal.ofReal_coe_nnreal]
          exact ENNReal.ofReal_le_ofReal (by linarith)
      · have h1 : intrinsicEDist x y < ENNReal.ofReal t + η := by
          refine lt_of_le_of_lt (show intrinsicEDist x y ≤ ENNReal.ofReal s from hy) ?_
          rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_add ht0.le η.coe_nonneg]
          exact (ENNReal.ofReal_lt_ofReal_iff (add_pos ht0 (NNReal.coe_pos.2 hη0))).2 (by linarith)
        obtain ⟨z, h2, h3⟩ := exists_intrinsicEDist_lt_and_lt (ENNReal.ofReal_pos.2 ht0)
          (ENNReal.coe_pos.2 hη0) h1
        refine ⟨z, ?_, ?_⟩
        · rw [max_eq_left ht0.le]
          exact h2.le
        · rw [edist_comm]
          exact ((edist_le_intrinsicEDist z y).trans_lt h3).trans hηε
    obtain ⟨w, hw, hzw⟩ := mem_iUnion₂.1 (hFc (subset_closure hz))
    refine mem_iUnion₂.2 ⟨w, hw, ?_⟩
    calc edist y w ≤ edist y z + edist z w := edist_triangle _ _ _
      _ < ε / 2 + ε / 2 := ENNReal.add_lt_add hzy hzw
      _ = ε := ENNReal.add_halves ε
  -- With `s` the set `S` contains larger numbers.
  have key : Icc 0 (r : ℝ) ⊆ S := by
    refine (hSc.inter isClosed_Icc).Icc_subset_of_forall_exists_gt h0 fun s hs t ht => ?_
    have hsc : IsCompact (closure (B s)) := hs.1
    obtain ⟨K, hK, hsK⟩ := exists_compact_superset hsc
    obtain ⟨δ, hδ, hδK⟩ := hsc.exists_thickening_subset_open isOpen_interior hsK
    refine ⟨min t (s + δ / 2), ?_, lt_min ht (by linarith), min_le_left _ _⟩
    refine hSm (min_le_right _ _) (hK.of_isClosed_subset isClosed_closure ?_)
    refine closure_minimal (fun y hy => interior_subset (hδK ?_)) hK.isClosed
    have hs0 : 0 ≤ s := hs.2.1
    rcases hs0.eq_or_lt with rfl | hs0
    · refine (Metric.mem_thickening_iff_exists_edist_lt _ _).2 ⟨x, subset_closure ?_, ?_⟩
      · change intrinsicEDist x x ≤ _
        rw [intrinsicEDist_self]
        exact zero_le
      · rw [edist_comm]
        refine (edist_le_intrinsicEDist x y).trans_lt (lt_of_le_of_lt hy ?_)
        exact (ENNReal.ofReal_lt_ofReal_iff hδ).2 (by linarith)
    · have h1 : intrinsicEDist x y < ENNReal.ofReal s + ENNReal.ofReal δ := by
        refine lt_of_le_of_lt hy ?_
        rw [← ENNReal.ofReal_add hs0.le hδ.le]
        exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)
      obtain ⟨z, h2, h3⟩ := exists_intrinsicEDist_lt_and_lt (ENNReal.ofReal_pos.2 hs0)
        (ENNReal.ofReal_pos.2 hδ) h1
      refine (Metric.mem_thickening_iff_exists_edist_lt _ _).2 ⟨z, subset_closure h2.le, ?_⟩
      rw [edist_comm]
      exact (edist_le_intrinsicEDist z y).trans_lt h3
  have h1 : IsCompact (closure (B r)) := key (right_mem_Icc.2 r.2)
  simpa only [B, ENNReal.ofReal_coe_nnreal] using h1

/-- **Existence of shortest paths** (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*,
2001, Exercise 2.5.25, which contains Proposition 2.5.19 and Corollary 2.5.20). In a complete
locally compact space, two points that are joined by a path of finite length are joined by a
shortest path. It can be parametrized with constant speed on `[0, 1]`. The space need not be a
length space. -/
theorem exists_isShortestPath [CompleteSpace X] [LocallyCompactSpace X] {x y : X}
    (h : intrinsicEDist x y ≠ ∞) : ∃ γ : ℝ → X, γ 0 = x ∧ γ 1 = y ∧ IsShortestPath γ 0 1 ∧
      HasConstantSpeedOnWith γ (Icc 0 1) (intrinsicEDist x y).toNNReal := by
  set L := intrinsicEDist x y with hL
  -- Paths from `x` to `y` with constant speed and length tending to `L`.
  have hex (n : ℕ) : ∃ δ : ℝ → X, IsCurveJoining δ x y ∧
      eVariationOn δ (Icc 0 1) < L + ((1 / (n + 1) : ℝ≥0) : ℝ≥0∞) ∧
      LipschitzOnWith (L.toNNReal + 1) δ (Icc 0 1) := by
    have hlt : L < L + ((1 / (n + 1) : ℝ≥0) : ℝ≥0∞) :=
      ENNReal.lt_add_right h (by simp)
    have h1 : ∃ σ : ℝ → X, IsCurveJoining σ x y ∧
        eVariationOn σ (Icc 0 1) < L + ((1 / (n + 1) : ℝ≥0) : ℝ≥0∞) := by
      conv at hlt => lhs; rw [hL, intrinsicEDist_eq_iInf_isCurveJoining]
      simpa only [iInf_lt_iff, exists_prop] using hlt
    obtain ⟨σ, hσ, hσl⟩ := h1
    have hσf : eVariationOn σ (Icc 0 1) ≠ ∞ := (hσl.trans_le le_top).ne
    obtain ⟨δ, -, hδ, h2, h3, -⟩ :=
      exists_constantSpeed_unitInterval zero_le_one hσ.continuousOn hσf
    have hδl := (HasConstantSpeedOnWith.lipschitzOnWith hδ)
    have hlen : eVariationOn δ (Icc 0 1) = eVariationOn σ (Icc 0 1) := by
      have := hδ (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
      rw [inter_self] at this
      rw [this]
      simp [ENNReal.coe_toNNReal hσf]
    refine ⟨δ, ⟨hδl.continuousOn, h2.trans hσ.source, h3.trans hσ.target⟩, hlen ▸ hσl,
      hδl.weaken ?_⟩
    rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal hσf, ENNReal.coe_add, ENNReal.coe_toNNReal h]
    refine hσl.le.trans ?_
    gcongr
    rw [div_le_iff₀ (by positivity)]
    simp
  choose δ hδ hδl hδL using hex
  -- They lie in a compact set.
  have hK := isCompact_closure_setOf_intrinsicEDist_le x (L.toNNReal + 1)
  have hmaps (n : ℕ) : MapsTo (δ n) (Icc 0 1)
      (closure {z | intrinsicEDist x z ≤ ((L.toNNReal + 1 : ℝ≥0) : ℝ≥0∞)}) := by
    refine fun t ht => subset_closure ?_
    have h1 := intrinsicEDist_le_eVariationOn_Icc ht.1
      ((hδ n).continuousOn.mono (Icc_subset_Icc_right ht.2))
    rw [(hδ n).source] at h1
    refine h1.trans ((eVariationOn.mono _ (Icc_subset_Icc_right ht.2)).trans ?_)
    refine ((hδL n).comp_eVariationOn_le (f := δ n) (g := id) (mapsTo_id _)).trans ?_
    rw [eVariationOn_id_Icc]
    simp
  obtain ⟨g, k, hk, hg, -, hlim⟩ :=
    exists_subseq_tendstoUniformlyOn_of_lipschitzOnWith hK hδL hmaps
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hg0 : g 0 = x := tendsto_nhds_unique (hlim.tendsto_at h0)
    (by simpa only [(hδ _).source] using tendsto_const_nhds)
  have hg1 : g 1 = y := tendsto_nhds_unique (hlim.tendsto_at h1)
    (by simpa only [(hδ _).target] using tendsto_const_nhds)
  have hlen : eVariationOn g (Icc 0 1) ≤ L := by
    refine (eVariationOn_le_liminf_of_eventually_le (l := atTop)
      (.of_forall fun n => (hδl (k n)).le) fun t ht => hlim.tendsto_at ht).trans ?_
    have h2 : Tendsto (fun n : ℕ => L + ((1 / (n + 1) : ℝ≥0) : ℝ≥0∞)) atTop
        (𝓝 (L + ((0 : ℝ≥0) : ℝ≥0∞))) :=
      tendsto_const_nhds.add
        (ENNReal.tendsto_coe.2 (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0)))
    rw [ENNReal.coe_zero, add_zero] at h2
    exact (h2.comp hk.tendsto_atTop).liminf_eq.le
  -- The final path is `g` with constant speed.
  have hgf : eVariationOn g (Icc 0 1) ≠ ∞ := ne_top_of_le_ne_top h hlen
  obtain ⟨σ, -, hσ, h2, h3, -⟩ := exists_constantSpeed_unitInterval zero_le_one hg.continuousOn hgf
  have hle : L ≤ eVariationOn g (Icc 0 1) := by
    have := intrinsicEDist_le_eVariationOn_Icc zero_le_one hg.continuousOn
    rwa [hg0, hg1] at this
  have heq := le_antisymm hlen hle
  rw [heq] at hσ
  refine ⟨σ, h2.trans hg0, h3.trans hg1, ?_, hσ⟩
  rw [isShortestPath_iff_eq_intrinsicEDist zero_le_one
    (HasConstantSpeedOnWith.lipschitzOnWith hσ).continuousOn, h2, h3, hg0, hg1]
  have := hσ h0 h1
  rw [inter_self] at this
  rw [this]
  simp [ENNReal.coe_toNNReal h, ← hL]

end Existence

end TopComb.MetricCurves

module

public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Topology.Algebra.Field
public import Mathlib.Topology.Connected.Clopen
public import TopComb.Planar.SimplePolygon

/-!
# The crossing index of a closed polygon

Let `q 0, …, q (n - 1)` be points of `ℝ × ℝ`. The crossing index of a point `z` with respect to the
closed polygon with these vertices is the number of the edges that cross the horizontal ray from `z`
to the right, where an edge that goes up is counted with the sign `+` and an edge that goes down
with the sign `-`. A vertex on the line of the ray is treated as if it was below the line.

The crossing index is locally constant on the complement of the polygon and zero far away from the
polygon. So it vanishes on every connected unbounded set that does not meet the polygon.

## Main results

* `TopComb.Planar.crossing`, `TopComb.Planar.crossingIndex`: the definitions.
* `TopComb.Planar.eventually_crossingIndex_eq`: the crossing index is locally constant.
* `TopComb.Planar.crossingIndex_eq_of_isPreconnected`: it is constant on connected sets.
* `TopComb.Planar.crossingIndex_eq_zero`: it is zero on connected unbounded sets.
-/

@[expose] public section

open Set Filter Topology

namespace TopComb.Planar

/-- The first coordinate of the point of the line through `a` and `b` with the second coordinate
`y`. -/
noncomputable def lineAt (a b : ℝ × ℝ) (y : ℝ) : ℝ := a.1 + (y - a.2) * ((b.1 - a.1) / (b.2 - a.2))

/-- The direction in which the edge from `a` to `b` crosses the height `y`: it is `1` if the edge
goes up from a height `≤ y` to a height `> y`, and `-1` if it goes down in this way. -/
noncomputable def crossingSign (a b : ℝ × ℝ) (y : ℝ) : ℤ :=
  (if y < b.2 then 1 else 0) - if y < a.2 then 1 else 0

/-- The signed crossing of the edge from `a` to `b` with the horizontal ray from `z` to the
right. -/
noncomputable def crossing (a b z : ℝ × ℝ) : ℤ :=
  crossingSign a b z.2 * if z.1 < lineAt a b z.2 then 1 else 0

/-- **The crossing index** of `z` with respect to the closed polygon with the vertices `q`. -/
noncomputable def crossingIndex {n : ℕ} [NeZero n] (q : Fin n → ℝ × ℝ) (z : ℝ × ℝ) : ℤ :=
  ∑ i, crossing (q i) (q (i + 1)) z

theorem continuous_lineAt (a b : ℝ × ℝ) : Continuous (lineAt a b) := by
  unfold lineAt
  fun_prop

@[simp] theorem lineAt_left (a b : ℝ × ℝ) : lineAt a b a.2 = a.1 := by simp [lineAt]

theorem lineAt_right {a b : ℝ × ℝ} (h : a.2 ≠ b.2) : lineAt a b b.2 = b.1 := by
  have h1 : b.2 - a.2 ≠ 0 := sub_ne_zero.2 h.symm
  rw [lineAt, mul_div_cancel₀ _ h1]
  ring

/-- The point of the line at a height between the heights of `a` and `b` is on the segment. -/
theorem lineAt_mem_segment {a b : ℝ × ℝ} {y : ℝ} (h : a.2 ≠ b.2) (hy : y ∈ uIcc a.2 b.2) :
    (lineAt a b y, y) ∈ segment ℝ a b := by
  have h1 : b.2 - a.2 ≠ 0 := sub_ne_zero.2 h.symm
  rw [segment_eq_image']
  refine ⟨(y - a.2) / (b.2 - a.2), ⟨?_, ?_⟩, ?_⟩
  · rcases le_total a.2 b.2 with h2 | h2
    · rw [uIcc_of_le h2] at hy
      exact div_nonneg (by linarith [hy.1]) (by linarith)
    · rw [uIcc_of_ge h2] at hy
      exact div_nonneg_of_nonpos (by linarith [hy.2]) (by linarith)
  · rcases le_total a.2 b.2 with h2 | h2
    · rw [uIcc_of_le h2] at hy
      exact (div_le_one (lt_of_le_of_ne (by linarith) h1.symm)).2 (by linarith [hy.2])
    · rw [uIcc_of_ge h2] at hy
      exact (div_le_one_of_neg (lt_of_le_of_ne (by linarith) h1)).2 (by linarith [hy.1])
  · ext
    · simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_sub, smul_eq_mul, lineAt]
      ring
    · simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_sub, smul_eq_mul]
      field_simp
      ring

/-- A point of a segment that is not horizontal is determined by its height. -/
theorem eq_lineAt_of_mem_segment {a b z : ℝ × ℝ} (h : a.2 ≠ b.2) (hz : z ∈ segment ℝ a b) :
    z.1 = lineAt a b z.2 := by
  have h1 : b.2 - a.2 ≠ 0 := sub_ne_zero.2 h.symm
  rw [segment_eq_image'] at hz
  obtain ⟨t, -, rfl⟩ := hz
  simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_sub, smul_eq_mul, lineAt, Prod.snd_add,
    Prod.smul_snd, Prod.snd_sub]
  field_simp
  ring

/-- If the edge crosses the height `y`, then `y` is between the heights of its endpoints. -/
theorem mem_uIcc_of_crossingSign_ne_zero {a b : ℝ × ℝ} {y : ℝ} (h : crossingSign a b y ≠ 0) :
    a.2 ≠ b.2 ∧ y ∈ uIcc a.2 b.2 := by
  rw [crossingSign] at h
  rw [mem_uIcc]
  split_ifs at h with h1 h2 h2 <;> simp only [sub_self, ne_eq, not_true_eq_false] at h
  · exact ⟨by linarith, .inl ⟨by linarith, by linarith⟩⟩
  · exact ⟨by linarith, .inr ⟨by linarith, by linarith⟩⟩

theorem sum_sub_eq_zero {n : ℕ} [NeZero n] {M : Type*} [AddCommGroup M] (g : Fin n → M) :
    ∑ i, (g (i + 1) - g i) = 0 := by
  rw [Finset.sum_sub_distrib, sub_eq_zero]
  exact Equiv.sum_comp (Equiv.addRight (1 : Fin n)) g

/-- A closed polygon crosses every height as often upwards as downwards. -/
theorem sum_crossingSign {n : ℕ} [NeZero n] (q : Fin n → ℝ × ℝ) (y : ℝ) :
    ∑ i, crossingSign (q i) (q (i + 1)) y = 0 :=
  sum_sub_eq_zero fun i => if y < (q i).2 then (1 : ℤ) else 0

/-! ### The crossing index is locally constant -/

/-- The crossing of one edge, up to a function whose sum over a closed polygon is zero, is constant
near every point that is not on the edge. -/
theorem eventually_crossing_sub_eq {a b z₀ : ℝ × ℝ} (h : z₀ ∉ segment ℝ a b) :
    ∀ᶠ z in 𝓝 z₀, crossing a b z - ((if z.2 < b.2 then if z₀.1 < b.1 then (1 : ℤ) else 0 else 0) -
        if z.2 < a.2 then if z₀.1 < a.1 then 1 else 0 else 0) =
      crossing a b z₀ - ((if z₀.2 < b.2 then if z₀.1 < b.1 then (1 : ℤ) else 0 else 0) -
        if z₀.2 < a.2 then if z₀.1 < a.1 then 1 else 0 else 0) := by
  have hlt {c : ℝ} (hc : z₀.2 ≠ c) : ∀ᶠ z : ℝ × ℝ in 𝓝 z₀, (z.2 < c ↔ z₀.2 < c) := by
    have h2 : Tendsto (fun z : ℝ × ℝ => z.2) (𝓝 z₀) (𝓝 z₀.2) := continuous_snd.tendsto _
    rcases lt_or_gt_of_ne hc with h1 | h1
    · filter_upwards [h2.eventually_lt_const h1] with z hz
      exact iff_of_true hz h1
    · filter_upwards [h2.eventually_const_lt h1] with z hz
      exact iff_of_false hz.not_gt h1.not_gt
  have hline (hc : z₀.1 ≠ lineAt a b z₀.2) :
      ∀ᶠ z : ℝ × ℝ in 𝓝 z₀, (z.1 < lineAt a b z.2 ↔ z₀.1 < lineAt a b z₀.2) := by
    have h2 : Tendsto (fun z : ℝ × ℝ => z.1) (𝓝 z₀) (𝓝 z₀.1) := continuous_fst.tendsto _
    have h3 : Tendsto (fun z : ℝ × ℝ => lineAt a b z.2) (𝓝 z₀) (𝓝 (lineAt a b z₀.2)) :=
      ((continuous_lineAt a b).comp continuous_snd).tendsto _
    rcases lt_or_gt_of_ne hc with h1 | h1
    · filter_upwards [h2.eventually_lt h3 h1] with z hz
      exact iff_of_true hz h1
    · filter_upwards [h3.eventually_lt h2 h1] with z hz
      exact iff_of_false hz.not_gt h1.not_gt
  by_cases ha : z₀.2 = a.2
  · by_cases hb : z₀.2 = b.2
    · -- a horizontal edge at the height of the point
      have h1 : (z₀.1 < b.1 ↔ z₀.1 < a.1) := by
        by_contra hne
        refine h ?_
        have h3 : z₀.1 ∈ segment ℝ a.1 b.1 := by
          rw [segment_eq_uIcc, mem_uIcc]
          by_contra h4
          push Not at h4
          refine hne ⟨fun h5 => ?_, fun h5 => ?_⟩
          · by_contra h6
            linarith [h4.1 (not_lt.1 h6)]
          · by_contra h6
            linarith [h4.2 (not_lt.1 h6)]
        rw [segment_eq_image'] at h3 ⊢
        obtain ⟨t, ht, h4⟩ := h3
        refine ⟨t, ht, Prod.ext h4 ?_⟩
        simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_sub, smul_eq_mul]
        rw [← ha, ← hb]
        ring
      refine .of_forall fun z => ?_
      simp only [crossing, crossingSign, ← ha, ← hb, h1, sub_self, zero_mul]
    · have h1 : z₀.1 ≠ a.1 := fun h2 => h (Prod.ext h2 ha ▸ left_mem_segment ℝ a b)
      have h2 : z₀.1 ≠ lineAt a b z₀.2 := by rwa [ha, lineAt_left]
      filter_upwards [hlt hb, hline h2] with z h3 h4
      simp only [crossing, crossingSign, h3, h4]
      rw [ha, lineAt_left]
      split_ifs <;> simp
  · by_cases hb : z₀.2 = b.2
    · have h1 : z₀.1 ≠ b.1 := fun h2 => h (Prod.ext h2 hb ▸ right_mem_segment ℝ a b)
      have hab : a.2 ≠ b.2 := fun h2 => ha (hb.trans h2.symm)
      have h2 : z₀.1 ≠ lineAt a b z₀.2 := by rwa [hb, lineAt_right hab]
      filter_upwards [hlt ha, hline h2] with z h3 h4
      simp only [crossing, crossingSign, h3, h4]
      rw [hb, lineAt_right hab]
      split_ifs <;> simp
    · by_cases h1 : crossingSign a b z₀.2 = 0
      · filter_upwards [hlt ha, hlt hb] with z h3 h4
        have h5 : crossingSign a b z.2 = crossingSign a b z₀.2 := by
          simp only [crossingSign, h3, h4]
        simp only [crossing, h5, h1, h3, h4, zero_mul]
      · obtain ⟨hab, hy⟩ := mem_uIcc_of_crossingSign_ne_zero h1
        have h2 : z₀.1 ≠ lineAt a b z₀.2 := fun h2 =>
          h (by have := lineAt_mem_segment hab hy; rwa [← h2] at this)
        filter_upwards [hlt ha, hlt hb, hline h2] with z h3 h4 h5
        simp only [crossing, crossingSign, h3, h4, h5]

variable {n : ℕ} [NeZero n] {q : Fin n → ℝ × ℝ}

/-- **The crossing index is locally constant** on the complement of the polygon. -/
theorem eventually_crossingIndex_eq {z₀ : ℝ × ℝ} (h : z₀ ∉ polygon q) :
    ∀ᶠ z in 𝓝 z₀, crossingIndex q z = crossingIndex q z₀ := by
  have h1 : ∀ᶠ z in 𝓝 z₀, ∀ i, _ := eventually_all.2 fun i =>
    eventually_crossing_sub_eq (a := q i) (b := q (i + 1)) fun hi => h (mem_polygon.2 ⟨i, hi⟩)
  filter_upwards [h1] with z hz
  have h2 (w : ℝ × ℝ) : ∑ i, ((if w.2 < (q (i + 1)).2 then
      if z₀.1 < (q (i + 1)).1 then (1 : ℤ) else 0 else 0) -
        if w.2 < (q i).2 then if z₀.1 < (q i).1 then 1 else 0 else 0) = 0 :=
    sum_sub_eq_zero fun i => if w.2 < (q i).2 then if z₀.1 < (q i).1 then (1 : ℤ) else 0 else 0
  have h3 (w : ℝ × ℝ) : crossingIndex q w = ∑ i, (crossing (q i) (q (i + 1)) w -
      ((if w.2 < (q (i + 1)).2 then if z₀.1 < (q (i + 1)).1 then (1 : ℤ) else 0 else 0) -
        if w.2 < (q i).2 then if z₀.1 < (q i).1 then 1 else 0 else 0)) := by
    rw [Finset.sum_sub_distrib, h2, sub_zero]
    rfl
  rw [h3 z, h3 z₀]
  exact Finset.sum_congr rfl fun i _ => hz i

/-- The crossing index is constant on connected sets that do not meet the polygon. -/
theorem crossingIndex_eq_of_isPreconnected {S : Set (ℝ × ℝ)} (hS : IsPreconnected S)
    (hq : Disjoint S (polygon q)) {z w : ℝ × ℝ} (hz : z ∈ S) (hw : w ∈ S) :
    crossingIndex q z = crossingIndex q w := by
  refine hS.constant (fun x hx => ContinuousAt.continuousWithinAt ?_) hz hw
  exact tendsto_nhds_of_eventually_eq (eventually_crossingIndex_eq (disjoint_left.1 hq hx))

/-- The point where an edge crosses a height is not further away than its endpoints. -/
theorem abs_lineAt_le {a b : ℝ × ℝ} {y M : ℝ} (h : crossingSign a b y ≠ 0) (ha : |a.1| ≤ M)
    (hb : |b.1| ≤ M) : |lineAt a b y| ≤ M := by
  obtain ⟨hab, hy⟩ := mem_uIcc_of_crossingSign_ne_zero h
  have h1 := lineAt_mem_segment hab hy
  have h2 : Convex ℝ {z : ℝ × ℝ | |z.1| ≤ M} := by
    have : {z : ℝ × ℝ | |z.1| ≤ M} = LinearMap.fst ℝ ℝ ℝ ⁻¹' Icc (-M) M := by
      ext z
      simp [abs_le]
    rw [this]
    exact (convex_Icc _ _).linear_preimage _
  exact h2.segment_subset ha hb h1

/-- The crossing index is zero far away from the polygon. -/
theorem crossingIndex_eq_zero_of_lt {M : ℝ} (hM : ∀ i, ‖q i‖ ≤ M) {z : ℝ × ℝ} (hz : M < ‖z‖) :
    crossingIndex q z = 0 := by
  have h1 (i : Fin n) : |(q i).1| ≤ M := (norm_fst_le (q i)).trans (hM i)
  have h2 (i : Fin n) : |(q i).2| ≤ M := (norm_snd_le (q i)).trans (hM i)
  have h3 (i : Fin n) (h : crossingSign (q i) (q (i + 1)) z.2 ≠ 0) :
      |lineAt (q i) (q (i + 1)) z.2| ≤ M := abs_lineAt_le h (h1 _) (h1 _)
  rw [Prod.norm_def, lt_max_iff, Real.norm_eq_abs, Real.norm_eq_abs, lt_abs, lt_abs] at hz
  -- a point where all crossings have the same position with respect to `z`
  have key (c : ℤ) (h : ∀ i, crossingSign (q i) (q (i + 1)) z.2 ≠ 0 →
      (if z.1 < lineAt (q i) (q (i + 1)) z.2 then (1 : ℤ) else 0) = c) :
      crossingIndex q z = 0 := by
    have h4 : crossingIndex q z = ∑ i, crossingSign (q i) (q (i + 1)) z.2 * c := by
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h5 : crossingSign (q i) (q (i + 1)) z.2 = 0
      · rw [crossing, h5, zero_mul, zero_mul]
      · rw [crossing, h i h5]
    rw [h4, ← Finset.sum_mul, sum_crossingSign, zero_mul]
  rcases hz with (hz | hz) | hz
  · exact key 0 fun i hi => ite_eq_right (by linarith [(abs_le.1 (h3 i hi)).2])
  · exact key 1 fun i hi => ite_eq_left (by linarith [(abs_le.1 (h3 i hi)).1])
  · refine key 0 fun i hi => absurd ?_ hi
    have h5 := abs_le.1 (h2 i)
    have h6 := abs_le.1 (h2 (i + 1))
    rcases hz with hz | hz
    · rw [crossingSign, ite_eq_right (by linarith), ite_eq_right (by linarith), sub_self]
    · rw [crossingSign, ite_eq_left (by linarith), ite_eq_left (by linarith), sub_self]

/-- **The crossing index is zero** on connected unbounded sets that do not meet the polygon. -/
theorem crossingIndex_eq_zero {S : Set (ℝ × ℝ)} (hS : IsPreconnected S)
    (hq : Disjoint S (polygon q)) (hb : ¬ Bornology.IsBounded S) {z : ℝ × ℝ} (hz : z ∈ S) :
    crossingIndex q z = 0 := by
  obtain ⟨M, hM⟩ : ∃ M, ∀ i, ‖q i‖ ≤ M := by
    obtain ⟨M, hM⟩ := (finite_range fun i => ‖q i‖).bddAbove
    exact ⟨M, fun i => hM ⟨i, rfl⟩⟩
  obtain ⟨w, hw, hMw⟩ : ∃ w ∈ S, M < ‖w‖ := by
    by_contra! h
    exact hb (isBounded_iff_forall_norm_le.2 ⟨M, h⟩)
  rw [crossingIndex_eq_of_isPreconnected hS hq hz hw, crossingIndex_eq_zero_of_lt hM hMw]

end TopComb.Planar

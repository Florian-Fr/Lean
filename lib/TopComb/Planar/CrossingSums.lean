module

public import TopComb.Planar.CrossingIndex

/-!
# Sums of crossings

Let finitely many edges in `ℝ × ℝ` be given, with an integral coefficient for each. If the sum of
the signed crossings of the edges with the horizontal rays is zero at all points that are not on the
edges, then the sum of the first coordinates of the edge vectors, over all edges that are not
horizontal, is zero.

For the proof one looks at the points where the edges cross a horizontal line. On the line the sum
of the coefficients of the edges through each point is zero, so the sum of the first coordinates of
the crossing points is zero (`TopComb.Planar.sum_mul_eq_zero_of_forall_notMem`). The comparison of
the limits of this sum from below and from above at the height `h` shows that the sum of the first
coordinates of the vertices at the height `h`, with signs for the initial and the final vertices, is
zero. The sum over all heights gives the result.

## Main results

* `TopComb.Planar.sum_lineAt_eq_zero`: the sum of the first coordinates of the crossing points.
* `TopComb.Planar.sum_fst_sub_eq_zero`: the sum over all edges that are not horizontal.
-/

@[expose] public section

open Set Filter Topology

namespace TopComb.Planar

variable {ι : Type*} [Fintype ι]

/-- If a combination of indicator functions of the half-lines `{x | x < t i}` is zero outside of the
points `t i`, then the combination of the numbers `t i` with the same coefficients is zero. -/
theorem sum_mul_eq_zero_of_forall_notMem {k : ι → ℤ} {t : ι → ℝ}
    (h : ∀ x ∉ range t, ∑ i, k i * (if x < t i then 1 else 0) = 0) :
    ∑ i, (k i : ℝ) * t i = 0 := by
  classical
  have hfib (s : ℝ) : ∑ i with t i = s, k i = 0 := by
    have h1 : ∀ᶠ x in 𝓝[<] s, ∀ i, x ≠ t i ∧ (x < t i ↔ s ≤ t i) := by
      refine eventually_all.2 fun i => ?_
      rcases le_or_gt s (t i) with h2 | h2
      · filter_upwards [self_mem_nhdsWithin] with x hx
        have h3 : x < t i := lt_of_lt_of_le hx h2
        exact ⟨h3.ne, iff_of_true h3 h2⟩
      · filter_upwards [nhdsWithin_le_nhds (eventually_gt_nhds h2)] with x hx
        exact ⟨hx.ne', iff_of_false hx.not_gt h2.not_ge⟩
    have h1' : ∀ᶠ x in 𝓝[>] s, ∀ i, x ≠ t i ∧ (x < t i ↔ s < t i) := by
      refine eventually_all.2 fun i => ?_
      rcases lt_or_ge s (t i) with h2 | h2
      · filter_upwards [nhdsWithin_le_nhds (eventually_lt_nhds h2)] with x hx
        exact ⟨hx.ne, iff_of_true hx h2⟩
      · filter_upwards [self_mem_nhdsWithin] with x hx
        have h3 : t i < x := lt_of_le_of_lt h2 hx
        exact ⟨h3.ne', iff_of_false h3.not_gt h2.not_gt⟩
    obtain ⟨x, hx⟩ := h1.exists
    obtain ⟨y, hy⟩ := h1'.exists
    have h3 := h x (by rintro ⟨i, hi⟩; exact (hx i).1 hi.symm)
    have h4 := h y (by rintro ⟨i, hi⟩; exact (hy i).1 hi.symm)
    rw [Finset.sum_filter]
    refine Eq.trans ?_ ((congrArg₂ (· - ·) h3 h4).trans (sub_zero 0))
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [(hx i).2, (hy i).2]
    rcases lt_trichotomy s (t i) with h5 | h5 | h5
    · rw [ite_eq_right h5.ne', ite_eq_left h5.le, ite_eq_left h5]
      ring
    · rw [ite_eq_left h5.symm, ite_eq_left h5.le, ite_eq_right h5.not_lt]
      ring
    · rw [ite_eq_right h5.ne, ite_eq_right h5.not_ge, ite_eq_right h5.not_gt]
      ring
  rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ.image t)
    (fun i _ => Finset.mem_image_of_mem t (Finset.mem_univ i))]
  refine Finset.sum_eq_zero fun s _ => ?_
  rw [Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.1 hi).2], ← Finset.sum_mul,
    ← Int.cast_sum, hfib, Int.cast_zero, zero_mul]

variable {a b : ι → ℝ × ℝ} {c : ι → ℤ}

/-- On a horizontal line that contains no vertex, the sum of the first coordinates of the points
where the edges cross the line, with the signs of the crossings and with the coefficients, is
zero. -/
theorem sum_lineAt_eq_zero (h : ∀ z, (∀ i, z ∉ segment ℝ (a i) (b i)) →
    ∑ i, c i * crossing (a i) (b i) z = 0) {y : ℝ} (hy : ∀ i, y ≠ (a i).2) :
    ∑ i, ((c i * crossingSign (a i) (b i) y : ℤ) : ℝ) * lineAt (a i) (b i) y = 0 := by
  refine sum_mul_eq_zero_of_forall_notMem fun x hx => ?_
  refine Eq.trans ?_ (h (x, y) fun i hi => ?_)
  · exact Finset.sum_congr rfl fun i _ => mul_assoc _ _ _
  · by_cases hab : (a i).2 = (b i).2
    · rw [segment_eq_image'] at hi
      obtain ⟨t, -, ht⟩ := hi
      refine hy i ?_
      have h1 := congrArg Prod.snd ht
      simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_sub, hab, sub_self, smul_zero, add_zero]
        at h1
      rw [← h1, hab]
    · exact hx ⟨i, (eq_lineAt_of_mem_segment hab hi).symm⟩

/-- At every height `h`, the sum of the first coordinates of the final vertices of the edges at this
height is the sum of the first coordinates of the initial vertices at this height. Horizontal edges
are left out. -/
theorem sum_fst_at_height (h : ∀ z, (∀ i, z ∉ segment ℝ (a i) (b i)) →
    ∑ i, c i * crossing (a i) (b i) z = 0) (y : ℝ) :
    ∑ i, (if (a i).2 = (b i).2 then 0 else
      (c i : ℝ) * ((if (b i).2 = y then (b i).1 else 0) - if (a i).2 = y then (a i).1 else 0)) =
      0 := by
  have hcont (k : ι → ℤ) : Continuous fun x => ∑ i, (k i : ℝ) * lineAt (a i) (b i) x :=
    continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_lineAt _ _)
  -- the limit from above
  have h1 : ∑ i, ((c i * crossingSign (a i) (b i) y : ℤ) : ℝ) * lineAt (a i) (b i) y = 0 := by
    refine tendsto_nhds_unique (((hcont _).tendsto y).mono_left (nhdsWithin_le_nhds (s := Ioi y)))
      (tendsto_nhds_of_eventually_eq ?_)
    have h2 (s : ℝ) : ∀ᶠ x in 𝓝[>] y, x ≠ s ∧ (x < s ↔ y < s) := by
      rcases lt_or_ge y s with h2 | h2
      · filter_upwards [nhdsWithin_le_nhds (eventually_lt_nhds h2)] with x hx
        exact ⟨hx.ne, iff_of_true hx h2⟩
      · filter_upwards [self_mem_nhdsWithin] with x hx
        have h3 : s < x := lt_of_le_of_lt h2 hx
        exact ⟨h3.ne', iff_of_false h3.not_gt h2.not_gt⟩
    filter_upwards [eventually_all.2 fun i => h2 (a i).2, eventually_all.2 fun i => h2 (b i).2]
      with x hxa hxb
    rw [← sum_lineAt_eq_zero h fun i => (hxa i).1]
    simp only [crossingSign, (hxa _).2, (hxb _).2]
  -- the limit from below
  have h1' : ∑ i, ((c i * ((if y ≤ (b i).2 then 1 else 0) - if y ≤ (a i).2 then 1 else 0) : ℤ) : ℝ)
      * lineAt (a i) (b i) y = 0 := by
    refine tendsto_nhds_unique (((hcont _).tendsto y).mono_left (nhdsWithin_le_nhds (s := Iio y)))
      (tendsto_nhds_of_eventually_eq ?_)
    have h2 (s : ℝ) : ∀ᶠ x in 𝓝[<] y, x ≠ s ∧ (x < s ↔ y ≤ s) := by
      rcases le_or_gt y s with h2 | h2
      · filter_upwards [self_mem_nhdsWithin] with x hx
        have h3 : x < s := lt_of_lt_of_le hx h2
        exact ⟨h3.ne, iff_of_true h3 h2⟩
      · filter_upwards [nhdsWithin_le_nhds (eventually_gt_nhds h2)] with x hx
        exact ⟨hx.ne', iff_of_false hx.not_gt h2.not_ge⟩
    filter_upwards [eventually_all.2 fun i => h2 (a i).2, eventually_all.2 fun i => h2 (b i).2]
      with x hxa hxb
    rw [← sum_lineAt_eq_zero h fun i => (hxa i).1]
    simp only [crossingSign, (hxa _).2, (hxb _).2]
  have hstep (s : ℝ) : (if y ≤ s then (1 : ℝ) else 0) - (if y < s then 1 else 0) =
      if s = y then 1 else 0 := by
    rcases lt_trichotomy y s with h5 | h5 | h5
    · rw [ite_eq_right h5.ne', ite_eq_left h5.le, ite_eq_left h5, sub_self]
    · rw [ite_eq_left h5.symm, ite_eq_left h5.le, ite_eq_right h5.not_lt, sub_zero]
    · rw [ite_eq_right h5.ne, ite_eq_right h5.not_ge, ite_eq_right h5.not_gt, sub_self]
  refine Eq.trans ?_ ((congrArg₂ (· - ·) h1' h1).trans (sub_zero 0))
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h3 := hstep (a i).2
  have h4 := hstep (b i).2
  have h5 : ((c i * ((if y ≤ (b i).2 then 1 else 0) - if y ≤ (a i).2 then 1 else 0) : ℤ) : ℝ) *
      lineAt (a i) (b i) y - ((c i * crossingSign (a i) (b i) y : ℤ) : ℝ) * lineAt (a i) (b i) y =
      c i * (((if (b i).2 = y then 1 else 0) - if (a i).2 = y then 1 else 0) *
        lineAt (a i) (b i) y) := by
    rw [← h3, ← h4, crossingSign]
    push_cast
    ring
  rw [h5]
  by_cases hab : (a i).2 = (b i).2
  · rw [ite_eq_left hab, hab, sub_self, zero_mul, mul_zero]
  rw [ite_eq_right hab]
  congr 1
  by_cases ha : (a i).2 = y
  · have hb : (b i).2 ≠ y := fun hb => hab (ha.trans hb.symm)
    rw [ite_eq_left ha, ite_eq_left ha, ite_eq_right hb, ite_eq_right hb, ← ha, lineAt_left]
    ring
  · by_cases hb : (b i).2 = y
    · rw [ite_eq_right ha, ite_eq_right ha, ite_eq_left hb, ite_eq_left hb, ← hb, lineAt_right hab]
      ring
    · simp [ha, hb]

/-- **Sums of crossings.** If the sum of the crossings of the edges, with the coefficients `c i`, is
zero at all points that are not on the edges, then the sum of the first coordinates of the edge
vectors with the same coefficients, over all edges that are not horizontal, is zero. -/
theorem sum_fst_sub_eq_zero (h : ∀ z, (∀ i, z ∉ segment ℝ (a i) (b i)) →
    ∑ i, c i * crossing (a i) (b i) z = 0) :
    ∑ i with (a i).2 ≠ (b i).2, (c i : ℝ) * ((b i).1 - (a i).1) = 0 := by
  classical
  let H : Finset ℝ := (Finset.univ.image fun i => (a i).2) ∪ Finset.univ.image fun i => (b i).2
  have h1 := Finset.sum_eq_zero fun y (_ : y ∈ H) => sum_fst_at_height h y
  rw [Finset.sum_comm] at h1
  rw [Finset.sum_filter]
  refine Eq.trans ?_ h1
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hab : (a i).2 = (b i).2
  · simp [hab]
  · have ha : (a i).2 ∈ H :=
      Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    have hb : (b i).2 ∈ H :=
      Finset.mem_union_right _ (Finset.mem_image_of_mem (fun i => (b i).2) (Finset.mem_univ i))
    simp only [hab, ite_false, ne_eq, not_false_eq_true, ite_true]
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq,
      ite_eq_left ha, ite_eq_left hb]

end TopComb.Planar

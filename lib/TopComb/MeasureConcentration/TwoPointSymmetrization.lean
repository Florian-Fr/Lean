module

public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import Mathlib.Topology.MetricSpace.Closeds

/-!
# Two-point symmetrization

Let `σ` be an isometric involution of a metric space and let `H` be a closed set that contains at
least one of the points `x` and `σ x`, for all `x`, and both only if they are equal. The two-point
symmetrization of a set `B` moves the points of `B` to `H`: of a pair `x`, `σ x` with exactly one
point in `B` it takes the point in `H`. If two points of `H` are at most as far from each other as
one of them is from the image of the other, then the symmetrization does not change the measure of
`B` and does not increase the measures of the neighbourhoods of `B`.

In a compact space the space of nonempty closed sets with the Hausdorff distance is compact. So
among the sets whose neighbourhoods are not larger than those of `A` there is one with the largest
intersection with a given set `C`. If the reflections `σ` can move points of `B \ C` to `C \ B`
without moving points of `C` away from `C`, then this set covers `C` up to a set of measure `0`.
This is the principle behind the isoperimetric inequality on the sphere.

* `TopComb.IsTwoPointReflection`: the conditions on `σ` and `H`.
* `TopComb.twoPointSymmetrization`: the symmetrization.
* `TopComb.IsTwoPointReflection.measure_symmetrization`,
  `TopComb.IsTwoPointReflection.measure_thickening_symmetrization_le`: the measure and the
  neighbourhoods.
* `TopComb.IsTwoPointReflection.two_mul_measure_inter_add_le`: the intersection with `C`.
* `TopComb.exists_measure_diff_eq_zero`: the passage to a set that covers `C`.
-/

@[expose] public section

open Filter MeasureTheory Metric Set TopologicalSpace

open scoped ENNReal Topology

namespace TopComb

variable {X : Type*}

/-- The **two-point symmetrization** of `B`: a point `x` of `H` belongs to it if `x` or `σ x` is in
`B`, and every other point if both are. -/
def twoPointSymmetrization (σ : X → X) (H B : Set X) : Set X :=
  H ∩ (B ∪ σ ⁻¹' B) ∪ B ∩ σ ⁻¹' B

section Metric

variable [PseudoMetricSpace X] [MeasurableSpace X] {P : Measure X} {σ : X → X} {H B C : Set X}

/-- A measure preserving isometric involution `σ` together with a closed set `H`, one side of the
reflection: every pair `x`, `σ x` meets `H`, in one point if `x ≠ σ x`, and the points of `H` are
not nearer to the images of the points of `H` than to these points. -/
structure IsTwoPointReflection (P : Measure X) (σ : X → X) (H : Set X) : Prop where
  isometry : Isometry σ
  involutive : Function.Involutive σ
  measurePreserving : MeasurePreserving σ P P
  isClosed : IsClosed H
  mem_or : ∀ x, x ∈ H ∨ σ x ∈ H
  eq_of_mem : ∀ x ∈ H, σ x ∈ H → σ x = x
  dist_le : ∀ x ∈ H, ∀ y ∈ H, dist x y ≤ dist x (σ y)

namespace IsTwoPointReflection

variable (h : IsTwoPointReflection P σ H)

include h

private theorem measurableSet [OpensMeasurableSpace X] : MeasurableSet H := h.isClosed.measurableSet

theorem isClosed_symmetrization (hB : IsClosed B) : IsClosed (twoPointSymmetrization σ H B) :=
  have h1 := hB.preimage h.isometry.continuous
  (h.isClosed.inter (hB.union h1)).union (hB.inter h1)

theorem nonempty_symmetrization (hB : B.Nonempty) : (twoPointSymmetrization σ H B).Nonempty := by
  obtain ⟨x, hx⟩ := hB
  rcases h.mem_or x with h1 | h1
  · exact ⟨x, .inl ⟨h1, .inl hx⟩⟩
  · exact ⟨σ x, .inl ⟨h1, .inr (by rwa [mem_preimage, h.involutive x])⟩⟩

/-- The neighbourhoods of the symmetrization lie in the symmetrizations of the neighbourhoods. -/
theorem thickening_symmetrization_subset (t : ℝ) :
    thickening t (twoPointSymmetrization σ H B) ⊆ twoPointSymmetrization σ H (thickening t B) := by
  have hd : ∀ x y, dist (σ x) (σ y) = dist x y := h.isometry.dist_eq
  have hs : ∀ x y, dist (σ x) y = dist x (σ y) := fun x y => by rw [← hd, h.involutive]
  intro y hy
  obtain ⟨x, hx, hyx⟩ := mem_thickening_iff.1 hy
  -- a point of `B` near `y` and a point of `B` near `σ y`
  have key : ∀ z, x ∈ B ∧ dist z x < t ∨ σ x ∈ B ∧ dist z (σ x) < t → z ∈ thickening t B := by
    rintro z (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact mem_thickening_iff.2 ⟨x, h1, h2⟩
    · exact mem_thickening_iff.2 ⟨σ x, h1, h2⟩
  by_cases hyH : y ∈ H
  · refine .inl ⟨hyH, ?_⟩
    have h1 : x ∈ B ∨ σ x ∈ B := by
      rcases hx with ⟨-, h1⟩ | ⟨h1, -⟩
      exacts [h1, .inl h1]
    rcases h1 with h1 | h1
    · exact .inl (key _ (.inl ⟨h1, hyx⟩))
    · exact .inr (key _ (.inr ⟨h1, by rwa [hd]⟩))
  · have hyH' := (h.mem_or y).resolve_left hyH
    refine .inr ?_
    rcases hx with ⟨hxH, h1⟩ | ⟨h1, h2⟩
    · have h3 : dist (σ y) x < t := by
        refine lt_of_le_of_lt ?_ hyx
        have h4 := h.dist_le x hxH (σ y) hyH'
        rwa [h.involutive, dist_comm, dist_comm x] at h4
      rcases h1 with h1 | h1
      · exact ⟨key _ (.inl ⟨h1, hyx⟩), key _ (.inl ⟨h1, h3⟩)⟩
      · exact ⟨key _ (.inr ⟨h1, by rwa [← hs]⟩), key _ (.inr ⟨h1, by rwa [hd]⟩)⟩
    · exact ⟨key _ (.inl ⟨h1, hyx⟩), key _ (.inr ⟨h2, by rwa [hd]⟩)⟩

/-- An inequality between the measures of two sets that can be checked on the pairs `x`, `σ x`. -/
private theorem two_mul_measure_add_le {S T U : Set X} (hS : MeasurableSet S)
    (hT : MeasurableSet T) (hU : MeasurableSet U)
    (hp : ∀ x, S.indicator (1 : X → ℝ≥0∞) x + S.indicator 1 (σ x) + U.indicator 1 x ≤
      T.indicator 1 x + T.indicator 1 (σ x)) : 2 * P S + P U ≤ 2 * P T := by
  have h1 : ∀ {V : Set X}, MeasurableSet V →
      ∫⁻ x, (V.indicator (1 : X → ℝ≥0∞) x + V.indicator 1 (σ x)) ∂P = 2 * P V := by
    intro V hV
    have hm : Measurable (V.indicator (1 : X → ℝ≥0∞)) := measurable_one.indicator hV
    rw [lintegral_add_left hm, h.measurePreserving.lintegral_comp hm, lintegral_indicator_one hV,
      two_mul]
  have hm : Measurable (U.indicator (1 : X → ℝ≥0∞)) := measurable_one.indicator hU
  rw [← h1 hS, ← h1 hT, ← lintegral_indicator_one hU, ← lintegral_add_right _ hm]
  exact lintegral_mono hp

/-- The points of a pair `x`, `σ x` in the symmetrization are as many as those in the set. -/
private theorem indicator_add (B : Set X) (x : X) :
    (twoPointSymmetrization σ H B).indicator (1 : X → ℝ≥0∞) x +
      (twoPointSymmetrization σ H B).indicator 1 (σ x) = B.indicator 1 x + B.indicator 1 (σ x) := by
  classical
  have h1 := h.mem_or x
  by_cases h2 : x ∈ H <;> by_cases h3 : σ x ∈ H <;> by_cases h4 : x ∈ B <;>
    by_cases h5 : σ x ∈ B <;>
    simp_all [twoPointSymmetrization, h.involutive x, h.eq_of_mem x]

/-- The symmetrization has the same measure. -/
theorem measure_symmetrization [OpensMeasurableSpace X] (hB : MeasurableSet B) :
    P (twoPointSymmetrization σ H B) = P B := by
  have hm := h.measurePreserving.measurable hB
  have hs : MeasurableSet (twoPointSymmetrization σ H B) :=
    (h.measurableSet.inter (hB.union hm)).union (hB.inter hm)
  have h1 := h.two_mul_measure_add_le hs hB .empty fun x => by
    simp [h.indicator_add B x]
  have h2 := h.two_mul_measure_add_le hB hs .empty fun x => by
    simp [h.indicator_add B x]
  rw [measure_empty, add_zero] at h1 h2
  have h3 : (2 : ℝ≥0∞) ≠ 0 := two_ne_zero
  have h4 : (2 : ℝ≥0∞) ≠ ∞ := ENNReal.ofNat_ne_top
  exact le_antisymm ((ENNReal.mul_le_mul_iff_right h3 h4).1 h1)
    ((ENNReal.mul_le_mul_iff_right h3 h4).1 h2)

/-- The neighbourhoods of the symmetrization are not larger than those of the set. -/
theorem measure_thickening_symmetrization_le [OpensMeasurableSpace X] (t : ℝ) (B : Set X) :
    P (thickening t (twoPointSymmetrization σ H B)) ≤ P (thickening t B) :=
  (measure_mono (h.thickening_symmetrization_subset t)).trans_eq
    (h.measure_symmetrization isOpen_thickening.measurableSet)

/-- The intersection with a set `C` grows by at least half of the measure of the points of `C \ B`
whose images are in `B \ C`, if the images of the points of `C` that lie in `H` are in `C`. -/
theorem two_mul_measure_inter_add_le [OpensMeasurableSpace X] (hB : MeasurableSet B)
    (hC : MeasurableSet C) (hCH : ∀ x ∈ C, σ x ∈ H → σ x ∈ C) :
    2 * P (B ∩ C) + P (C \ B ∩ σ ⁻¹' (B \ C)) ≤ 2 * P (twoPointSymmetrization σ H B ∩ C) := by
  classical
  have hm := h.measurePreserving.measurable hB
  refine h.two_mul_measure_add_le (hB.inter hC)
    (((h.measurableSet.inter (hB.union hm)).union (hB.inter hm)).inter hC)
    ((hC.diff hB).inter (h.measurePreserving.measurable (hB.diff hC))) fun x => ?_
  have h1 := h.mem_or x
  have h6 := hCH x
  have h7 := hCH (σ x)
  rw [h.involutive x] at h7
  by_cases h2 : x ∈ H <;> by_cases h3 : σ x ∈ H <;> by_cases h4 : x ∈ B <;>
    by_cases h5 : σ x ∈ B <;> by_cases h8 : x ∈ C <;> by_cases h9 : σ x ∈ C <;>
    simp_all [twoPointSymmetrization, h.involutive x, h.eq_of_mem x]

end IsTwoPointReflection

end Metric

section Compact

variable [MetricSpace X] [MeasurableSpace X] [BorelSpace X] {P : Measure X} [IsFiniteMeasure P]

omit [MeasurableSpace X] [BorelSpace X] in
/-- A set at Hausdorff distance less than `ε` from `L` lies in the neighbourhood of `L`. -/
private theorem subset_thickening_of_dist_lt {K L : NonemptyCompacts X} {ε : ℝ}
    (h : dist K L < ε) : (K : Set X) ⊆ thickening ε (L : Set X) := fun x hx => by
  have h5 := infDist_le_infDist_add_hausdorffDist (x := x) (s := (K : Set X)) (t := (L : Set X))
    (hausdorffEDist_ne_top_of_nonempty_of_bounded K.nonempty L.nonempty K.isCompact.isBounded
      L.isCompact.isBounded)
  rw [infDist_zero_of_mem hx, zero_add, ← TopologicalSpace.NonemptyCompacts.dist_eq] at h5
  exact mem_thickening_iff.2 ((infDist_lt_iff L.nonempty).1 (h5.trans_lt h))

/-- The measure is upper semicontinuous on the space of nonempty compact sets. -/
theorem upperSemicontinuous_measure_nonemptyCompacts :
    UpperSemicontinuous fun K : NonemptyCompacts X => P K := by
  intro K r hr
  have h1 := tendsto_measure_cthickening_of_isClosed (μ := P) (s := (K : Set X))
    ⟨1, one_pos, measure_ne_top _ _⟩ K.isCompact.isClosed
  have h2 := (h1.mono_left (nhdsWithin_le_nhds (s := Ioi 0))).eventually_lt_const (u := r) hr
  obtain ⟨ε, h3, hε⟩ := (h2.and self_mem_nhdsWithin).exists
  filter_upwards [ball_mem_nhds K hε] with L hL
  exact (measure_mono ((subset_thickening_of_dist_lt hL).trans
    (thickening_subset_cthickening _ _))).trans_lt h3

omit [BorelSpace X] [IsFiniteMeasure P] in
/-- The measure of the open neighbourhood of radius `t` is lower semicontinuous on the space of
nonempty compact sets. -/
theorem lowerSemicontinuous_measure_thickening (t : ℝ) :
    LowerSemicontinuous fun K : NonemptyCompacts X => P (thickening t (K : Set X)) := by
  intro K r hr
  obtain ⟨u, hu, hut, hlim⟩ := exists_seq_strictMono_tendsto t
  have h1 : thickening t (K : Set X) = ⋃ n, thickening (u n) (K : Set X) := by
    refine Subset.antisymm (fun x hx => ?_)
      (iUnion_subset fun n => thickening_mono (hut n).le _)
    obtain ⟨y, hy, hxy⟩ := mem_thickening_iff.1 hx
    obtain ⟨n, hn⟩ := (hlim.eventually_const_lt hxy).exists
    exact mem_iUnion.2 ⟨n, mem_thickening_iff.2 ⟨y, hy, hn⟩⟩
  have h2 : Monotone fun n => thickening (u n) (K : Set X) := fun m n hmn =>
    thickening_mono (hu.monotone hmn) _
  change r < P (thickening t (K : Set X)) at hr
  rw [h1, h2.measure_iUnion] at hr
  obtain ⟨n, hn⟩ := lt_iSup_iff.1 hr
  filter_upwards [ball_mem_nhds K (sub_pos.2 (hut n))] with L hL
  refine hn.trans_le (measure_mono ?_)
  refine (thickening_subset_of_subset _ (subset_thickening_of_dist_lt
    (by rw [dist_comm]; exact hL))).trans ((thickening_thickening_subset _ _ _).trans ?_)
  rw [add_sub_cancel]

/-- A summand of a finite sum that does not make it larger is `0`. -/
private theorem eq_zero_of_add_le {a b : ℝ≥0∞} (ha : a ≠ ∞) (h : a + b ≤ a) : b = 0 :=
  nonpos_iff_eq_zero.1 ((ENNReal.add_le_add_iff_left ha).1 (h.trans (add_zero a).ge))

/-- **Symmetrization to a given set.** Let `X` be compact, let `A` be a nonempty closed set and let
`C` be a closed set with `P C ≤ P A`. Suppose that for every closed set `B` with `P (C \ B) > 0` and
`P (B \ C) > 0` there is a two-point reflection that maps some points of `C \ B`, of positive
measure, to `B \ C`, and maps no point of `C` to a point of `H \ C`. Then there is a nonempty closed
set `B` that contains almost all of `C` and whose neighbourhoods are not larger than those
of `A`. -/
theorem exists_measure_diff_eq_zero [CompactSpace X] {A C : Set X} (hA : IsClosed A)
    (hA' : A.Nonempty) (hC : IsClosed C) (hCA : P C ≤ P A)
    (hr : ∀ B : Set X, IsClosed B → P (C \ B) ≠ 0 → P (B \ C) ≠ 0 →
      ∃ σ H, IsTwoPointReflection P σ H ∧ (∀ x ∈ C, σ x ∈ H → σ x ∈ C) ∧
        P (C \ B ∩ σ ⁻¹' (B \ C)) ≠ 0) :
    ∃ B : Set X, IsClosed B ∧ P (C \ B) = 0 ∧
      ∀ t : ℝ, P (thickening t B) ≤ P (thickening t A) := by
  set 𝓕 : Set (NonemptyCompacts X) :=
    {K | P A ≤ P K} ∩ ⋂ t : ℝ, {K | P (thickening t (K : Set X)) ≤ P (thickening t A)} with h𝓕
  have hcl : IsClosed 𝓕 :=
    (upperSemicontinuous_measure_nonemptyCompacts.isClosed_preimage (P A)).inter
      (isClosed_iInter fun t => (lowerSemicontinuous_measure_thickening t).isClosed_preimage _)
  have husc : UpperSemicontinuous fun K : NonemptyCompacts X => P (K ∩ C) := by
    have h1 := upperSemicontinuous_measure_nonemptyCompacts (P := P.restrict C)
    simpa only [Measure.restrict_apply' hC.measurableSet] using h1
  obtain ⟨K, hK, hmax⟩ := UpperSemicontinuousOn.exists_isMaxOn (s := 𝓕)
    ⟨⟨⟨A, hA.isCompact⟩, hA'⟩, le_refl (P A), mem_iInter.2 fun t => le_refl (P (thickening t A))⟩
    hcl.isCompact (husc.upperSemicontinuousOn _)
  have hKt := fun t => mem_iInter.1 hK.2 t
  refine ⟨K, K.isCompact.isClosed, ?_, hKt⟩
  by_contra h0
  have hKc := K.isCompact.isClosed
  have h1 : P ((K : Set X) \ C) ≠ 0 := fun h2 => h0 <| by
    have h3 := measure_inter_add_sdiff (μ := P) (K : Set X) hC.measurableSet
    have h4 := measure_inter_add_sdiff (μ := P) C hKc.measurableSet
    rw [h2, add_zero, inter_comm] at h3
    have h5 : P C ≤ P (C ∩ K) := (hCA.trans hK.1).trans_eq h3.symm
    rw [← h4] at h5
    exact eq_zero_of_add_le (measure_ne_top P _) h5
  obtain ⟨σ, H, h, hCH, h2⟩ := hr K hKc h0 h1
  set L : NonemptyCompacts X := ⟨⟨twoPointSymmetrization σ H K,
    (h.isClosed_symmetrization hKc).isCompact⟩, h.nonempty_symmetrization K.nonempty⟩
  have hL : L ∈ 𝓕 := ⟨hK.1.trans_eq (h.measure_symmetrization hKc.measurableSet).symm,
    mem_iInter.2 fun t => (h.measure_thickening_symmetrization_le t K).trans (hKt t)⟩
  have h3 := h.two_mul_measure_inter_add_le hKc.measurableSet hC.measurableSet hCH
  have h4 : P (twoPointSymmetrization σ H K ∩ C) ≤ P (K ∩ C) := hmax hL
  have h5 := h3.trans (mul_le_mul_right h4 2)
  exact h2 (eq_zero_of_add_le (ENNReal.mul_ne_top (by simp) (measure_ne_top P _)) h5)

end Compact

end TopComb

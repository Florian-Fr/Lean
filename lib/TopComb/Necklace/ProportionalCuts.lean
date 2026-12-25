module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.Calculus.LocalExtr.Rolle

/-!
# A given fraction of each of two colors with two cuts

N. Alon and D. B. West, *The Borsuk–Ulam theorem and bisection of necklaces*, Proc. Amer. Math. Soc.
98 (1986), 623–628, Proposition 4.3: if the points of `[0, 1]` have two colors and `0 ≤ α ≤ 1`, then
two cuts suffice to form a set of intervals that captures the fraction `α` of each of the two colors
(`exists_two_cuts`). The set is an arc of length `α` of the circle `[0, 1]` with its ends identified
(`circleArc`).

As in the paper, the average over all arcs of length `α` of the measure of the first color is `α`
times its total measure (`exists_arc_increment_eq`).
-/

@[expose] public section

noncomputable section

open MeasureTheory Set intervalIntegral

namespace TopComb.Necklace

/-- For a continuous function `F` on `[0, 1]` with `F 0 = 0` and `0 ≤ α ≤ 1`, on some arc of length
`α` of the circle `[0, 1] / (0 = 1)` the increment of `F` is `α * F 1`. -/
theorem exists_arc_increment_eq {F : ℝ → ℝ} (hF : ContinuousOn F (Icc 0 1)) (h0 : F 0 = 0) {α : ℝ}
    (hα : α ∈ Icc (0 : ℝ) 1) :
    ∃ x ∈ Icc (0 : ℝ) 1, (x + α ≤ 1 ∧ F (x + α) - F x = α * F 1) ∨
      (1 ≤ x + α ∧ F 1 - F x + F (x + α - 1) = α * F 1) := by
  -- the periodic continuation of the increments
  let P (y : ℝ) : ℝ := max 0 (min 1 y)
  have hP : Continuous P := by fun_prop
  have hP01 (y) : P y ∈ Icc (0 : ℝ) 1 :=
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hPid {y : ℝ} (h : y ∈ Icc (0 : ℝ) 1) : P y = y := by
    simp only [P, min_eq_right h.2, max_eq_right h.1]
  have hP0 {y : ℝ} (h : y ≤ 0) : P y = 0 :=
    max_eq_left ((min_le_right _ _).trans h)
  have hP1 {y : ℝ} (h : 1 ≤ y) : P y = 1 := by
    simp only [P, min_eq_left h, max_eq_right zero_le_one]
  let H (y : ℝ) : ℝ := F (P y) + F (P (y - 1))
  have hH : Continuous H := (hF.comp_continuous hP hP01).add
    (hF.comp_continuous (hP.comp (continuous_id.sub continuous_const)) fun _ => hP01 _)
  have hHle {y : ℝ} (h : y ∈ Icc (0 : ℝ) 1) : H y = F y := by
    simp only [H, hPid h, hP0 (by linarith [h.2] : y - 1 ≤ 0), h0, add_zero]
  have hHge {y : ℝ} (h : y ∈ Icc (1 : ℝ) 2) : H y = F 1 + F (y - 1) := by
    simp only [H, hP1 h.1, hPid (by constructor <;> linarith [h.1, h.2] : y - 1 ∈ Icc (0 : ℝ) 1)]
  let G (x : ℝ) : ℝ := H (x + α) - H x - α * F 1
  have hG : Continuous G := by
    have : Continuous fun x => H (x + α) := hH.comp (continuous_id.add continuous_const)
    exact (this.sub hH).sub continuous_const
  have hint (a b : ℝ) : IntervalIntegrable H volume a b := hH.intervalIntegrable a b
  have hzero : ∫ x in (0 : ℝ)..1, G x = 0 := by
    have h1 : ∫ x in (0 : ℝ)..1, H (x + α) = ∫ x in α..(1 + α), H x := by
      rw [integral_comp_add_right (fun x => H x), zero_add]
    have h2 : ∫ x in (1 : ℝ)..(1 + α), H x = α * F 1 + ∫ x in (0 : ℝ)..α, H x := by
      have h3 : ∫ x in (0 : ℝ)..α, H (x + 1) = ∫ x in (1 : ℝ)..(1 + α), H x := by
        rw [integral_comp_add_right (fun x => H x), zero_add, add_comm α]
      have h4 : ∫ x in (0 : ℝ)..α, H (x + 1) = ∫ x in (0 : ℝ)..α, (F 1 + H x) := by
        refine integral_congr fun x hx => ?_
        rw [uIcc_of_le hα.1] at hx
        have hx1 : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1, hx.2.trans hα.2⟩
        rw [hHge ⟨by linarith [hx1.1], by linarith [hx1.2]⟩, hHle hx1, add_sub_cancel_right]
      rw [← h3, h4, integral_add (by simp) (hint _ _),
        intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    have h5 := integral_add_adjacent_intervals (hint 0 α) (hint α (1 + α))
    have h6 := integral_add_adjacent_intervals (hint 0 1) (hint 1 (1 + α))
    have hs : IntervalIntegrable (fun x => H (x + α)) volume 0 1 :=
      (hH.comp (continuous_id.add continuous_const)).intervalIntegrable _ _
    simp only [G]
    rw [integral_sub (hs.sub (hint _ _)) (by simp), integral_sub hs (hint _ _), h1,
      intervalIntegral.integral_const, smul_eq_mul]
    linarith
  -- Rolle's theorem for the integral
  obtain ⟨x, hx, hx0⟩ := exists_hasDerivAt_eq_zero (f := fun x => ∫ y in (0 : ℝ)..x, G y) (f' := G)
    zero_lt_one ((continuous_primitive (fun a b => hG.intervalIntegrable a b) 0).continuousOn)
    (by rw [integral_same]; exact hzero.symm)
    fun x _ => integral_hasDerivAt_right (hG.intervalIntegrable _ _)
      hG.stronglyMeasurable.stronglyMeasurableAtFilter hG.continuousAt
  have hx' : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1.le, hx.2.le⟩
  refine ⟨x, hx', ?_⟩
  simp only [G, hHle hx'] at hx0
  rcases le_total (x + α) 1 with h | h
  · refine Or.inl ⟨h, ?_⟩
    rw [hHle ⟨by linarith [hx.1, hα.1], h⟩] at hx0
    linarith
  · refine Or.inr ⟨h, ?_⟩
    rw [hHge ⟨h, by linarith [hx.2, hα.2]⟩] at hx0
    linarith

/-- The arc of length `α` that begins at `x` on the circle `[0, 1]` with its ends identified. It is
an interval or the union of an interval at the beginning and one at the end of `[0, 1]`. Its ends
are the only cuts. -/
def circleArc (x α : ℝ) : Set ℝ :=
  if x + α ≤ 1 then Ioc x (x + α) else Ioc 0 (x + α - 1) ∪ Ioc x 1

/-- **A given fraction of two colors with two cuts** (N. Alon and D. B. West (1986), Proposition
4.3). Let the points of the unit interval be divided into a measurable set `A` and its complement,
and let `0 ≤ α ≤ 1`. There is a set formed by two cuts, an arc of the circle, that contains the
fraction `α` of the measure of each of the two colors. -/
theorem exists_two_cuts {A : Set ℝ} (hA : MeasurableSet A) (hA1 : A ⊆ Ioc 0 1) {α : ℝ}
    (hα : α ∈ Icc (0 : ℝ) 1) :
    ∃ x ∈ Icc (0 : ℝ) 1, circleArc x α ⊆ Ioc 0 1 ∧
      volume.real (A ∩ circleArc x α) = α * volume.real A ∧
      volume.real ((Ioc 0 1 \ A) ∩ circleArc x α) = α * volume.real (Ioc 0 1 \ A) := by
  have hfin {S : Set ℝ} (hS : S ⊆ Ioc 0 1) : volume S ≠ ⊤ :=
    measure_ne_top_of_subset hS (by simp)
  let F (x : ℝ) : ℝ := volume.real (A ∩ Ioc 0 x)
  have hfinA (S : Set ℝ) : volume (A ∩ S) ≠ ⊤ := hfin (inter_subset_left.trans hA1)
  -- increments of `F`
  have hinc {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : F y - F x = volume.real (A ∩ Ioc x y) := by
    have h1 : A ∩ Ioc 0 y = (A ∩ Ioc 0 x) ∪ (A ∩ Ioc x y) := by
      rw [← inter_union_distrib_left, Ioc_union_Ioc_eq_Ioc hx hxy]
    have h2 : Disjoint (A ∩ Ioc 0 x) (A ∩ Ioc x y) :=
      (Ioc_disjoint_Ioc_of_le le_rfl).mono inter_subset_right inter_subset_right
    simp only [F]
    rw [h1, measureReal_union h2 (hA.inter measurableSet_Ioc) (hfinA _) (hfinA _),
      add_sub_cancel_left]
  have hF : ContinuousOn F (Icc 0 1) := by
    have hLip : LipschitzOnWith 1 F (Icc 0 1) := by
      refine LipschitzOnWith.of_le_add_mul 1 fun x hx y hy => ?_
      rw [NNReal.coe_one, one_mul, Real.dist_eq]
      rcases le_total x y with h | h
      · have := hinc hx.1 h
        have h2 : 0 ≤ volume.real (A ∩ Ioc x y) := measureReal_nonneg
        have h3 := abs_nonneg (x - y)
        linarith
      · have h1 := hinc hy.1 h
        have h2 : volume.real (A ∩ Ioc y x) ≤ x - y :=
          (measureReal_mono inter_subset_right (by simp)).trans_eq (by simp [h])
        have h3 := le_abs_self (x - y)
        linarith
    exact hLip.continuousOn
  have h0 : F 0 = 0 := by simp [F]
  have h1 : F 1 = volume.real A := by simp only [F]; rw [inter_eq_left.2 hA1]
  obtain ⟨x, hx, h⟩ := exists_arc_increment_eq hF h0 hα
  have hJ : circleArc x α ⊆ Ioc 0 1 ∧ MeasurableSet (circleArc x α) ∧
      volume.real (circleArc x α) = α ∧ volume.real (A ∩ circleArc x α) = α * volume.real A := by
    by_cases hxα : x + α ≤ 1
    · have he : circleArc x α = Ioc x (x + α) := ite_eq_left hxα
      refine ⟨by rw [he]; exact Ioc_subset_Ioc hx.1 hxα, by rw [he]; exact measurableSet_Ioc,
        by rw [he]; simp [hα.1], ?_⟩
      rw [he, ← hinc hx.1 (by linarith [hα.1]), ← h1]
      rcases h with h | h
      · exact h.2
      · have h2 : x + α = 1 := le_antisymm hxα h.1
        have h3 := h.2
        rw [h2, sub_self, h0, add_zero] at h3
        rw [h2, h3]
    · have he : circleArc x α = Ioc 0 (x + α - 1) ∪ Ioc x 1 := ite_eq_right hxα
      have hle : x + α - 1 ≤ x := by linarith [hα.2]
      have hd : Disjoint (Ioc 0 (x + α - 1)) (Ioc x 1) := Ioc_disjoint_Ioc_of_le hle
      refine ⟨?_, by rw [he]; exact measurableSet_Ioc.union measurableSet_Ioc, ?_, ?_⟩
      · rw [he]
        exact union_subset (Ioc_subset_Ioc le_rfl (hle.trans hx.2)) (Ioc_subset_Ioc hx.1 le_rfl)
      · rw [he, measureReal_union hd measurableSet_Ioc (by simp) (by simp), Real.volume_real_Ioc,
          Real.volume_real_Ioc, max_eq_left (by linarith), max_eq_left (by linarith [hx.2])]
        ring
      · rcases h with h | h
        · exact absurd h.1 hxα
        · rw [he, inter_union_distrib_left, measureReal_union (hd.mono inter_subset_right
            inter_subset_right) (hA.inter measurableSet_Ioc) (hfinA _) (hfinA _), ← hinc hx.1 hx.2,
            ← h1, ← h.2, add_comm]
  obtain ⟨hJ1, hJm, hJα, hJA⟩ := hJ
  refine ⟨x, hx, hJ1, hJA, ?_⟩
  have h2 : (Ioc 0 1 \ A) ∩ circleArc x α = circleArc x α \ (A ∩ circleArc x α) := by
    ext y
    simp only [mem_inter_iff, mem_sdiff]
    exact ⟨fun h => ⟨h.2, fun h' => h.1.2 h'.1⟩, fun h => ⟨⟨hJ1 h.1, fun h' => h.2 ⟨h', h.1⟩⟩, h.1⟩⟩
  rw [h2, measureReal_sdiff inter_subset_right (hA.inter hJm) (hfin hJ1),
    measureReal_sdiff hA1 hA (hfin Subset.rfl), hJα, hJA]
  simp
  ring

end TopComb.Necklace

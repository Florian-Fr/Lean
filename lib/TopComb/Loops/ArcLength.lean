module

public import Mathlib.Topology.EMetricSpace.VariationOnFromTo
public import Mathlib.Tactic.NormNum

/-!
# Arc length and cumulative variation

Arc length as finite variation and its continuous cumulative function, used in Theorems 3.1 and 3.2
of arXiv:1806.02484. Bounded variation gives additivity on subintervals and positivity for
nonconstant curves.
-/

@[expose] public section

noncomputable section
open Set

namespace TopComb.Loops

/-- Arc length on a closed parameter interval, expressed as finite variation. -/
def arcLen {E : Type*} [PseudoEMetricSpace E] (γ : ℝ → E) (a b : ℝ) : ℝ :=
  (eVariationOn γ (Icc a b)).toReal

/-- Cumulative arc length from zero, extended as signed variation outside the unit interval. -/
def cumulativeLength {E : Type*} [PseudoEMetricSpace E] (γ : ℝ → E) (s : ℝ) : ℝ :=
  variationOnFromTo γ (Icc 0 1) 0 s

@[simp] theorem cumulativeLength_zero {E : Type*} [PseudoEMetricSpace E] (γ : ℝ → E) :
    cumulativeLength γ 0 = 0 := by
  exact variationOnFromTo.self γ (Icc 0 1) 0

theorem cumulativeLength_eq_arcLen {E : Type*} [PseudoEMetricSpace E] (γ : ℝ → E)
    {s : ℝ} (hs : s ∈ Icc 0 1) : cumulativeLength γ s = arcLen γ 0 s := by
  rw [cumulativeLength, variationOnFromTo.eq_of_le _ _ hs.1]
  congr 2
  exact inter_eq_right.mpr (Icc_subset_Icc le_rfl hs.2)

@[simp] theorem cumulativeLength_one {E : Type*} [PseudoEMetricSpace E] (γ : ℝ → E) :
    cumulativeLength γ 1 = arcLen γ 0 1 :=
  cumulativeLength_eq_arcLen γ (by constructor <;> norm_num)

theorem arcLen_nonneg {E : Type*} [PseudoEMetricSpace E] (γ : ℝ → E) (a b : ℝ) :
    0 ≤ arcLen γ a b := ENNReal.toReal_nonneg

/--
Arc-length additivity used in Theorems 3.1 and 3.2 of arXiv:1806.02484. On a subinterval, the
arc length is the increment of cumulative length.
-/
theorem arcLen_eq_sub {E : Type*} [PseudoEMetricSpace E] (γ : ℝ → E)
    (hbv : BoundedVariationOn γ (Icc 0 1)) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    arcLen γ a b = cumulativeLength γ b - cumulativeLength γ a := by
  have ha' : a ∈ Icc (0 : ℝ) 1 := ⟨ha, hab.trans hb⟩
  have hb' : b ∈ Icc (0 : ℝ) 1 := ⟨ha.trans hab, hb⟩
  have hz : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by constructor <;> norm_num
  rw [cumulativeLength, cumulativeLength,
    variationOnFromTo.sub_right hbv.locallyBoundedVariationOn hz hb' ha',
    variationOnFromTo.eq_of_le _ _ hab]
  rw [inter_eq_right.mpr (Icc_subset_Icc ha hb)]
  rfl

/--
Continuity of cumulative arc length for Theorems 3.1 and 3.2 of arXiv:1806.02484. A continuous
curve of bounded variation has a continuous length function.
-/
theorem continuousOn_cumulativeLength {E : Type*} [PseudoEMetricSpace E] (γ : ℝ → E)
    (hc : ContinuousOn γ (Icc 0 1)) (hbv : BoundedVariationOn γ (Icc 0 1)) :
    ContinuousOn (cumulativeLength γ) (Icc 0 1) := by
  intro x hx
  exact (hbv.continuousWithinAt_variationOnFromTo_iff
    (by constructor <;> norm_num) hx).2 (hc x hx)

/--
Monotonicity of cumulative arc length used in Theorems 3.1 and 3.2 of arXiv:1806.02484.
-/
theorem monotoneOn_cumulativeLength {E : Type*} [PseudoEMetricSpace E] (γ : ℝ → E)
    (hbv : BoundedVariationOn γ (Icc 0 1)) :
    MonotoneOn (cumulativeLength γ) (Icc 0 1) := by
  exact variationOnFromTo.monotoneOn hbv.locallyBoundedVariationOn
    (by constructor <;> norm_num)

/--
Positivity of length used in Theorem 3.2 of arXiv:1806.02484. Two distinct image points give a
positive lower bound on the total arc length.
-/
theorem arcLen_pos_of_ne {E : Type*} [MetricSpace E] (γ : ℝ → E)
    (hbv : BoundedVariationOn γ (Icc 0 1)) {a b : ℝ}
    (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1) (hne : γ a ≠ γ b) :
    0 < arcLen γ 0 1 := by
  exact lt_of_lt_of_le (dist_pos.mpr hne) (hbv.dist_le ha hb)

end TopComb.Loops

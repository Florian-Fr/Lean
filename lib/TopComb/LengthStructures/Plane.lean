module

public import TopComb.LengthStructures.Constructions
public import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Topology.MetricSpace.Length
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Length structures on the Euclidean plane

Two examples in which the class of paths is a class of broken lines.

* `axisParallel`: the Euclidean length, for the paths that are finite concatenations of paths in
  lines parallel to the coordinate axes. The associated distance of `x` and `y` is
  `|x₀ - y₀| + |x₁ - y₁|` (`pathEDist_axisParallel`), so that the balls are squares with diagonals
  parallel to the axes.
* `brokenLine`: all continuous paths are admissible, the length of a broken line is the Euclidean
  length, and the length of any other path is `∞`. The associated distance is the Euclidean distance
  (`pathEDist_brokenLine`), but the length of the arc `t ↦ (t, t²)` of a parabola is not the
  Euclidean length (`brokenLine_len_parabola`). The distance therefore does not determine the length
  structure.

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, AMS, 2001, Example 2.2.1 and
  Exercise 2.4.2.
-/

@[expose] public section

open Set Filter TauCeti
open scoped Topology ENNReal NNReal

namespace TopComb.LengthStructures

/-! ### Broken lines -/

section BrokenLine

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {γ : ℝ → E} {a b : ℝ}

/-- The path `γ` on `[a, b]` runs in a line. -/
def IsCollinearPath (γ : ℝ → E) (a b : ℝ) : Prop :=
  ∃ p v : E, ∀ t ∈ Icc a b, ∃ r : ℝ, γ t = p + r • v

/-- The finite concatenations of paths in lines are a class of paths. -/
theorem isPathClass_piecewise_isCollinearPath :
    IsPathClass (Piecewise (IsCollinearPath (E := E))) := by
  refine Piecewise.isPathClass ?_ ?_ ?_ ?_ ?_
  · rintro γ δ a b ⟨p, v, h⟩ e
    exact ⟨p, v, fun t ht => e ht ▸ h t ht⟩
  · exact fun x a b _ => ⟨x, 0, fun _ _ => ⟨0, by simp⟩⟩
  · rintro γ a b c d ⟨p, v, h⟩ hac - hdb
    exact ⟨p, v, fun t ht => h t ⟨hac.trans ht.1, ht.2.trans hdb⟩⟩
  · rintro γ α β c d hα ⟨p, v, h⟩
    refine ⟨p, v, fun t ht => h _ ⟨?_, ?_⟩⟩
    · have := mul_le_mul_of_nonneg_left ht.1 hα.le
      linarith
    · have := mul_le_mul_of_nonneg_left ht.2 hα.le
      linarith
  · rintro γ c d ⟨p, v, h⟩
    exact ⟨p, v, fun t ht => h _ ⟨neg_le_neg ht.2, neg_le_neg ht.1⟩⟩

variable (E) in
/-- The length structure on a normed space for which all continuous paths are admissible, the length
of a broken line is its length for the norm, and the length of any other path is `∞`. -/
noncomputable def brokenLine : LengthStructure E :=
  (ofMetric E).penalize _ isPathClass_piecewise_isCollinearPath

theorem brokenLine_adm_iff : (brokenLine E).Adm γ a b ↔ a ≤ b ∧ ContinuousOn γ (Icc a b) :=
  ofMetric_adm_iff

theorem isCompatible_brokenLine : (brokenLine E).IsCompatible :=
  (isCompatible_ofMetric (X := E)).penalize isPathClass_piecewise_isCollinearPath

theorem brokenLine_len_of_piecewise (h : Piecewise IsCollinearPath γ a b) :
    (brokenLine E).len γ a b = eVariationOn γ (Icc a b) :=
  LengthStructure.penalize_len_of_mem h

/-- The distance associated with `brokenLine E` is the distance of the norm. -/
theorem pathEDist_brokenLine (x y : E) : (brokenLine E).pathEDist x y = edist x y := by
  refine le_antisymm ?_ ?_
  · have h1 : ContinuousOn (AffineMap.lineMap x y : ℝ → E) (Icc 0 1) :=
      AffineMap.lineMap_continuous.continuousOn
    have h2 : Piecewise IsCollinearPath (AffineMap.lineMap x y : ℝ → E) 0 1 :=
      .of zero_le_one ⟨x, y - x, fun t _ => ⟨t, by
        rw [AffineMap.lineMap_apply_module', add_comm]⟩⟩
    have h := LengthStructure.pathEDist_le_len (brokenLine_adm_iff.2 ⟨zero_le_one, h1⟩)
    rw [brokenLine_len_of_piecewise h2, AffineMap.lineMap_apply_zero,
      AffineMap.lineMap_apply_one, (isGeodesicSegment_lineMap x y).eVariationOn_eq] at h
    exact h
  · refine LengthStructure.le_pathEDist_iff.2 fun γ a b hγ hx hy => ?_
    rw [← hx, ← hy]
    have hab := (brokenLine_adm_iff.1 hγ).1
    refine (eVariationOn.edist_le γ (left_mem_Icc.2 hab) (right_mem_Icc.2 hab)).trans ?_
    by_cases h : Piecewise IsCollinearPath γ a b
    · exact (brokenLine_len_of_piecewise h).ge
    · exact le_top.trans_eq (LengthStructure.penalize_len_of_not_mem h).symm

end BrokenLine

/-- The arc `t ↦ (t, t²)` of a parabola in the Euclidean plane. -/
noncomputable def parabola (t : ℝ) : EuclideanSpace ℝ (Fin 2) := !₂[t, t ^ 2]

/-- The arc of a parabola on an interval of positive length is not a broken line. -/
theorem not_piecewise_isCollinearPath_parabola {a b : ℝ} (hab : a < b) :
    ¬Piecewise IsCollinearPath parabola a b := by
  intro h
  induction h with
  | @of a b _ h =>
    obtain ⟨p, v, h⟩ := h
    -- Three points of the parabola are not in a line.
    obtain ⟨r, hr⟩ := h a ⟨le_rfl, hab.le⟩
    obtain ⟨s, hs⟩ := h ((a + b) / 2) ⟨by linarith, by linarith⟩
    obtain ⟨t, ht⟩ := h b ⟨hab.le, le_rfl⟩
    have e (u q : ℝ) (h : parabola u = p + q • v) : u = p 0 + q * v 0 ∧ u ^ 2 = p 1 + q * v 1 :=
      ⟨by simpa [parabola] using congrArg (fun z => z 0) h,
        by simpa [parabola] using congrArg (fun z => z 1) h⟩
    obtain ⟨r0, r1⟩ := e _ _ hr
    obtain ⟨s0, s1⟩ := e _ _ hs
    obtain ⟨t0, t1⟩ := e _ _ ht
    have hdet : (((a + b) / 2) - a) * (b ^ 2 - a ^ 2) = (b - a) * (((a + b) / 2) ^ 2 - a ^ 2) := by
      have h1 : (a + b) / 2 - a = (s - r) * v 0 := by linarith
      have h2 : b ^ 2 - a ^ 2 = (t - r) * v 1 := by linarith
      have h3 : b - a = (t - r) * v 0 := by linarith
      have h4 : ((a + b) / 2) ^ 2 - a ^ 2 = (s - r) * v 1 := by linarith
      rw [h1, h2, h3, h4]
      ring
    have h5 : (b - a) ^ 3 = 0 := by linear_combination 4 * hdet
    exact (sub_pos.2 hab).ne' (pow_eq_zero_iff three_ne_zero |>.1 h5)
  | @trans a c b h h' ih ih' =>
    rcases h.le.eq_or_lt with rfl | hac
    · exact ih' hab
    · exact ih hac

/-- **Two length structures with the same distance** (D. Burago, Y. Burago, S. Ivanov, *A Course in
Metric Geometry*, 2001, Exercise 2.4.2). For the length structure `brokenLine` the length of the arc
of a parabola is `∞`, while its Euclidean length is finite. -/
theorem brokenLine_len_parabola {a b : ℝ} (hab : a < b) :
    (brokenLine (EuclideanSpace ℝ (Fin 2))).len parabola a b = ∞ ∧
      eVariationOn parabola (Icc a b) ≠ ∞ := by
  refine ⟨LengthStructure.penalize_len_of_not_mem (not_piecewise_isCollinearPath_parabola hab), ?_⟩
  have h0 : ContDiff ℝ 1 parabola := by
    rw [contDiff_euclidean]
    intro i
    fin_cases i <;> simp [parabola] <;> fun_prop
  have h : LocallyLipschitz parabola := h0.locallyLipschitz
  have h1 := (h.locallyLipschitzOn (s := Icc a b)).exists_lipschitzOnWith_of_compact isCompact_Icc
  obtain ⟨K, hK⟩ := h1
  have h2 := hK.locallyBoundedVariationOn a b (left_mem_Icc.2 hab.le) (right_mem_Icc.2 hab.le)
  rwa [inter_self] at h2

/-! ### Paths parallel to the axes -/

section AxisParallel

variable {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {a b : ℝ} {x y : EuclideanSpace ℝ (Fin 2)}

/-- The path `γ` on `[a, b]` runs in a line parallel to a coordinate axis: one of the two
coordinates is constant. -/
def IsAxisParallelPath (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (a b : ℝ) : Prop :=
  ∃ (i : Fin 2) (c : ℝ), ∀ t ∈ Icc a b, γ t i = c

/-- The finite concatenations of paths in lines parallel to the axes are a class of paths. -/
theorem isPathClass_piecewise_isAxisParallelPath :
    IsPathClass (Piecewise IsAxisParallelPath) := by
  refine Piecewise.isPathClass ?_ ?_ ?_ ?_ ?_
  · rintro γ δ a b ⟨i, r, h⟩ e
    exact ⟨i, r, fun t ht => e ht ▸ h t ht⟩
  · exact fun x a b _ => ⟨0, x 0, fun _ _ => rfl⟩
  · rintro γ a b c d ⟨i, r, h⟩ hac - hdb
    exact ⟨i, r, fun t ht => h t ⟨hac.trans ht.1, ht.2.trans hdb⟩⟩
  · rintro γ α β c d hα ⟨i, r, h⟩
    refine ⟨i, r, fun t ht => h _ ⟨?_, ?_⟩⟩
    · have := mul_le_mul_of_nonneg_left ht.1 hα.le
      linarith
    · have := mul_le_mul_of_nonneg_left ht.2 hα.le
      linarith
  · rintro γ c d ⟨i, r, h⟩
    exact ⟨i, r, fun t ht => h _ ⟨neg_le_neg ht.2, neg_le_neg ht.1⟩⟩

/-- **Driving in Manhattan** (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001,
Example 2.2.1): the length structure on the Euclidean plane with the Euclidean length, for which the
finite concatenations of continuous paths in lines parallel to the coordinate axes are
admissible. -/
noncomputable def axisParallel : LengthStructure (EuclideanSpace ℝ (Fin 2)) :=
  (ofMetric _).restrict _ isPathClass_piecewise_isAxisParallelPath

theorem axisParallel_adm_iff : axisParallel.Adm γ a b ↔
    (a ≤ b ∧ ContinuousOn γ (Icc a b)) ∧ Piecewise IsAxisParallelPath γ a b := Iff.rfl

@[simp]
theorem axisParallel_len : axisParallel.len γ a b = eVariationOn γ (Icc a b) := rfl

theorem isCompatible_axisParallel : axisParallel.IsCompatible :=
  (isCompatible_ofMetric (X := EuclideanSpace ℝ (Fin 2))).restrict
    isPathClass_piecewise_isAxisParallelPath

/-- If one coordinate of two points of the plane agrees, then their distance is the sum of the
differences of the coordinates. -/
theorem edist_eq_of_apply_eq {i : Fin 2} (h : x i = y i) :
    edist x y = ENNReal.ofReal (|x 0 - y 0| + |x 1 - y 1|) := by
  rw [edist_dist, EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq]
  congr 1
  fin_cases i
  · have h' : x 0 = y 0 := h
    simp [h', Real.sqrt_sq_eq_abs]
  · have h' : x 1 = y 1 := h
    simp [h', Real.sqrt_sq_eq_abs]

/-- A broken line with edges parallel to the axes is at least as long as the sum of the differences
of the coordinates of its ends. -/
theorem ofReal_le_eVariationOn_of_piecewise (h : Piecewise IsAxisParallelPath γ a b) :
    ENNReal.ofReal (|γ a 0 - γ b 0| + |γ a 1 - γ b 1|) ≤ eVariationOn γ (Icc a b) := by
  induction h with
  | @of a b hab h =>
    obtain ⟨i, r, h⟩ := h
    rw [← edist_eq_of_apply_eq (i := i) ((h a (left_mem_Icc.2 hab)).trans
      (h b (right_mem_Icc.2 hab)).symm)]
    exact eVariationOn.edist_le γ (left_mem_Icc.2 hab) (right_mem_Icc.2 hab)
  | @trans a c b h h' ih ih' =>
    have h1 := eVariationOn.Icc_add_Icc γ h.le h'.le (mem_univ c)
    simp only [univ_inter] at h1
    rw [← h1]
    refine le_trans ?_ (add_le_add ih ih')
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    linarith [abs_sub_le (γ a 0) (γ c 0) (γ b 0), abs_sub_le (γ a 1) (γ c 1) (γ b 1)]

/-- **The distance for paths parallel to the axes** is the sum of the differences of the
coordinates (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001,
Example 2.2.1). -/
theorem pathEDist_axisParallel (x y : EuclideanSpace ℝ (Fin 2)) :
    axisParallel.pathEDist x y = ENNReal.ofReal (|x 0 - y 0| + |x 1 - y 1|) := by
  refine le_antisymm ?_ ?_
  · -- The segments between points with a common coordinate are admissible.
    have key (i : Fin 2) (x y : EuclideanSpace ℝ (Fin 2)) (h : x i = y i) :
        axisParallel.pathEDist x y ≤ ENNReal.ofReal (|x 0 - y 0| + |x 1 - y 1|) := by
      have h1 : axisParallel.Adm (AffineMap.lineMap x y : ℝ → _) 0 1 :=
        ⟨⟨zero_le_one, AffineMap.lineMap_continuous.continuousOn⟩, .of zero_le_one
          ⟨i, x i, fun t _ => by simp [AffineMap.lineMap_apply, h]⟩⟩
      have h2 := LengthStructure.pathEDist_le_len h1
      rwa [axisParallel_len, AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one,
        (isGeodesicSegment_lineMap x y).eVariationOn_eq, edist_eq_of_apply_eq h] at h2
    refine (axisParallel.pathEDist_triangle x !₂[y 0, x 1] y).trans ?_
    refine (add_le_add (key 1 _ _ (by simp)) (key 0 _ _ (by simp))).trans_eq ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    simp
  · refine LengthStructure.le_pathEDist_iff.2 fun γ a b hγ hx hy => ?_
    rw [← hx, ← hy]
    exact ofReal_le_eVariationOn_of_piecewise hγ.2

end AxisParallel

end TopComb.LengthStructures

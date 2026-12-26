module

public import TopComb.MetricGluing.Overview

/-!
# Chapter 3, Section 1: maximal metrics

D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, Section 3.1.3, pp. 65–67.

A semi-metric is an element of `PseudoEMetricSpace X`; its values may be infinite. The largest
semi-metric below a function `b` is `TopComb.MetricGluing.chainEDist b`, and the largest semi-metric
below semi-metrics on the sets of a covering is `familyEDist` of the inclusions.
-/

@[expose] public section

open Set Filter TauCeti TopComb.LengthStructures TopComb.MetricGluing
open scoped Topology ENNReal

namespace MetricGeometry

/-- **Lemma 3.1.23** (p. 66): for each function `b : X × X → [0, ∞]` there is exactly one largest
semi-metric among those that do not exceed `b`. -/
theorem lemma_3_1_23 {X : Type*} (b : X → X → ℝ≥0∞) : ∃! dₘ : PseudoEMetricSpace X,
    (∀ x y, dₘ.edist x y ≤ b x y) ∧ ∀ d : PseudoEMetricSpace X, (∀ x y, d.edist x y ≤ b x y) →
      ∀ x y, d.edist x y ≤ dₘ.edist x y := by
  refine ⟨.induced (toChainSpace b) inferInstance, ⟨fun x y => chainEDist_le b x y,
    fun d hd x y => le_chainEDist d.edist_self d.edist_comm d.edist_triangle hd x y⟩,
    fun d ⟨hd, hmax⟩ => PseudoEMetricSpace.ext (EDist.ext (funext fun x => funext fun y => ?_))⟩
  exact le_antisymm (le_chainEDist d.edist_self d.edist_comm d.edist_triangle hd x y)
    (hmax (.induced (toChainSpace b) inferInstance) (fun x y => chainEDist_le b x y) x y)

/-- **Lemma 3.1.23** (p. 66), the formula of the proof: the largest semi-metric below `b` is the
supremum of all semi-metrics below `b`. It is also the infimum of the sums of `b` along chains of
points, by the definition of `chainEDist`. -/
theorem lemma_3_1_23_iSup {X : Type*} (b : X → X → ℝ≥0∞) (x y : X) : chainEDist b x y =
    ⨆ (d : PseudoEMetricSpace X) (_ : ∀ x y, d.edist x y ≤ b x y), d.edist x y :=
  chainEDist_eq_iSup b x y

/-- **Corollary 3.1.24** (p. 66): let the sets `A i` cover `X` and carry semi-metrics `d i`. Among
the semi-metrics `d` on `X` with `d ≤ d i` on `A i` for all `i` there is exactly one largest. If all
`d i` are intrinsic, then so is the largest one. The hypothesis that the sets cover `X` is not
needed, because distances may be infinite. -/
theorem corollary_3_1_24 {ι X : Type*} (A : ι → Set X) (d : ∀ i, PseudoEMetricSpace (A i)) :
    ∃ dₘ : PseudoEMetricSpace X, (∀ i (x y : A i), dₘ.edist x y ≤ (d i).edist x y) ∧
      (∀ d' : PseudoEMetricSpace X, (∀ i (x y : A i), d'.edist x y ≤ (d i).edist x y) →
        ∀ x y, d'.edist x y ≤ dₘ.edist x y) ∧
      (∀ d' : PseudoEMetricSpace X, (∀ i (x y : A i), d'.edist x y ≤ (d i).edist x y) →
        (∀ d'' : PseudoEMetricSpace X, (∀ i (x y : A i), d''.edist x y ≤ (d i).edist x y) →
          ∀ x y, d''.edist x y ≤ d'.edist x y) → d' = dₘ) ∧
      ((∀ i, IsLengthSpace (A i)) → @IsLengthSpace X dₘ) := by
  let f (i : ι) (x : A i) : X := x
  have hle (i : ι) (x y : A i) : familyEDist f x y ≤ edist x y := familyEDist_map_le f i x y
  have hmax (d' : PseudoEMetricSpace X) (h : ∀ i (x y : A i), d'.edist x y ≤ (d i).edist x y)
      (x y : X) : d'.edist x y ≤ familyEDist f x y :=
    le_familyEDist d'.edist_self d'.edist_comm d'.edist_triangle h x y
  refine ⟨instPseudoEMetricSpaceChainSpace (b := familyCost f), hle, hmax, fun d' h h' =>
    PseudoEMetricSpace.ext (EDist.ext (funext fun x => funext fun y => ?_)), fun _ =>
    isLengthSpace_familyCost (f := f)⟩
  exact le_antisymm (hmax d' h x y) (h' (instPseudoEMetricSpaceChainSpace (b := familyCost f))
    hle x y)

/-- **Exercise 3.1.25** (p. 66): if a connected space `X` is covered by open sets `U i` with finite
semi-metrics, then the largest semi-metric on `X` that does not exceed them on the sets `U i` is
finite. -/
theorem exercise_3_1_25 {ι X : Type*} [TopologicalSpace X] [ConnectedSpace X] {U : ι → Set X}
    [∀ i, PseudoMetricSpace (U i)] (hU : ∀ i, IsOpen (U i)) (hcover : ⋃ i, U i = univ) (x y : X) :
    familyEDist (fun i (x : U i) => (x : X)) x y ≠ ∞ :=
  familyEDist_ne_top (by simpa only [Subtype.range_coe] using hU)
    (by simpa only [Subtype.range_coe] using hcover) (fun _ _ _ => edist_ne_top _ _) x y

/-- **Exercise 3.1.26** (p. 66), for spaces with compact closed balls: let `d ε` be the largest
semi-metric that does not exceed the metric of `X` on the balls of radius `ε`. Then `sup d ε` is the
intrinsic metric induced by the metric of `X`. Completeness is not enough, see
`exercise_3_1_26_complete`. -/
theorem exercise_3_1_26 {X : Type*} [MetricSpace X] [ProperSpace X] (x y : X) :
    ⨆ (ε : ℝ≥0∞) (_ : 0 < ε), familyEDist (fun (c : X) (p : Metric.eball c ε) => (p : X)) x y =
      intrinsicEDist x y := by
  rw [iSup_familyEDist_eq_iSup_stepEDist]
  refine iSup_stepEDist_eq_intrinsicEDist (fun x r hr => ?_) x y
  lift r to NNReal using hr
  rw [Metric.closedEBall_coe]
  exact isCompact_closedBall x r

/-- **Exercise 3.1.26** (p. 66), the hypothesis: there is a complete metric space in which the
supremum of the metrics `d ε` is `1` for two points, but no curve of finite length joins these
points. -/
theorem exercise_3_1_26_complete : ∃ (X : Type) (_ : MetricSpace X) (_ : CompleteSpace X) (x y : X),
    ⨆ (ε : ℝ≥0∞) (_ : 0 < ε), familyEDist (fun (c : X) (p : Metric.eball c ε) => (p : X)) x y = 1 ∧
      intrinsicEDist x y = ∞ := by
  obtain ⟨X, hX, hc, x, y, -, h, h'⟩ := exists_completeSpace_stepEDist_eq_one
  refine ⟨X, hX, hc, x, y, ?_, h'⟩
  rw [iSup_familyEDist_eq_iSup_stepEDist]
  refine le_antisymm (iSup₂_le fun ε hε => (h ε hε).le) ?_
  exact (h 1 one_pos).ge.trans (le_iSup₂ (f := fun ε (_ : 0 < ε) => stepEDist ε x y) 1 one_pos)

open scoped Classical in
/-- **Theorem 3.1.27** (p. 67): the semi-metric obtained by gluing `X` along `R` is the largest
semi-metric that does not exceed the function `b` with `b(x, y) = 0` for equivalent points and
`b(x, y) = d(x, y)` for all others. -/
theorem theorem_3_1_27 {X : Type*} [PseudoEMetricSpace X] {R : X → X → Prop} (hR : Equivalence R) :
    let b : X → X → ℝ≥0∞ := fun x y => if R x y then 0 else edist x y
    let d_R : X → X → ℝ≥0∞ := fun x y =>
      ⨅ (n : ℕ) (p : ℕ → X) (q : ℕ → X) (_ : p 0 = x) (_ : q n = y)
        (_ : ∀ i < n, R (q i) (p (i + 1))), ∑ i ∈ Finset.range (n + 1), edist (p i) (q i)
    (∀ x, d_R x x = 0) ∧ (∀ x y, d_R x y = d_R y x) ∧
      (∀ x y z, d_R x z ≤ d_R x y + d_R y z) ∧ (∀ x y, d_R x y ≤ b x y) ∧
      ∀ d : PseudoEMetricSpace X, (∀ x y, d.edist x y ≤ b x y) → ∀ x y, d.edist x y ≤ d_R x y := by
  intro b d_R
  have h : d_R = gluingEDist R := funext fun x => funext fun y => (gluingEDist_eq_iInf hR x y).symm
  have hb (x y : X) : b x y ≤ edist x y := by by_cases hxy : R x y <;> simp [b, hxy]
  have key (δ : X → X → ℝ≥0∞) (h0 : ∀ x, δ x x = 0) (hs : ∀ x y, δ x y = δ y x)
      (ht : ∀ x y z, δ x z ≤ δ x y + δ y z) (hδ : ∀ x y, δ x y ≤ b x y) (x y : X) :
      δ x y ≤ gluingEDist R x y :=
    le_gluingEDist h0 hs ht (fun x y => (hδ x y).trans (hb x y))
      (fun x y hxy => by simpa [b, hxy] using hδ x y) x y
  rw [h]
  refine ⟨gluingEDist_self R, gluingEDist_comm R, gluingEDist_triangle R, fun x y => ?_,
    fun d hd => key d.edist d.edist_self d.edist_comm d.edist_triangle hd⟩
  by_cases hxy : R x y
  · simp [b, hxy, gluingEDist_eq_zero_of_rel]
  · simpa [b, hxy] using gluingEDist_le_edist R x y

end MetricGeometry

module

public import TopComb.MetricGluing.PointwiseLipschitz
public import TopComb.MetricGluing.Family
public import TopComb.LengthStructures.Criteria

/-!
# Metrics and their local values

An intrinsic metric is determined by its values near each point (`isometry_of_eventually_edist_eq`),
and complete length spaces are the only complete spaces with this property
(`exists_locally_edist_eq_of_not_isLengthSpace`). The tool is the distance `stepEDist ε` by chains
with steps of length at most `ε`, which agrees with the given distance up to `ε`.

The supremum of `stepEDist ε` over all `ε > 0` is at most the intrinsic distance, and equal to it if
closed balls are compact (`iSup_stepEDist_eq_intrinsicEDist`). Completeness does not suffice: see
`TopComb.MetricGluing.ChainsWithoutCurves`.

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, AMS, 2001, Section 3.1.
-/

@[expose] public section

noncomputable section

open Set Filter TauCeti TopComb.LengthStructures Finset
open scoped ENNReal Topology

universe u

namespace TopComb.MetricGluing

/-! ### Locality of intrinsic metrics -/

/-- **Intrinsic metrics are determined locally** (D. Burago, Y. Burago, S. Ivanov, *A Course in
Metric Geometry*, 2001, Corollary 3.1.2). A homeomorphism `f` between length spaces is an isometry
if for each `x` it preserves the distances from `x` to all points near `x`. -/
theorem isometry_of_eventually_edist_eq {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
    [IsLengthSpace X] [IsLengthSpace Y] (f : X ≃ₜ Y)
    (hf : ∀ x, ∀ᶠ y in 𝓝 x, edist (f x) (f y) = edist x y) : Isometry f := by
  have h1 : LipschitzWith 1 f := lipschitzWith_of_eventually one_ne_zero fun x =>
    (hf x).mono fun y hy => by simp [hy]
  have h2 : LipschitzWith 1 f.symm := lipschitzWith_of_eventually one_ne_zero fun y => by
    have h := f.symm.continuous.continuousAt (x := y) |>.eventually (hf (f.symm y))
    refine h.mono fun z hz => ?_
    simp only [Homeomorph.apply_symm_apply] at hz
    simp [hz]
  intro x y
  refine le_antisymm (by simpa using h1 x y) ?_
  simpa using h2 (f x) (f y)

/-! ### Chains with small steps -/

section Pseudo

variable {X : Type*} [PseudoEMetricSpace X] {ε ε' c : ℝ≥0∞} {x y z : X}

open scoped Classical in
/-- The distance if it is at most `ε`, and `∞` otherwise. -/
def stepCost (ε : ℝ≥0∞) (x y : X) : ℝ≥0∞ := if edist x y ≤ ε then edist x y else ∞

/-- The **distance by chains with steps of length at most `ε`**: the infimum of the sums of
distances along the finite sequences from `x` to `y` in which consecutive points have distance at
most `ε`. -/
def stepEDist (ε : ℝ≥0∞) : X → X → ℝ≥0∞ := chainEDist (stepCost ε)

theorem stepCost_of_le (h : edist x y ≤ ε) : stepCost ε x y = edist x y := ite_eq_left h

theorem edist_le_stepCost (ε : ℝ≥0∞) (x y : X) : edist x y ≤ stepCost ε x y := by
  by_cases h : edist x y ≤ ε
  · exact (stepCost_of_le h).ge
  · exact le_top.trans_eq (ite_eq_right h).symm

theorem stepCost_comm (ε : ℝ≥0∞) (x y : X) : stepCost ε x y = stepCost ε y x := by
  simp only [stepCost, edist_comm]

theorem edist_le_stepEDist (ε : ℝ≥0∞) (x y : X) : edist x y ≤ stepEDist ε x y :=
  edist_le_chainEDist (edist_le_stepCost ε) x y

theorem stepEDist_eq_edist (h : edist x y ≤ ε) : stepEDist ε x y = edist x y :=
  le_antisymm ((chainEDist_le _ x y).trans_eq (stepCost_of_le h)) (edist_le_stepEDist ε x y)

theorem stepEDist_anti (h : ε ≤ ε') (x y : X) : stepEDist ε' x y ≤ stepEDist ε x y := by
  refine chainEDist_mono (fun x y => ?_) x y
  by_cases h' : edist x y ≤ ε
  · rw [stepCost_of_le h', stepCost_of_le (h'.trans h)]
  · exact le_top.trans_eq (ite_eq_right h').symm

/-- The distance `stepEDist ε x y` is less than `c` if and only if there is a chain with steps of
length at most `ε` and with sum less than `c`. -/
theorem stepEDist_lt_iff : stepEDist ε x y < c ↔ ∃ (n : ℕ) (z : ℕ → X), z 0 = x ∧ z n = y ∧
    (∀ i < n, edist (z i) (z (i + 1)) ≤ ε) ∧ ∑ i ∈ range n, edist (z i) (z (i + 1)) < c := by
  rw [stepEDist, chainEDist_lt_iff (stepCost_comm ε)]
  refine exists₂_congr fun n z => and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · intro h
    have h1 (i : ℕ) (hi : i < n) : edist (z i) (z (i + 1)) ≤ ε := by
      by_contra hcon
      have h2 : stepCost ε (z i) (z (i + 1)) = ∞ := ite_eq_right hcon
      have h3 := single_le_sum (f := fun i => stepCost ε (z i) (z (i + 1))) (fun _ _ => zero_le)
        (Finset.mem_range.2 hi)
      simp only [h2] at h3
      exact (h.trans_le le_top).not_ge h3
    exact ⟨h1, (sum_le_sum fun i _ => edist_le_stepCost ε _ _).trans_lt h⟩
  · rintro ⟨h1, h2⟩
    rwa [sum_congr rfl fun i hi => stepCost_of_le (h1 i (Finset.mem_range.1 hi))]

theorem stepEDist_le_sum {n : ℕ} {z : ℕ → X} (h : ∀ i < n, edist (z i) (z (i + 1)) ≤ ε) :
    stepEDist ε (z 0) (z n) ≤ ∑ i ∈ range n, edist (z i) (z (i + 1)) :=
  (chainEDist_le_sum _ z n).trans_eq <|
    sum_congr rfl fun i hi => stepCost_of_le (h i (Finset.mem_range.1 hi))

theorem continuous_toChainSpace_stepCost (hε : 0 < ε) :
    Continuous (toChainSpace (stepCost (X := X) ε)) := by
  refine continuous_iff_continuousAt.2 fun x => tendsto_iff_edist_tendsto_0.2 ?_
  have h : Tendsto (fun y => edist y x) (𝓝 x) (𝓝 0) := by
    have h1 : Continuous fun y => edist y x := continuous_id.edist continuous_const
    simpa only [edist_self] using h1.tendsto x
  refine h.congr' ?_
  filter_upwards [Metric.eball_mem_nhds x hε] with y hy
  exact (stepEDist_eq_edist (Metric.mem_eball.1 hy).le).symm

/-- The distance by chains with small steps is at most the intrinsic distance. -/
theorem stepEDist_le_intrinsicEDist (hε : 0 < ε) (x y : X) :
    stepEDist ε x y ≤ intrinsicEDist x y := by
  rw [intrinsicEDist_eq_iInf_isCurveJoining]
  refine le_iInf₂ fun γ hγ => ?_
  have h := edist_le_mul_eVariationOn_of_eventually (f := toChainSpace (stepCost (X := X) ε))
    one_ne_zero zero_le_one hγ.continuousOn fun t _ => ?_
  · rwa [hγ.source, hγ.target, ENNReal.coe_one, one_mul] at h
  · filter_upwards [Metric.eball_mem_nhds (γ t) hε] with y hy
    rw [ENNReal.coe_one, one_mul]
    exact (stepEDist_eq_edist (by rw [edist_comm]; exact (Metric.mem_eball.1 hy).le)).le

/-- The largest semi-metric below the restrictions of the distance to the balls of radius `ε`
(D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Exercise 3.1.26) lies between
the distances by chains with steps of length at most `2 ε` and `ε / 2`. -/
theorem stepEDist_two_mul_le_familyEDist (ε : ℝ≥0∞) (x y : X) : stepEDist (2 * ε) x y ≤
    familyEDist (fun (c : X) (p : Metric.eball c ε) => (p : X)) x y := by
  refine chainEDist_mono (fun x y => le_familyCost_iff.2 ?_) x y
  rintro c ⟨x, hx⟩ ⟨y, hy⟩ rfl rfl
  refine (stepCost_of_le ?_).le
  rw [two_mul]
  exact (edist_triangle_right x y c).trans (add_le_add (Metric.mem_eball.1 hx).le
    (Metric.mem_eball.1 hy).le)

theorem familyEDist_le_stepEDist (hε : 0 < ε) (hε' : ε ≠ ∞) (x y : X) :
    familyEDist (fun (c : X) (p : Metric.eball c ε) => (p : X)) x y ≤ stepEDist (ε / 2) x y := by
  refine chainEDist_mono (fun x y => ?_) x y
  by_cases h : edist x y ≤ ε / 2
  · rw [stepCost_of_le h]
    have hy : y ∈ Metric.eball x ε := by
      rw [Metric.mem_eball, edist_comm]
      exact h.trans_lt (ENNReal.half_lt_self hε.ne' hε')
    exact familyCost_le (fun (c : X) (p : Metric.eball c ε) => (p : X)) x
      ⟨x, Metric.mem_eball_self hε⟩ ⟨y, hy⟩
  · exact le_top.trans_eq (ite_eq_right h).symm

/-- The supremum over all `ε > 0` is the same for both distances. -/
theorem iSup_familyEDist_eq_iSup_stepEDist (x y : X) :
    ⨆ (ε : ℝ≥0∞) (_ : 0 < ε), familyEDist (fun (c : X) (p : Metric.eball c ε) => (p : X)) x y =
      ⨆ (ε : ℝ≥0∞) (_ : 0 < ε), stepEDist ε x y := by
  refine le_antisymm (iSup₂_le fun ε hε => ?_) (iSup₂_le fun ε hε => ?_)
  · rcases eq_or_ne ε ∞ with rfl | h
    · refine le_iSup₂_of_le 1 one_pos ?_
      refine chainEDist_mono (fun x y => ?_) x y
      by_cases h : edist x y ≤ 1
      · rw [stepCost_of_le h]
        have hy : y ∈ Metric.eball x ∞ := by
          rw [Metric.mem_eball, edist_comm]
          exact h.trans_lt ENNReal.one_lt_top
        exact familyCost_le (fun (c : X) (p : Metric.eball c ∞) => (p : X)) x
          ⟨x, Metric.mem_eball_self ENNReal.zero_lt_top⟩ ⟨y, hy⟩
      · exact le_top.trans_eq (ite_eq_right h).symm
    · exact le_iSup₂_of_le (ε / 2) (ENNReal.half_pos hε.ne') (familyEDist_le_stepEDist hε h x y)
  · refine le_iSup₂_of_le (ε / 2) (ENNReal.half_pos hε.ne') ?_
    have h := stepEDist_two_mul_le_familyEDist (ε / 2) x y
    rwa [ENNReal.mul_div_cancel two_ne_zero ENNReal.ofNat_ne_top] at h

end Pseudo

/-! ### Locality characterizes intrinsic metrics -/

section Characterization

variable {X : Type*} [EMetricSpace X]

/-- The minimum of `stepEDist ε x y` and `edist x y + 1`: a metric that is equal to the given one up
to `ε`, and finite where the given one is finite. -/
private def boundedStepEDist (ε : ℝ≥0∞) (x y : X) : ℝ≥0∞ := min (stepEDist ε x y) (edist x y + 1)

private theorem edist_le_boundedStepEDist (ε : ℝ≥0∞) (x y : X) :
    edist x y ≤ boundedStepEDist ε x y := le_min (edist_le_stepEDist ε x y) le_self_add

private theorem boundedStepEDist_triangle (ε : ℝ≥0∞) (x y z : X) :
    boundedStepEDist ε x z ≤ boundedStepEDist ε x y + boundedStepEDist ε y z := by
  rcases le_total (stepEDist ε x y) (edist x y + 1) with h1 | h1
  · rcases le_total (stepEDist ε y z) (edist y z + 1) with h2 | h2
    · rw [boundedStepEDist, boundedStepEDist, boundedStepEDist, min_eq_left h1, min_eq_left h2]
      exact (min_le_left _ _).trans (chainEDist_triangle _ x y z)
    · rw [show boundedStepEDist ε y z = edist y z + 1 from min_eq_right h2, ← add_assoc]
      refine (min_le_right _ _).trans (add_le_add ?_ le_rfl)
      exact (edist_triangle x y z).trans (add_le_add (edist_le_boundedStepEDist ε x y) le_rfl)
  · rw [show boundedStepEDist ε x y = edist x y + 1 from min_eq_right h1, add_right_comm]
    refine (min_le_right _ _).trans (add_le_add ?_ le_rfl)
    exact (edist_triangle x y z).trans (add_le_add le_rfl (edist_le_boundedStepEDist ε y z))

/-- The set `X` with the distance `boundedStepEDist ε`. -/
private def StepSpace (X : Type*) (_ : ℝ≥0∞) : Type _ := X

private instance (ε : ℝ≥0∞) : EMetricSpace (StepSpace X ε) where
  edist x y := boundedStepEDist (X := X) ε x y
  edist_self x := nonpos_iff_eq_zero.1 ((min_le_left _ _).trans (chainEDist_self (X := X) _ x).le)
  edist_comm x y := congrArg₂ min (chainEDist_comm (X := X) _ x y)
    (congrArg (· + 1) (edist_comm (α := X) x y))
  edist_triangle x y z := boundedStepEDist_triangle (X := X) ε x y z
  eq_of_edist_eq_zero {x y} h := (edist_eq_zero (γ := X)).1 <| nonpos_iff_eq_zero.1 <|
    (edist_le_boundedStepEDist (X := X) ε x y).trans_eq h

/-- **Locality characterizes intrinsic metrics** (D. Burago, Y. Burago, S. Ivanov, *A Course in
Metric Geometry*, 2001, Proposition 3.1.5). If a complete metric space `X` is not a length space,
then for some `ε > 0` there is another metric on the same set that agrees with the given one for all
pairs of points at distance at most `ε`. It is finite for points at finite distance. The second
metric is given by a space `Y` and a bijection `f` of `X` onto `Y`. -/
theorem exists_locally_edist_eq_of_not_isLengthSpace {X : Type u} [EMetricSpace X] [CompleteSpace X]
    (hX : ¬IsLengthSpace X) : ∃ (Y : Type u) (_ : EMetricSpace Y) (f : X ≃ Y),
      (∃ ε > 0, ∀ x y, edist x y ≤ ε → edist (f x) (f y) = edist x y) ∧
      (∀ x y, edist x y ≠ ∞ → edist (f x) (f y) ≠ ∞) ∧ ∃ x y, edist (f x) (f y) ≠ edist x y := by
  rw [isLengthSpace_iff_exists_edist_chain] at hX
  push Not at hX
  obtain ⟨x, y, hxy, ε, hε, h⟩ := hX
  let f : X ≃ StepSpace X ε := Equiv.refl X
  have hf (x y : X) : edist (f x) (f y) = min (stepEDist ε x y) (edist x y + 1) := rfl
  refine ⟨StepSpace X ε, inferInstance, f, ⟨ε, hε, fun x y h => ?_⟩, fun x y h => ?_, x, y,
    fun h' => ?_⟩
  · rw [hf, stepEDist_eq_edist h, min_eq_left le_self_add]
  · rw [hf]
    exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨h, ENNReal.one_ne_top⟩) (min_le_right _ _)
  · rw [hf] at h'
    have h1 : min (stepEDist ε x y) (edist x y + 1) < edist x y + min ε 1 :=
      h'.trans_lt (ENNReal.lt_add_right hxy (lt_min hε one_pos).ne')
    rcases min_lt_iff.1 h1 with h1 | h1
    · obtain ⟨n, z, h0, hn, hz, hs⟩ := stepEDist_lt_iff.1 h1
      exact (h n z h0 hn hz).not_gt (hs.trans_le (add_le_add le_rfl (min_le_left _ _)))
    · exact h1.not_ge (add_le_add le_rfl (min_le_right _ _))

end Characterization

/-! ### The limit for small steps -/

section Limit

variable {X : Type*} [EMetricSpace X]

/-- The supremum of the distances `stepEDist ε` over all `ε > 0`. -/
private def limitEDist (x y : X) : ℝ≥0∞ := ⨆ (ε : ℝ≥0∞) (_ : 0 < ε), stepEDist ε x y

private theorem stepEDist_le_limitEDist {ε : ℝ≥0∞} (hε : 0 < ε) (x y : X) :
    stepEDist ε x y ≤ limitEDist x y :=
  le_iSup₂ (f := fun ε (_ : 0 < ε) => stepEDist ε x y) ε hε

private theorem edist_le_limitEDist (x y : X) : edist x y ≤ limitEDist x y :=
  (edist_le_stepEDist 1 x y).trans (stepEDist_le_limitEDist one_pos x y)

/-- The set `X` with the distance `limitEDist`. -/
private def LimitSpace (X : Type*) : Type _ := X

private instance : EMetricSpace (LimitSpace X) where
  edist x y := limitEDist (X := X) x y
  edist_self x := nonpos_iff_eq_zero.1 (iSup₂_le fun ε _ => (chainEDist_self (X := X) _ x).le)
  edist_comm x y := iSup_congr fun ε => iSup_congr fun _ => chainEDist_comm (X := X) _ x y
  edist_triangle x y z := iSup₂_le fun ε hε => (chainEDist_triangle (X := X) _ x y z).trans <|
    add_le_add (stepEDist_le_limitEDist (X := X) hε x y) (stepEDist_le_limitEDist (X := X) hε y z)
  eq_of_edist_eq_zero {x y} h := (edist_eq_zero (γ := X)).1 <| nonpos_iff_eq_zero.1 <|
    (edist_le_limitEDist (X := X) x y).trans_eq h

/-- A finite sum with terms at most `ε` can be cut into two parts that are at most half the sum plus
`ε`. -/
private theorem exists_sum_le_half {f : ℕ → ℝ≥0∞} {ε : ℝ≥0∞} {n : ℕ}
    (hf : ∀ i < n, f i ≤ ε) :
    ∃ k ≤ n, ∑ i ∈ range k, f i ≤ (∑ i ∈ range n, f i) / 2 ∧
      ∑ i ∈ range (n - k), f (k + i) ≤ (∑ i ∈ range n, f i) / 2 + ε := by
  classical
  set S := ∑ i ∈ range n, f i with hS
  let P : ℕ → Prop := fun k => ∑ i ∈ range k, f i ≤ S / 2
  have h0 : P 0 := by simp [P]
  set k := Nat.findGreatest P n
  have hk : P k := Nat.findGreatest_spec (Nat.zero_le n) h0
  have hkn : k ≤ n := Nat.findGreatest_le n
  refine ⟨k, hkn, hk, ?_⟩
  rcases hkn.eq_or_lt with h | h
  · simp [h]
  have h1 : S / 2 < ∑ i ∈ range (k + 1), f i :=
    not_le.1 (Nat.findGreatest_is_greatest k.lt_succ_self
    h)
  obtain ⟨m, hm⟩ : ∃ m, n - k = m + 1 := ⟨n - k - 1, by omega⟩
  have h2 : S = ∑ i ∈ range (k + 1), f i + ∑ i ∈ range m, f (k + (i + 1)) := by
    rw [hS, show n = (k + 1) + m by omega, sum_range_add]
    simp only [add_assoc, add_comm 1]
  rw [hm, sum_range_succ', add_zero]
  refine add_le_add ?_ (hf k h)
  by_contra! hcon
  have h3 := ENNReal.add_lt_add h1 hcon
  rw [ENNReal.add_halves, ← h2] at h3
  exact h3.false

/-- **Distances by small steps in proper spaces** (D. Burago, Y. Burago, S. Ivanov, *A Course in
Metric Geometry*, 2001, Exercise 3.1.26). If the closed balls of finite radius are compact, then the
supremum over `ε > 0` of the distances by chains with steps of length at most `ε` is the intrinsic
distance. -/
theorem iSup_stepEDist_eq_intrinsicEDist
    (hX : ∀ (x : X) (r : ℝ≥0∞), r ≠ ∞ → IsCompact (Metric.closedEBall x r)) (x y : X) :
    ⨆ (ε : ℝ≥0∞) (_ : 0 < ε), stepEDist ε x y = intrinsicEDist x y := by
  refine le_antisymm (iSup₂_le fun ε hε => stepEDist_le_intrinsicEDist hε x y) ?_
  let f : X ≃ LimitSpace X := Equiv.refl X
  have hf (x y : X) : edist (f x) (f y) = ⨆ (ε : ℝ≥0∞) (_ : 0 < ε), stepEDist ε x y := rfl
  have hle (x y : X) : edist x y ≤ edist (f x) (f y) := edist_le_limitEDist x y
  have hstep {ε : ℝ≥0∞} (hε : 0 < ε) (x y : X) : stepEDist ε x y ≤ edist (f x) (f y) :=
    stepEDist_le_limitEDist hε x y
  have hcont {ε : ℝ≥0∞} (hε : 0 < ε) (x : X) : Continuous fun y => stepEDist ε x y :=
    (continuous_const (y := toChainSpace (stepCost ε) x)).edist
      (continuous_toChainSpace_stepCost hε)
  -- The space with the limit distance is complete.
  have hcomplete : CompleteSpace (LimitSpace X) := by
    refine EMetric.complete_of_cauchySeq_tendsto fun v hu => ?_
    obtain ⟨u, rfl⟩ : ∃ u : ℕ → X, v = f ∘ u := ⟨f.symm ∘ v, by simp [← Function.comp_assoc]⟩
    have hu' := EMetric.cauchySeq_iff.1 hu
    obtain ⟨M, hM⟩ := hu' 1 one_pos
    have hcs : CauchySeq u := EMetric.cauchySeq_iff.2 fun ε hε =>
      (hu' ε hε).imp fun M h m hm n hn => (hle _ _).trans_lt (h m hm n hn)
    obtain ⟨a, -, ha⟩ := cauchySeq_tendsto_of_isComplete (K := Metric.closedEBall (u M : X) 1)
      (hX (u M) 1 ENNReal.one_ne_top).isComplete (u := fun n => u (n + M))
      (fun n => ((hle _ _).trans_lt (hM _ (by omega) _ le_rfl)).le)
      (hcs.comp_tendsto (tendsto_add_atTop_nat M))
    have ha' : Tendsto u atTop (𝓝 a) := (tendsto_add_atTop_iff_nat M).1 ha
    refine ⟨f a, EMetric.tendsto_atTop.2 fun ε hε => ?_⟩
    obtain ⟨δ, hδ, hδε⟩ := exists_between hε
    refine (hu' δ hδ).imp fun M h n hn => lt_of_le_of_lt ?_ hδε
    rw [Function.comp_apply, hf]
    refine iSup₂_le fun η hη => ?_
    refine le_of_tendsto (((hcont hη (u n)).tendsto a).comp ha') ?_
    filter_upwards [eventually_ge_atTop M] with m hm
    exact (hstep hη _ _).trans (h n hn m hm).le
  -- Two points at finite distance have a midpoint, by compactness.
  have hmid : IsStrictlyIntrinsic (LimitSpace X) := by
    refine isStrictlyIntrinsic_of_exists_midpoint fun x' y' hxy => ?_
    obtain ⟨x, rfl⟩ := f.surjective x'
    obtain ⟨y, rfl⟩ := f.surjective y'
    set ℓ : ℝ≥0∞ := edist (f x) (f y)
    have key (n : ℕ) : ∃ z : X, stepEDist ((n : ℝ≥0∞) + 1)⁻¹ x z ≤ ℓ / 2 + 2 * ((n : ℝ≥0∞) + 1)⁻¹ ∧
        stepEDist ((n : ℝ≥0∞) + 1)⁻¹ z y ≤ ℓ / 2 + 2 * ((n : ℝ≥0∞) + 1)⁻¹ := by
      set ε : ℝ≥0∞ := ((n : ℝ≥0∞) + 1)⁻¹
      have hε : 0 < ε := ENNReal.inv_pos.2 (by finiteness)
      obtain ⟨m, z, rfl, rfl, hz, hs⟩ := stepEDist_lt_iff.1
        ((hstep hε x y).trans_lt (ENNReal.lt_add_right hxy hε.ne'))
      obtain ⟨k, hkm, h1, h2⟩ := exists_sum_le_half hz
      have h3 : (∑ i ∈ range m, edist (z i) (z (i + 1))) / 2 ≤ ℓ / 2 + ε := by
        refine (ENNReal.div_le_div_right hs.le 2).trans ?_
        rw [ENNReal.add_div]
        gcongr
        exact ENNReal.half_le_self
      refine ⟨z k, ?_, ?_⟩
      · refine ((stepEDist_le_sum fun i hi => hz i (hi.trans_le hkm)).trans h1).trans (h3.trans ?_)
        gcongr
        rw [two_mul]
        exact le_self_add
      · have h4 := stepEDist_le_sum (ε := ε) (n := m - k) (z := fun i => z (k + i))
          fun i hi => hz (k + i) (by omega)
        simp only [add_zero, Nat.add_sub_of_le hkm] at h4
        refine (h4.trans h2).trans ((add_le_add h3 le_rfl).trans_eq ?_)
        rw [add_assoc, two_mul]
    choose z hz1 hz2 using key
    have hε (n : ℕ) : 0 < ((n : ℝ≥0∞) + 1)⁻¹ := ENNReal.inv_pos.2 (by finiteness)
    have hε1 (n : ℕ) : ((n : ℝ≥0∞) + 1)⁻¹ ≤ 1 := ENNReal.inv_le_one.2 le_add_self
    have hlim : Tendsto (fun n : ℕ => ℓ / 2 + 2 * ((n : ℝ≥0∞) + 1)⁻¹) atTop (𝓝 (ℓ / 2)) := by
      have h1 : Tendsto (fun n : ℕ => ((n : ℝ≥0∞) + 1)⁻¹) atTop (𝓝 0) := by
        have := (tendsto_add_atTop_iff_nat 1).2 ENNReal.tendsto_inv_nat_nhds_zero
        simpa using this
      have h2 := ENNReal.Tendsto.const_mul (a := 2) h1 (.inr ENNReal.ofNat_ne_top)
      simpa using h2.const_add (ℓ / 2)
    have hball (n : ℕ) : z n ∈ Metric.closedEBall x (ℓ / 2 + 2) := by
      rw [Metric.mem_closedEBall, edist_comm]
      refine (edist_le_stepEDist _ _ _).trans ((hz1 n).trans ?_)
      gcongr
      exact mul_le_of_le_one_right zero_le (hε1 n)
    obtain ⟨m, -, φ, hφ, hm⟩ := (hX x (ℓ / 2 + 2) (by finiteness)).tendsto_subseq hball
    have hsmall {δ : ℝ≥0∞} (hδ : 0 < δ) : ∀ᶠ n in atTop, ((φ n : ℝ≥0∞) + 1)⁻¹ ≤ δ := by
      have h1 : Tendsto (fun n : ℕ => ((n : ℝ≥0∞) + 1)⁻¹) atTop (𝓝 0) := by
        have := (tendsto_add_atTop_iff_nat 1).2 ENNReal.tendsto_inv_nat_nhds_zero
        simpa using this
      exact (h1.comp hφ.tendsto_atTop).eventually_le_const hδ
    refine ⟨f m, (hf x m).trans_le (iSup₂_le fun δ hδ => ?_),
      (hf m y).trans_le (iSup₂_le fun δ hδ => ?_)⟩
    · refine le_of_tendsto_of_tendsto (((hcont hδ x).tendsto m).comp hm)
        (hlim.comp hφ.tendsto_atTop) ?_
      filter_upwards [hsmall hδ] with n hn
      exact (stepEDist_anti hn _ _).trans (hz1 (φ n))
    · have hc : Continuous fun z => stepEDist δ z y := by
        simpa only [stepEDist, chainEDist_comm _ y] using hcont hδ y
      refine le_of_tendsto_of_tendsto ((hc.tendsto m).comp hm) (hlim.comp hφ.tendsto_atTop) ?_
      filter_upwards [hsmall hδ] with n hn
      exact (stepEDist_anti hn _ _).trans (hz2 (φ n))
  -- Shortest paths for the limit distance are curves for the given distance.
  have hid : LipschitzWith 1 f.symm := fun p q => by
    rw [ENNReal.coe_one, one_mul]
    exact hle (f.symm p) (f.symm q)
  have h := intrinsicEDist_le_of_lipschitzWith_one hid (f x) (f y)
  rwa [f.symm_apply_apply, f.symm_apply_apply,
    ← isLengthSpace_iff_edist_eq_intrinsicEDist.1 inferInstance (f x) (f y), hf] at h

end Limit

end TopComb.MetricGluing

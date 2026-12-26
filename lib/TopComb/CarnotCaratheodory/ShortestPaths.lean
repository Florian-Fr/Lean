module

public import TopComb.CarnotCaratheodory.Distance
public import TopComb.CarnotCaratheodory.Manifold
import TopComb.LengthStructures.Criteria
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Existence of shortest paths for Carnot–Carathéodory distances

Under the hypotheses of the theorem of Chow and Rashevsky the Carnot–Carathéodory distance induces
the topology of the manifold. Thus the metric space is locally compact, and if it is complete, then
any two points at finite distance are joined by a shortest path. Completeness holds on a compact
manifold, and for fields on a finite-dimensional vector space that grow at most linearly.

## Main results

* `LengthStructure.isStrictlyIntrinsic_space`: a length structure with a continuous and complete
  distance on a locally compact space has shortest paths.
* `isStrictlyIntrinsic_controlStructure`, `isStrictlyIntrinsic_mcontrolStructure`: shortest paths
  for complete Carnot–Carathéodory distances.
* `isCompact_closedEBall_controlStructure_univ`, `completeSpace_controlStructure_univ`,
  `isStrictlyIntrinsic_controlStructure_univ`: fields on the whole space with
  `Σ ‖Vᵢ(x)‖ ≤ C (1 + ‖x‖)`.

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, AMS, 2001, Sections 2.5 and 5.4.
-/

@[expose] public section

open Set Filter MeasureTheory Manifold TopComb.LengthStructures
open scoped Topology ENNReal

namespace TopComb.LengthStructures.LengthStructure

variable {X : Type*} [TopologicalSpace X] {L : LengthStructure X}

/-- **Shortest paths.** Let the distance of a length structure on a locally compact space be
continuous, and let the length structure be compatible with the topology. If the distance is
complete, then points at finite distance are joined by a shortest path. -/
theorem isStrictlyIntrinsic_space [T0Space X] [LocallyCompactSpace X] (hL : L.IsCompatible)
    (h : Continuous L.toSpace) [hc : CompleteSpace L.Space] : IsStrictlyIntrinsic L.Space := by
  let _ : EMetricSpace L.Space := L.emetricSpace hL
  have : LocallyCompactSpace L.Space := (L.homeomorph hL h).locallyCompactSpace_iff.1 inferInstance
  have : TauCeti.IsLengthSpace L.Space := L.instIsLengthSpaceSpace
  exact isStrictlyIntrinsic_of_completeSpace

/-- If the closed balls of finite radius are compact, then the space is complete. -/
theorem completeSpace_space_of_isCompact (h : ∀ (x : L.Space) (r : ℝ≥0∞), r ≠ ∞ →
    IsCompact (Metric.closedEBall x r)) : CompleteSpace L.Space := by
  refine ⟨fun {f} hf => ?_⟩
  obtain ⟨s, hs, hsd⟩ := (EMetric.cauchy_iff.1 hf).2 1 one_pos
  obtain ⟨x, hx⟩ := hf.1.nonempty_of_mem hs
  obtain ⟨y, -, hy⟩ := (h x 1 ENNReal.one_ne_top).isComplete f hf
    (le_principal_iff.2 (mem_of_superset hs fun z hz => (hsd z hz x hx).le))
  exact ⟨y, hy⟩

end TopComb.LengthStructures.LengthStructure

namespace TopComb.CarnotCaratheodory

open LengthStructure

/-! ### Complete distances -/

section Fields

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Fintype ι]
  {V : ι → E → E} {Ω : Set E}

/-- **Shortest paths for Carnot–Carathéodory distances.** Let the iterated brackets of the fields
`V i` of class `C²` span the space at each point of the open set `Ω`. If the Carnot–Carathéodory
distance is complete, then points at finite distance are joined by a shortest path. -/
theorem isStrictlyIntrinsic_controlStructure (hΩ : IsOpen Ω) (hV : ∀ i, ContDiffOn ℝ 2 (V i) Ω)
    (hspan : IsBracketGenerating V Ω) [CompleteSpace (controlStructure V Ω).Space] :
    IsStrictlyIntrinsic (controlStructure V Ω).Space := by
  have := FiniteDimensional.proper ℝ E
  have := hΩ.locallyCompactSpace
  exact isStrictlyIntrinsic_space (isCompatible_controlStructure hΩ fun i => (hV i).continuousOn)
    (continuous_toSpace_controlStructure hΩ hV hspan)

/-! ### Fields of linear growth -/

omit [FiniteDimensional ℝ E] in
/-- Let `Σ ‖Vᵢ(x)‖ ≤ C (1 + ‖x‖)`. If the distance of `x` and `y` is less than `1 / (2 C)`, then
`1 + ‖y‖ ≤ 2 (1 + ‖x‖)`. -/
theorem one_add_norm_le_of_controlDistance_lt {C : ℝ} (hC : 0 < C)
    (hg : ∀ x, ∑ i, ‖V i x‖ ≤ C * (1 + ‖x‖)) {x y : (univ : Set E)}
    (h : controlDistance V univ x y < ENNReal.ofReal (1 / (2 * C))) :
    1 + ‖(y : E)‖ ≤ 2 * (1 + ‖(x : E)‖) := by
  obtain ⟨γ, a, b, hγ, -, hx, hy, hlen⟩ := pathEDist_finslerOn_lt_iff.1 h
  obtain ⟨c, hc, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hγ.le)
    hγ.continuousOn.norm
  have hm : 0 < 1 + ‖γ c‖ := by positivity
  have h1 : ENNReal.ofReal ‖γ c - γ a‖ ≤ ENNReal.ofReal ((1 + ‖γ c‖) / 2) := by
    calc ENNReal.ofReal ‖γ c - γ a‖ = edist (γ c) (γ a) := by rw [edist_dist, dist_eq_norm]
      _ ≤ eVariationOn γ (Icc a b) := eVariationOn.edist_le γ hc (left_mem_Icc.2 hγ.le)
      _ = ∫⁻ t in Ioc a b, ‖deriv γ t‖ₑ := hγ.eVariationOn_eq
      _ ≤ ∫⁻ t in Ioc a b, ENNReal.ofReal (C * (1 + ‖γ c‖)) *
            controlNorm V (γ t) (deriv γ t) := by
          refine setLIntegral_mono' measurableSet_Ioc fun t ht =>
            enorm_le_mul_controlNorm_of_le (by positivity) ?_ _
          simp_rw [← ofReal_norm]
          rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => norm_nonneg _]
          refine ENNReal.ofReal_le_ofReal ((hg _).trans ?_)
          have := hmax (Ioc_subset_Icc_self ht)
          gcongr
          exact this
      _ = ENNReal.ofReal (C * (1 + ‖γ c‖)) * ∫⁻ t in Ioc a b, controlNorm V (γ t) (deriv γ t) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (C * (1 + ‖γ c‖)) * ENNReal.ofReal (1 / (2 * C)) := by gcongr
      _ = ENNReal.ofReal ((1 + ‖γ c‖) / 2) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          field_simp
  have h2 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h1
  have h3 : ‖γ b‖ ≤ ‖γ c‖ := hmax (right_mem_Icc.2 hγ.le)
  have h4 : ‖γ c‖ ≤ ‖γ a‖ + ‖γ c - γ a‖ := norm_le_insert' _ _
  rw [hy] at h3
  rw [hx] at h4 h2
  linarith

omit [FiniteDimensional ℝ E] in
/-- Let `Σ ‖Vᵢ(x)‖ ≤ C (1 + ‖x‖)`. Then the balls of the Carnot–Carathéodory distance are bounded:
if the distance of `x` and `y` is less than `n / (2 C)`, then `1 + ‖y‖ ≤ 2 ^ n (1 + ‖x‖)`. -/
theorem one_add_norm_le_two_pow_mul (hV : ∀ i, Continuous (V i)) {C : ℝ} (hC : 0 < C)
    (hg : ∀ x, ∑ i, ‖V i x‖ ≤ C * (1 + ‖x‖)) (n : ℕ) {x y : (univ : Set E)}
    (h : controlDistance V univ x y < n * ENNReal.ofReal (1 / (2 * C))) :
    1 + ‖(y : E)‖ ≤ 2 ^ n * (1 + ‖(x : E)‖) := by
  let _ : EMetricSpace (controlStructure V univ).Space := (controlStructure V univ).emetricSpace
    (isCompatible_controlStructure isOpen_univ fun i => (hV i).continuousOn)
  have : TauCeti.IsLengthSpace (controlStructure V univ).Space :=
    (controlStructure V univ).instIsLengthSpaceSpace
  have hr : 0 < ENNReal.ofReal (1 / (2 * C)) := ENNReal.ofReal_pos.2 (by positivity)
  induction n generalizing y with
  | zero => simp at h
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simpa using one_add_norm_le_of_controlDistance_lt hC hg (by simpa using h)
    · obtain ⟨z, h1, h2⟩ := exists_edist_lt_and_edist_lt
        (x := (controlStructure V univ).toSpace x) (y := (controlStructure V univ).toSpace y)
        (r := n * ENNReal.ofReal (1 / (2 * C)))
        (ENNReal.mul_pos (Nat.cast_ne_zero.2 hn.ne') hr.ne') hr
        (h.trans_eq (by rw [Nat.cast_succ, add_one_mul]))
      have h3 := ih (y := (controlStructure V univ).toSpace.symm z) h1
      have h4 := one_add_norm_le_of_controlDistance_lt hC hg
        (x := (controlStructure V univ).toSpace.symm z) h2
      calc _ ≤ _ := h4
        _ ≤ 2 * (2 ^ n * (1 + ‖(x : E)‖)) := by gcongr
        _ = _ := by ring

/-- **Compact balls.** Let the fields `V i` of class `C²` on the finite-dimensional space `E`
satisfy `Σ ‖Vᵢ(x)‖ ≤ C (1 + ‖x‖)`, and let their iterated brackets span the space at each point.
Then the closed balls of finite radius of the Carnot–Carathéodory distance are compact. -/
theorem isCompact_closedEBall_controlStructure_univ (hV : ∀ i, ContDiff ℝ 2 (V i))
    (hspan : IsBracketGenerating V univ) {C : ℝ} (hg : ∀ x, ∑ i, ‖V i x‖ ≤ C * (1 + ‖x‖))
    (x : (controlStructure V univ).Space) {r : ℝ≥0∞} (hr : r ≠ ∞) :
    IsCompact (Metric.closedEBall x r) := by
  have := FiniteDimensional.proper ℝ E
  -- The constant can be taken positive.
  have hC' : 0 < max C 1 := lt_max_of_lt_right one_pos
  have hg' (x : E) : ∑ i, ‖V i x‖ ≤ max C 1 * (1 + ‖x‖) :=
    (hg x).trans (by gcongr; exact le_max_left _ _)
  let φ := controlHomeomorph isOpen_univ (fun i => (hV i).contDiffOn) hspan
  have hpos : 0 < ENNReal.ofReal (1 / (2 * max C 1)) := ENNReal.ofReal_pos.2 (by positivity)
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_mul_gt hpos.ne' hr
  set R := 2 ^ n * (1 + ‖((φ.symm x : (univ : Set E)) : E)‖)
  have hK : IsCompact ((fun z : ↥(univ : Set E) => (z : E)) ⁻¹' Metric.closedBall 0 R) :=
    isClosed_univ.isClosedEmbedding_subtypeVal.isCompact_preimage (isCompact_closedBall 0 R)
  refine (hK.image φ.continuous).of_isClosed_subset Metric.isClosed_closedEBall fun y hy => ?_
  refine ⟨φ.symm y, ?_, φ.apply_symm_apply y⟩
  rw [Metric.mem_closedEBall, edist_comm] at hy
  have h1 : controlDistance V univ (φ.symm x) (φ.symm y) <
      n * ENNReal.ofReal (1 / (2 * max C 1)) := lt_of_le_of_lt hy hn
  have h2 := one_add_norm_le_two_pow_mul (fun i => (hV i).continuous) hC' hg' n h1
  rw [mem_preimage, mem_closedBall_zero_iff]
  linarith

/-- Fields of linear growth have a complete Carnot–Carathéodory distance. -/
theorem completeSpace_controlStructure_univ (hV : ∀ i, ContDiff ℝ 2 (V i))
    (hspan : IsBracketGenerating V univ) {C : ℝ} (hg : ∀ x, ∑ i, ‖V i x‖ ≤ C * (1 + ‖x‖)) :
    CompleteSpace (controlStructure V univ).Space :=
  completeSpace_space_of_isCompact fun x _ hr =>
    isCompact_closedEBall_controlStructure_univ hV hspan hg x hr

/-- **Shortest paths for fields of linear growth.** Let the fields `V i` of class `C²` on the
finite-dimensional space `E` satisfy `Σ ‖Vᵢ(x)‖ ≤ C (1 + ‖x‖)`, and let their iterated brackets span
the space at each point. Then any two points are joined by a shortest path of the
Carnot–Carathéodory distance. -/
theorem isStrictlyIntrinsic_controlStructure_univ (hV : ∀ i, ContDiff ℝ 2 (V i))
    (hspan : IsBracketGenerating V univ) {C : ℝ} (hg : ∀ x, ∑ i, ‖V i x‖ ≤ C * (1 + ‖x‖)) :
    IsStrictlyIntrinsic (controlStructure V univ).Space :=
  have := completeSpace_controlStructure_univ hV hspan hg
  isStrictlyIntrinsic_controlStructure isOpen_univ (fun i => (hV i).contDiffOn) hspan

end Fields

/-! ### Manifolds -/

section Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ⊤ M] [T2Space M] {ι : Type*} [Fintype ι]
  {V : ι → (x : M) → TangentSpace I x}

/-- **Shortest paths on manifolds.** Let the values of the iterated brackets of the fields `V i` of
class `C²` span the tangent space at each point of the manifold. If the Carnot–Carathéodory distance
is complete, then points at finite distance are joined by a shortest path. -/
theorem isStrictlyIntrinsic_mcontrolStructure (hV : ∀ i, CMDiff 2 (T% (V i)))
    (hspan : IsMBracketGenerating I V) [CompleteSpace (mcontrolStructure I V).Space] :
    IsStrictlyIntrinsic (mcontrolStructure I V).Space := by
  have := Manifold.locallyCompact_of_finiteDimensional (M := M) I
  exact isStrictlyIntrinsic_space
    (isCompatible_mcontrolStructure fun i => (hV i).of_le (by norm_num))
    (continuous_toSpace_mcontrolStructure hV hspan)

/-- On a compact manifold the Carnot–Carathéodory distance of a bracket generating family is
complete, and points at finite distance are joined by a shortest path. -/
theorem isStrictlyIntrinsic_mcontrolStructure_of_compactSpace [CompactSpace M]
    (hV : ∀ i, CMDiff 2 (T% (V i))) (hspan : IsMBracketGenerating I V) :
    IsStrictlyIntrinsic (mcontrolStructure I V).Space :=
  have : CompactSpace (mcontrolStructure I V).Space := (mcontrolHomeomorph hV hspan).compactSpace
  isStrictlyIntrinsic_mcontrolStructure hV hspan

end Manifold

end TopComb.CarnotCaratheodory

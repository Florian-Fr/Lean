module

public import TopComb.BallBox.UpperEstimate
public import TopComb.BallBox.LowerEstimate
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Group.Quotient
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The ball-box theorem for fields of step two

Let `V i` be finitely many vector fields of class `C²` near a point `a` of a finite-dimensional
space `E`, and let `H` be the span of the vectors `V i a`. The **box** `flagBox H a r` consists of
the points `x` with `‖x - a‖ ≤ r` and `dist(x - a, H) ≤ r²`. So it has the size `r` in the
directions of `H` and the size `r²` in the other directions.

If the vectors `V i a` and `[V i, V j](a)` span the space (`IsStepTwoAt V a`), then there are
positive numbers `c`, `C` such that for all small `r > 0` the ball of radius `r` about `a` for the
Carnot–Carathéodory distance contains the box `flagBox H a (c r)`, and is contained in the box
`flagBox H a (C r)`:

* `exists_flagBox_subset_controlDistance` for the distance of the fields;
* `exists_flagBox_subset_horizontalDistance` for the distance of a distribution that is spanned near
  `a` by fields that are linearly independent at `a`; the length is the length for the norm of `E`;
* `exists_flagBox_subset` for the distance of any length `F(x, v)` that is comparable with the
  control norm near `a` (`IsComparableCost`).

`exists_le_pathEDist_le` states the same as an estimate of the distance from `a` to `x` by multiples
of `max(‖x - a‖, √dist(x - a, H))`. For two points `x`, `y` near `a` the distance is at most a
multiple of `√‖y - x‖` (`exists_pathEDist_le_sqrt`).

The hypothesis is about the point `a` only. The dimension of the span of the vectors `V i x` need
not be constant near `a`. For example, the theorem applies at each point of the plane to the fields
`(1, 0)` and `(0, x)`. For fields that need more than one bracket to span the space, the box has
other exponents (`TopComb.BallBox.HigherDepth`).

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, AMS, 2001, Theorem 5.4.10.
-/

@[expose] public section

open Set Filter MeasureTheory TopComb.LengthStructures TopComb.CarnotCaratheodory LengthStructure
open scoped Topology ENNReal

namespace TopComb.BallBox

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### Boxes -/

/-- **The box** of size `r` at `a` for the subspace `H`: the points `x` with `‖x - a‖ ≤ r` whose
difference `x - a` has distance at most `r²` from `H`. -/
def flagBox (H : Submodule ℝ E) (a : E) (r : ℝ) : Set E :=
  {x | ‖x - a‖ ≤ r ∧ Metric.infDist (x - a) (H : Set E) ≤ r ^ 2}

variable {H : Submodule ℝ E} {a : E} {r s : ℝ}

theorem mem_flagBox {x : E} :
    x ∈ flagBox H a r ↔ ‖x - a‖ ≤ r ∧ Metric.infDist (x - a) (H : Set E) ≤ r ^ 2 := Iff.rfl

theorem flagBox_mono (hrs : r ≤ s) : flagBox H a r ⊆ flagBox H a s := fun _ ⟨h1, h2⟩ =>
  ⟨h1.trans hrs, h2.trans (pow_le_pow_left₀ ((norm_nonneg _).trans h1) hrs 2)⟩

theorem flagBox_subset_closedBall : flagBox H a r ⊆ Metric.closedBall a r := fun x h => by
  rw [Metric.mem_closedBall, dist_eq_norm]
  exact h.1

/-- The points of the box in terms of the function `max(‖x - a‖, √dist(x - a, H))`. -/
theorem mem_flagBox_iff_max_le (hr : 0 ≤ r) {x : E} :
    x ∈ flagBox H a r ↔ max ‖x - a‖ √(Metric.infDist (x - a) (H : Set E)) ≤ r := by
  rw [mem_flagBox, max_le_iff, Real.sqrt_le_left hr]

/-! ### Comparable costs -/

/-- The length `F(x, v)` of velocity vectors is **comparable** with the control norm of the fields
`V` near `a`: the control norm is at most a multiple of `F`, and `F(x, V i x)` is bounded. -/
structure IsComparableCost [Fintype ι] (V : ι → E → E) (a : E) (F : E → E → ℝ≥0∞) : Prop where
  controlNorm_le : ∃ C : ℝ, 0 < C ∧ ∀ᶠ x in 𝓝 a, ∀ v, controlNorm V x v ≤ .ofReal C * F x v
  apply_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ x in 𝓝 a, ∀ i, F x (V i x) ≤ .ofReal C

section Costs

variable [Fintype ι] {V : ι → E → E}

/-- The control norm is comparable with itself. -/
theorem isComparableCost_controlNorm : IsComparableCost V a (controlNorm V) :=
  ⟨⟨1, one_pos, .of_forall fun x v => by simp⟩,
    ⟨1, zero_le_one, .of_forall fun x i => by simpa using controlNorm_self_le V x i⟩⟩

/-- The norm on a distribution that is spanned near `a` by the fields `V i` is comparable with the
control norm if the fields are linearly independent at `a`. -/
theorem isComparableCost_horizontalNorm {H : E → Submodule ℝ E}
    (hV : ∀ i, ContinuousAt (V i) a) (hli : LinearIndependent ℝ fun i => V i a)
    (hH : ∀ᶠ x in 𝓝 a, H x = Submodule.span ℝ (range fun i => V i x)) :
    IsComparableCost V a (horizontalNorm H) := by
  obtain ⟨C, hC, h1⟩ := exists_controlNorm_le_mul_enorm hV hli
  constructor
  · refine ⟨C, hC, ?_⟩
    filter_upwards [h1, hH] with x h2 h3 v
    by_cases hv : v ∈ H x
    · rw [horizontalNorm_of_mem hv]
      exact h2 v (h3 ▸ hv)
    · rw [horizontalNorm_of_notMem hv, ENNReal.mul_top (ENNReal.ofReal_pos.2 hC).ne']
      exact le_top
  · have hc : ContinuousAt (fun x => ∑ i, ‖V i x‖) a := tendsto_finsetSum _ fun i _ => (hV i).norm
    refine ⟨∑ i, ‖V i a‖ + 1, by positivity, ?_⟩
    filter_upwards [hc.eventually_lt_const (lt_add_one _), hH] with x h2 h3 i
    rw [horizontalNorm_of_mem (h3 ▸ Submodule.subset_span (mem_range_self i)), ← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal (le_trans ?_ h2.le)
    exact Finset.single_le_sum (f := fun i => ‖V i x‖) (fun i _ => norm_nonneg _)
      (Finset.mem_univ i)

end Costs

/-! ### The ball-box theorem -/

variable {F : E → E → ℝ≥0∞} {hF : ∀ x (k : ℝ) v, F x (k • v) = ‖k‖ₑ * F x v} {Ω : Set E}

/-- The distance of a length structure is Lipschitz along the integral curves of a field `v` for
which `F(x, v x)` is bounded near `a`. -/
theorem isLipschitzAlong_pathEDist {v : E → E} (hΩ : Ω ∈ 𝓝 a) (hv : ∀ᶠ x in 𝓝 a, ContinuousAt v x)
    (hb : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ x in 𝓝 a, F x (v x) ≤ .ofReal C) :
    IsLipschitzAlong (extendDistance (finslerOn F hF Ω).pathEDist) v a := by
  obtain ⟨C, hC, h1⟩ := hb
  obtain ⟨N, hN, hNo, haN⟩ := eventually_nhds_iff.1 (hv.and h1)
  refine ⟨C, hC, N ∩ Ω, inter_mem (hNo.mem_nhds haN) hΩ, fun γ t hγ => ?_⟩
  have h0 := (hγ 0 left_mem_uIcc).2.2
  have ht := (hγ t right_mem_uIcc).2.2
  rw [extendDistance_of_mem h0 ht]
  have key (α β : ℝ) (hαβ : α ≤ β) (hsub : Icc α β ⊆ uIcc 0 t) (hα : γ α ∈ Ω) (hβ : γ β ∈ Ω) :
      (finslerOn F hF Ω).pathEDist ⟨γ α, hα⟩ ⟨γ β, hβ⟩ ≤ .ofReal (C * (β - α)) := by
    have hvN : ContinuousOn v N := fun x hx => (hN x hx).1.continuousWithinAt
    have h2 : ContDiffOn ℝ 1 γ (Icc α β) :=
      contDiffOn_one_of_hasDerivAt hvN fun s hs => ⟨(hγ s (hsub hs)).1, (hγ s (hsub hs)).2.1⟩
    refine (pathEDist_finslerOn_le (.of hαβ h2) (fun s hs => (hγ s (hsub hs)).2.2) rfl rfl).trans ?_
    calc ∫⁻ s in Ioc α β, F (γ s) (deriv γ s) ≤ ∫⁻ _ in Ioc α β, .ofReal C := by
          refine setLIntegral_mono' measurableSet_Ioc fun s hs => ?_
          have h3 := hγ s (hsub (Ioc_subset_Icc_self hs))
          rw [h3.1.deriv]
          exact (hN _ h3.2.1).2
      _ = .ofReal (C * (β - α)) := by simp [ENNReal.ofReal_mul hC]
  rcases le_total 0 t with h1 | h1
  · simpa [abs_of_nonneg h1] using key 0 t h1 (uIcc_of_le h1).ge h0 ht
  · rw [pathEDist_comm]
    simpa [abs_of_nonpos h1] using key t 0 h1 (uIcc_of_ge h1).ge ht h0

section Main

variable [Fintype ι] [FiniteDimensional ℝ E] {V : ι → E → E}

/-- The upper estimate for the distance of a length that is comparable with the control norm. -/
theorem exists_pathEDist_le_max (hΩ : Ω ∈ 𝓝 a) (hV : ∀ i, ContDiffAt ℝ 2 (V i) a)
    (h2 : IsStepTwoAt V a) (hcost : IsComparableCost V a F) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ x in 𝓝 a, ∀ hx : x ∈ Ω,
      (finslerOn F hF Ω).pathEDist ⟨a, mem_of_mem_nhds hΩ⟩ ⟨x, hx⟩ ≤ .ofReal (C * max ‖x - a‖
        √(Metric.infDist (x - a) (Submodule.span ℝ (range fun i => V i a)))) := by
  obtain ⟨C, hC, h1⟩ := hcost.apply_le
  obtain ⟨C', hC', h⟩ := exists_forall_le_max
    (D := extendDistance (finslerOn F hF Ω).pathEDist)
    (extendDistance_triangle (pathEDist_triangle _) (pathEDist_self _))
    (extendDistance_comm (pathEDist_comm _)) (extendDistance_self (pathEDist_self _)) hV h2
    fun i => isLipschitzAlong_pathEDist hΩ
      (((hV i).eventually (by simp)).mono fun x hx => hx.continuousAt)
      ⟨C, hC, h1.mono fun x hx => hx i⟩
  refine ⟨C', hC', h.mono fun x hx hxΩ => ?_⟩
  rwa [extendDistance_of_mem (mem_of_mem_nhds hΩ) hxΩ] at hx

/-- **The Hölder estimate.** If the values and the first brackets of the fields span the space at
`a`, then the distance of two points near `a` is at most a multiple of `√‖y - x‖`. -/
theorem exists_pathEDist_le_sqrt (hΩ : Ω ∈ 𝓝 a) (hV : ∀ i, ContDiffAt ℝ 2 (V i) a)
    (h2 : IsStepTwoAt V a) (hcost : IsComparableCost V a F) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N ∈ 𝓝 a, ∀ x y : Ω, (x : E) ∈ N → (y : E) ∈ N →
      (finslerOn F hF Ω).pathEDist x y ≤ .ofReal (C * √‖(y : E) - x‖) := by
  obtain ⟨C, hC, h1⟩ := hcost.apply_le
  obtain ⟨C', hC', h⟩ := exists_forall_le_sqrt
    (D := extendDistance (finslerOn F hF Ω).pathEDist)
    (extendDistance_triangle (pathEDist_triangle _) (pathEDist_self _))
    (extendDistance_comm (pathEDist_comm _)) (extendDistance_self (pathEDist_self _)) hV h2
    fun i => isLipschitzAlong_pathEDist hΩ
      (((hV i).eventually (by simp)).mono fun x hx => hx.continuousAt)
      ⟨C, hC, h1.mono fun x hx => hx i⟩
  obtain ⟨N₁, hN₁, N₂, hN₂, hN⟩ := mem_nhds_prod_iff.1 h
  refine ⟨C', hC', N₁ ∩ N₂, inter_mem hN₁ hN₂, fun x y hx hy => ?_⟩
  have h3 : extendDistance (finslerOn F hF Ω).pathEDist x y ≤ .ofReal (C' * √‖(y : E) - x‖) :=
    hN (mk_mem_prod hx.1 hy.2)
  rwa [extendDistance_of_mem x.2 y.2] at h3

/-- The lower estimate for the distance of a length that is comparable with the control norm. No
condition on the brackets is needed. -/
theorem exists_mem_flagBox_of_pathEDist_lt (ha : a ∈ Ω) (hV : ∀ i, ContDiffAt ℝ 1 (V i) a)
    (hcost : IsComparableCost V a F) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ x : Ω,
      (finslerOn F hF Ω).pathEDist ⟨a, ha⟩ x < .ofReal r →
        (x : E) ∈ flagBox (Submodule.span ℝ (range fun i => V i a)) a (C * r) := by
  set H := Submodule.span ℝ (range fun i => V i a)
  have hHc : IsClosed (H : Set E) := H.isClosed_of_finiteDimensional
  obtain ⟨K, hK, h1⟩ := hcost.controlNorm_le
  obtain ⟨M, hM, h2⟩ := exists_enorm_le_mul_controlNorm fun i => (hV i).continuousAt
  obtain ⟨A, hA, h3⟩ := exists_enorm_clm_le_mul_controlNorm hV H.mkQL fun i => by
    simpa using Submodule.subset_span (mem_range_self i)
  obtain ⟨R, hR, hball⟩ := Metric.eventually_nhds_iff_ball.1 h1
  have h4 := exists_forall_norm_le (hF := hF) ha (M := M * K) (A := A * K) (by positivity)
    (by positivity) (F := F) (by
      filter_upwards [h1, h2] with x k1 k2 v
      rw [ENNReal.ofReal_mul hM.le, mul_assoc]
      exact (k2 v).trans (by gcongr; exact k1 v)) H.mkQL (by
      filter_upwards [h3, self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hR)]
        with ρ k1 (hρ : 0 < ρ) (hρR : ρ < R) x hx v
      rw [mul_right_comm, ENNReal.ofReal_mul (by positivity), mul_assoc]
      refine (k1 x hx v).trans ?_
      gcongr
      exact hball x (Metric.closedBall_subset_ball hρR hx) v)
  set C := max (M * K) √(A * K * (M * K))
  have hC : 0 < C := lt_max_of_lt_left (by positivity)
  refine ⟨C, hC, ?_⟩
  filter_upwards [h4, self_mem_nhdsWithin] with r h5 (hr : 0 < r) x hx
  obtain ⟨h6, h7⟩ := h5 x hx
  refine ⟨h6.trans (by gcongr; exact le_max_left _ _), ?_⟩
  have h8 : ‖H.mkQL (x - a)‖ = Metric.infDist ((x : E) - a) H :=
    QuotientAddGroup.norm_mk (S := H.toAddSubgroup) _
  rw [← h8, mul_pow]
  refine h7.trans ?_
  gcongr
  calc A * K * (M * K) = √(A * K * (M * K)) ^ 2 := (Real.sq_sqrt (by positivity)).symm
    _ ≤ C ^ 2 := by gcongr; exact le_max_right _ _

/-- **The ball-box theorem**, general form. Let `V i` be finitely many fields of class `C²` near `a`
whose values and first brackets span the space at `a`, and let `H` be the span of the vectors
`V i a`. Let `F(x, v)` be a length of velocity vectors that is comparable with the control norm near
`a`. Then there are `0 < c < C` such that for all small `r > 0` the box of size `c r` is contained
in the open ball of radius `r` about `a`, and the closed ball is contained in the box of size `C r`.
-/
theorem exists_flagBox_subset (hΩ : Ω ∈ 𝓝 a) (hV : ∀ i, ContDiffAt ℝ 2 (V i) a)
    (h2 : IsStepTwoAt V a) (hcost : IsComparableCost V a F) :
    ∃ c C : ℝ, 0 < c ∧ c < C ∧ ∀ᶠ r in 𝓝[>] (0 : ℝ),
      flagBox (Submodule.span ℝ (range fun i => V i a)) a (c * r) ⊆ ((↑) : Ω → E) ''
        {x | (finslerOn F hF Ω).pathEDist ⟨a, mem_of_mem_nhds hΩ⟩ x < .ofReal r} ∧
      ((↑) : Ω → E) '' {x | (finslerOn F hF Ω).pathEDist ⟨a, mem_of_mem_nhds hΩ⟩ x ≤ .ofReal r} ⊆
        flagBox (Submodule.span ℝ (range fun i => V i a)) a (C * r) := by
  set H := Submodule.span ℝ (range fun i => V i a)
  obtain ⟨C₁, hC₁, h1⟩ := exists_pathEDist_le_max (hF := hF) hΩ hV h2 hcost
  obtain ⟨C₂, hC₂, h3⟩ := exists_mem_flagBox_of_pathEDist_lt (hF := hF) (mem_of_mem_nhds hΩ)
    (fun i => (hV i).of_le one_le_two) hcost
  obtain ⟨R, hR, hball⟩ := Metric.eventually_nhds_iff_ball.1
    (h1.and (show ∀ᶠ x in 𝓝 a, x ∈ Ω from hΩ))
  have hc1 : (C₁ + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have ht : Tendsto (fun r : ℝ => 2 * r) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h4 : Continuous fun r : ℝ => 2 * r := by fun_prop
      simpa using (h4.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r) using mul_pos two_pos hr
  refine ⟨(C₁ + 1)⁻¹, 2 * C₂ + 1, by positivity, by linarith, ?_⟩
  filter_upwards [ht.eventually h3, self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hR)] with r h4 (hr : 0 < r) (hrR : r < R)
  constructor
  · intro x hx
    have hx' : x ∈ Metric.ball a R := by
      refine Metric.closedBall_subset_ball (lt_of_le_of_lt ?_ hrR) (flagBox_subset_closedBall hx)
      exact mul_le_of_le_one_left hr.le hc1
    obtain ⟨h5, hxΩ⟩ := hball x hx'
    refine ⟨⟨x, hxΩ⟩, (h5 hxΩ).trans_lt ((ENNReal.ofReal_lt_ofReal_iff hr).2 ?_), rfl⟩
    have h6 := (mem_flagBox_iff_max_le (by positivity)).1 hx
    calc C₁ * max ‖x - a‖ √(Metric.infDist (x - a) H) ≤ C₁ * ((C₁ + 1)⁻¹ * r) := by gcongr
      _ = C₁ / (C₁ + 1) * r := by ring
      _ < r := mul_lt_of_lt_one_left hr ((div_lt_one (by positivity)).2 (lt_add_one _))
  · rintro _ ⟨x, hx, rfl⟩
    have h5 : (finslerOn F hF Ω).pathEDist ⟨a, mem_of_mem_nhds hΩ⟩ x < .ofReal (2 * r) :=
      lt_of_le_of_lt hx ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith))
    exact flagBox_mono (by nlinarith) (h4 x h5)

/-- **The ball-box theorem as an estimate of the distance**: near `a` the distance from `a` to `x`
lies between two positive multiples of `max(‖x - a‖, √dist(x - a, H))`. -/
theorem exists_le_pathEDist_le (hΩ : Ω ∈ 𝓝 a) (hV : ∀ i, ContDiffAt ℝ 2 (V i) a)
    (h2 : IsStepTwoAt V a) (hcost : IsComparableCost V a F) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ x in 𝓝 a, ∀ hx : x ∈ Ω,
      .ofReal (c * max ‖x - a‖
        √(Metric.infDist (x - a) (Submodule.span ℝ (range fun i => V i a)))) ≤
          (finslerOn F hF Ω).pathEDist ⟨a, mem_of_mem_nhds hΩ⟩ ⟨x, hx⟩ ∧
      (finslerOn F hF Ω).pathEDist ⟨a, mem_of_mem_nhds hΩ⟩ ⟨x, hx⟩ ≤ .ofReal (C * max ‖x - a‖
        √(Metric.infDist (x - a) (Submodule.span ℝ (range fun i => V i a)))) := by
  set H := Submodule.span ℝ (range fun i => V i a)
  obtain ⟨C₁, hC₁, h1⟩ := exists_pathEDist_le_max (hF := hF) hΩ hV h2 hcost
  obtain ⟨C₂, hC₂, h3⟩ := exists_mem_flagBox_of_pathEDist_lt (hF := hF) (mem_of_mem_nhds hΩ)
    (fun i => (hV i).of_le one_le_two) hcost
  obtain ⟨R, hR, h4⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h3
  let g : E → ℝ := fun x => max ‖x - a‖ √(Metric.infDist (x - a) H)
  have hg0 (x : E) : 0 ≤ g x := (norm_nonneg _).trans (le_max_left _ _)
  have hg : ∀ᶠ x in 𝓝 a, (2 * C₂)⁻¹ * g x < R := by
    have h5 : Continuous fun x => (2 * C₂)⁻¹ * g x := by
      have h6 : Continuous fun x => Metric.infDist (x - a) (H : Set E) :=
        (Metric.continuous_infDist_pt _).comp (by fun_prop)
      fun_prop
    refine (h5.tendsto a).eventually_lt_const ?_
    have h6 : g a = 0 := by simp [g, Metric.infDist_zero_of_mem H.zero_mem]
    rw [h6, mul_zero]
    exact hR
  refine ⟨(2 * C₂)⁻¹, C₁ + 1, by positivity, by positivity, ?_⟩
  filter_upwards [h1, hg] with x h5 h6 hx
  refine ⟨?_, (h5 hx).trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (by linarith) (hg0 x)))⟩
  by_contra hlt
  rw [not_le] at hlt
  have h7 : 0 < (2 * C₂)⁻¹ * g x := ENNReal.ofReal_pos.1 (bot_le.trans_lt hlt)
  have h8 := (mem_flagBox_iff_max_le (by positivity)).1 (h4 ⟨h7, h6⟩ ⟨x, hx⟩ hlt)
  have h9 : C₂ * ((2 * C₂)⁻¹ * g x) = g x / 2 := by field_simp
  have h10 : g x ≤ g x / 2 := h9 ▸ h8
  have h11 : 0 < g x := (mul_pos_iff_of_pos_left (by positivity)).1 h7
  linarith

/-- **The ball-box theorem** for the Carnot–Carathéodory distance of fields (compare D. Burago,
Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Theorem 5.4.10). Let `V i` be finitely
many fields of class `C²` near `a` whose values and first brackets span the space at `a`. Then the
balls of small radius `r` about `a` lie between two boxes whose sizes are multiples of `r`. -/
theorem exists_flagBox_subset_controlDistance (hΩ : Ω ∈ 𝓝 a) (hV : ∀ i, ContDiffAt ℝ 2 (V i) a)
    (h2 : IsStepTwoAt V a) : ∃ c C : ℝ, 0 < c ∧ c < C ∧ ∀ᶠ r in 𝓝[>] (0 : ℝ),
      flagBox (Submodule.span ℝ (range fun i => V i a)) a (c * r) ⊆
        ((↑) : Ω → E) '' {x | controlDistance V Ω ⟨a, mem_of_mem_nhds hΩ⟩ x < .ofReal r} ∧
      ((↑) : Ω → E) '' {x | controlDistance V Ω ⟨a, mem_of_mem_nhds hΩ⟩ x ≤ .ofReal r} ⊆
        flagBox (Submodule.span ℝ (range fun i => V i a)) a (C * r) :=
  exists_flagBox_subset hΩ hV h2 isComparableCost_controlNorm

/-- **The ball-box theorem** for the Carnot–Carathéodory distance of a distribution (compare
D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Theorem 5.4.10). Near `a` let
the distribution `D` be spanned by fields `V i` of class `C²` that are linearly independent at `a`,
and let the vectors `V i a` and `[V i, V j](a)` span the space. Then the balls of small radius `r`
about `a` lie between two boxes for the subspace `D a` whose sizes are multiples of `r`. -/
theorem exists_flagBox_subset_horizontalDistance {D : E → Submodule ℝ E} (hΩ : Ω ∈ 𝓝 a)
    (hV : ∀ i, ContDiffAt ℝ 2 (V i) a) (hli : LinearIndependent ℝ fun i => V i a)
    (hD : ∀ᶠ x in 𝓝 a, D x = Submodule.span ℝ (range fun i => V i x)) (h2 : IsStepTwoAt V a) :
    ∃ c C : ℝ, 0 < c ∧ c < C ∧ ∀ᶠ r in 𝓝[>] (0 : ℝ),
      flagBox (D a) a (c * r) ⊆
        ((↑) : Ω → E) '' {x | horizontalDistance D Ω ⟨a, mem_of_mem_nhds hΩ⟩ x < .ofReal r} ∧
      ((↑) : Ω → E) '' {x | horizontalDistance D Ω ⟨a, mem_of_mem_nhds hΩ⟩ x ≤ .ofReal r} ⊆
        flagBox (D a) a (C * r) := by
  rw [hD.self_of_nhds]
  exact exists_flagBox_subset hΩ hV h2
    (isComparableCost_horizontalNorm (fun i => (hV i).continuousAt) hli hD)

end Main

end TopComb.BallBox

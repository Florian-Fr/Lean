module

public import TopComb.BallBox.FlowExpansion
public import TopComb.CarnotCaratheodory.LocalTheorem
public import TopComb.CarnotCaratheodory.ControlNorm
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Normed.Module.ContinuousInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The upper estimate in the ball-box theorem

Let `V i` be finitely many vector fields of class `C²` near a point `a` of a finite-dimensional
space `E`, such that the values at `a` of the fields and of their first brackets `[V i, V j]` span
`E` (`IsStepTwoAt V a`). Let `D : E → E → [0, ∞]` satisfy the triangle inequality, `D x y = D y x`
and `D x x = 0`, and suppose that `D` is at most a multiple of the time along the integral curves of
the fields near `a` (`IsLipschitzAlong`). The example is the Carnot–Carathéodory distance.

* `exists_forall_le_sqrt`: near `a` the function `D x y` is at most `C √‖y - x‖`.
* `exists_forall_le_max`: if `H` is the span of the vectors `V i a`, then `D a x` is at most
  `C max(‖x - a‖, √dist(x - a, H))` for `x` near `a`.

For the first statement, the flows of the fields and the quadrilaterals of two flows lead from `x`
to a point whose distance to `y` is at most `‖y - x‖ / 4`, and the cost is at most `C √‖y - x‖`,
with the same constant for all `x` near `a`. This step is repeated, and the costs form a geometric
series. The continuity of `D`, that is, the theorem of Chow and Rashevsky, gives the statement for
the limit.
-/

@[expose] public section

open Set Filter Asymptotics VectorField TopComb.CarnotCaratheodory
open scoped Topology ENNReal

namespace TopComb.BallBox

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### Fields whose first brackets span -/

/-- The family of the fields `V i` and of their brackets `[V i, V j]`. -/
noncomputable def bracketFamily (V : ι → E → E) : ι ⊕ ι × ι → E → E :=
  Sum.elim V fun p => lieBracket ℝ (V p.1) (V p.2)

/-- The fields `V i` are **bracket generating of step two** at `a`: the vectors `V i a` and
`[V i, V j](a)` span the space. -/
def IsStepTwoAt (V : ι → E → E) (a : E) : Prop :=
  Submodule.span ℝ (range fun k => bracketFamily V k a) = ⊤

variable {V : ι → E → E} {a : E}

theorem continuousAt_bracketFamily (hV : ∀ i, ContDiffAt ℝ 1 (V i) a) (k : ι ⊕ ι × ι) :
    ContinuousAt (bracketFamily V k) a := by
  rcases k with i | ⟨i, j⟩
  · exact (hV i).continuousAt
  · exact ((hV j).continuousAt_fderiv one_ne_zero).clm_apply (hV i).continuousAt |>.sub
      (((hV i).continuousAt_fderiv one_ne_zero).clm_apply (hV j).continuousAt)

/-- Being bracket generating of step two is an open condition. -/
theorem IsStepTwoAt.eventually [Finite ι] [FiniteDimensional ℝ E]
    (hV : ∀ i, ContDiffAt ℝ 1 (V i) a) (h : IsStepTwoAt V a) : ∀ᶠ x in 𝓝 a, IsStepTwoAt V x := by
  have := Fintype.ofFinite ι
  have := FiniteDimensional.completeSpace ℝ E
  have hiff (x : E) : IsStepTwoAt V x ↔ Function.Surjective (controlMap (bracketFamily V) x) := by
    rw [IsStepTwoAt, ← range_controlMap]
    exact LinearMap.range_eq_top
  obtain ⟨R, hR⟩ := LinearMap.exists_rightInverse_of_surjective
    (controlMap (bracketFamily V) a : EuclideanSpace ℝ (ι ⊕ ι × ι) →ₗ[ℝ] E)
    (LinearMap.range_eq_top.2 ((hiff a).1 h))
  let R' : E →L[ℝ] EuclideanSpace ℝ (ι ⊕ ι × ι) := LinearMap.toContinuousLinearMap R
  have hc : ContinuousAt (fun x => controlMap (bracketFamily V) x ∘L R') a := by
    refine ContinuousAt.clm_comp ?_ continuousAt_const
    refine tendsto_finsetSum _ fun k _ => ?_
    exact ((ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (ι ⊕ ι × ι)) E
      (EuclideanSpace.proj k)).continuous.tendsto _).comp (continuousAt_bracketFamily hV k)
  have ha : controlMap (bracketFamily V) a ∘L R' = ContinuousLinearMap.id ℝ E :=
    ContinuousLinearMap.ext fun v => DFunLike.congr_fun hR v
  have h1 : (controlMap (bracketFamily V) a ∘L R').IsInvertible :=
    ha ▸ ⟨ContinuousLinearEquiv.refl ℝ E, rfl⟩
  filter_upwards [hc.eventually h1.eventually_nhds] with x hx
  refine (hiff x).2 fun v => ?_
  obtain ⟨e, he⟩ := hx
  refine ⟨R' (e.symm v), ?_⟩
  change (controlMap (bracketFamily V) x ∘L R') (e.symm v) = v
  rw [← he]
  exact e.apply_symm_apply v

/-- If the first brackets span at each point of `U`, then the fields are bracket generating. -/
theorem isBracketGenerating_of_isStepTwoAt {U : Set E} (hV : ∀ i, DifferentiableOn ℝ (V i) U)
    (h : ∀ x ∈ U, IsStepTwoAt V x) : IsBracketGenerating V U := by
  intro x hx
  refine top_le_iff.1 ((h x hx).ge.trans (Submodule.span_mono ?_))
  rintro _ ⟨i | ⟨i, j⟩, rfl⟩
  · exact ⟨_, .of i, rfl⟩
  · exact ⟨_, .bracket (.of i) (.of j) (hV i) (hV j), rfl⟩

/-! ### Functions that are Lipschitz along integral curves -/

/-- The function `D` is **Lipschitz along the integral curves** of the field `v` near `a`: at the
end points of an integral curve that stays in a certain neighbourhood of `a`, it is at most a
constant multiple of the time. -/
def IsLipschitzAlong (D : E → E → ℝ≥0∞) (v : E → E) (a : E) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∃ N ∈ 𝓝 a, ∀ (γ : ℝ → E) (t : ℝ),
    (∀ s ∈ uIcc 0 t, HasDerivAt γ (v (γ s)) s ∧ γ s ∈ N) → D (γ 0) (γ t) ≤ .ofReal (C * |t|)

variable {D : E → E → ℝ≥0∞} {v w : E → E} {φ ψ : ℝ → E → E}

theorem IsLipschitzAlong.eventually_isSmallAlong (h : IsLipschitzAlong D v a) :
    ∀ᶠ x in 𝓝 a, IsSmallAlong D v x := by
  obtain ⟨C, hC, N, hN, h⟩ := h
  filter_upwards [eventually_mem_nhds_iff.2 hN] with x hx ε hε
  have h1 : Tendsto (fun t : ℝ => ENNReal.ofReal (C * |t|)) (𝓝 0) (𝓝 0) := by
    have h2 : Continuous fun t : ℝ => ENNReal.ofReal (C * |t|) :=
      ENNReal.continuous_ofReal.comp (by fun_prop)
    simpa using h2.tendsto 0
  obtain ⟨τ, hτ, hball⟩ := Metric.eventually_nhds_iff_ball.1 (h1.eventually_lt_const hε)
  exact ⟨N, hx, τ, hτ, fun γ t ht hγ => (h γ t hγ).trans_lt (hball t (by simpa using ht))⟩

/-- The cost of following the flow. -/
theorem IsLipschitzAlong.eventually_flow_le (h : IsLipschitzAlong D v a) (hφ : IsFlowNear v a φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ q in 𝓝 ((0 : ℝ), a), D q.2 (φ q.1 q.2) ≤ .ofReal (C * |q.1|) := by
  obtain ⟨C, hC, N, hN, h⟩ := h
  refine ⟨C, hC, ?_⟩
  filter_upwards [tendsto_point.eventually hφ.zero,
    eventually_forall_uIcc (hφ.hasDerivAt.and (hφ.tendsto.eventually hN))] with q h1 h2
  have h3 := h (fun t => φ t q.2) q.1 h2
  rwa [h1] at h3

/-! ### Moves of cost `√s` -/

/-- The vector `w` is the direction of a **move of order one half**: for `(s, x)` near `(0, a)` a
point `x + s w + o(s)` is reached from `x` at the cost `O(√s)`. -/
def IsHalfMove (D : E → E → ℝ≥0∞) (a w : E) : Prop :=
  ∃ m : ℝ × E → E, (fun q : ℝ × E => m q - q.2 - q.1 • w) =o[𝓝 (0, a)] (fun q => q.1) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ q in 𝓝 ((0 : ℝ), a), D q.2 (m q) ≤ .ofReal (C * √|q.1|)

/-- The value of a field is the direction of a move: one follows the flow. -/
theorem isHalfMove_of_flow (h : IsLipschitzAlong D v a) (hφ : IsFlowNear v a φ)
    (hv : HasStrictFDerivAt v (fderiv ℝ v a) a) : IsHalfMove D a (v a) := by
  obtain ⟨C, hC, hcost⟩ := h.eventually_flow_le hφ
  refine ⟨fun q => φ q.1 q.2, ?_, C, hC, ?_⟩
  · have h0 : (fun q : ℝ × E => q.2 - q.2 - q.1 • (0 : E)) =o[𝓝 (0, a)] fun q => q.1 := by simp
    simpa using hφ.expansion_comp_one hv h0 1
  · have h1 : ∀ᶠ q in 𝓝 ((0 : ℝ), a), |q.1| < 1 :=
      tendsto_time.abs.eventually_lt_const (by simp)
    filter_upwards [hcost, h1] with q hq hq1
    refine hq.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hC))
    exact Real.le_sqrt_of_sq_le (by nlinarith [abs_nonneg q.1])

/-- The cost of the quadrilateral of two flows. -/
theorem eventually_quadrilateral_le (htri : ∀ x y z, D x z ≤ D x y + D y z)
    (hv : IsLipschitzAlong D v a) (hw : IsLipschitzAlong D w a) (hφ : IsFlowNear v a φ)
    (hψ : IsFlowNear w a ψ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ q in 𝓝 ((0 : ℝ), a),
      D q.2 (ψ q.1 (φ q.1 (ψ (-q.1) (φ (-q.1) q.2)))) ≤ .ofReal (C * |q.1|) := by
  obtain ⟨C, hC, h1⟩ := hv.eventually_flow_le hφ
  obtain ⟨C', hC', h2⟩ := hw.eventually_flow_le hψ
  have ht : Tendsto (fun q : ℝ × E => q.1) (𝓝 (0, a)) (𝓝 0) := tendsto_time
  have ht' : Tendsto (fun q : ℝ × E => -q.1) (𝓝 (0, a)) (𝓝 0) := by simpa using ht.neg
  have hy1 := hφ.tendsto_comp ht' (tendsto_point (a := a))
  have hy2 := hψ.tendsto_comp ht' hy1
  have hy3 := hφ.tendsto_comp ht hy2
  refine ⟨C + C' + C + C', by positivity, ?_⟩
  filter_upwards [(ht'.prodMk_nhds tendsto_point).eventually h1,
    (ht'.prodMk_nhds hy1).eventually h2, (ht.prodMk_nhds hy2).eventually h1,
    (ht.prodMk_nhds hy3).eventually h2] with q k1 k2 k3 k4
  simp only [abs_neg] at k1 k2
  have hnn := abs_nonneg q.1
  rw [add_mul, add_mul, add_mul, ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity)]
  exact (htri _ _ _).trans (add_le_add ((htri _ _ _).trans (add_le_add ((htri _ _ _).trans
    (add_le_add k1 k2)) k3)) k4)

/-- The value of the bracket of two fields is the direction of a move: one follows the quadrilateral
of the two flows. For negative `s` the fields are exchanged. -/
theorem isHalfMove_lieBracket (htri : ∀ x y z, D x z ≤ D x y + D y z)
    (hv : IsLipschitzAlong D v a) (hw : IsLipschitzAlong D w a) (hφ : IsFlowNear v a φ)
    (hψ : IsFlowNear w a ψ) (hv' : HasStrictFDerivAt v (fderiv ℝ v a) a)
    (hw' : HasStrictFDerivAt w (fderiv ℝ w a) a) : IsHalfMove D a (lieBracket ℝ v w a) := by
  obtain ⟨C, hC, h1⟩ := eventually_quadrilateral_le htri hv hw hφ hψ
  obtain ⟨C', hC', h2⟩ := eventually_quadrilateral_le htri hw hv hψ hφ
  have hsq : Tendsto (fun q : ℝ × E => (√|q.1|, q.2)) (𝓝 (0, a)) (𝓝 (0, a)) := by
    have h3 : Continuous fun q : ℝ × E => (√|q.1|, q.2) := by fun_prop
    simpa using h3.tendsto (0, a)
  have e1 := (hφ.quadrilateral hψ hv' hw').comp_tendsto hsq
  have e2 := (hψ.quadrilateral hφ hw' hv').comp_tendsto hsq
  classical
  refine ⟨fun q => if 0 ≤ q.1 then
      ψ √|q.1| (φ √|q.1| (ψ (-√|q.1|) (φ (-√|q.1|) q.2)))
    else φ √|q.1| (ψ √|q.1| (φ (-√|q.1|) (ψ (-√|q.1|) q.2))), ?_, max C C',
    le_max_of_le_left hC, ?_⟩
  · refine isLittleO_iff.2 fun c hc => ?_
    filter_upwards [isLittleO_iff.1 e1 hc, isLittleO_iff.1 e2 hc] with q k1 k2
    simp only [Function.comp_apply, Real.sq_sqrt (abs_nonneg q.1), norm_abs_eq_norm] at k1 k2
    split_ifs with hq
    · simpa only [abs_of_nonneg hq] using k1
    · have h3 : |q.1| • lieBracket ℝ w v a = q.1 • lieBracket ℝ v w a := by
        rw [lieBracket_swap, abs_of_neg (not_le.1 hq)]
        exact neg_smul_neg _ _
      rwa [h3] at k2
  · filter_upwards [hsq.eventually h1, hsq.eventually h2] with q k1 k2
    have hnn := Real.sqrt_nonneg |q.1|
    rw [abs_of_nonneg hnn] at k1 k2
    split_ifs with hq
    · refine k1.trans (ENNReal.ofReal_le_ofReal ?_)
      gcongr
      exact le_max_left _ _
    · refine k2.trans (ENNReal.ofReal_le_ofReal ?_)
      gcongr
      exact le_max_right _ _

/-- The composition of moves, with parameters. Suppose that for `q` along `l` the point `y q` is
reached from `x q` at the cost `O(√r)`, and `y = x + p + o(r)`. If `w` is the direction of a move
and `s = O(r)`, then a point `x + p + s w + o(r)` is reached at the cost `O(√r)`. -/
theorem IsHalfMove.comp (htri : ∀ x y z, D x z ≤ D x y + D y z) {w : E} (hw : IsHalfMove D a w)
    {α : Type*} {l : Filter α} {x y p : α → E} {s r : α → ℝ} (hr : ∀ q, 0 ≤ r q)
    (hr0 : Tendsto r l (𝓝 0)) (hy : Tendsto y l (𝓝 a)) (hs : s =O[l] r)
    (hyx : (fun q => y q - x q - p q) =o[l] r)
    (hc : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ q in l, D (x q) (y q) ≤ .ofReal (C * √(r q))) :
    ∃ z : α → E, Tendsto z l (𝓝 a) ∧ (fun q => z q - x q - (p q + s q • w)) =o[l] r ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ q in l, D (x q) (z q) ≤ .ofReal (C * √(r q)) := by
  obtain ⟨m, hm, C, hC, hcost⟩ := hw
  obtain ⟨C', hC', hcost'⟩ := hc
  obtain ⟨K, hK, hs'⟩ := hs.exists_nonneg
  have hs0 : Tendsto s l (𝓝 0) := hs.trans_tendsto hr0
  have ht := hs0.prodMk_nhds hy
  have h1 : (fun q => m (s q, y q) - y q - s q • w) =o[l] r :=
    (hm.comp_tendsto ht).trans_isBigO hs
  refine ⟨fun q => m (s q, y q), ?_, (h1.add hyx).congr_left fun q => by abel, C' + C * √K,
    by positivity, ?_⟩
  · have h2 : Tendsto (fun q => m (s q, y q) - y q - s q • w) l (𝓝 0) := h1.trans_tendsto hr0
    have h3 := (h2.add (hs0.smul_const w)).add hy
    simp only [zero_smul, zero_add] at h3
    exact h3.congr fun q => by abel
  · filter_upwards [ht.eventually hcost, hcost', hs'.bound] with q k1 k2 k3
    have hnn := Real.sqrt_nonneg (r q)
    rw [add_mul, ENNReal.ofReal_add (by positivity) (by positivity)]
    refine (htri _ (y q) _).trans (add_le_add k2 (k1.trans (ENNReal.ofReal_le_ofReal ?_)))
    rw [mul_assoc, ← Real.sqrt_mul hK]
    refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) hC
    rwa [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hr q)] at k3

/-- **One step of the approximation.** If the directions of moves span the space, then for `(v, x)`
near `(0, a)` one reaches from `x` a point whose distance to `x + v` is at most `‖v‖ / 4`, at the
cost `O(√‖v‖)`. -/
theorem exists_step [FiniteDimensional ℝ E] (htri : ∀ x y z, D x z ≤ D x y + D y z)
    (hself : ∀ x, D x x = 0) {κ : Type*} [Finite κ] {w : κ → E} (hw : ∀ k, IsHalfMove D a (w k))
    (hspan : Submodule.span ℝ (range w) = ⊤) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ q in 𝓝 ((0 : E), a),
      ∃ y, D q.2 y ≤ .ofReal (C * √‖q.1‖) ∧ ‖q.2 + q.1 - y‖ ≤ ‖q.1‖ / 4 := by
  classical
  have := Fintype.ofFinite κ
  -- Coefficients of `v` that depend linearly on `v`.
  obtain ⟨R, hR⟩ := (Fintype.linearCombination ℝ w).exists_rightInverse_of_surjective
    (by rw [Fintype.range_linearCombination, hspan])
  let c (k : κ) : E →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (LinearMap.proj k ∘ₗ R)
  have hc (u : E) : ∑ k, c k u • w k = u := DFunLike.congr_fun hR u
  have hfst : Tendsto (fun q : E × E => q.1) (𝓝 (0, a)) (𝓝 0) := continuous_fst.tendsto _
  have hsnd : Tendsto (fun q : E × E => q.2) (𝓝 (0, a)) (𝓝 a) := continuous_snd.tendsto _
  have key (S : Finset κ) : ∃ y : E × E → E, Tendsto y (𝓝 (0, a)) (𝓝 a) ∧
      (fun q => y q - q.2 - ∑ k ∈ S, c k q.1 • w k) =o[𝓝 (0, a)] (fun q => ‖q.1‖) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ q in 𝓝 ((0 : E), a), D q.2 (y q) ≤ .ofReal (C * √‖q.1‖) := by
    induction S using Finset.induction_on with
    | empty => exact ⟨fun q => q.2, hsnd, by simp, 0, le_rfl, .of_forall fun q => by simp [hself]⟩
    | insert k S hk ih =>
      obtain ⟨y, h1, h2, h3⟩ := ih
      obtain ⟨z, h4, h5, h6⟩ := (hw k).comp htri (x := fun q => q.2) (s := fun q => c k q.1)
        (fun q => norm_nonneg _) (by simpa using hfst.norm) h1
        (((c k).isBigO_comp (fun q : E × E => q.1) _).norm_right) h2 h3
      exact ⟨z, h4, h5.congr_left fun q => by rw [Finset.sum_insert hk, add_comm (c k q.1 • w k)],
        h6⟩
  obtain ⟨y, -, h1, C, hC, h2⟩ := key Finset.univ
  refine ⟨C, hC, ?_⟩
  filter_upwards [h2, isLittleO_iff.1 h1 (c := 1 / 4) (by norm_num)] with q k1 k2
  refine ⟨y q, k1, ?_⟩
  rw [hc, norm_norm] at k2
  rw [← norm_neg]
  calc ‖-(q.2 + q.1 - y q)‖ = ‖y q - q.2 - q.1‖ := by congr 1; abel
    _ ≤ ‖q.1‖ / 4 := by linarith

omit [NormedSpace ℝ E] in
/-- **Repetition of the step.** If from each `x` near `a` one reaches a point whose distance to
`x + v` is at most `‖v‖ / 4`, at the cost `C √‖v‖`, and if `D` is continuous near `a`, then
`D x y ≤ 2 C √‖y - x‖` for `x`, `y` near `a`. -/
theorem eventually_le_sqrt_of_step (htri : ∀ x y z, D x z ≤ D x y + D y z)
    (hcomm : ∀ x y, D x y = D y x) (hself : ∀ x, D x x = 0) {C : ℝ} (hC : 0 ≤ C)
    (hstep : ∀ᶠ q in 𝓝 ((0 : E), a),
      ∃ y, D q.2 y ≤ .ofReal (C * √‖q.1‖) ∧ ‖q.2 + q.1 - y‖ ≤ ‖q.1‖ / 4)
    (hcont : ∀ᶠ x in 𝓝 a, ∀ ε > 0, ∀ᶠ y in 𝓝 x, D x y < ε) :
    ∀ᶠ q in 𝓝 (a, a), D q.1 q.2 ≤ .ofReal (2 * C * √‖q.2 - q.1‖) := by
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 hstep
  have hnear : ∀ᶠ q in 𝓝 (a, a), dist q (a, a) < δ / 4 :=
    Metric.ball_mem_nhds _ (by linarith)
  filter_upwards [hnear, (continuous_snd.tendsto (a, a)).eventually hcont] with ⟨x, y⟩ hq hy
  rw [Prod.dist_eq, max_lt_iff] at hq
  simp only [dist_eq_norm] at hq hy ⊢
  set R := ‖y - x‖
  have hR0 : 0 ≤ R := norm_nonneg _
  have hR : R < δ / 2 := by
    have := norm_sub_le_norm_sub_add_norm_sub y a x
    rw [norm_sub_rev a x] at this
    linarith [hq.1, hq.2]
  have key (n : ℕ) : ∃ z, ‖y - z‖ ≤ R / 4 ^ n ∧
      D x z ≤ .ofReal (2 * C * √R * (1 - (1 / 2) ^ n)) := by
    induction n with
    | zero => exact ⟨x, by simp [R], by simp [hself]⟩
    | succ n ih =>
      obtain ⟨z, h1, h2⟩ := ih
      have h3 : ‖y - z‖ ≤ R := h1.trans (div_le_self hR0 (one_le_pow₀ (by norm_num)))
      have h4 : ‖z - a‖ < δ := by
        have := norm_sub_le_norm_sub_add_norm_sub z y a
        rw [norm_sub_rev z y] at this
        linarith [hq.2]
      obtain ⟨z', h5, h6⟩ := hball (y - z, z) (by
        rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, dist_zero_right, dist_eq_norm]
        exact ⟨by linarith, h4⟩)
      simp only [add_sub_cancel] at h5 h6
      refine ⟨z', h6.trans ?_, (htri x z z').trans ((add_le_add h2 h5).trans ?_)⟩
      · rw [pow_succ, ← div_div]
        linarith
      · have h7 : √‖y - z‖ ≤ √R * (1 / 2) ^ n := by
          refine Real.sqrt_le_iff.2 ⟨by positivity, h1.trans_eq ?_⟩
          rw [mul_pow, Real.sq_sqrt hR0, ← pow_mul, mul_comm n 2, pow_mul, div_eq_mul_inv,
            ← inv_pow]
          norm_num
        have h8 : (0 : ℝ) ≤ 1 - (1 / 2) ^ n :=
          sub_nonneg.2 (pow_le_one₀ (by norm_num) (by norm_num))
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have h9 := mul_le_mul_of_nonneg_left h7 hC
        calc 2 * C * √R * (1 - (1 / 2) ^ n) + C * √‖y - z‖
            ≤ 2 * C * √R * (1 - (1 / 2) ^ n) + C * (√R * (1 / 2) ^ n) := by linarith
          _ = 2 * C * √R * (1 - (1 / 2) ^ (n + 1)) := by ring
  -- The points `z` tend to `y`.
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  obtain ⟨η, hη, h1⟩ := Metric.eventually_nhds_iff_ball.1 (hy ε (by simpa using hε))
  have h2 : Tendsto (fun n : ℕ => R / 4 ^ n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  obtain ⟨n, hn⟩ := (h2.eventually_lt_const hη).exists
  obtain ⟨z, h3, h4⟩ := key n
  refine (htri x z y).trans (add_le_add (h4.trans (ENNReal.ofReal_le_ofReal ?_)) ?_)
  · refine mul_le_of_le_one_right (by positivity) ?_
    have : (0 : ℝ) ≤ (1 / 2) ^ n := by positivity
    linarith
  · rw [hcomm]
    refine (h1 z ?_).le
    rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev]
    exact h3.trans_lt hn

/-! ### The estimates for fields of step two -/

section StepTwo

variable [Finite ι] [FiniteDimensional ℝ E]

/-- The function `D` is continuous near a point where the fields are bracket generating of step
two. -/
theorem eventually_continuous (htri : ∀ x y z, D x z ≤ D x y + D y z)
    (hcomm : ∀ x y, D x y = D y x) (hself : ∀ x, D x x = 0) (hV : ∀ i, ContDiffAt ℝ 2 (V i) a)
    (h2 : IsStepTwoAt V a) (hD : ∀ i, IsLipschitzAlong D (V i) a) :
    ∀ᶠ x in 𝓝 a, ∀ ε > 0, ∀ᶠ y in 𝓝 x, D x y < ε := by
  have h1 : ∀ᶠ x in 𝓝 a, (∀ i, ContDiffAt ℝ 2 (V i) x) ∧ IsStepTwoAt V x ∧
      ∀ i, IsSmallAlong D (V i) x :=
    (eventually_all.2 fun i => (hV i).eventually (by simp)).and
      ((h2.eventually fun i => (hV i).of_le one_le_two).and
        (eventually_all.2 fun i => (hD i).eventually_isSmallAlong))
  obtain ⟨U, hUs, hU, haU⟩ := eventually_nhds_iff.1 h1
  filter_upwards [hU.mem_nhds haU] with x hx ε hε
  have hVU (i : ι) : ContDiffOn ℝ 2 (V i) U := fun y hy => ((hUs y hy).1 i).contDiffWithinAt
  exact eventually_lt_of_isBracketGenerating htri hcomm hself hU hVU
    (isBracketGenerating_of_isStepTwoAt (fun i => (hVU i).differentiableOn two_ne_zero)
      fun y hy => (hUs y hy).2.1) (fun i y hy => (hUs y hy).2.2 i) hx hε

/-- **The Hölder estimate with exponent one half.** Let the values at `a` of finitely many fields of
class `C²` and of their first brackets span the space, and let `D` be Lipschitz along the integral
curves of the fields. Then `D x y ≤ C √‖y - x‖` for all `x`, `y` near `a`. -/
theorem exists_forall_le_sqrt (htri : ∀ x y z, D x z ≤ D x y + D y z)
    (hcomm : ∀ x y, D x y = D y x) (hself : ∀ x, D x x = 0) (hV : ∀ i, ContDiffAt ℝ 2 (V i) a)
    (h2 : IsStepTwoAt V a) (hD : ∀ i, IsLipschitzAlong D (V i) a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ q in 𝓝 (a, a), D q.1 q.2 ≤ .ofReal (C * √‖q.2 - q.1‖) := by
  have := FiniteDimensional.completeSpace ℝ E
  have hs (i : ι) : HasStrictFDerivAt (V i) (fderiv ℝ (V i) a) a :=
    (hV i).hasStrictFDerivAt_fderiv two_ne_zero
  choose φ hφ using fun i => exists_isFlowNear ((hV i).of_le one_le_two)
  have hw (k : ι ⊕ ι × ι) : IsHalfMove D a (bracketFamily V k a) := by
    rcases k with i | ⟨i, j⟩
    · exact isHalfMove_of_flow (hD i) (hφ i) (hs i)
    · exact isHalfMove_lieBracket htri (hD i) (hD j) (hφ i) (hφ j) (hs i) (hs j)
  obtain ⟨C, hC, h⟩ := exists_step htri hself hw h2
  exact ⟨2 * C, by positivity, eventually_le_sqrt_of_step htri hcomm hself hC h
    (eventually_continuous htri hcomm hself hV h2 hD)⟩

omit [Finite ι] [FiniteDimensional ℝ E] in
/-- **Moves along the fields.** For small `u` one reaches from `a` a point
`a + Σ uᵢ Vᵢ(a) + O(‖u‖²)` at the cost `O(‖u‖)`. -/
theorem exists_linear_move [CompleteSpace E] [Fintype ι] (htri : ∀ x y z, D x z ≤ D x y + D y z)
    (hself : ∀ x, D x x = 0) (hV : ∀ i, ContDiffAt ℝ 1 (V i) a)
    (hD : ∀ i, IsLipschitzAlong D (V i) a) :
    ∃ y : (ι → ℝ) → E, (fun u => y u - a - ∑ i, u i • V i a) =O[𝓝 0] (fun u => ‖u‖ ^ 2) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ u in 𝓝 0, D a (y u) ≤ .ofReal (C * ‖u‖) := by
  classical
  have hu0 : Tendsto (fun u : ι → ℝ => ‖u‖) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_norm (E := ι → ℝ)).tendsto 0
  have hui (i : ι) : (fun u : ι → ℝ => u i) =O[𝓝 0] fun u => ‖u‖ :=
    .of_bound 1 (.of_forall fun u => by simpa using norm_le_pi_norm u i)
  have hsq : (fun u : ι → ℝ => ‖u‖ ^ 2) =O[𝓝 0] fun u => ‖u‖ := by
    simpa [Function.comp_def] using
      ((isLittleO_pow_pow (𝕜 := ℝ) one_lt_two).comp_tendsto hu0).isBigO
  have key (S : Finset ι) : ∃ y : (ι → ℝ) → E,
      (fun u => y u - a - ∑ i ∈ S, u i • V i a) =O[𝓝 0] (fun u => ‖u‖ ^ 2) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ u in 𝓝 0, D a (y u) ≤ .ofReal (C * ‖u‖) := by
    induction S using Finset.induction_on with
    | empty =>
      exact ⟨fun _ => a, by simpa using isBigO_zero _ _, 0, le_rfl,
        .of_forall fun q => by simp [hself]⟩
    | insert i S hi ih =>
      obtain ⟨y, h1, C, hC, h2⟩ := ih
      have hs : HasStrictFDerivAt (V i) (fderiv ℝ (V i) a) a :=
        (hV i).hasStrictFDerivAt_fderiv one_ne_zero
      obtain ⟨φ, hφ⟩ := exists_isFlowNear (hV i)
      obtain ⟨C', hC', h3⟩ := (hD i).eventually_flow_le hφ
      have h4 : (fun u : ι → ℝ => ∑ i ∈ S, u i • V i a) =O[𝓝 0] fun u => ‖u‖ := by
        refine IsBigO.fun_sum fun j _ => .of_bound ‖V j a‖ (.of_forall fun u => ?_)
        rw [norm_smul, norm_norm, mul_comm]
        gcongr
        exact norm_le_pi_norm u j
      have h5 : (fun u => y u - a) =O[𝓝 0] fun u => ‖u‖ := by
        simpa using (h1.trans hsq).add h4
      have hya : Tendsto y (𝓝 0) (𝓝 a) := by
        simpa using (h5.trans_tendsto hu0).add_const a
      have ht : Tendsto (fun u : ι → ℝ => (u i, y u)) (𝓝 0) (𝓝 (0, a)) :=
        ((hui i).trans_tendsto hu0).prodMk_nhds hya
      have h6 : (fun u => φ (u i) (y u) - y u - u i • V i (y u)) =O[𝓝 0] fun u => ‖u‖ ^ 2 :=
        ((hφ.isBigO_sub_sub hs).comp_tendsto ht).trans ((hui i).pow 2)
      have h7 : (fun u => u i • (V i (y u) - V i a)) =O[𝓝 0] fun u => ‖u‖ ^ 2 := by
        have h8 : (fun u => V i (y u) - V i a) =O[𝓝 0] fun u => ‖u‖ :=
          (hs.isBigO_sub.comp_tendsto (hya.prodMk_nhds tendsto_const_nhds)).trans h5
        simpa [pow_two] using (hui i).smul h8
      refine ⟨fun u => φ (u i) (y u), ((h6.add h7).add h1).congr_left fun u => ?_, C + C',
        by positivity, ?_⟩
      · rw [Finset.sum_insert hi]
        module
      · filter_upwards [h2, ht.eventually h3] with u k1 k2
        rw [add_mul, ENNReal.ofReal_add (by positivity) (by positivity)]
        refine (htri _ (y u) _).trans (add_le_add k1 (k2.trans (ENNReal.ofReal_le_ofReal ?_)))
        exact mul_le_mul_of_nonneg_left (by simpa using norm_le_pi_norm u i) hC'
  exact key Finset.univ

/-- **The upper estimate of the ball-box theorem.** Let the values at `a` of finitely many fields
`V i` of class `C²` and of their first brackets span the space, and let `D` be Lipschitz along the
integral curves of the fields. Let `H` be the span of the vectors `V i a`. Then
`D a x ≤ C max(‖x - a‖, √dist(x - a, H))` for `x` near `a`. -/
theorem exists_forall_le_max (htri : ∀ x y z, D x z ≤ D x y + D y z)
    (hcomm : ∀ x y, D x y = D y x) (hself : ∀ x, D x x = 0) (hV : ∀ i, ContDiffAt ℝ 2 (V i) a)
    (h2 : IsStepTwoAt V a) (hD : ∀ i, IsLipschitzAlong D (V i) a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ x in 𝓝 a, D a x ≤ .ofReal (C * max ‖x - a‖
      √(Metric.infDist (x - a) (Submodule.span ℝ (range fun i => V i a)))) := by
  have := Fintype.ofFinite ι
  have := FiniteDimensional.completeSpace ℝ E
  have := FiniteDimensional.proper ℝ E
  set H := Submodule.span ℝ (range fun i => V i a) with hH
  obtain ⟨C₁, hC₁, h1⟩ := exists_forall_le_sqrt htri hcomm hself hV h2 hD
  obtain ⟨y, hy, C₂, hC₂, hcost⟩ :=
    exists_linear_move htri hself (fun i => (hV i).of_le one_le_two) hD
  obtain ⟨C₃, hC₃, hy'⟩ := hy.exists_nonneg
  -- Coefficients that depend linearly on the vectors of `H`.
  let T : (ι → ℝ) →ₗ[ℝ] E := Fintype.linearCombination ℝ fun i => V i a
  have hrange : LinearMap.range T = H := Fintype.range_linearCombination _ _
  obtain ⟨R, hR⟩ := T.rangeRestrict.exists_rightInverse_of_surjective T.range_rangeRestrict
  let R' : LinearMap.range T →L[ℝ] (ι → ℝ) := LinearMap.toContinuousLinearMap R
  have hcoef (u : E) (hu : u ∈ H) : ∃ c : ι → ℝ, ∑ i, c i • V i a = u ∧ ‖c‖ ≤ ‖R'‖ * ‖u‖ := by
    have hu' : u ∈ LinearMap.range T := hrange ▸ hu
    refine ⟨R' ⟨u, hu'⟩, ?_, R'.le_opNorm ⟨u, hu'⟩⟩
    have h3 := DFunLike.congr_fun hR ⟨u, hu'⟩
    exact congrArg Subtype.val h3
  set K := ‖R'‖
  have hK : 0 ≤ K := norm_nonneg R'
  -- The nearest point of `H`.
  have hnear (u : E) : ∃ h ∈ H, ‖u - h‖ = Metric.infDist u H ∧ ‖h‖ ≤ 2 * ‖u‖ := by
    obtain ⟨h, hh, h3⟩ := (Submodule.isClosed_of_finiteDimensional H).exists_infDist_eq_dist
      ⟨0, H.zero_mem⟩ u
    rw [dist_eq_norm] at h3
    refine ⟨h, hh, h3.symm, ?_⟩
    have h4 : Metric.infDist u H ≤ ‖u‖ := by
      simpa using Metric.infDist_le_dist_of_mem (x := u) H.zero_mem
    have h5 := norm_sub_norm_le h u
    rw [norm_sub_rev] at h5
    linarith
  choose h hhH hhd hhn using hnear
  choose c hc hcn using fun u => hcoef (h u) (hhH u)
  have hcn' (u : E) : ‖c u‖ ≤ 2 * K * ‖u‖ := by
    refine (hcn u).trans ?_
    nlinarith [hhn u]
  have hx0 : Tendsto (fun x : E => ‖x - a‖) (𝓝 a) (𝓝 0) := by
    simpa using ((continuous_id.sub (continuous_const (y := a))).norm).tendsto a
  have hc0 : Tendsto (fun x => c (x - a)) (𝓝 a) (𝓝 0) := by
    refine squeeze_zero_norm (fun x => hcn' _) ?_
    simpa using hx0.const_mul (2 * K)
  have hya : Tendsto y (𝓝 0) (𝓝 a) := by
    have h3 : Tendsto (fun u : ι → ℝ => ‖u‖ ^ 2) (𝓝 0) (𝓝 0) := by
      simpa using! ((continuous_norm (E := ι → ℝ)).pow 2).tendsto 0
    have h4 : Tendsto (fun u : ι → ℝ => a + ∑ i, u i • V i a) (𝓝 0) (𝓝 a) := by
      have h5 : Continuous fun u : ι → ℝ => a + ∑ i, u i • V i a := by fun_prop
      simpa using h5.tendsto 0
    have h6 := (hy.trans_tendsto h3).add h4
    rw [zero_add] at h6
    exact h6.congr fun u => by abel
  set K' := C₃ * (2 * K) ^ 2
  have hK' : 0 ≤ K' := by positivity
  refine ⟨C₂ * (2 * K) + C₁ * √(1 + K'), by positivity, ?_⟩
  filter_upwards [hc0.eventually hcost, hc0.eventually hy'.bound,
    ((hya.comp hc0).prodMk_nhds tendsto_id).eventually h1] with x k1 k2 k3
  set d := Metric.infDist (x - a) H
  have hd : 0 ≤ d := Metric.infDist_nonneg
  set M := max ‖x - a‖ √d
  have hM : 0 ≤ M := (norm_nonneg _).trans (le_max_left _ _)
  have hM1 : ‖x - a‖ ≤ M := le_max_left _ _
  have hM2 : d ≤ M ^ 2 := by
    rw [← Real.sq_sqrt hd]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_right _ _) 2
  have hcM : ‖c (x - a)‖ ≤ 2 * K * M := (hcn' _).trans (by gcongr)
  rw [hc, norm_pow, norm_norm] at k2
  have h3 : ‖x - y (c (x - a))‖ ≤ (1 + K') * M ^ 2 := by
    calc ‖x - y (c (x - a))‖ = ‖(x - a - h (x - a)) - (y (c (x - a)) - a - h (x - a))‖ := by
          congr 1; abel
      _ ≤ d + C₃ * ‖c (x - a)‖ ^ 2 := (norm_sub_le _ _).trans (add_le_add (hhd _).le k2)
      _ ≤ M ^ 2 + C₃ * (2 * K * M) ^ 2 := by gcongr
      _ = (1 + K') * M ^ 2 := by ring
  rw [add_mul, ENNReal.ofReal_add (by positivity) (by positivity)]
  refine (htri _ (y (c (x - a))) _).trans (add_le_add (k1.trans (ENNReal.ofReal_le_ofReal ?_))
    (k3.trans (ENNReal.ofReal_le_ofReal ?_)))
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hcM hC₂
  · rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ((Real.sqrt_le_sqrt h3).trans_eq ?_) hC₁
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hM]

end StepTwo

end TopComb.BallBox

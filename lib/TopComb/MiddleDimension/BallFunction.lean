module

public import TopComb.MiddleDimension.CollarPush
public import TopComb.TransformationGroups.SemifreeDisks.StripHomotopy
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

@[expose] public section

/-!
# A function between a ball and the collar

Let `X` be a manifold with a smooth open collar. There is a smooth function `ψ` on `X` such that
`{ψ ≤ 1}` is the unit ball of a chart, where `ψ` is the square of the norm, and such that the points
with `ψ ≥ 9` are the points `(t, y)` of the collar with `t ≤ ε/8`, where `ε` is the length of the
collar. The levels `{ψ = 1}` and `{ψ = 9}` are regular.

* `TopComb.MiddleDimension.exists_ball_chart`: the chart;
* `TopComb.MiddleDimension.IsBallFunction`: the properties of `ψ`;
* `TopComb.MiddleDimension.exists_isBallFunction`: the existence of `ψ`.
-/

noncomputable section

open Set Function Topology Manifold Module Metric
open DifferentialGeometry.Topology.Morse

open scoped ContDiff Manifold

namespace TopComb.MiddleDimension

/-- A smooth function on `[0, ∞)` with the value `q` for `q ≤ 2` and the value `3` for `q ≥ 4`,
minus `3`. -/
def ballProfile (q : ℝ) : ℝ := (q - 3) * (1 - Real.smoothTransition (q / 2 - 1))

/-- A smooth function with the value `8 - 16 t` for `t ≤ 1/4` and the value `0` for `t ≥ 1/2`. -/
def collarProfile (t : ℝ) : ℝ := (1 - Real.smoothTransition (4 * t - 1)) * (8 - 16 * t)

theorem contDiff_ballProfile : ContDiff ℝ ∞ ballProfile :=
  (contDiff_id.sub contDiff_const).mul (contDiff_const.sub
    (Real.smoothTransition.contDiff.comp ((contDiff_id.div_const 2).sub contDiff_const)))

theorem contDiff_collarProfile : ContDiff ℝ ∞ collarProfile :=
  (contDiff_const.sub (Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const))).mul
      (contDiff_const.sub (contDiff_const.mul contDiff_id))

theorem ballProfile_of_le {q : ℝ} (h : q ≤ 2) : ballProfile q = q - 3 := by
  rw [ballProfile, Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero, mul_one]

theorem ballProfile_of_ge {q : ℝ} (h : 4 ≤ q) : ballProfile q = 0 := by
  rw [ballProfile, Real.smoothTransition.one_of_one_le (by linarith), sub_self, mul_zero]

theorem ballProfile_mem {q : ℝ} (h : 2 ≤ q) : -1 ≤ ballProfile q ∧ ballProfile q ≤ 1 := by
  rcases le_or_gt 4 q with h4 | h4
  · rw [ballProfile_of_ge h4]
    norm_num
  · have h1 := Real.smoothTransition.nonneg (q / 2 - 1)
    have h2 := Real.smoothTransition.le_one (q / 2 - 1)
    unfold ballProfile
    constructor <;> nlinarith

theorem collarProfile_of_le {t : ℝ} (h : t ≤ 1 / 4) : collarProfile t = 8 - 16 * t := by
  rw [collarProfile, Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero, one_mul]

theorem collarProfile_of_ge {t : ℝ} (h : 1 / 2 ≤ t) : collarProfile t = 0 := by
  rw [collarProfile, Real.smoothTransition.one_of_one_le (by linarith), sub_self, zero_mul]

theorem collarProfile_mem {t : ℝ} (h : 1 / 4 ≤ t) :
    0 ≤ collarProfile t ∧ collarProfile t ≤ 4 := by
  rcases le_or_gt (1 / 2) t with h4 | h4
  · rw [collarProfile_of_ge h4]
    norm_num
  · have h1 := Real.smoothTransition.nonneg (4 * t - 1)
    have h2 := Real.smoothTransition.le_one (4 * t - 1)
    unfold collarProfile
    constructor <;> nlinarith

theorem collarProfile_nonneg (t : ℝ) : 0 ≤ collarProfile t := by
  rcases le_total t (1 / 4) with h | h
  · rw [collarProfile_of_le h]
    linarith
  · exact (collarProfile_mem h).1

theorem collarProfile_le_iff (t : ℝ) : collarProfile t ≤ 6 ↔ 1 / 8 ≤ t := by
  rcases le_total t (1 / 4) with h | h
  · rw [collarProfile_of_le h]
    constructor <;> intro h <;> linarith
  · have := (collarProfile_mem h).2
    constructor <;> intro h <;> linarith

theorem collarProfile_eq_iff (t : ℝ) : collarProfile t = 6 ↔ t = 1 / 8 := by
  rcases le_total t (1 / 4) with h | h
  · rw [collarProfile_of_le h]
    constructor <;> intro h <;> linarith
  · have := (collarProfile_mem h).2
    constructor <;> intro h <;> linarith

variable {E X S : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace S]

/-- **Ball charts**: a neighbourhood of a point contains the ball of radius `3` of a chart. -/
theorem exists_ball_chart [IsManifold 𝓘(ℝ, E) ∞ X] {U : Set X} (hU : IsOpen U) {x : X}
    (hx : x ∈ U) :
    ∃ χ : OpenPartialHomeomorph X E, χ.source ⊆ U ∧ ball 0 3 ⊆ χ.target ∧
      ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ χ χ.source ∧
      ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ χ.symm χ.target := by
  let e := (chartAt E x).restrOpen U hU
  have hxe : x ∈ e.source := ⟨mem_chart_source E x, hx⟩
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 e.open_target _ (e.map_source hxe)
  have hε3 : ε / 3 ≠ 0 := by positivity
  let a : E ≃ₜ E := (Homeomorph.smulOfNeZero (ε / 3) hε3).trans (Homeomorph.addRight (e x))
  have ha (v : E) : a v = (ε / 3) • v + e x := rfl
  have ha' (v : E) : a.symm v = (ε / 3)⁻¹ • (v - e x) := by
    rw [Homeomorph.symm_apply_eq, ha, smul_inv_smul₀ hε3, sub_add_cancel]
  have has : ContDiff ℝ ∞ a := (contDiff_const.smul contDiff_id).add contDiff_const
  have has' : ContDiff ℝ ∞ a.symm := by
    rw [show ⇑a.symm = fun v ↦ (ε / 3)⁻¹ • (v - e x) from funext ha']
    exact contDiff_const.smul (contDiff_id.sub contDiff_const)
  refine ⟨e.transHomeomorph a.symm, fun y hy ↦ hy.2, fun v hv ↦ ?_, ?_, ?_⟩
  · refine hb ?_
    change a v ∈ _
    rw [mem_ball, dist_eq_norm, ha, add_sub_cancel_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by positivity)]
    have := mem_ball_zero_iff.1 hv
    nlinarith
  · exact has'.contMDiff.comp_contMDiffOn (contMDiffOn_chart.mono fun y hy ↦ hy.1)
  · refine (contMDiffOn_chart_symm (x := x)).comp has.contMDiff.contMDiffOn fun v hv ↦ ?_
    have h : (chartAt E x) (e.symm (a v)) ∈ (chartAt E x).target :=
      (chartAt E x).map_source (e.map_target hv).1
    rwa [show (chartAt E x) (e.symm (a v)) = a v from e.right_inv hv] at h

/-- **Functions between a ball and the collar**: `ψ` is the square of the norm in the ball of radius
`6/5` of the chart `χ`, the set `{ψ ≤ 1}` is the unit ball of the chart, and
`{ψ ≤ 9} = {f ≥ ε/8}` for the distance `f` of the collar, with `{ψ = 9} = {f = ε/8}`. -/
structure IsBallFunction (c : OpenCollar X S) (χ : OpenPartialHomeomorph X E) (ψ : X → ℝ) :
    Prop where
  contMDiff : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ ψ
  ball_subset : ball 0 (6 / 5) ⊆ χ.target
  apply_eq : ∀ x ∈ χ.source, ‖χ x‖ < 6 / 5 → ψ x = ‖χ x‖ ^ 2
  sublevel : ∀ x, ψ x ≤ 1 → x ∈ χ.source ∧ ‖χ x‖ ≤ 1
  le_iff : ∀ x, ψ x ≤ 9 ↔ c.size / 8 ≤ c.dist x
  eq_iff : ∀ x, ψ x = 9 ↔ c.dist x = c.size / 8
  apply_collar : ∀ x, c.dist x < c.size / 4 → ψ x = 11 - 16 * (c.dist x / c.size)

theorem exists_isBallFunction [T2Space X] (c : OpenCollar X S)
    (hd : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ c.dist c.collarSet) [FiniteDimensional ℝ E]
    {χ : OpenPartialHomeomorph X E} (hχ : ball 0 3 ⊆ χ.target)
    (hχU : ∀ x ∈ χ.source, c.size / 2 < c.dist x)
    (hχs : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ χ χ.source) : ∃ ψ, IsBallFunction c χ ψ := by
  classical
  have hs := c.size_pos
  let α : X → ℝ := fun x ↦ if x ∈ χ.source then ballProfile (‖χ x‖ ^ 2) else 0
  let κ : X → ℝ := fun x ↦ collarProfile (c.dist x / c.size)
  have hα₁ {x} (h : x ∈ χ.source) : α x = ballProfile (‖χ x‖ ^ 2) := ite_eq_left h
  have hα₀ {x} (h : x ∉ χ.source) : α x = 0 := ite_eq_right h
  have hκ₀ {x} (h : c.size / 2 ≤ c.dist x) : κ x = 0 :=
    collarProfile_of_ge ((le_div_iff₀ hs).2 (by linarith))
  let K : Set X := χ.symm '' closedBall 0 2
  have hKt : closedBall (0 : E) 2 ⊆ χ.target :=
    (closedBall_subset_ball (by norm_num)).trans hχ
  have hK : IsCompact K :=
    (isCompact_closedBall _ _).image_of_continuousOn (χ.symm.continuousOn.mono hKt)
  have hαK {x} (h : x ∉ K) : α x = 0 := by
    by_cases hx : x ∈ χ.source
    · rw [hα₁ hx]
      refine ballProfile_of_ge ?_
      by_contra h4
      refine h ⟨χ x, mem_closedBall_zero_iff.2 ?_, χ.left_inv hx⟩
      nlinarith [norm_nonneg (χ x)]
    · exact hα₀ hx
  have hαs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ α := fun x ↦ by
    by_cases hx : x ∈ χ.source
    · have h1 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun x ↦ ballProfile (‖χ x‖ ^ 2)) x :=
        (contDiff_ballProfile.comp (contDiff_norm_sq ℝ)).contMDiff.contMDiffAt.comp x
          (hχs.contMDiffAt (χ.open_source.mem_nhds hx))
      exact h1.congr_of_eventuallyEq
        (Filter.eventually_of_mem (χ.open_source.mem_nhds hx) fun y hy ↦ hα₁ hy)
    · have h1 : x ∉ K := by
        rintro ⟨v, hv, rfl⟩
        exact hx (χ.map_target (hKt hv))
      exact (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hK.isClosed.isOpen_compl.mem_nhds h1) fun y hy ↦ hαK hy)
  have hκs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ κ := fun x ↦ by
    rcases lt_or_ge (c.dist x) c.size with hx | hx
    · exact (contDiff_collarProfile.comp (contDiff_id.div_const c.size)).contMDiff.contMDiffAt.comp
        x (hd.contMDiffAt ((isOpen_lt c.continuous_dist continuous_const).mem_nhds hx))
    · exact (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
        (Filter.eventually_of_mem ((isOpen_lt continuous_const c.continuous_dist).mem_nhds
          (show c.size / 2 < c.dist x by linarith)) fun y hy ↦ hκ₀ (le_of_lt hy))
  have hκ' (x) : κ x ≤ 6 ↔ c.size / 8 ≤ c.dist x := by
    rw [collarProfile_le_iff, le_div_iff₀ hs]
    constructor <;> intro h <;> linarith
  have hκ'' (x) : κ x = 6 ↔ c.dist x = c.size / 8 := by
    rw [collarProfile_eq_iff, div_eq_iff hs.ne']
    constructor <;> intro h <;> linarith
  -- The values on the domain of the chart.
  have hsrc {x} (hx : x ∈ χ.source) : 3 + α x + κ x = 3 + ballProfile (‖χ x‖ ^ 2) := by
    rw [hκ₀ (hχU x hx).le, hα₁ hx, add_zero]
  have hsrc₂ {x} (hx : x ∈ χ.source) (h : 2 < ‖χ x‖ ^ 2) :
      2 ≤ 3 + α x + κ x ∧ 3 + α x + κ x ≤ 4 := by
    have := ballProfile_mem h.le
    rw [hsrc hx]
    constructor <;> linarith
  have hsrc₁ {x} (hx : x ∈ χ.source) (h : ‖χ x‖ ^ 2 ≤ 2) : 3 + α x + κ x = ‖χ x‖ ^ 2 := by
    rw [hsrc hx, ballProfile_of_le h]
    ring
  have hout {x} (hx : x ∉ χ.source) : 3 + α x + κ x = 3 + κ x := by rw [hα₀ hx, add_zero]
  have hin {x} (hx : x ∈ χ.source) : 3 + α x + κ x ≤ 4 := by
    rcases le_or_gt (‖χ x‖ ^ 2) 2 with h | h
    · rw [hsrc₁ hx h]
      linarith
    · exact (hsrc₂ hx h).2
  refine ⟨fun x ↦ 3 + α x + κ x, (contMDiff_const.add hαs).add hκs,
    (ball_subset_ball (by norm_num)).trans hχ, fun x hx h ↦ ?_, fun x h ↦ ?_, fun x ↦ ?_,
    fun x ↦ ?_, fun x h ↦ ?_⟩
  · exact hsrc₁ hx (by nlinarith [norm_nonneg (χ x)])
  · have hx : x ∈ χ.source := by
      by_contra hx
      have h1 : 3 + α x + κ x ≤ 1 := h
      rw [hout hx] at h1
      linarith [collarProfile_nonneg (c.dist x / c.size)]
    refine ⟨hx, ?_⟩
    rcases le_or_gt (‖χ x‖ ^ 2) 2 with h2 | h2
    · have h1 : 3 + α x + κ x ≤ 1 := h
      rw [hsrc₁ hx h2] at h1
      exact (sq_le_one_iff₀ (norm_nonneg _)).1 h1
    · have := (hsrc₂ hx h2).1
      linarith
  · by_cases hx : x ∈ χ.source
    · have := hin hx
      have := hχU x hx
      constructor <;> intro _ <;> linarith
    · rw [hout hx, ← hκ' x]
      constructor <;> intro _ <;> linarith
  · by_cases hx : x ∈ χ.source
    · have := hin hx
      have := hχU x hx
      constructor <;> intro _ <;> linarith
    · rw [hout hx, ← hκ'' x]
      constructor <;> intro _ <;> linarith
  · have hx : x ∉ χ.source := fun hx ↦ by
      have := hχU x hx
      linarith
    change 3 + α x + κ x = _
    rw [hout hx]
    change 3 + collarProfile (c.dist x / c.size) = _
    rw [collarProfile_of_le ((div_le_iff₀ hs).2 (by linarith))]
    ring

end TopComb.MiddleDimension

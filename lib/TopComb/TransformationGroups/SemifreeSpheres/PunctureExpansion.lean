module

public import TopComb.TransformationGroups.SemifreeDisks.OrthogonalChart
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The complement of a point and the complement of a closed ball

Let `χ` be an orthogonal chart at a fixed point `p` of a smooth circle action, whose image contains
the ball of radius `4`. An equivariant diffeomorphism carries the complement of `p` onto the
complement of the closed unit ball of `χ` (`exists_puncture_expansion`). In the chart it is a radial
map that is the identity outside the ball of radius `3`.
-/

@[expose] public section

noncomputable section

open Set Filter Function Manifold Topology Metric
open scoped ContDiff Manifold

namespace TopComb.SemifreeSpheres

open SemifreeDisks

/-! ### The radial map -/

/-- An increasing function that equals `1 + s / 2` for `s ≤ 2` and `s` for `s ≥ 3`. -/
def radialFun (s : ℝ) : ℝ := s + Real.smoothTransition (3 - s) * (1 - s / 2)

theorem radialFun_of_le {s : ℝ} (hs : s ≤ 2) : radialFun s = 1 + s / 2 := by
  rw [radialFun, Real.smoothTransition.one_of_one_le (by linarith)]
  ring

theorem radialFun_of_ge {s : ℝ} (hs : 3 ≤ s) : radialFun s = s := by
  rw [radialFun, Real.smoothTransition.zero_of_nonpos (by linarith)]
  ring

theorem contDiff_radialFun : ContDiff ℝ ∞ radialFun :=
  contDiff_id.add ((Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)).mul
    (contDiff_const.sub (contDiff_id.div_const 2)))

theorem deriv_radialFun_pos (s : ℝ) : 0 < deriv radialFun s := by
  have h1 : DifferentiableAt ℝ Real.smoothTransition (3 - s) :=
    (Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) _
  have h2 : HasDerivAt radialFun (1 + (deriv Real.smoothTransition (3 - s) * (-1) * (1 - s / 2) +
      Real.smoothTransition (3 - s) * (-(1 / 2)))) s :=
    (hasDerivAt_id s).add ((h1.hasDerivAt.comp s ((hasDerivAt_id s).const_sub 3)).mul
      (((hasDerivAt_id s).div_const 2).const_sub 1))
  have h3 : deriv Real.smoothTransition (3 - s) * (1 - s / 2) ≤ 0 := by
    rcases lt_or_ge s 2 with hs | hs
    · have h4 : Real.smoothTransition =ᶠ[𝓝 (3 - s)] fun _ ↦ 1 := by
        filter_upwards [lt_mem_nhds (show 1 < 3 - s by linarith)] with t ht
        exact Real.smoothTransition.one_of_one_le ht.le
      rw [h4.deriv_eq, deriv_const, zero_mul]
    · exact mul_nonpos_of_nonneg_of_nonpos Real.smoothTransition.monotone.deriv_nonneg
        (by linarith)
  rw [h2.deriv]
  nlinarith [Real.smoothTransition.le_one (3 - s)]

/-- The radial function as a homeomorphism of the real line. -/
def radialHomeo : ℝ ≃ₜ ℝ :=
  (StrictMono.orderIsoOfSurjective radialFun (strictMono_of_deriv_pos deriv_radialFun_pos)
    (contDiff_radialFun.continuous.surjective
      (tendsto_id.congr' (by
        filter_upwards [eventually_ge_atTop 3] with s hs
        exact (radialFun_of_ge hs).symm))
      ((tendsto_atBot_add_const_left atBot (1 : ℝ)
        (tendsto_id.atBot_div_const two_pos)).congr' (by
          filter_upwards [eventually_le_atBot 2] with s hs
          exact (radialFun_of_le hs).symm)))).toHomeomorph

theorem radialHomeo_apply (s : ℝ) : radialHomeo s = radialFun s := rfl

theorem contDiff_radialHomeo_symm : ContDiff ℝ ∞ radialHomeo.symm :=
  radialHomeo.contDiff_symm_deriv (fun s ↦ (deriv_radialFun_pos s).ne')
    (fun s ↦ (contDiff_radialFun.differentiable (by simp) s).hasDerivAt) contDiff_radialFun

theorem strictMono_radialHomeo : StrictMono radialHomeo :=
  strictMono_of_deriv_pos deriv_radialFun_pos

theorem one_lt_radialHomeo {s : ℝ} : 1 < radialHomeo s ↔ 0 < s := by
  have h : radialHomeo 0 = 1 := (radialFun_of_le (by norm_num)).trans (by norm_num)
  rw [← h, strictMono_radialHomeo.lt_iff_lt]

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The radial map with the function `f`. -/
def radialMap (f : ℝ → ℝ) (v : V) : V := (f ‖v‖ / ‖v‖) • v

theorem contDiffAt_radialMap {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {v : V} (hv : v ≠ 0) :
    ContDiffAt ℝ ∞ (radialMap f) v := by
  have h := contDiffAt_norm (n := ∞) ℝ hv
  exact ((hf.contDiffAt.comp v h).div h (norm_ne_zero_iff.2 hv)).smul contDiffAt_id

theorem norm_radialMap {f : ℝ → ℝ} {v : V} (hv : v ≠ 0) (hf : 0 ≤ f ‖v‖) :
    ‖radialMap f v‖ = f ‖v‖ := by
  rw [radialMap, norm_smul, norm_div, norm_norm, Real.norm_of_nonneg hf,
    div_mul_cancel₀ _ (norm_ne_zero_iff.2 hv)]

theorem radialMap_radialMap {f f' : ℝ → ℝ} {v : V} (hv : v ≠ 0) (hf : 0 < f ‖v‖)
    (h : f' (f ‖v‖) = ‖v‖) : radialMap f' (radialMap f v) = v := by
  have h1 := norm_ne_zero_iff.2 hv
  rw [radialMap, norm_radialMap hv hf.le, h, radialMap, smul_smul]
  field_simp
  exact one_smul _ _

theorem radialMap_of_eq {f : ℝ → ℝ} {v : V} (hv : v ≠ 0) (h : f ‖v‖ = ‖v‖) :
    radialMap f v = v := by
  rw [radialMap, h, div_self (norm_ne_zero_iff.2 hv), one_smul]

/-! ### The map on the manifold -/

variable [DistribMulAction Circle V] [SMulCommClass Circle ℝ V] [FiniteDimensional ℝ V]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {N : Type} [TopologicalSpace N] [ChartedSpace H N] [T2Space N] [MulAction Circle N]

/-- A radial map in a chart, extended by the identity. -/
def chartRadialMap (χ : OpenPartialHomeomorph N V) (f : ℝ → ℝ) (x : N) : N := by
  classical exact if x ∈ χ.source then χ.symm (radialMap f (χ x)) else x

variable {χ : OpenPartialHomeomorph N V} {f : ℝ → ℝ}

omit [DistribMulAction Circle V] [SMulCommClass Circle ℝ V] [FiniteDimensional ℝ V] [T2Space N]
  [ChartedSpace H N] [MulAction Circle N] in
theorem chartRadialMap_of_mem {x : N} (hx : x ∈ χ.source) :
    chartRadialMap χ f x = χ.symm (radialMap f (χ x)) := ite_eq_left hx

omit [DistribMulAction Circle V] [SMulCommClass Circle ℝ V] [FiniteDimensional ℝ V] [T2Space N]
  [ChartedSpace H N] [MulAction Circle N] in
theorem chartRadialMap_of_notMem {x : N} (hx : x ∉ χ.source) : chartRadialMap χ f x = x :=
  ite_eq_right hx

/-- The properties of the extended radial map for a function that is the identity from `3` on. -/
theorem chartRadialMap_spec {p : N} (hχ : IsOrthogonalChart J χ p)
    (hiso : ∀ (g : Circle) (v : V), ‖g • v‖ = ‖v‖) (ht : ball 0 4 ⊆ χ.target)
    (hf : ContDiff ℝ ∞ f) (hf3 : ∀ s, 3 ≤ s → f s = s) (hf3' : ∀ s, s ≤ 3 → f s ≤ 3) {a : ℝ}
    (ha : 0 ≤ a) (hfa : ∀ s, a < s → 0 < f s) :
    (∀ x ∈ χ.source, a < ‖χ x‖ → chartRadialMap χ f x ∈ χ.source ∧
      χ (chartRadialMap χ f x) = radialMap f (χ x)) ∧
    (∀ (g : Circle) x, (x ∈ χ.source → a < ‖χ x‖) →
      chartRadialMap χ f (g • x) = g • chartRadialMap χ f x) ∧
    ContMDiffOn J J ∞ (chartRadialMap χ f) {x | x ∈ χ.source → a < ‖χ x‖} := by
  have hne {v : V} (hv : a < ‖v‖) : v ≠ 0 := norm_pos_iff.1 (ha.trans_lt hv)
  have hmem {x : N} (hx : x ∈ χ.source) (h1 : a < ‖χ x‖) : radialMap f (χ x) ∈ χ.target := by
    rcases le_total 3 ‖χ x‖ with h3 | h3
    · rw [radialMap_of_eq (hne h1) (hf3 _ h3)]
      exact χ.map_source hx
    · refine ht (mem_ball_zero_iff.2 ?_)
      rw [norm_radialMap (hne h1) (hfa _ h1).le]
      exact (hf3' _ h3).trans_lt (by norm_num)
  have h3 : IsCompact (χ.symm '' closedBall 0 3) :=
    (isCompact_closedBall (0 : V) 3).image_of_continuousOn (χ.continuousOn_symm.mono
      ((closedBall_subset_ball (by norm_num)).trans ht))
  have hout {x : N} (hx : x ∉ χ.symm '' closedBall 0 3) : chartRadialMap χ f x = x := by
    by_cases h1 : x ∈ χ.source
    · have h2 : 3 < ‖χ x‖ := by
        by_contra! h2
        exact hx ⟨χ x, mem_closedBall_zero_iff.2 h2, χ.left_inv h1⟩
      rw [chartRadialMap_of_mem h1, radialMap_of_eq (norm_pos_iff.1 (by linarith)) (hf3 _ h2.le),
        χ.left_inv h1]
    · exact chartRadialMap_of_notMem h1
  refine ⟨fun x hx h1 ↦ ?_, fun g x hx ↦ ?_, fun x hx ↦ ContMDiffAt.contMDiffWithinAt ?_⟩
  · rw [chartRadialMap_of_mem hx]
    exact ⟨χ.map_target (hmem hx h1), χ.right_inv (hmem hx h1)⟩
  · by_cases h1 : x ∈ χ.source
    · rw [chartRadialMap_of_mem h1, chartRadialMap_of_mem (hχ.smul_mem g x h1), hχ.map_smul g x h1,
        (hχ.smul_symm g (hmem h1 (hx h1))).2, radialMap, radialMap, hiso, smul_comm g]
    · rw [chartRadialMap_of_notMem h1, chartRadialMap_of_notMem fun h2 ↦ h1 ?_]
      simpa using hχ.smul_mem g⁻¹ _ h2
  · by_cases h1 : x ∈ χ.source
    · have h2 := χ.open_source.mem_nhds h1
      refine ContMDiffAt.congr_of_eventuallyEq ?_ (eventually_of_mem h2 fun y hy ↦
        chartRadialMap_of_mem hy)
      exact (hχ.smooth_symm.contMDiffAt (χ.open_target.mem_nhds (hmem h1 (hx h1)))).comp x
        ((contDiffAt_radialMap hf (hne (hx h1))).contMDiffAt.comp x (hχ.smooth.contMDiffAt h2))
    · refine contMDiffAt_id.congr_of_eventuallyEq (eventually_of_mem
        (h3.isClosed.isOpen_compl.mem_nhds ?_) fun y hy ↦ hout hy)
      rintro ⟨v, hv, rfl⟩
      exact h1 (χ.map_target (ht (closedBall_subset_ball (by norm_num) hv)))

/-- **The complement of a fixed point expands onto the complement of a ball.** The maps `D` and `D'`
are equivariant diffeomorphisms, inverse to each other, between the complement of the centre `p` of
the orthogonal chart `χ` and the complement of the closed unit ball in this chart. -/
theorem exists_puncture_expansion {p : N} (hχ : IsOrthogonalChart J χ p)
    (hiso : ∀ (g : Circle) (v : V), ‖g • v‖ = ‖v‖) (ht : ball 0 4 ⊆ χ.target) {O : Set N}
    (hO : O = {x | x ∈ χ.source → 1 < ‖χ x‖}) :
    ∃ D D' : N → N, ContMDiffOn J J ∞ D {p}ᶜ ∧ ContMDiffOn J J ∞ D' O ∧ MapsTo D {p}ᶜ O ∧
      MapsTo D' O {p}ᶜ ∧ (∀ x ≠ p, D' (D x) = x) ∧ (∀ x ∈ O, D (D' x) = x) ∧
      ∀ (g : Circle), ∀ x ≠ p, D (g • x) = g • D x := by
  have hs3 {s : ℝ} (hs : 3 ≤ s) : radialHomeo.symm s = s :=
    radialHomeo.symm_apply_eq.2 (radialFun_of_ge hs).symm
  have h33 : radialHomeo 3 = 3 := radialFun_of_ge le_rfl
  have hle {s : ℝ} (hs : s ≤ 3) : radialHomeo s ≤ 3 :=
    (strictMono_radialHomeo.monotone hs).trans h33.le
  have hle' {s : ℝ} (hs : s ≤ 3) : radialHomeo.symm s ≤ 3 := by
    rwa [← strictMono_radialHomeo.le_iff_le, radialHomeo.apply_symm_apply, h33]
  have hpos {s : ℝ} (hs : 1 < s) : 0 < radialHomeo.symm s := by
    rwa [← one_lt_radialHomeo, radialHomeo.apply_symm_apply]
  have hp : ({p}ᶜ : Set N) = {x | x ∈ χ.source → 0 < ‖χ x‖} := by
    ext x
    refine ⟨fun hx h1 ↦ norm_pos_iff.2 fun h2 ↦ hx ?_, ?_⟩
    · exact χ.injOn h1 hχ.mem_source (h2.trans hχ.map_eq.symm)
    · rintro hx rfl
      simpa [hχ.map_eq] using hx hχ.mem_source
  obtain ⟨h1, h2, h3⟩ := chartRadialMap_spec hχ hiso ht (f := radialHomeo) contDiff_radialFun
    (fun s ↦ radialFun_of_ge) (fun s ↦ hle) le_rfl fun s hs ↦
      one_pos.trans (one_lt_radialHomeo.2 hs)
  obtain ⟨h1', -, h3'⟩ := chartRadialMap_spec hχ hiso ht (f := radialHomeo.symm)
    contDiff_radialHomeo_symm (fun s ↦ hs3) (fun s ↦ hle') zero_le_one fun s ↦ hpos
  have hmem {x : N} (h : chartRadialMap χ radialHomeo x ∈ χ.source) : x ∈ χ.source := by
    by_contra h4
    rw [chartRadialMap_of_notMem h4] at h
    exact h4 h
  have hmem' {x : N} (h : chartRadialMap χ radialHomeo.symm x ∈ χ.source) : x ∈ χ.source := by
    by_contra h4
    rw [chartRadialMap_of_notMem h4] at h
    exact h4 h
  rw [hp, hO]
  refine ⟨chartRadialMap χ radialHomeo, chartRadialMap χ radialHomeo.symm, h3, h3',
    fun x hx h4 ↦ ?_, fun x hx h4 ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_, fun g x hx ↦ h2 g x ?_⟩
  · have h5 := hx (hmem h4)
    rw [(h1 x (hmem h4) h5).2, norm_radialMap (norm_pos_iff.1 h5)
      (one_pos.trans (one_lt_radialHomeo.2 h5)).le]
    exact one_lt_radialHomeo.2 h5
  · have h5 := hx (hmem' h4)
    rw [(h1' x (hmem' h4) h5).2, norm_radialMap (norm_pos_iff.1 (one_pos.trans h5)) (hpos h5).le]
    exact hpos h5
  · replace hx : x ∈ ({p}ᶜ : Set N) := hx
    rw [hp] at hx
    by_cases h4 : x ∈ χ.source
    · obtain ⟨h5, h6⟩ := h1 x h4 (hx h4)
      rw [chartRadialMap_of_mem h5, h6, radialMap_radialMap (norm_pos_iff.1 (hx h4))
        (one_pos.trans (one_lt_radialHomeo.2 (hx h4))) (radialHomeo.symm_apply_apply _),
        χ.left_inv h4]
    · rw [chartRadialMap_of_notMem (x := x) h4, chartRadialMap_of_notMem h4]
  · by_cases h4 : x ∈ χ.source
    · obtain ⟨h5, h6⟩ := h1' x h4 (hx h4)
      rw [chartRadialMap_of_mem h5, h6, radialMap_radialMap
        (norm_pos_iff.1 (one_pos.trans (hx h4))) (hpos (hx h4)) (radialHomeo.apply_symm_apply _),
        χ.left_inv h4]
    · rw [chartRadialMap_of_notMem (x := x) h4, chartRadialMap_of_notMem h4]
  · replace hx : x ∈ ({p}ᶜ : Set N) := hx
    rwa [hp] at hx

end TopComb.SemifreeSpheres

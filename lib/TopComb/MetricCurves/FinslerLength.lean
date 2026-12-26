module

public import TopComb.CarnotCaratheodory.FinslerOn
public import TopComb.LengthStructures.Recovery
import TopComb.MetricCurves.Geodesics
import TauCeti.Topology.EMetricSpace.BoundedVariation
import Mathlib.Tactic.Module
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Finsler lengths: topology and lower semi-continuity

Let `Ω` be an open subset of a finite-dimensional normed space `E` and let `G(x, v)` be continuous
on `Ω × E`, with `G(x, k v) = |k| G(x, v)`, and positive for `v ≠ 0`. The length of a piecewise
continuously differentiable path `γ` in `Ω` is the integral of `G(γ(t), γ'(t))`; this is `finslerOn`
with `F(x, v) = G(x, v)` as a number in `[0, ∞]`.

## Main results

* `IsFinsler.exists_pathEDist_le`, `IsFinsler.exists_le_pathEDist`: near a point `x₀` the
  distance of `x` and `y` is at most `C G(x₀, y - x)` for each `C > 1`, and at least
  `G(x₀, y - x) / C` if `G(x₀, ·)` is subadditive.
* `IsFinsler.homeomorph`: the distance induces the topology of `Ω`. Here `G(x, ·)` need not be a
  norm.
* `IsFinsler.isLowerSemicontinuous_iff`: the length is lower semi-continuous if and only if
  `G(x, v + w) ≤ G(x, v) + G(x, w)`.
* `exists_stairs`: for a function `F(v)` the segment from `0` to `v + w` is the uniform limit of
  broken lines of length `F(v) + F(w)`.

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, AMS, 2001, Section 2.4.2.
-/

@[expose] public section

open Set Filter MeasureTheory TopComb.LengthStructures TopComb.CarnotCaratheodory
open scoped Topology ENNReal NNReal

namespace TopComb.MetricCurves

universe u

/-! ### Preliminaries -/

/-- Paths `f` and `g` with `d(f s, f t) ≤ C d(g s, g t)`: the lengths satisfy the same inequality.
-/
theorem eVariationOn_le_mul_of_edist_le {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
    {f : ℝ → X} {g : ℝ → Y} {I : Set ℝ} {C : ℝ≥0∞}
    (h : ∀ s ∈ I, ∀ t ∈ I, edist (f s) (f t) ≤ C * edist (g s) (g t)) :
    eVariationOn f I ≤ C * eVariationOn g I := by
  refine iSup_le ?_
  rintro ⟨n, u, hu, hI⟩
  refine (Finset.sum_le_sum fun i _ => h _ (hI _) _ (hI _)).trans ?_
  rw [← Finset.mul_sum]
  gcongr
  exact eVariationOn.sum_le hu hI

/-- If `a ≤ C b` for all real numbers `C > 1`, then `a ≤ b`. -/
theorem ENNReal_le_of_forall_one_lt {a b : ℝ≥0∞}
    (h : ∀ C : ℝ, 1 < C → a ≤ ENNReal.ofReal C * b) : a ≤ b := by
  rcases eq_or_ne b ∞ with rfl | hb
  · exact le_top
  have h1 : Tendsto (fun C : ℝ => ENNReal.ofReal C * b) (𝓝[>] 1) (𝓝 (ENNReal.ofReal 1 * b)) :=
    ENNReal.Tendsto.mul_const
      ((ENNReal.continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds) (.inr hb)
  rw [ENNReal.ofReal_one, one_mul] at h1
  refine ge_of_tendsto h1 ?_
  filter_upwards [self_mem_nhdsWithin] with C hC using h C hC

section Renorm

/-- The vector space `E` with another norm. -/
private def Renormed (E : Type*) (_N : E → ℝ) : Type _ := E

private instance (E : Type*) [AddCommGroup E] (N : E → ℝ) :
    AddCommGroup (Renormed E N) := inferInstanceAs (AddCommGroup E)

private instance (E : Type*) [AddCommGroup E] [Module ℝ E] (N : E → ℝ) :
    Module ℝ (Renormed E N) := inferInstanceAs (Module ℝ E)

private instance (E : Type*) (N : E → ℝ) :
    Norm (Renormed E N) := ⟨N⟩

/-- Each norm `N` on a finite-dimensional space `E` is the norm of a normed space that is
isomorphic to `E`. -/
theorem exists_continuousLinearEquiv_norm_eq {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {N : E → ℝ} (hhom : ∀ (k : ℝ) v, N (k • v) = |k| * N v)
    (hpos : ∀ v, v ≠ 0 → 0 < N v) (hadd : ∀ v w, N (v + w) ≤ N v + N w) :
    ∃ (E' : Type u) (_ : NormedAddCommGroup E') (_ : NormedSpace ℝ E') (e : E ≃L[ℝ] E'),
      ∀ v, ‖e v‖ = N v := by
  have h0 : N 0 = 0 := by simpa using hhom 0 0
  have core : NormedSpace.Core ℝ (Renormed E N) :=
    { norm_nonneg := fun v => by
        rcases eq_or_ne v 0 with rfl | hv
        · exact h0.ge
        · exact (hpos v hv).le
      norm_smul := fun k v => hhom k v
      norm_triangle := fun v w => hadd v w
      norm_eq_zero_iff := fun v => ⟨fun h => by_contra fun hv => (hpos v hv).ne' h, fun h => by
        rw [h]; exact h0⟩ }
  let i1 : NormedAddCommGroup (Renormed E N) := NormedAddCommGroup.ofCore core
  let i2 : NormedSpace ℝ (Renormed E N) := NormedSpace.ofCore core
  let e : E ≃ₗ[ℝ] Renormed E N := LinearEquiv.refl ℝ E
  exact ⟨Renormed E N, i1, i2, e.toContinuousLinearEquiv, fun v => rfl⟩

end Renorm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A continuous linear map preserves the piecewise continuously differentiable paths. -/
theorem _root_.TopComb.LengthStructures.IsPiecewiseC1.clm_comp {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] {γ : ℝ → E} {a b : ℝ} (h : IsPiecewiseC1 γ a b) (e : E →L[ℝ] E') :
    IsPiecewiseC1 (fun t => e (γ t)) a b := by
  induction h with
  | of hab h => exact .of hab (e.contDiff.comp_contDiffOn h)
  | trans _ _ h h' => exact .trans h h'

/-- **The length for a norm `N`** of a piecewise continuously differentiable path is the integral of
`N (γ')`. -/
theorem eVariationOn_comp_eq_lintegral {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {N : E → ℝ} (e : E ≃L[ℝ] E') (he : ∀ v, ‖e v‖ = N v) {γ : ℝ → E} {a b : ℝ}
    (h : IsPiecewiseC1 γ a b) :
    eVariationOn (fun t => e (γ t)) (Icc a b) =
      ∫⁻ t in Ioc a b, ENNReal.ofReal (N (deriv γ t)) := by
  refine (h.clm_comp (e : E →L[ℝ] E')).eVariationOn_eq.trans (lintegral_congr fun t => ?_)
  have h1 : deriv (fun t => e (γ t)) t = e (deriv γ t) := by
    have h2 := e.comp_fderiv (f := γ) (x := t)
    rw [← fderiv_apply_one_eq_deriv, ← fderiv_apply_one_eq_deriv]
    exact DFunLike.congr_fun h2 1
  change ‖deriv (fun t => e (γ t)) t‖ₑ = _
  rw [h1, ← ofReal_norm, he]

/-! ### Finsler functions -/

/-- The function `G(x, v)` is a **Finsler function** on `Ω`: it is continuous for `x ∈ Ω`, `v ∈ E`,
with `G(x, k v) = |k| G(x, v)`, and `G(x, v) > 0` for `v ≠ 0`. It is not assumed that `G(x, ·)` is
subadditive. -/
structure IsFinsler (G : E → E → ℝ) (Ω : Set E) : Prop where
  continuousOn : ContinuousOn (fun p : E × E => G p.1 p.2) (Ω ×ˢ univ)
  smul : ∀ x (k : ℝ) v, G x (k • v) = |k| * G x v
  pos : ∀ x ∈ Ω, ∀ v, v ≠ 0 → 0 < G x v

namespace IsFinsler

variable {G : E → E → ℝ} {Ω : Set E}

theorem apply_zero (h : IsFinsler G Ω) (x : E) : G x 0 = 0 := by simpa using h.smul x 0 0

theorem nonneg (h : IsFinsler G Ω) {x : E} (hx : x ∈ Ω) (v : E) : 0 ≤ G x v := by
  rcases eq_or_ne v 0 with rfl | hv
  · exact (h.apply_zero x).ge
  · exact (h.pos x hx v hv).le

theorem ofReal_smul (h : IsFinsler G Ω) (x : E) (k : ℝ) (v : E) :
    ENNReal.ofReal (G x (k • v)) = ‖k‖ₑ * ENNReal.ofReal (G x v) := by
  rw [h.smul, ENNReal.ofReal_mul (abs_nonneg k), Real.eNorm_eq_ofReal_abs]

theorem apply_sub_comm (h : IsFinsler G Ω) (z x y : E) : G z (x - y) = G z (y - x) := by
  have := h.smul z (-1) (y - x)
  simpa using this

/-- The Finsler length structure on `Ω`: the length of a piecewise continuously differentiable path
`γ` in `Ω` is the integral of `G(γ(t), γ'(t))`. -/
noncomputable def lengthStructure (h : IsFinsler G Ω) : LengthStructure Ω :=
  finslerOn (fun x v => ENNReal.ofReal (G x v)) h.ofReal_smul Ω

theorem lengthStructure_adm_iff (h : IsFinsler G Ω) {γ : ℝ → Ω} {a b : ℝ} :
    h.lengthStructure.Adm γ a b ↔ IsPiecewiseC1 (fun t => (γ t : E)) a b := finslerOn_adm_iff

theorem lengthStructure_len (h : IsFinsler G Ω) {γ : ℝ → Ω} {a b : ℝ} :
    h.lengthStructure.len γ a b =
      ∫⁻ t in Ioc a b, ENNReal.ofReal (G (γ t) (deriv (fun t => (γ t : E)) t)) := rfl

variable [FiniteDimensional ℝ E]

/-- The functions `G(z, ·)` for `z` near `x₀` are comparable with constants near `1`. -/
theorem eventually_le_mul (h : IsFinsler G Ω) (hΩ : IsOpen Ω) {x₀ : E} (hx : x₀ ∈ Ω) {C : ℝ}
    (hC : 1 < C) : ∀ᶠ z in 𝓝 x₀, ∀ v, G z v ≤ C * G x₀ v ∧ G x₀ v ≤ C * G z v := by
  have := FiniteDimensional.proper ℝ E
  have hcont (v : E) : ContinuousAt (fun p : E × E => G p.1 p.2) (x₀, v) :=
    h.continuousOn.continuousAt ((hΩ.prod isOpen_univ).mem_nhds ⟨hx, mem_univ v⟩)
  have hcont' (v : E) : ContinuousAt (fun p : E × E => G x₀ p.2) (x₀, v) :=
    ContinuousAt.comp (f := fun p : E × E => (x₀, p.2)) (x := (x₀, v)) (hcont v) (by fun_prop)
  have key : ∀ᶠ z in 𝓝 x₀, ∀ v ∈ Metric.sphere (0 : E) 1,
      G z v < C * G x₀ v ∧ G x₀ v < C * G z v := by
    refine (isCompact_sphere (0 : E) 1).eventually_forall_of_forall_eventually fun v hv => ?_
    have hv0 : v ≠ 0 := by
      rintro rfl
      simp at hv
    have h1 : G x₀ v < C * G x₀ v := by nlinarith [h.pos x₀ hx v hv0]
    exact ((hcont v).eventually_lt (continuousAt_const.mul (hcont' v)) h1).and
      ((hcont' v).eventually_lt (continuousAt_const.mul (hcont v)) h1)
  filter_upwards [key] with z hz v
  rcases eq_or_ne v 0 with rfl | hv
  · simp [h.apply_zero]
  have h1 := hz (‖v‖⁻¹ • v) (by simp [norm_smul, hv])
  have hp : 0 < ‖v‖⁻¹ := inv_pos.2 (norm_pos_iff.2 hv)
  rw [h.smul, h.smul, abs_of_pos hp] at h1
  constructor
  · exact le_of_mul_le_mul_left (by linarith [h1.1]) hp
  · exact le_of_mul_le_mul_left (by linarith [h1.2]) hp

theorem exists_mul_enorm_le (h : IsFinsler G Ω) (hΩ : IsOpen Ω) :
    ∀ x ∈ Ω, ∃ c > 0, ∀ᶠ y in 𝓝 x, ∀ v, c * ‖v‖ₑ ≤ ENNReal.ofReal (G y v) := by
  have := FiniteDimensional.proper ℝ E
  intro x hx
  have hc : ContinuousOn (fun v => G x v) (Metric.sphere 0 1) :=
    h.continuousOn.comp (f := fun v => (x, v)) (by fun_prop) fun v _ => ⟨hx, mem_univ v⟩
  obtain ⟨c, hc0, hc⟩ : ∃ c : ℝ, 0 < c ∧ ∀ v ∈ Metric.sphere (0 : E) 1, c ≤ G x v :=
    (isCompact_sphere (0 : E) 1).exists_forall_le' hc fun v hv => h.pos x hx v (by
      rintro rfl
      simp at hv)
  refine ⟨ENNReal.ofReal (c / 2), ENNReal.ofReal_pos.2 (by positivity), ?_⟩
  filter_upwards [h.eventually_le_mul hΩ hx one_lt_two] with y hy v
  rw [← ofReal_norm, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rcases eq_or_ne v 0 with rfl | hv
  · simp [h.apply_zero]
  have h1 := hc (‖v‖⁻¹ • v) (by simp [norm_smul, hv])
  have hp : 0 < ‖v‖ := norm_pos_iff.2 hv
  rw [h.smul, abs_of_pos (inv_pos.2 hp), inv_mul_eq_div, le_div_iff₀ hp] at h1
  linarith [(hy v).2]

theorem isCompatible (h : IsFinsler G Ω) (hΩ : IsOpen Ω) : h.lengthStructure.IsCompatible :=
  isCompatible_finslerOn (h.exists_mul_enorm_le hΩ)

/-- **Upper bound of the distance**: `d(x, y) ≤ C G(x₀, y - x)` for `x`, `y` near `x₀`. -/
theorem exists_pathEDist_le (h : IsFinsler G Ω) (hΩ : IsOpen Ω) {x₀ : E} (hx : x₀ ∈ Ω) {C : ℝ}
    (hC : 1 < C) : ∃ r > 0, Metric.ball x₀ r ⊆ Ω ∧ ∀ x y : Ω, (x : E) ∈ Metric.ball x₀ r →
      (y : E) ∈ Metric.ball x₀ r →
        h.lengthStructure.pathEDist x y ≤ ENNReal.ofReal (C * G x₀ (y - x)) := by
  obtain ⟨r, hr, hball⟩ :=
    Metric.mem_nhds_iff.1 (inter_mem (hΩ.mem_nhds hx) (h.eventually_le_mul hΩ hx hC))
  refine ⟨r, hr, fun z hz => (hball hz).1, fun x y hxr hyr => ?_⟩
  have hmem (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : (x : E) + t • ((y : E) - x) ∈ Metric.ball x₀ r :=
    (convex_ball x₀ r).add_smul_sub_mem hxr hyr ht
  have hd (t : ℝ) : HasDerivAt (fun t : ℝ => (x : E) + t • ((y : E) - x)) ((y : E) - x) t := by
    simpa using ((hasDerivAt_id t).smul_const ((y : E) - x)).const_add (x : E)
  have h1 : IsPiecewiseC1 (fun t : ℝ => (x : E) + t • ((y : E) - x)) 0 1 :=
    .of zero_le_one (by fun_prop)
  refine (pathEDist_finslerOn_le h1 (fun t ht => (hball (hmem t ht)).1) (by simp)
    (by simp)).trans ?_
  calc ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal
        (G ((x : E) + t • ((y : E) - x)) (deriv (fun t : ℝ => (x : E) + t • ((y : E) - x)) t))
      ≤ ∫⁻ _ in Ioc (0 : ℝ) 1, ENNReal.ofReal (C * G x₀ (y - x)) := by
        refine setLIntegral_mono measurable_const fun t ht => ENNReal.ofReal_le_ofReal ?_
        rw [(hd t).deriv]
        exact ((hball (hmem t (Ioc_subset_Icc_self ht))).2 _).1
    _ = ENNReal.ofReal (C * G x₀ (y - x)) := by simp

/-- **The distance is continuous for the topology of `Ω`.** -/
theorem continuous_toSpace (h : IsFinsler G Ω) (hΩ : IsOpen Ω) :
    Continuous h.lengthStructure.toSpace := by
  refine LengthStructure.continuous_toSpace_iff.2 fun p ε hε => ?_
  obtain ⟨r, hr, -, hle⟩ := h.exists_pathEDist_le hΩ p.2 one_lt_two
  have hc : Continuous fun y : Ω => ENNReal.ofReal (2 * G p (y - p)) := by
    refine ENNReal.continuous_ofReal.comp (continuous_const.mul ?_)
    exact h.continuousOn.comp_continuous (f := fun y : Ω => ((p : E), (y : E) - p)) (by fun_prop)
      fun y => ⟨p.2, mem_univ _⟩
  have h0 : ∀ᶠ y : Ω in 𝓝 p, ENNReal.ofReal (2 * G p (y - p)) < ε :=
    hc.continuousAt.eventually_lt continuousAt_const (by simpa [h.apply_zero] using hε)
  have hb : ∀ᶠ y : Ω in 𝓝 p, (y : E) ∈ Metric.ball (p : E) r :=
    continuous_subtype_val.continuousAt.eventually (Metric.ball_mem_nhds _ hr)
  filter_upwards [h0, hb] with y hy hy'
  exact (hle p y (Metric.mem_ball_self hr) hy').trans_lt hy

/-- **The topology of a Finsler distance** (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric
Geometry*, 2001, Exercise 2.4.6): the identity is a homeomorphism from the open set `Ω` with the
topology of the normed space to `Ω` with the distance of the length structure. -/
noncomputable def homeomorph (h : IsFinsler G Ω) (hΩ : IsOpen Ω) : Ω ≃ₜ h.lengthStructure.Space :=
  LengthStructure.homeomorph (h.isCompatible hΩ) (h.continuous_toSpace hΩ)

@[simp]
theorem homeomorph_apply (h : IsFinsler G Ω) (hΩ : IsOpen Ω) (x : Ω) :
    h.homeomorph hΩ x = h.lengthStructure.toSpace x := rfl

/-- **Lower bound of the distance** if `G(x₀, ·)` is subadditive: `G(x₀, y - x) ≤ C d(x, y)` for
`x`, `y` near `x₀`. -/
theorem exists_le_pathEDist (h : IsFinsler G Ω) (hΩ : IsOpen Ω) {x₀ : E} (hx : x₀ ∈ Ω)
    (hadd : ∀ v w, G x₀ (v + w) ≤ G x₀ v + G x₀ w) {C : ℝ} (hC : 1 < C) :
    ∃ r > 0, ∀ x y : Ω, (x : E) ∈ Metric.ball x₀ r → (y : E) ∈ Metric.ball x₀ r →
      ENNReal.ofReal (G x₀ (y - x)) ≤ ENNReal.ofReal C * h.lengthStructure.pathEDist x y := by
  have hC0 : 0 < C := zero_lt_one.trans hC
  obtain ⟨E', i1, i2, e, he⟩ :=
    exists_continuousLinearEquiv_norm_eq (N := G x₀) (h.smul x₀) (h.pos x₀ hx) hadd
  obtain ⟨R, hR, hball⟩ :=
    Metric.mem_nhds_iff.1 (inter_mem (hΩ.mem_nhds hx) (h.eventually_le_mul hΩ hx hC))
  -- A path that leaves the ball with radius `R` has length at least `ε` if it starts at `x₀`.
  obtain ⟨ε, hε, hεR⟩ := (h.isCompatible hΩ).exists_pathEDist_lt (x := ⟨x₀, hx⟩)
    (U := {y : Ω | (y : E) ∈ Metric.ball x₀ R})
    (continuous_subtype_val.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ hR))
  have hε2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  have h1 : ∀ᶠ x : Ω in 𝓝 ⟨x₀, hx⟩, h.lengthStructure.pathEDist ⟨x₀, hx⟩ x < ε / 2 :=
    LengthStructure.continuous_toSpace_iff.1 (h.continuous_toSpace hΩ) _ _ hε2
  have hGc : Continuous fun v => G x₀ v :=
    h.continuousOn.comp_continuous (f := fun v => (x₀, v)) (by fun_prop) fun v => ⟨hx, mem_univ v⟩
  have h2 : ∀ᶠ p : E × E in 𝓝 (x₀, x₀), ENNReal.ofReal (G x₀ (p.2 - p.1)) < ε / 2 := by
    have : Continuous fun p : E × E => ENNReal.ofReal (G x₀ (p.2 - p.1)) :=
      ENNReal.continuous_ofReal.comp (hGc.comp (by fun_prop))
    exact this.continuousAt.eventually_lt continuousAt_const (by simpa [h.apply_zero] using hε.ne')
  obtain ⟨V, hV, hV1⟩ := mem_nhds_subtype Ω ⟨x₀, hx⟩ _ |>.1 h1
  obtain ⟨r1, hr1, hV2⟩ := Metric.mem_nhds_iff.1 hV
  obtain ⟨r2, hr2, hV3⟩ := Metric.mem_nhds_iff.1 h2
  refine ⟨min r1 (min r2 R), lt_min hr1 (lt_min hr2 hR), fun x y hxr hyr => ?_⟩
  have hx1 := hV1 (hV2 (Metric.ball_subset_ball (min_le_left _ _) hxr))
  have hxy : ENNReal.ofReal (G x₀ (y - x)) < ε / 2 := by
    refine hV3 (a := ((x : E), (y : E))) ?_
    rw [Metric.mem_ball, Prod.dist_eq]
    have hle : min r1 (min r2 R) ≤ r2 := (min_le_right _ _).trans (min_le_left _ _)
    exact max_lt ((Metric.mem_ball.1 hxr).trans_le hle) ((Metric.mem_ball.1 hyr).trans_le hle)
  have hC1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal C := ENNReal.one_le_ofReal.2 hC.le
  refine le_of_forall_gt fun c hc => ?_
  obtain ⟨c', hc', hcc'⟩ :
      ∃ c', h.lengthStructure.pathEDist x y < c' ∧ ENNReal.ofReal C * c' ≤ c := by
    refine ⟨c / ENNReal.ofReal C, ?_, ENNReal.mul_div_le⟩
    rw [ENNReal.lt_div_iff_mul_lt (.inl (ENNReal.ofReal_pos.2 hC0).ne')
      (.inl ENNReal.ofReal_ne_top),
      mul_comm]
    exact hc
  obtain ⟨σ, a, b, hσ, rfl, rfl, hlen⟩ := LengthStructure.pathEDist_lt_iff.1 hc'
  refine lt_of_lt_of_le ?_ hcc'
  have hσ' := h.lengthStructure_adm_iff.1 hσ
  have hab := hσ'.le
  by_cases hin : ∀ t ∈ Icc a b, (σ t : E) ∈ Metric.ball x₀ R
  · -- The path stays near `x₀`.
    calc ENNReal.ofReal (G x₀ (σ b - σ a)) = edist (e (σ a)) (e (σ b)) := by
          rw [edist_comm, edist_dist, dist_eq_norm, ← map_sub, he]
      _ ≤ eVariationOn (fun t => e (σ t : E)) (Icc a b) :=
          eVariationOn.edist_le (fun t => e (σ t : E)) (left_mem_Icc.2 hab) (right_mem_Icc.2 hab)
      _ = ∫⁻ t in Ioc a b, ENNReal.ofReal (G x₀ (deriv (fun t => (σ t : E)) t)) :=
          eVariationOn_comp_eq_lintegral e he hσ'
      _ ≤ ∫⁻ t in Ioc a b, ENNReal.ofReal C *
            ENNReal.ofReal (G (σ t) (deriv (fun t => (σ t : E)) t)) := by
          refine setLIntegral_mono' measurableSet_Ioc fun t ht => ?_
          rw [← ENNReal.ofReal_mul hC0.le]
          exact ENNReal.ofReal_le_ofReal ((hball (hin t (Ioc_subset_Icc_self ht))).2 _).2
      _ = ENNReal.ofReal C * h.lengthStructure.len σ a b := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, h.lengthStructure_len]
      _ < ENNReal.ofReal C * c' :=
          ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.2 hC0).ne' ENNReal.ofReal_ne_top hlen
  · -- The path leaves the ball with radius `R`.
    push Not at hin
    obtain ⟨t, ht, htR⟩ := hin
    have h3 : ε ≤ h.lengthStructure.pathEDist ⟨x₀, hx⟩ (σ t) := by
      by_contra hcon
      exact htR (hεR _ (not_le.1 hcon))
    have h4 : h.lengthStructure.pathEDist (σ a) (σ t) ≤ h.lengthStructure.len σ a b :=
      (LengthStructure.pathEDist_le_len (h.lengthStructure.adm_mono hσ le_rfl ht.1 ht.2)).trans
        (LengthStructure.len_mono hσ le_rfl ht.1 ht.2)
    have h5 : ε / 2 ≤ h.lengthStructure.len σ a b := by
      by_contra hcon
      have h6 := h.lengthStructure.pathEDist_triangle ⟨x₀, hx⟩ (σ a) (σ t)
      refine absurd (h3.trans (h6.trans (add_le_add le_rfl h4))) (not_le.2 ?_)
      calc _ < ε / 2 + ε / 2 := ENNReal.add_lt_add hx1 (not_le.1 hcon)
        _ = ε := ENNReal.add_halves ε
    calc ENNReal.ofReal (G x₀ (σ b - σ a)) < ε / 2 := hxy
      _ < c' := h5.trans_lt hlen
      _ ≤ ENNReal.ofReal C * c' := le_mul_of_one_le_left' hC1

/-! ### Lower semi-continuity -/

/-- **The length is the length of the distance** if the functions `G(x, ·)` are subadditive. -/
theorem len_eq_eVariationOn_toSpace (h : IsFinsler G Ω) (hΩ : IsOpen Ω)
    (hadd : ∀ x ∈ Ω, ∀ v w, G x (v + w) ≤ G x v + G x w) {γ : ℝ → Ω} {a b : ℝ}
    (hγ : h.lengthStructure.Adm γ a b) :
    h.lengthStructure.len γ a b = eVariationOn (h.lengthStructure.toSpace ∘ γ) (Icc a b) := by
  refine le_antisymm ?_ (LengthStructure.eVariationOn_toSpace_le hγ)
  have hγ' := h.lengthStructure_adm_iff.1 hγ
  suffices key : ∀ C : ℝ, 1 < C → h.lengthStructure.len γ a b ≤
      ENNReal.ofReal C * (ENNReal.ofReal C *
        eVariationOn (h.lengthStructure.toSpace ∘ γ) (Icc a b)) by
    refine ENNReal_le_of_forall_one_lt fun C hC => ?_
    have h1 := key (√C) (Real.lt_sqrt_of_sq_lt (by simpa using hC))
    rwa [← mul_assoc, ← ENNReal.ofReal_mul (Real.sqrt_nonneg C),
      Real.mul_self_sqrt (zero_le_one.trans hC.le)] at h1
  intro C hC
  have hC0 : 0 ≤ C := zero_le_one.trans hC.le
  refine of_forall_exists_mem_nhdsWithin (P := fun u v => a ≤ u → v ≤ b →
    h.lengthStructure.len γ u v ≤ ENNReal.ofReal C * (ENNReal.ofReal C *
      eVariationOn (h.lengthStructure.toSpace ∘ γ) (Icc u v))) hγ'.le
    (fun p q r hpq hqr h1 h2 hp hr => ?_) (fun t ht => ?_) le_rfl le_rfl
  · rw [← h.lengthStructure.len_add_len
        (h.lengthStructure.adm_mono hγ hp (hpq.trans hqr) hr) hpq hqr,
      ← eVariationOn_Icc_add_Icc _ hpq hqr, mul_add, mul_add]
    exact add_le_add (h1 hp (hqr.trans hr)) (h2 (hp.trans hpq) hr)
  · have hx := (γ t).2
    obtain ⟨E', i1, i2, e, he⟩ :=
      exists_continuousLinearEquiv_norm_eq (N := G (γ t)) (h.smul _) (h.pos _ hx) (hadd _ hx)
    obtain ⟨r, hr, hle⟩ := h.exists_le_pathEDist hΩ hx (hadd _ hx) hC
    have hnear : ∀ᶠ s in 𝓝[Icc a b] t, (γ s : E) ∈ Metric.ball (γ t : E) r ∧
        ∀ v, G (γ s) v ≤ C * G (γ t) v := by
      have h1 := hγ'.continuousOn t ht
      exact (h1.eventually (Metric.ball_mem_nhds _ hr)).and
        ((h1.eventually (h.eventually_le_mul hΩ hx hC)).mono fun s hs v => (hs v).1)
    obtain ⟨δ, hδ, hδ'⟩ := Metric.mem_nhdsWithin_iff.1 hnear
    refine ⟨Metric.ball t δ ∩ Icc a b, inter_mem (mem_nhdsWithin_of_mem_nhds
      (Metric.ball_mem_nhds t hδ)) self_mem_nhdsWithin, fun u hu v hv huv _ _ => ?_⟩
    have hsub : Icc u v ⊆ Metric.ball t δ ∩ Icc a b := by
      rw [Real.ball_eq_Ioo] at hu hv ⊢
      exact (ordConnected_Ioo.inter ordConnected_Icc).out hu hv
    have huv' : IsPiecewiseC1 (fun t => (γ t : E)) u v :=
      isPathClass_isPiecewiseC1.mono hγ' hu.2.1 huv hv.2.2
    calc h.lengthStructure.len γ u v
        ≤ ∫⁻ s in Ioc u v, ENNReal.ofReal C *
            ENNReal.ofReal (G (γ t) (deriv (fun t => (γ t : E)) s)) := by
          rw [h.lengthStructure_len]
          refine setLIntegral_mono' measurableSet_Ioc fun s hs => ?_
          rw [← ENNReal.ofReal_mul hC0]
          exact ENNReal.ofReal_le_ofReal ((hδ' (hsub (Ioc_subset_Icc_self hs))).2 _)
      _ = ENNReal.ofReal C * eVariationOn (fun s => e (γ s : E)) (Icc u v) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            eVariationOn_comp_eq_lintegral e he huv']
      _ ≤ _ := by
          gcongr
          refine eVariationOn_le_mul_of_edist_le fun s hs s' hs' => ?_
          rw [edist_comm (e _), edist_dist, dist_eq_norm, ← map_sub, he]
          exact hle _ _ (hδ' (hsub hs)).1 (hδ' (hsub hs')).1

/-- **Lower semi-continuity of Finsler lengths** (D. Burago, Y. Burago, S. Ivanov, *A Course in
Metric Geometry*, 2001, Exercise 2.4.5): the length on the open set `Ω` is lower semi-continuous if
and only if `G(x, v + w) ≤ G(x, v) + G(x, w)` for all `x ∈ Ω`. -/
theorem isLowerSemicontinuous_iff (h : IsFinsler G Ω) (hΩ : IsOpen Ω) :
    h.lengthStructure.IsLowerSemicontinuous ↔
      ∀ x ∈ Ω, ∀ v w, G x (v + w) ≤ G x v + G x w := by
  constructor
  · intro hs x hx v w
    -- It suffices to prove the inequality with a factor `C ^ 2`, `C > 1`.
    suffices key : ∀ C : ℝ, 1 < C → G x (v + w) ≤ C * (C * (G x v + G x w)) by
      have h1 : Tendsto (fun C : ℝ => C * (C * (G x v + G x w))) (𝓝[>] 1)
          (𝓝 (1 * (1 * (G x v + G x w)))) :=
        (Continuous.tendsto (by fun_prop) 1).mono_left nhdsWithin_le_nhds
      rw [one_mul, one_mul] at h1
      refine ge_of_tendsto h1 ?_
      filter_upwards [self_mem_nhdsWithin] with C hC using key C hC
    intro C hC
    have hC0 : 0 < C := zero_lt_one.trans hC
    obtain ⟨r, hr, hrΩ, hle⟩ := h.exists_pathEDist_le hΩ hx hC
    have hnear : ∀ᶠ p : ℝ × ℝ in 𝓝 (0, 0), x + p.1 • v + p.2 • w ∈ Metric.ball x r ∧
        ∀ u, G x u ≤ C * G (x + p.1 • v + p.2 • w) u := by
      have h1 : Continuous fun p : ℝ × ℝ => x + p.1 • v + p.2 • w := by fun_prop
      have h2 := h1.tendsto (0, 0)
      simp only [zero_smul, add_zero] at h2
      exact (h2.eventually (Metric.ball_mem_nhds _ hr)).and
        ((h2.eventually (h.eventually_le_mul hΩ hx hC)).mono fun p hp u => (hp u).2)
    obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff_ball.1 hnear
    let τ := δ / 2
    have hτ : 0 < τ := half_pos hδ
    have hmem (s t : ℝ) (hs : s ∈ Icc 0 τ) (ht : t ∈ Icc 0 τ) :
        ((s, t) : ℝ × ℝ) ∈ Metric.ball ((0, 0) : ℝ × ℝ) δ := by
      have h3 : τ < δ := half_lt_self hδ
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero,
        abs_of_nonneg hs.1, abs_of_nonneg ht.1]
      exact ⟨hs.2.trans_lt h3, ht.2.trans_lt h3⟩
    let q : ℝ → ℝ → E := fun s t => x + s • v + t • w
    have hq (s t : ℝ) (hs : s ∈ Icc 0 τ) (ht : t ∈ Icc 0 τ) : q s t ∈ Metric.ball x r :=
      (hδ' _ (hmem s t hs ht)).1
    -- The path with the direction `v + w`.
    classical
    let γ : ℝ → Ω := fun t => if ht : q t t ∈ Ω then ⟨q t t, ht⟩ else ⟨x, hx⟩
    have hγ (t : ℝ) (ht : t ∈ Icc 0 τ) : (γ t : E) = q t t := by
      simp [γ, hrΩ (hq t t ht ht)]
    have hd (t : ℝ) : HasDerivAt (fun t => q t t) (v + w) t := by
      have h3 := ((hasDerivAt_id t).smul_const v).add ((hasDerivAt_id t).smul_const w)
      have h4 := h3.const_add x
      simp only [one_smul, id_eq] at h4
      refine h4.congr_of_eventuallyEq (.of_forall fun s => ?_)
      simp [q, add_assoc]
    have hadm : h.lengthStructure.Adm γ 0 τ := by
      refine h.lengthStructure_adm_iff.2 (.of hτ.le ?_)
      refine ContDiffOn.congr (f := fun t => q t t) ?_ hγ
      exact ContDiff.contDiffOn (by fun_prop)
    have hlen := LengthStructure.len_eq_eVariationOn_toSpace (h.isCompatible hΩ) hs hadm
    -- A lower bound of the length.
    have hlow : ENNReal.ofReal (G x (v + w)) * ENNReal.ofReal τ ≤
        ENNReal.ofReal C * h.lengthStructure.len γ 0 τ := by
      calc ENNReal.ofReal (G x (v + w)) * ENNReal.ofReal τ
          = ∫⁻ _ in Ioc 0 τ, ENNReal.ofReal (G x (v + w)) := by simp
        _ ≤ ∫⁻ t in Ioc 0 τ, ENNReal.ofReal C *
              ENNReal.ofReal (G (γ t) (deriv (fun t => (γ t : E)) t)) := by
            refine lintegral_mono_ae ((ae_restrict_iff' measurableSet_Ioc).2 ?_)
            filter_upwards [volume.ae_ne τ] with t htτ ht
            have ht' := Ioc_subset_Icc_self ht
            have h3 : (fun t => (γ t : E)) =ᶠ[𝓝 t] fun t => q t t := by
              filter_upwards [Icc_mem_nhds ht.1 (ht.2.lt_of_ne htτ)] with s hs using hγ s hs
            rw [h3.deriv_eq, (hd t).deriv, hγ t ht', ← ENNReal.ofReal_mul hC0.le]
            exact ENNReal.ofReal_le_ofReal ((hδ' _ (hmem t t ht' ht')).2 _)
        _ = ENNReal.ofReal C * h.lengthStructure.len γ 0 τ := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, h.lengthStructure_len]
    -- An upper bound of the length for the distance, by paths with the directions `v` and `w`.
    have hGv := h.nonneg hx v
    have hGw := h.nonneg hx w
    have hup : eVariationOn (h.lengthStructure.toSpace ∘ γ) (Icc 0 τ) ≤
        ENNReal.ofReal (C * (G x v + G x w)) * ENNReal.ofReal τ := by
      refine (eVariationOn_le_mul_of_edist_le (g := id) (C := ENNReal.ofReal (C * (G x v + G x w)))
        fun s hs t ht => ?_).trans ?_
      · let y : Ω := ⟨q t s, hrΩ (hq t s ht hs)⟩
        have h3 := hle (γ s) y (by rw [hγ s hs]; exact hq s s hs hs) (hq t s ht hs)
        have h4 := hle y (γ t) (hq t s ht hs) (by rw [hγ t ht]; exact hq t t ht ht)
        have e3 : ((y : E) - γ s) = (t - s) • v := by
          rw [hγ s hs]
          simp only [y, q, sub_smul]
          abel
        have e4 : ((γ t : E) - y) = (t - s) • w := by
          rw [hγ t ht]
          simp only [y, q, sub_smul]
          abel
        rw [e3, h.smul] at h3
        rw [e4, h.smul] at h4
        refine (h.lengthStructure.pathEDist_triangle (γ s) y (γ t)).trans
          ((add_le_add h3 h4).trans_eq ?_)
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), id, id, edist_comm, edist_dist,
          Real.dist_eq, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring
      · rw [eVariationOn_id_Icc, sub_zero]
    have h5 : ENNReal.ofReal (G x (v + w)) * ENNReal.ofReal τ ≤
        ENNReal.ofReal (C * (C * (G x v + G x w))) * ENNReal.ofReal τ := by
      refine hlow.trans ?_
      rw [hlen, ENNReal.ofReal_mul hC0.le, mul_assoc]
      gcongr
    rw [← ENNReal.ofReal_mul (h.nonneg hx _), ← ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at h5
    exact le_of_mul_le_mul_right h5 hτ
  · intro hadd a b γ σ hγ hσ hlim
    rw [h.len_eq_eVariationOn_toSpace hΩ hadd hγ]
    refine TauCeti.eVariationOn_le_liminf_of_eventually_le
      (.of_forall fun n => LengthStructure.eVariationOn_toSpace_le (hσ n)) fun t ht => ?_
    exact ((h.continuous_toSpace hΩ).tendsto _).comp (hlim t ht)

end IsFinsler

/-! ### Stairs -/

omit [NormedSpace ℝ E] in
private theorem sum_range_two_mul (F : ℕ → ℝ≥0∞) (p q : ℝ≥0∞) (h0 : ∀ k, F (2 * k) = p)
    (h1 : ∀ k, F (2 * k + 1) = q) (m : ℕ) : ∑ i ∈ Finset.range (2 * m), F i = m * (p + q) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      h0, h1]
    push_cast
    ring

/-- **Stairs.** Let the length of a path in the normed space `E` be the integral of `F(γ'(t))`, with
`F(k v) = |k| F(v)`. The segment `t ↦ t (v + w)`, `0 ≤ t ≤ 1`, is the uniform limit of broken lines
with the same end points and with sides parallel to `v` and `w`, all of length `F(v) + F(w)`. -/
theorem exists_stairs {F : E → ℝ≥0∞} (hF : ∀ (k : ℝ) v, F (k • v) = ‖k‖ₑ * F v) (v w : E) :
    ∃ σ : ℕ → ℝ → E, (∀ n, IsPiecewiseC1 (σ n) 0 1 ∧ σ n 0 = 0 ∧ σ n 1 = v + w ∧
      ∫⁻ t in Ioc 0 1, F (deriv (σ n) t) = F v + F w) ∧
      TendstoUniformlyOn σ (fun t => t • (v + w)) atTop (Icc 0 1) := by
  let L := LengthStructure.finsler (fun _ : E => F) fun _ => hF
  suffices key : ∀ n : ℕ, ∃ σ : ℝ → E, (IsPiecewiseC1 σ 0 1 ∧ σ 0 = 0 ∧ σ 1 = v + w ∧
      ∫⁻ t in Ioc 0 1, F (deriv σ t) = F v + F w) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ‖σ t - t • (v + w)‖ ≤ 1 / ((n : ℝ) + 1) * (‖v‖ + ‖w‖) by
    choose σ hσ hσ' using key
    refine ⟨σ, hσ, Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_⟩
    have h1 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1) * (‖v‖ + ‖w‖)) atTop
        (𝓝 (0 * (‖v‖ + ‖w‖))) := tendsto_one_div_add_atTop_nhds_zero_nat.mul_const _
    rw [zero_mul] at h1
    filter_upwards [h1.eventually_lt_const hε] with n hn t ht
    rw [dist_comm, dist_eq_norm]
    exact (hσ' n t ht).trans_lt hn
  intro n
  let m : ℝ := (n : ℝ) + 1
  have hm : 0 < m := by positivity
  let u : ℕ → ℝ := fun i => i / (2 * m)
  let dir : ℕ → E := fun i => if Even i then v else w
  let p : ℕ → E := fun i => (((i + 1) / 2 : ℕ) / m) • v + ((i / 2 : ℕ) / m) • w
  let σ : ℕ → ℝ → E := fun i t => p i + (t - u i) • ((2 : ℝ) • dir i)
  have hu (i : ℕ) : u (i + 1) - u i = 1 / (2 * m) := by
    simp only [u]
    push_cast
    field_simp
    ring
  have hu0 : u 0 = 0 := by simp [u]
  have hu1 : u (2 * (n + 1)) = 1 := by
    simp only [u, m]
    push_cast
    field_simp
  have hle (i : ℕ) : u i ≤ u (i + 1) := by
    have : 0 < 1 / (2 * m) := by positivity
    linarith [hu i]
  have hd (i : ℕ) (t : ℝ) : HasDerivAt (σ i) ((2 : ℝ) • dir i) t := by
    have h := (((hasDerivAt_id t).sub_const (u i)).smul_const ((2 : ℝ) • dir i)).const_add (p i)
    rw [one_smul] at h
    exact h
  have hadm (i : ℕ) : L.Adm (σ i) (u i) (u (i + 1)) :=
    LengthStructure.finsler_adm_iff.2 (.of (hle i) (by fun_prop))
  have hlen (i : ℕ) : L.len (σ i) (u i) (u (i + 1)) = ENNReal.ofReal (1 / m) * F (dir i) := by
    rw [LengthStructure.finsler_len]
    simp only [(hd i _).deriv]
    rw [setLIntegral_const, Real.volume_Ioc, hu, hF, Real.eNorm_eq_ofReal zero_le_two, mul_comm,
      ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    congr 2
    field_simp
  -- The coefficients of `v` and `w`.
  have hcases (i : ℕ) : (dir i = v ∧ ((((i + 1) / 2 : ℕ) : ℝ) = i / 2 ∧ ((i / 2 : ℕ) : ℝ) = i / 2) ∧
      (((i + 1 + 1) / 2 : ℕ) : ℝ) = i / 2 + 1) ∨
      (dir i = w ∧ (((i + 1) / 2 : ℕ) : ℝ) = i / 2 + 1 / 2 ∧ ((i / 2 : ℕ) : ℝ) = i / 2 - 1 / 2 ∧
        (((i + 1 + 1) / 2 : ℕ) : ℝ) = i / 2 + 1 / 2) := by
    rcases Nat.even_or_odd' i with ⟨k, rfl | rfl⟩
    · refine .inl ⟨by simp [dir], ⟨?_, ?_⟩, ?_⟩
      · rw [show (2 * k + 1) / 2 = k by omega]; push_cast; ring
      · rw [show 2 * k / 2 = k by omega]; push_cast; ring
      · rw [show (2 * k + 1 + 1) / 2 = k + 1 by omega]; push_cast; ring
    · refine .inr ⟨by simp [dir], ?_, ?_, ?_⟩
      · rw [show (2 * k + 1 + 1) / 2 = k + 1 by omega]; push_cast; ring
      · rw [show (2 * k + 1) / 2 = k by omega]; push_cast; ring
      · rw [show (2 * k + 1 + 1 + 1) / 2 = k + 1 by omega]; push_cast; ring
  have hend (i : ℕ) : σ i (u (i + 1)) = p (i + 1) := by
    simp only [σ, p, hu]
    rcases hcases i with ⟨e, ⟨e1, e2⟩, e3⟩ | ⟨e, e1, e2, e3⟩
    · rw [e, e1, e2, e3]
      match_scalars
      · field_simp
      · rfl
    · rw [e, e1, e2, e3]
      match_scalars
      all_goals field_simp
      ring
  obtain ⟨τ, h1, h2, h3, h4, h5⟩ := LengthStructure.exists_concat_range (L := L) (u := u) (p := p)
    (σ := σ) (2 * (n + 1)) (fun i _ => hadm i) (fun i _ => by simp [σ]) fun i _ => hend i
  rw [hu0, hu1] at h1 h5
  refine ⟨τ, ⟨h1, ?_, ?_, ?_⟩, fun t ht => ?_⟩
  · rw [← hu0, h2]
    simp [p]
  · rw [← hu1, h3]
    simp only [p]
    rw [show (2 * (n + 1) + 1) / 2 = n + 1 by omega, show 2 * (n + 1) / 2 = n + 1 by omega]
    push_cast
    rw [div_self hm.ne', one_smul, one_smul]
  · refine h5.trans ?_
    simp only [hlen]
    rw [← Finset.mul_sum, sum_range_two_mul (fun i => F (dir i)) (F v) (F w) (by simp [dir])
      (by simp [dir]), ← mul_assoc]
    have : ENNReal.ofReal (1 / m) * ((n + 1 : ℕ) : ℝ≥0∞) = 1 := by
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one]
      congr 1
      push_cast
      exact one_div_mul_cancel hm.ne'
    rw [this, one_mul]
  · -- The distance from the segment.
    obtain ⟨i, hi, hti⟩ : ∃ i < 2 * (n + 1), t ∈ Icc (u i) (u (i + 1)) := by
      rcases ht.2.eq_or_lt with rfl | ht1
      · refine ⟨2 * n + 1, by omega, ?_, ?_⟩
        · exact (hle _).trans_eq hu1
        · exact hu1.ge
      · have hpos : 0 < 2 * m := by positivity
        refine ⟨⌊2 * m * t⌋₊, ?_, ?_, ?_⟩
        · rw [Nat.floor_lt (mul_nonneg hpos.le ht.1)]
          push_cast
          nlinarith
        · rw [div_le_iff₀ hpos]
          linarith [Nat.floor_le (mul_nonneg hpos.le ht.1)]
        · rw [le_div_iff₀ hpos]
          push_cast
          linarith [Nat.lt_floor_add_one (2 * m * t)]
    rw [h4 i hi hti]
    have hs0 : 0 ≤ t - u i := sub_nonneg.2 hti.1
    have hs1 : t - u i ≤ 1 / (2 * m) := by linarith [hti.2, hu i]
    have hui : (i : ℝ) / 2 / m = u i := by
      simp only [u]
      field_simp
    have hhalf : (1 : ℝ) / 2 / m = 1 / (2 * m) := by field_simp
    have hone : 1 / m = 1 / (2 * m) + 1 / (2 * m) := by field_simp; ring
    obtain ⟨α, β, hα, hβ, he⟩ : ∃ α β : ℝ, |α| ≤ 1 / m ∧ |β| ≤ 1 / m ∧
        σ i t - t • (v + w) = α • v + β • w := by
      simp only [σ, p]
      rcases hcases i with ⟨e, ⟨e1, e2⟩, -⟩ | ⟨e, e1, e2, -⟩
      · refine ⟨t - u i, -(t - u i), ?_, ?_, ?_⟩
        · rw [abs_of_nonneg hs0]; linarith
        · rw [abs_neg, abs_of_nonneg hs0]; linarith
        · rw [e, e1, e2, hui]
          module
      · refine ⟨1 / (2 * m) - (t - u i), (t - u i) - 1 / (2 * m), ?_, ?_, ?_⟩
        · rw [abs_of_nonneg (by linarith)]; linarith
        · rw [abs_of_nonpos (by linarith)]; linarith
        · rw [e, e1, e2, add_div, sub_div, hui, hhalf]
          module
    rw [he, mul_add]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_eq_abs]
      gcongr
    · rw [norm_smul, Real.norm_eq_abs]
      gcongr

/-- **Lengths that are not lower semi-continuous**: if `F(v + w) > F(v) + F(w)` for some `v` and
`w`, then the length `∫ F(γ'(t)) dt` is not lower semi-continuous, even for uniform convergence. -/
theorem not_isLowerSemicontinuous_finsler {F : E → ℝ≥0∞}
    (hF : ∀ (k : ℝ) v, F (k • v) = ‖k‖ₑ * F v) {v w : E} (h : F v + F w < F (v + w)) :
    ¬ (LengthStructure.finsler (fun _ : E => F) fun _ => hF).IsLowerSemicontinuous := by
  intro hs
  obtain ⟨σ, hσ, hlim⟩ := exists_stairs hF v w
  have h1 : IsPiecewiseC1 (fun t : ℝ => t • (v + w)) 0 1 := .of zero_le_one (by fun_prop)
  have h2 := hs 0 1 _ σ h1 (fun n => (hσ n).1) fun t ht => hlim.tendsto_at ht
  have hd (t : ℝ) : deriv (fun t : ℝ => t • (v + w)) t = v + w := by
    simpa using ((hasDerivAt_id t).smul_const (v + w)).deriv
  simp only [LengthStructure.finsler_len, (hσ _).2.2.2, hd, liminf_const, setLIntegral_const,
    Real.volume_Ioc, sub_zero, ENNReal.ofReal_one, mul_one] at h2
  exact absurd h (not_lt.2 h2)

end TopComb.MetricCurves

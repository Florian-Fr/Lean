module

public import TopComb.FermiCoordinates.EquidistantFamilies
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Analysis.Calculus.Deriv.Prod
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.ContMDiff.Defs
import TauCeti.Geometry.Manifold.Riemannian.Distance
import TopComb.FermiCoordinates.LocalLength
import TopComb.RiemannianMetrics.ConstantCurvature

/-!
# The distance between the curves of an equidistant family

Let `γ_ε(t) = φ (ε, t)` be an equidistant family of curves on a surface and let `γ_0` be regular.
For small `ε` every point of `γ_ε` has the distance `|ε|` from the curve `γ_0`. This is true near
every parameter (`IsEquidistantFamily.eventually_abs_le_dist`), and it is true for the whole
curve if the curve is compact and does not intersect itself: for an arc
(`IsEquidistantFamily.eventually_infDist_eq`) and for a closed curve
(`IsEquidistantFamily.eventually_infDist_eq_of_periodic`).

The proof uses that `(ε, t)` are coordinates near `(0, t₀)` and that the function `ε` of these
coordinates has a differential of norm one, so it is Lipschitz with constant one.

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, AMS (2001), Exercise 6.4.4.
-/

public section

open Bundle Filter Manifold Set TauCeti TauCeti.Manifold
open TopComb.RiemannianMetrics
open scoped ContDiff Manifold Topology

noncomputable section

namespace TopComb.FermiCoordinates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}

namespace IsEquidistantFamily

section Diffeomorphism

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {φ : ℝ × ℝ → M} {D : Set (ℝ × ℝ)} {z : ℝ × ℝ}

/-- On a surface the parameters `(ε, t)` of an equidistant family are local coordinates near every
regular point. -/
theorem isLocalDiffeomorphAt (h : IsEquidistantFamily I φ D) (hz : z ∈ D)
    (hdim : Module.finrank ℝ E = 2) (hG : coeffG I φ z ≠ 0) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) I ∞ φ z :=
  isLocalDiffeomorphAt_of_injective_mfderiv h.contMDiffOn h.isOpen hz
    BoundarylessManifold.isInteriorPoint (by simp) (h.injective_coordVector hz hG)
    (by rw [Module.finrank_prod, Module.finrank_self, hdim])

end Diffeomorphism

variable {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {φ : ℝ × ℝ → M} {D : Set (ℝ × ℝ)} (h : IsEquidistantFamily I φ D) {t₀ : ℝ}
include h

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- Corresponding points of two curves of the family are at most `|ε - ε'|` apart. -/
theorem dist_le {e e' t : ℝ} (hD : ∀ s ∈ uIcc e e', (s, t) ∈ D) :
    dist (φ (e, t)) (φ (e', t)) ≤ |e - e'| := by
  have h1 := IsRiemannianManifold.lipschitzOnWith_of_norm_curveVelocity_le (I := I) (K := 1)
    (γ := fun s ↦ φ (s, t)) (ordConnected_uIcc (a := e) (b := e')) (fun s hs ↦
      ((h.contMDiffAt (hD s hs)).of_le (by simp)).comp s
        (contDiff_id.prodMk contDiff_const).contMDiff.contMDiffAt) (fun s hs ↦ by
          rw [curveVelocity_fst (z := (s, t)) (h.mdifferentiableAt (hD s hs)),
            h.norm_coordVector_fst (hD s hs)]
          rfl)
  have h2 := h1.dist_le_mul e left_mem_uIcc e' right_mem_uIcc
  rwa [NNReal.coe_one, one_mul, Real.dist_eq] at h2

/-- **The distance between neighbouring curves, local form**: for `ε` close to `0` and `t`, `t'`
close to `t₀` the distance of `γ_ε(t)` and `γ_0(t')` is at least `|ε|`. -/
theorem eventually_abs_le_dist (hz : ((0 : ℝ), t₀) ∈ D) (hdim : Module.finrank ℝ E = 2)
    (hG : coeffG I φ (0, t₀) ≠ 0) :
    ∀ᶠ x : ℝ × ℝ × ℝ in 𝓝 (0, t₀, t₀),
      |x.1| ≤ dist (φ (x.1, x.2.1)) (φ (0, x.2.2)) := by
  have hloc := h.isLocalDiffeomorphAt hz hdim hG
  set p := φ (0, t₀)
  -- the coordinate `ε` as a function on the surface
  set g : M → ℝ × ℝ := fun x ↦ hloc.localInverse x
  set f : M → ℝ := fun x ↦ (g x).1
  have hg0 : g p = (0, t₀) := hloc.localInverse_left_inv hloc.localInverse_mem_target
  have hgs : ContMDiffAt I 𝓘(ℝ, ℝ × ℝ) ∞ g p := hloc.contMDiffAt_localInverse
  have hfs : ContMDiffAt I 𝓘(ℝ, ℝ) 1 f p :=
    (contDiff_fst.contMDiff.contMDiffAt.comp p hgs).of_le (by simp)
  have hfφ : ∀ᶠ w in 𝓝 ((0 : ℝ), t₀), f (φ w) = w.1 :=
    hloc.localInverse_eventuallyEq_left.mono fun w hw ↦ congrArg Prod.fst hw
  have hU : ∀ᶠ w in 𝓝 ((0 : ℝ), t₀), (w ∈ D ∧ coeffG I φ w ≠ 0) ∧
      ∀ᶠ w' in 𝓝 w, f (φ w') = w'.1 :=
    ((h.eventually_mem hz).and ((h.contDiffAt_coeffG hz).continuousAt.eventually_ne hG)).and
      (eventually_eventually_nhds.2 hfφ)
  have hbound : ∀ w, (w ∈ D ∧ coeffG I φ w ≠ 0) ∧ (∀ᶠ w' in 𝓝 w, f (φ w') = w'.1) →
      ContMDiffAt I 𝓘(ℝ, ℝ) 1 f (φ w) →
      ∀ v : TangentSpace I (φ w), ‖mvfderiv I f (φ w) v‖ ≤ ‖v‖ := by
    rintro w ⟨⟨hw1, hw2⟩, hw3⟩ hw4 v
    have hsurj : Function.Surjective (coordVector I φ w) :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (by rw [Module.finrank_prod, Module.finrank_self]; exact hdim.symm)).1
          (h.injective_coordVector hw1 hw2)
    obtain ⟨a, rfl⟩ := hsurj v
    have h1 : mvfderiv I f (φ w) (coordVector I φ w a) = a.1 := by
      have h2' : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) (f ∘ φ) w
          ((mfderiv I 𝓘(ℝ, ℝ) f (φ w)).comp (mfderiv 𝓘(ℝ, ℝ × ℝ) I φ w)) :=
        (hw4.mdifferentiableAt one_ne_zero).hasMFDerivAt.comp w
          (h.mdifferentiableAt hw1).hasMFDerivAt
      have h3 : HasFDerivAt (f ∘ φ) (ContinuousLinearMap.fst ℝ ℝ ℝ) w :=
        hasFDerivAt_fst.congr_of_eventuallyEq hw3
      exact DFunLike.congr_fun (hasMFDerivAt_unique h2' h3.hasMFDerivAt) a
    have h2 : a.1 ^ 2 ≤ ‖coordVector I φ w a‖ ^ 2 := by
      rw [← coordMetric_self, coordMetric_prod, h.coeffE_eq w hw1, h.coeffF_eq w hw1]
      nlinarith [mul_nonneg (coeffG_nonneg (I := I) φ w) (sq_nonneg a.2)]
    rw [h1, Real.norm_eq_abs]
    exact abs_le_of_sq_le_sq h2 (norm_nonneg _)
  have hV : ∀ᶠ x in 𝓝 p, ContMDiffAt I 𝓘(ℝ, ℝ) 1 f x ∧
      ∀ v : TangentSpace I x, ‖mvfderiv I f x v‖ ≤ ‖v‖ := by
    have hgt : Tendsto g (𝓝 p) (𝓝 (0, t₀)) := by
      have h1 := hgs.continuousAt.tendsto
      rwa [hg0] at h1
    have hev : ∀ᶠ x in 𝓝 p, ContMDiffAt I 𝓘(ℝ, ℝ) 1 f x :=
      (TauCeti.isOpen_setOfPred_contMDiffAt (by simp)).mem_nhds hfs
    filter_upwards [hloc.localInverse_eventuallyEq_right, hgt.eventually hU, hev] with x h1 h2 h3
    have h1' : φ (g x) = x := h1
    refine ⟨h3, ?_⟩
    have h4 := hbound (g x) h2
    rw [h1'] at h4
    exact h4 h3
  obtain ⟨R, hR, hball⟩ := Metric.eventually_nhds_iff_ball.1 hV
  have hR3 : 3 * (R / 3) = R := by ring
  have key {x y : M} (hx : x ∈ Metric.ball p (R / 3)) (hy : y ∈ Metric.ball p (R / 3)) :
      ‖f x - f y‖ ≤ (1 : NNReal) * dist x y :=
    norm_sub_le_mul_dist_of_norm_mfderiv_le (I := I) (fun x hx ↦ (hball x (hR3 ▸ hx)).1)
      (fun x hx v ↦ by
        rw [NNReal.coe_one, one_mul]
        exact (hball x (hR3 ▸ hx)).2 v) hx hy
  have hc1 : Tendsto (fun x : ℝ × ℝ × ℝ ↦ (x.1, x.2.1)) (𝓝 (0, t₀, t₀)) (𝓝 (0, t₀)) := by
    have : Continuous fun x : ℝ × ℝ × ℝ ↦ (x.1, x.2.1) := by fun_prop
    exact this.tendsto _
  have hc2 : Tendsto (fun x : ℝ × ℝ × ℝ ↦ ((0 : ℝ), x.2.2)) (𝓝 (0, t₀, t₀)) (𝓝 (0, t₀)) := by
    have : Continuous fun x : ℝ × ℝ × ℝ ↦ ((0 : ℝ), x.2.2) := by fun_prop
    exact this.tendsto _
  have hB : ∀ᶠ w in 𝓝 ((0 : ℝ), t₀), f (φ w) = w.1 ∧ φ w ∈ Metric.ball p (R / 3) :=
    hfφ.and ((h.contMDiffAt hz).continuousAt.eventually
      (Metric.ball_mem_nhds _ (by positivity)))
  filter_upwards [hc1.eventually hB, hc2.eventually hB] with x h1 h2
  have h3 := key h1.2 h2.2
  rwa [h1.1, h2.1, sub_zero, NNReal.coe_one, one_mul] at h3

variable {S : Set ℝ}

omit [FiniteDimensional ℝ E] [IsRiemannianManifold I M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] [IsManifold I ∞ M] in
/-- **The distance between neighbouring curves**, uniform form. Let `S` be a compact set of
parameters such that the coordinates are regular on `{0} × S`, and suppose that near every pair of
parameters `t`, `t'` in `S` with `γ_0(t) = γ_0(t')` the inequality `|ε| ≤ d(γ_ε(s), γ_0(s'))` is
true. Then for small `ε` it is true for all parameters in `S`. -/
private theorem eventually_forall_abs_le_dist (hS : IsCompact S) (hSD : ∀ t ∈ S, (0, t) ∈ D)
    (hinj : ∀ t ∈ S, ∀ t' ∈ S, φ (0, t) = φ (0, t') → ∀ᶠ x : ℝ × ℝ × ℝ in 𝓝 (0, t, t'),
      |x.1| ≤ dist (φ (x.1, x.2.1)) (φ (0, x.2.2))) :
    ∀ᶠ e : ℝ in 𝓝 0, ∀ t ∈ S, ∀ t' ∈ S, |e| ≤ dist (φ (e, t)) (φ (0, t')) := by
  have key := (hS.prod hS).eventually_forall_of_forall_eventually (x₀ := (0 : ℝ))
    (P := fun e (x : ℝ × ℝ) ↦ |e| ≤ dist (φ (e, x.1)) (φ (0, x.2))) fun x hx ↦ by
      by_cases hne : φ (0, x.1) = φ (0, x.2)
      · exact hinj _ hx.1 _ hx.2 hne
      · have h1 : ContinuousAt (fun y : ℝ × ℝ × ℝ ↦ φ (y.1, y.2.1)) (0, x) :=
          ContinuousAt.comp (g := φ) (f := fun y : ℝ × ℝ × ℝ ↦ (y.1, y.2.1))
            (h.contMDiffAt (hSD _ hx.1)).continuousAt (by fun_prop)
        have h2 : ContinuousAt (fun y : ℝ × ℝ × ℝ ↦ φ (0, y.2.2)) (0, x) :=
          ContinuousAt.comp (g := φ) (f := fun y : ℝ × ℝ × ℝ ↦ ((0 : ℝ), y.2.2))
            (h.contMDiffAt (hSD _ hx.2)).continuousAt (by fun_prop)
        have h3 : ContinuousAt (fun y : ℝ × ℝ × ℝ ↦ |y.1|) (0, x) := by fun_prop
        refine (h3.eventually_lt (h1.dist h2) ?_).mono fun y hy ↦ hy.le
        change |(0 : ℝ)| < _
        rw [abs_zero]
        exact dist_pos.2 hne
  filter_upwards [key] with e he t ht t' ht' using he (t, t') ⟨ht, ht'⟩

omit [FiniteDimensional ℝ E] [IsRiemannianManifold I M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] [IsManifold I ∞ M] in
/-- A strip about a compact part of the curve `γ_0` lies in the domain. -/
theorem eventually_forall_uIcc_mem (hS : IsCompact S) (hSD : ∀ t ∈ S, (0, t) ∈ D) :
    ∀ᶠ e : ℝ in 𝓝 0, ∀ t ∈ S, ∀ s ∈ uIcc e 0, (s, t) ∈ D := by
  have h1 : ∀ᶠ e : ℝ in 𝓝 0, ∀ t ∈ S, (e, t) ∈ D :=
    hS.eventually_forall_of_forall_eventually fun t ht ↦ h.eventually_mem (hSD t ht)
  obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff_ball.1 h1
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with e he t ht s hs
  exact h2 s ((convex_ball (0 : ℝ) δ).ordConnected.uIcc_subset he
    (Metric.mem_ball_self hδ) hs) t ht

/-- **The distance between neighbouring curves for an arc**: let `γ_0` be regular and injective on a
compact set `S` of parameters. Then for small `ε` all points `γ_ε(t)`, `t ∈ S`, have the distance
`|ε|` from the arc `γ_0(S)`. -/
theorem eventually_infDist_eq (hdim : Module.finrank ℝ E = 2) (hS : IsCompact S)
    (hSD : ∀ t ∈ S, (0, t) ∈ D) (hG : ∀ t ∈ S, coeffG I φ (0, t) ≠ 0)
    (hinj : InjOn (fun t ↦ φ (0, t)) S) :
    ∀ᶠ e : ℝ in 𝓝 0, ∀ t ∈ S,
      Metric.infDist (φ (e, t)) ((fun t ↦ φ (0, t)) '' S) = |e| := by
  filter_upwards [h.eventually_forall_uIcc_mem hS hSD,
    h.eventually_forall_abs_le_dist hS hSD fun t ht t' ht' he ↦ by
      obtain rfl := hinj ht ht' he
      exact h.eventually_abs_le_dist (hSD t ht) hdim (hG t ht)] with e h1 h2 t ht
  refine le_antisymm ?_ ((Metric.le_infDist (Set.Nonempty.image _ ⟨t, ht⟩)).2 ?_)
  · refine (Metric.infDist_le_dist_of_mem (mem_image_of_mem _ ht)).trans ?_
    simpa using h.dist_le (h1 t ht)
  · rintro _ ⟨t', ht', rfl⟩
    exact h2 t ht t' ht'

/-- **The distance between neighbouring curves for a closed curve**: let the curves of the family
have the period `L`, and let `γ_0` be regular and injective on `[0, L)`. Then for small `ε` all
points of `γ_ε` have the distance `|ε|` from the curve `γ_0`. -/
theorem eventually_infDist_eq_of_periodic (hdim : Module.finrank ℝ E = 2) {L : ℝ} (hL : 0 < L)
    (hper : ∀ e t, φ (e, t + L) = φ (e, t))
    (hSD : ∀ t ∈ Icc 0 L, (0, t) ∈ D) (hG : ∀ t ∈ Icc 0 L, coeffG I φ (0, t) ≠ 0)
    (hinj : InjOn (fun t ↦ φ (0, t)) (Ico 0 L)) :
    ∀ᶠ e : ℝ in 𝓝 0, ∀ t, Metric.infDist (φ (e, t)) (range fun t ↦ φ (0, t)) = |e| := by
  have hper' (e t : ℝ) : φ (e, t - L) = φ (e, t) := by
    have h1 := hper e (t - L)
    rwa [sub_add_cancel, eq_comm] at h1
  have h0 : (0 : ℝ) ∈ Icc 0 L := left_mem_Icc.2 hL.le
  have hloc := h.eventually_abs_le_dist (hSD 0 h0) hdim (hG 0 h0)
  have key : ∀ t ∈ Icc 0 L, ∀ t' ∈ Icc 0 L, φ (0, t) = φ (0, t') →
      ∀ᶠ x : ℝ × ℝ × ℝ in 𝓝 (0, t, t'), |x.1| ≤ dist (φ (x.1, x.2.1)) (φ (0, x.2.2)) := by
    intro t ht t' ht' he
    have hL0 : φ (0, L) = φ (0, 0) := by simpa using hper 0 0
    rcases ht.2.eq_or_lt with rfl | h1 <;> rcases ht'.2.eq_or_lt with rfl | h2
    · exact h.eventually_abs_le_dist (hSD _ ht) hdim (hG _ ht)
    · obtain rfl : 0 = t' := hinj ⟨le_rfl, hL⟩ ⟨ht'.1, h2⟩ (hL0.symm.trans he)
      have h3 : Tendsto (fun x : ℝ × ℝ × ℝ ↦ (x.1, x.2.1 - t, x.2.2)) (𝓝 (0, t, 0))
          (𝓝 (0, 0, 0)) := by
        have h4 : Continuous fun x : ℝ × ℝ × ℝ ↦ (x.1, x.2.1 - t, x.2.2) := by fun_prop
        simpa using h4.tendsto (0, t, 0)
      filter_upwards [h3.eventually hloc] with x hx
      rwa [hper'] at hx
    · obtain rfl : 0 = t := hinj ⟨le_rfl, hL⟩ ⟨ht.1, h1⟩ (hL0.symm.trans he.symm)
      have h3 : Tendsto (fun x : ℝ × ℝ × ℝ ↦ (x.1, x.2.1, x.2.2 - t')) (𝓝 (0, 0, t'))
          (𝓝 (0, 0, 0)) := by
        have h4 : Continuous fun x : ℝ × ℝ × ℝ ↦ (x.1, x.2.1, x.2.2 - t') := by fun_prop
        simpa using h4.tendsto (0, 0, t')
      filter_upwards [h3.eventually hloc] with x hx
      rwa [hper'] at hx
    · obtain rfl := hinj ⟨ht.1, h1⟩ ⟨ht'.1, h2⟩ he
      exact h.eventually_abs_le_dist (hSD _ ht) hdim (hG _ ht)
  filter_upwards [h.eventually_forall_uIcc_mem isCompact_Icc hSD,
    h.eventually_forall_abs_le_dist isCompact_Icc hSD key] with e h1 h2 t
  have hred (e t : ℝ) : ∃ s ∈ Ico 0 L, φ (e, t) = φ (e, s) :=
    (show Function.Periodic (fun t ↦ φ (e, t)) L from hper e).exists_mem_Ico₀ hL t
  obtain ⟨s, hs, he⟩ := hred e t
  rw [he]
  refine le_antisymm ?_ ((Metric.le_infDist (range_nonempty _)).2 ?_)
  · refine (Metric.infDist_le_dist_of_mem (mem_range_self s)).trans ?_
    simpa using h.dist_le (h1 s (Ico_subset_Icc_self hs))
  · rintro _ ⟨t', rfl⟩
    obtain ⟨s', hs', he'⟩ := hred 0 t'
    simp only [he']
    exact h2 s (Ico_subset_Icc_self hs) s' (Ico_subset_Icc_self hs')

end IsEquidistantFamily

end TopComb.FermiCoordinates

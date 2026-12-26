module

public import TopComb.CarnotCaratheodory.MeasurableControls
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Normed.Module.ContinuousInverse
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Lipschitz curves tangent to a distribution

Let `H` be a distribution on an open set `Ω` of a finite-dimensional space: near each point there
are linearly independent fields of class `C²` that span `H` (`HasLocalFrames`). Let `N x` be
seminorms that depend continuously on `x`. The value of `horizontalCost H F` at `(x, v)` is
`F(x, v)` if `v` is in `H x`, and `∞` otherwise.

The main result is `pathEDist_horizontalCost_le_lintegral`: if a Lipschitz curve in `Ω` has its
velocity in `H` at almost all times, then the distance of its ends is at most its length. The
distance is the infimum of the lengths of the piecewise continuously differentiable paths tangent to
`H`. No condition on the brackets of the fields is assumed.
-/

@[expose] public section

open Set Filter MeasureTheory TopComb.LengthStructures LengthStructure
open scoped Topology ENNReal NNReal

namespace TopComb.CarnotCaratheodory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### Distributions -/

/-- The family `H` of subspaces is a **distribution of class `C²`** on `Ω`: near each point of `Ω`
there are linearly independent vector fields of class `C²` that span the subspaces `H x`. -/
def HasLocalFrames (H : E → Submodule ℝ E) (Ω : Set E) : Prop :=
  ∀ x ∈ Ω, ∃ U : Set E, IsOpen U ∧ x ∈ U ∧ U ⊆ Ω ∧ ∃ (n : ℕ) (V : Fin n → E → E),
    (∀ i, ContDiffOn ℝ 2 (V i) U) ∧ ∀ y ∈ U, LinearIndependent ℝ (fun i => V i y) ∧
      Submodule.span ℝ (range fun i => V i y) = H y

open scoped Classical in
/-- The cost `F` restricted to the distribution `H`: it is `F x v` if `v` is in `H x`, and `∞`
otherwise. -/
noncomputable def horizontalCost (H : E → Submodule ℝ E) (F : E → E → ℝ≥0∞) (x v : E) : ℝ≥0∞ :=
  if v ∈ H x then F x v else ∞

theorem horizontalCost_enorm (H : E → Submodule ℝ E) :
    horizontalCost H (fun _ v => ‖v‖ₑ) = horizontalNorm H := rfl

variable {H : E → Submodule ℝ E} {F : E → E → ℝ≥0∞} {Ω : Set E}

theorem horizontalCost_of_mem {x v : E} (h : v ∈ H x) : horizontalCost H F x v = F x v :=
  ite_eq_left h

theorem horizontalCost_of_notMem {x v : E} (h : v ∉ H x) : horizontalCost H F x v = ∞ :=
  ite_eq_right h

theorem le_horizontalCost (H : E → Submodule ℝ E) (F : E → E → ℝ≥0∞) (x v : E) :
    F x v ≤ horizontalCost H F x v := by
  by_cases h : v ∈ H x
  · rw [horizontalCost_of_mem h]
  · rw [horizontalCost_of_notMem h]
    exact le_top

theorem horizontalCost_smul (hF : ∀ x (k : ℝ) v, F x (k • v) = ‖k‖ₑ * F x v) (x : E) (k : ℝ)
    (v : E) : horizontalCost H F x (k • v) = ‖k‖ₑ * horizontalCost H F x v := by
  rcases eq_or_ne k 0 with rfl | hk
  · rw [zero_smul, horizontalCost_of_mem (H x).zero_mem]
    simpa using hF x 0 0
  · by_cases h : v ∈ H x
    · rw [horizontalCost_of_mem h, horizontalCost_of_mem ((H x).smul_mem k h), hF]
    · rw [horizontalCost_of_notMem h, horizontalCost_of_notMem fun h' => h (by
        simpa [smul_smul, inv_mul_cancel₀ hk] using (H x).smul_mem k⁻¹ h'),
        ENNReal.mul_top (by simpa using hk)]

/-- The cost given by a family of seminorms. -/
noncomputable def seminormCost (N : E → Seminorm ℝ E) (x v : E) : ℝ≥0∞ := ENNReal.ofReal (N x v)

theorem seminormCost_smul (N : E → Seminorm ℝ E) (x : E) (k : ℝ) (v : E) :
    seminormCost N x (k • v) = ‖k‖ₑ * seminormCost N x v := by
  rw [seminormCost, map_smul_eq_mul, ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm]
  rfl

/-! ### Coordinates of the velocity -/

/-- The coordinates in a frame are given near a point by linear maps that depend measurably on the
point and are bounded. -/
theorem exists_measurable_leftInverse [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {n : ℕ} {V : Fin n → E → E} {U : Set E} (hU : IsOpen U) (hV : ∀ i, ContinuousOn (V i) U) {q : E}
    (hq : q ∈ U) (hli : LinearIndependent ℝ fun i => V i q) :
    ∃ (A : E → E →L[ℝ] EuclideanSpace ℝ (Fin n)) (C : ℝ≥0), StronglyMeasurable A ∧
      (∀ x, ‖A x‖ ≤ C) ∧ ∀ᶠ x in 𝓝 q, ∀ u, A x (controlMap V x u) = u := by
  classical
  have hinj : Function.Injective (controlMap V q) := by
    refine (injective_iff_map_eq_zero _).2 fun u hu => ?_
    rw [controlMap_apply] at hu
    ext i
    exact Fintype.linearIndependent_iff.1 hli _ hu i
  obtain ⟨L, hL⟩ := ContinuousLinearMap.HasLeftInverse.of_injective_of_finiteDimensional hinj
  let B : E → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    fun x => L ∘L controlMap V x
  have hBq : B q = ContinuousLinearMap.id ℝ _ := ContinuousLinearMap.ext hL
  have hBc : ContinuousOn B U := (ContinuousLinearMap.compL ℝ _ _ _ L).continuous.comp_continuousOn
    (continuousOn_controlMap hV)
  have hinvq : (B q).IsInvertible := hBq ▸ ⟨ContinuousLinearEquiv.refl ℝ _, rfl⟩
  have hBcq : ContinuousAt B q := hBc.continuousAt (hU.mem_nhds hq)
  have h1 : ∀ᶠ x in 𝓝 q, (B x).IsInvertible := hBcq.eventually hinvq.eventually_nhds
  have hcq : ContinuousAt (fun x => (B x).inverse) q := by
    obtain ⟨e, he⟩ := hinvq
    have h2 : ContinuousAt ContinuousLinearMap.inverse (B q) := by
      rw [← he]
      exact (contDiffAt_map_inverse (𝕜 := ℝ) (n := 0) e).continuousAt
    exact h2.comp hBcq
  have h2 : ∀ᶠ x in 𝓝 q, ‖(B x).inverse‖ < ‖(B q).inverse‖ + 1 :=
    hcq.norm.eventually_lt_const (by linarith)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 ((h1.and h2).and (hU.mem_nhds hq))
  let A : E → E →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (Metric.ball q r).piecewise (fun x => (B x).inverse ∘L L) fun _ => 0
  have hinvc : ContinuousOn (fun x => (B x).inverse ∘L L) (Metric.ball q r) := by
    intro x hx
    obtain ⟨⟨⟨e, he⟩, -⟩, hxU⟩ := hball x hx
    have h2 : ContinuousAt ContinuousLinearMap.inverse (B x) := by
      rw [← he]
      exact (contDiffAt_map_inverse (𝕜 := ℝ) (n := 0) e).continuousAt
    have h3 : ContinuousAt (fun x => (B x).inverse) x :=
      h2.comp (hBc.continuousAt (hU.mem_nhds hxU))
    exact (h3.clm_comp continuousAt_const).continuousWithinAt
  refine ⟨A, (‖(B q).inverse‖₊ + 1) * ‖L‖₊, ?_, fun x => ?_, ?_⟩
  · borelize (E →L[ℝ] EuclideanSpace ℝ (Fin n))
    exact (hinvc.measurable_piecewise continuousOn_const measurableSet_ball).stronglyMeasurable
  · by_cases hx : x ∈ Metric.ball q r
    · rw [show A x = (B x).inverse ∘L L from piecewise_eq_of_mem _ _ _ hx]
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      push_cast
      exact mul_le_mul_of_nonneg_right (hball x hx).1.2.le (norm_nonneg _)
    · rw [show A x = 0 from piecewise_eq_of_notMem _ _ _ hx, norm_zero]
      positivity
  · filter_upwards [Metric.ball_mem_nhds q hr] with x hx u
    rw [show A x = (B x).inverse ∘L L from piecewise_eq_of_mem _ _ _ hx]
    change (B x).inverse (B x u) = u
    obtain ⟨e, he⟩ := (hball x hx).1.1
    rw [← he, ContinuousLinearMap.inverse_equiv]
    exact e.symm_apply_apply u

/-! ### The length of a Lipschitz curve -/

/-- An additive property of the subintervals of `[a, b]` that holds near each point holds for
`[a, b]`. -/
theorem of_eventually_uIcc {p : ℝ → ℝ → Prop} {a b : ℝ} (hab : a ≤ b)
    (htrans : ∀ r ∈ Icc a b, ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, r ≤ s → s ≤ t → p r s → p s t → p r t)
    (h : ∀ t₀ ∈ Icc a b, ∀ᶠ t in 𝓝[Icc a b] t₀, (t ≤ t₀ → p t t₀) ∧ (t₀ ≤ t → p t₀ t)) :
    p a b := by
  have ha : a ∈ Icc a b := left_mem_Icc.2 hab
  let S : Set ℝ := {t | t ∈ Icc a b ∧ p a t}
  have haS : a ∈ S := ⟨ha, ((h a ha).self_of_nhdsWithin ha).1 le_rfl⟩
  have hbdd : BddAbove S := ⟨b, fun t ht => ht.1.2⟩
  set c := sSup S
  have hc : c ∈ Icc a b := ⟨le_csSup hbdd haS, csSup_le ⟨a, haS⟩ fun t ht => ht.1.2⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1 (h c hc)
  have hcS : p a c := by
    obtain ⟨t, htS, htc⟩ := exists_lt_of_lt_csSup ⟨a, haS⟩ (sub_lt_self c hδ)
    have htc' : t ≤ c := le_csSup hbdd htS
    refine htrans a ha t htS.1 c hc htS.1.1 htc' htS.2 ((hball ⟨?_, htS.1⟩).1 htc')
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith
  rcases hc.2.eq_or_lt with hcb | hcb
  · rwa [← hcb]
  · -- Otherwise the property holds beyond the supremum.
    set t := min b (c + δ / 2)
    have hct : c < t := lt_min hcb (by linarith)
    have ht : t ∈ Icc a b := ⟨hc.1.trans hct.le, min_le_left _ _⟩
    have htS : t ∈ S := by
      refine ⟨ht, htrans a ha c hc t ht hc.1 hct.le hcS ((hball ⟨?_, ht⟩).2 hct.le)⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [min_le_right b (c + δ / 2)]
    exact absurd (le_csSup hbdd htS) hct.not_ge

/-- **The length of a Lipschitz curve tangent to a distribution.** Let `H` be a distribution of
class `C²` on the open set `Ω`, and let the seminorms `N x` depend continuously on `x`. If a
Lipschitz curve in `Ω` has its velocity in `H` at almost all times, then the distance of its ends is
at most the integral of `N` of its velocity. The distance is that of the piecewise continuously
differentiable paths tangent to `H`. -/
theorem pathEDist_horizontalCost_le_lintegral [FiniteDimensional ℝ E] (hH : HasLocalFrames H Ω)
    {N : E → Seminorm ℝ E} (hN : ContinuousOn (fun p : E × E => N p.1 p.2) (Ω ×ˢ univ))
    {σ : ℝ → E} {a b : ℝ} {K : ℝ≥0} (hab : a ≤ b) (hσ : LipschitzOnWith K σ (Icc a b))
    (hσΩ : MapsTo σ (Icc a b) Ω) (hd : ∀ᵐ t, t ∈ Icc a b → deriv σ t ∈ H (σ t)) :
    (finslerOn (horizontalCost H (seminormCost N)) (horizontalCost_smul (seminormCost_smul N))
      Ω).pathEDist ⟨σ a, hσΩ (left_mem_Icc.2 hab)⟩ ⟨σ b, hσΩ (right_mem_Icc.2 hab)⟩ ≤
      ∫⁻ t in Ioc a b, seminormCost N (σ t) (deriv σ t) := by
  borelize E
  set L := finslerOn (horizontalCost H (seminormCost N))
    (horizontalCost_smul (seminormCost_smul N)) Ω
  let p : ℝ → ℝ → Prop := fun s t => ∀ (hs : σ s ∈ Ω) (ht : σ t ∈ Ω),
    L.pathEDist ⟨σ s, hs⟩ ⟨σ t, ht⟩ ≤ ∫⁻ x in Ioc s t, seminormCost N (σ x) (deriv σ x)
  refine of_eventually_uIcc (p := p) hab ?_ ?_ _ _
  · intro r hr s hs t ht hrs hst h1 h2 hr' ht'
    have hs' := hσΩ hs
    rw [← Ioc_union_Ioc_eq_Ioc hrs hst, lintegral_union measurableSet_Ioc
      (Ioc_disjoint_Ioc_of_le le_rfl)]
    exact (L.pathEDist_triangle _ ⟨σ s, hs'⟩ _).trans (add_le_add (h1 _ _) (h2 _ _))
  intro t₀ ht₀
  -- The coordinates of the velocity in a frame.
  obtain ⟨U₀, hU₀, hq, hUΩ, n, V, hV, hframe⟩ := hH _ (hσΩ ht₀)
  obtain ⟨A, C, hA, hAC, hAV⟩ := exists_measurable_leftInverse hU₀
    (fun i => (hV i).continuousOn) hq (hframe _ hq).1
  obtain ⟨U, hUA, hU, hqU⟩ := mem_nhds_iff.1 (inter_mem hAV (hU₀.mem_nhds hq))
  have hcont : ContinuousOn σ (Icc a b) := hσ.continuousOn
  let u : ℝ → EuclideanSpace ℝ (Fin n) := (Ioo a b).indicator fun t => A (σ t) (deriv σ t)
  have hum : AEStronglyMeasurable u (volume.restrict (Icc a b)) := by
    refine AEStronglyMeasurable.indicator ?_ measurableSet_Ioo
    have h1 : AEMeasurable σ (volume.restrict (Icc a b)) := hcont.aemeasurable measurableSet_Icc
    have h2 : AEStronglyMeasurable (fun t => A (σ t)) (volume.restrict (Icc a b)) :=
      hA.aestronglyMeasurable.comp_aemeasurable h1
    exact (ContinuousLinearMap.id ℝ _).aestronglyMeasurable_comp₂ h2
      (measurable_deriv σ).aestronglyMeasurable
  have hub (t : ℝ) : ‖u t‖ ≤ (C * K : ℝ≥0) := by
    by_cases ht : t ∈ Ioo a b
    · rw [show u t = A (σ t) (deriv σ t) from indicator_of_mem ht _]
      push_cast
      exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (hAC _)
        (norm_deriv_le_of_lipschitzOn (Icc_mem_nhds ht.1 ht.2) hσ) (norm_nonneg _)
        (NNReal.coe_nonneg _))
    · rw [show u t = 0 from indicator_of_notMem ht _, norm_zero]
      exact NNReal.coe_nonneg _
  have hud : ∀ᵐ t, t ∈ Icc a b → σ t ∈ U → deriv σ t = controlMap V (σ t) (u t) := by
    filter_upwards [hd, volume.ae_ne a, volume.ae_ne b] with t h1 h2 h3 ht htU
    have h4 : t ∈ Ioo a b := ⟨lt_of_le_of_ne ht.1 h2.symm, lt_of_le_of_ne ht.2 h3⟩
    have h5 : deriv σ t ∈ (controlMap V (σ t)).range := by
      rw [range_controlMap, (hframe _ (hUA htU).2).2]
      exact h1 ht
    obtain ⟨v, hv⟩ := h5
    rw [show u t = A (σ t) (deriv σ t) from indicator_of_mem h4 _, ← hv]
    exact congrArg _ ((hUA htU).1 v).symm
  have hσac : AbsolutelyContinuousOnInterval σ a b :=
    LipschitzOnWith.absolutelyContinuousOnInterval (by rwa [uIcc_of_le hab])
  have hVU : ∀ i, ContDiffOn ℝ 2 (V i) U := fun i => (hV i).mono fun x hx => (hUA hx).2
  have hUΩ' : U ⊆ Ω := fun x hx => hUΩ (hUA hx).2
  have hVc : ContinuousOn (fun p : E × EuclideanSpace ℝ (Fin n) => controlMap V p.1 p.2)
      (U ×ˢ univ) :=
    ((continuousOn_controlMap fun i => (hVU i).continuousOn).comp continuousOn_fst
      fun p (hp : p ∈ U ×ˢ univ) => hp.1).clm_apply continuousOn_snd
  have key := eventually_pathEDist_le_lintegral (F := horizontalCost H (seminormCost N))
    (hF := horizontalCost_smul (seminormCost_smul N)) (Ω := Ω)
    (Ψ := fun x v => N x (controlMap V x v)) hU hUΩ' hVU
    (hN.comp (continuousOn_fst.prodMk hVc) fun p hp => ⟨hUΩ' hp.1, mem_univ _⟩)
    (fun x hx v => ?_) hab hσac ht₀ hqU hum hub hud
  · have hσU : ∀ᶠ t in 𝓝[Icc a b] t₀, σ t ∈ U := (hcont t₀ ht₀).eventually (hU.mem_nhds hqU)
    obtain ⟨δ, hδ, hδU⟩ := Metric.mem_nhdsWithin_iff.1 hσU
    filter_upwards [key, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds t₀ hδ),
      self_mem_nhdsWithin] with t h1 h2 h3
    have h4 : ∫⁻ s in uIoc t₀ t, ENNReal.ofReal (N (σ s) (controlMap V (σ s) (u s))) =
        ∫⁻ s in uIoc t₀ t, seminormCost N (σ s) (deriv σ s) := by
      refine setLIntegral_congr_fun_ae measurableSet_uIoc ?_
      filter_upwards [hud] with s hs hsJ
      have hsJ := uIoc_subset_uIcc hsJ
      have hs1 : s ∈ Icc a b := uIcc_subset_Icc ht₀ h3 hsJ
      rw [seminormCost, ← hs hs1 (hδU ⟨?_, hs1⟩)]
      rw [Metric.mem_ball, Real.dist_eq] at h2 ⊢
      exact (abs_sub_left_of_mem_uIcc hsJ).trans_lt h2
    rw [h4] at h1
    refine ⟨fun h5 hs ht => ?_, fun h5 hs ht => ?_⟩
    · rw [L.pathEDist_comm, ← uIoc_of_ge h5]
      exact h1 ht hs
    · rw [← uIoc_of_le h5]
      exact h1 hs ht
  · rw [horizontalCost_of_mem]
    · rfl
    · rw [← (hframe x (hUA hx).2).2, ← range_controlMap]
      exact ⟨v, rfl⟩

/-! ### The distance in terms of admissible paths -/

/-- The pairs `(x, v)` with `x` in `Ω` and `v` outside of `H x` form an open set. -/
theorem HasLocalFrames.isOpen_notMem (hH : HasLocalFrames H Ω) :
    IsOpen {p : E × E | p.1 ∈ Ω ∧ p.2 ∉ H p.1} := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro ⟨x, v⟩ ⟨hx, hv⟩
  obtain ⟨U, hU, hxU, hUΩ, n, V, hV, hframe⟩ := hH x hx
  have h1 : LinearIndependent ℝ (Fin.cons v fun i => V i x : Fin (n + 1) → E) :=
    linearIndependent_finCons.2 ⟨(hframe x hxU).1, by rwa [(hframe x hxU).2]⟩
  have h2 : ContinuousAt (fun p : E × E => (Fin.cons p.2 fun i => V i p.1 : Fin (n + 1) → E))
      (x, v) := by
    refine continuousAt_pi.2 fun j => ?_
    refine Fin.cases ?_ (fun i => ?_) j
    · exact continuousAt_snd
    · exact ((hV i).continuousOn.continuousAt (hU.mem_nhds hxU)).comp
        (f := fun p : E × E => p.1) (x := (x, v)) continuousAt_fst
  filter_upwards [h2.eventually (isOpen_setOfPred_linearIndependent.mem_nhds h1),
    continuousAt_fst.eventually (hU.mem_nhds hxU)] with p h3 h4
  have h3 : LinearIndependent ℝ (Fin.cons p.2 fun i => V i p.1 : Fin (n + 1) → E) := h3
  exact ⟨hUΩ h4, by
    rw [← (hframe _ h4).2]
    exact (linearIndependent_finCons.1 h3).2⟩

/-- **The Carnot–Carathéodory distance in terms of admissible paths.** For a distribution `H` of
class `C²` the distance is less than `r` if and only if there is a piecewise continuously
differentiable path in `Ω` of length less than `r` whose velocity is in `H` at almost all times. -/
theorem horizontalDistance_lt_iff [FiniteDimensional ℝ E] (hH : HasLocalFrames H Ω) {x y : Ω}
    {r : ℝ≥0∞} : horizontalDistance H Ω x y < r ↔ ∃ (γ : ℝ → E) (a b : ℝ), IsPiecewiseC1 γ a b ∧
      MapsTo γ (Icc a b) Ω ∧ γ a = x ∧ γ b = y ∧
      (∀ᵐ t, t ∈ Ioc a b → deriv γ t ∈ H (γ t)) ∧ eVariationOn γ (Icc a b) < r := by
  classical
  borelize E
  rw [horizontalDistance, horizontalStructure, pathEDist_finslerOn_lt_iff]
  have key {γ : ℝ → E} {a b : ℝ} (h : ∀ᵐ t, t ∈ Ioc a b → deriv γ t ∈ H (γ t)) :
      ∫⁻ t in Ioc a b, horizontalNorm H (γ t) (deriv γ t) = ∫⁻ t in Ioc a b, ‖deriv γ t‖ₑ :=
    setLIntegral_congr_fun_ae measurableSet_Ioc
      (h.mono fun t h1 ht => horizontalNorm_of_mem (h1 ht))
  constructor
  · rintro ⟨γ, a, b, hγ, hΩ, hx, hy, hlen⟩
    have hae : ∀ᵐ t, t ∈ Ioc a b → deriv γ t ∈ H (γ t) := by
      -- The set of the exceptional times is measurable.
      let γ' : ℝ → E := (Ioc a b).piecewise γ fun _ => 0
      have h1 : Measurable γ' := (hγ.continuousOn.mono Ioc_subset_Icc_self).measurable_piecewise
        continuousOn_const measurableSet_Ioc
      let T : Set ℝ := Ioc a b ∩ (fun t => (γ' t, deriv γ t)) ⁻¹' {p | p.1 ∈ Ω ∧ p.2 ∉ H p.1}
      have hT : MeasurableSet T := measurableSet_Ioc.inter
        ((h1.prodMk (measurable_deriv γ)) hH.isOpen_notMem.measurableSet)
      have h2 : ∀ t ∈ T, horizontalNorm H (γ t) (deriv γ t) = ∞ := by
        rintro t ⟨ht, -, h3⟩
        simp only [γ', piecewise_eq_of_mem _ _ _ ht] at h3
        exact horizontalNorm_of_notMem h3
      have h3 : ∞ * volume T < ∞ := by
        rw [← setLIntegral_const, ← setLIntegral_congr_fun hT h2]
        exact (lintegral_mono_set inter_subset_left).trans_lt (hlen.trans_le le_top)
      have h4 : volume T = 0 := by
        by_contra h4
        rw [ENNReal.top_mul h4] at h3
        exact lt_irrefl _ h3
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 h4] with t h5 ht
      by_contra h6
      refine h5 ⟨ht, ?_⟩
      simp only [mem_preimage, γ', piecewise_eq_of_mem _ _ _ ht]
      exact ⟨hΩ (Ioc_subset_Icc_self ht), h6⟩
    rw [key hae, ← hγ.eVariationOn_eq] at hlen
    exact ⟨γ, a, b, hγ, hΩ, hx, hy, hae, hlen⟩
  · rintro ⟨γ, a, b, hγ, hΩ, hx, hy, hae, hlen⟩
    rw [hγ.eVariationOn_eq, ← key hae] at hlen
    exact ⟨γ, a, b, hγ, hΩ, hx, hy, hlen⟩

end TopComb.CarnotCaratheodory

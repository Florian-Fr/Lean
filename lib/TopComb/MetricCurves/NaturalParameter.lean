module

public import TopComb.MetricCurves.Reparametrization
public import Mathlib.Analysis.ConstantSpeed
public import TauCeti.Topology.MetricSpace.Length
import TopComb.LengthStructures.Criteria
import TauCeti.Analysis.ConstantSpeed
import TauCeti.Topology.EMetricSpace.VariationOnFromTo
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Natural parameters and constant speed

A path on an interval `I` is parametrized by arc length, or naturally, if the length of each piece
`[s, t] ⊆ I` is `t - s`. This is `HasUnitSpeedOn γ I`. It has constant speed `v` if the length is
`v (t - s)`; this is `HasConstantSpeedOnWith γ I v`.

## Main results

* `hasConstantSpeedOnWith_iff_of_ordConnected`, `hasConstantSpeedOnWith_iff_base`: the condition for
  the pieces `[s, t]`, and for the pieces that begin or end at a fixed parameter.
* `isReparam_naturalParameterization`: a path of locally finite length on any interval is a change
  of variable of a naturally parametrized path. `exists_natural_Icc`: the form for
  compact intervals, with the parameters `[0, L]`.
* `exists_forall_eq_add_of_hasUnitSpeedOn`: the natural parametrization of a curve is unique up to a
  translation of the parameter.
* `exists_constantSpeed`, `exists_constantSpeed_unitInterval`: a given constant speed `v > 0`, and
  constant speed on `[0, 1]`.
* `exists_isometryEquiv_Icc_of_homeomorph`: a length space that is homeomorphic to a compact
  interval is isometric to a compact interval.

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, AMS, 2001, Section 2.5.1.
-/

@[expose] public section

open Set Filter TauCeti
open scoped Topology ENNReal NNReal

namespace TopComb.MetricCurves

section Speed

variable {X : Type*} [PseudoEMetricSpace X] {γ δ : ℝ → X} {I J : Set ℝ} {v : ℝ≥0}

/-- On an interval `I`, the path `γ` has constant speed `v` if and only if the length of the piece
on `[s, t]` is `v (t - s)` for all `s ≤ t` in `I`. -/
theorem hasConstantSpeedOnWith_iff_of_ordConnected (hI : I.OrdConnected) :
    HasConstantSpeedOnWith γ I v ↔ ∀ s ∈ I, ∀ t ∈ I, s ≤ t →
      eVariationOn γ (Icc s t) = ENNReal.ofReal (v * (t - s)) := by
  rw [hasConstantSpeedOnWith_iff_ordered]
  refine ⟨fun h s hs t ht hst => ?_, fun h s hs t ht hst => ?_⟩
  · rw [← h hs ht hst, inter_eq_right.2 (hI.out hs ht)]
  · rw [← h s hs t ht hst, inter_eq_right.2 (hI.out hs ht)]

/-- **It suffices to check the pieces with one fixed end**: a path on the interval `I` has constant
speed `v` if and only if, for a fixed `a ∈ I`, the length between `a` and `t` is `v |t - a|` for all
`t ∈ I`. -/
theorem hasConstantSpeedOnWith_iff_base (hI : I.OrdConnected) {a : ℝ} (ha : a ∈ I) :
    HasConstantSpeedOnWith γ I v ↔ ∀ t ∈ I,
      eVariationOn γ (uIcc a t) = ENNReal.ofReal (v * |t - a|) := by
  rw [hasConstantSpeedOnWith_iff_of_ordConnected hI]
  constructor
  · intro h t ht
    rcases le_total a t with hat | hta
    · rw [uIcc_of_le hat, h a ha t ht hat, abs_of_nonneg (sub_nonneg.2 hat)]
    · rw [uIcc_of_ge hta, h t ht a ha hta, abs_of_nonpos (sub_nonpos.2 hta), neg_sub]
  · intro h s hs t ht hst
    have hadd {p q r : ℝ} (hpq : p ≤ q) (hqr : q ≤ r) :
        eVariationOn γ (Icc p q) + eVariationOn γ (Icc q r) = eVariationOn γ (Icc p r) := by
      simpa using eVariationOn.Icc_add_Icc γ hpq hqr (mem_univ q)
    have hle {t : ℝ} (ht : t ∈ I) (hat : a ≤ t) :
        eVariationOn γ (Icc a t) = ENNReal.ofReal (v * (t - a)) := by
      rw [← uIcc_of_le hat, h t ht, abs_of_nonneg (sub_nonneg.2 hat)]
    have hge {t : ℝ} (ht : t ∈ I) (hta : t ≤ a) :
        eVariationOn γ (Icc t a) = ENNReal.ofReal (v * (a - t)) := by
      rw [← uIcc_of_ge hta, h t ht, abs_of_nonpos (sub_nonpos.2 hta), neg_sub]
    have hv := v.2
    change 0 ≤ (v : ℝ) at hv
    rcases le_total a s with has | hsa
    · have h1 := hadd has hst
      rw [hle hs has, hle ht (has.trans hst), add_comm] at h1
      rw [ENNReal.eq_sub_of_add_eq ENNReal.ofReal_ne_top h1,
        ← ENNReal.ofReal_sub _ (mul_nonneg hv (sub_nonneg.2 has))]
      ring_nf
    · rcases le_total a t with hat | hta
      · rw [← hadd hsa hat, hge hs hsa, hle ht hat,
          ← ENNReal.ofReal_add (mul_nonneg hv (sub_nonneg.2 hsa))
              (mul_nonneg hv (sub_nonneg.2 hat))]
        ring_nf
      · have h1 := hadd hst hta
        rw [hge ht hta, hge hs (hst.trans hta)] at h1
        rw [ENNReal.eq_sub_of_add_eq ENNReal.ofReal_ne_top h1,
          ← ENNReal.ofReal_sub _ (mul_nonneg hv (sub_nonneg.2 hta))]
        ring_nf

/-- A path with constant speed `v > 0` is never locally constant. -/
theorem _root_.HasConstantSpeedOnWith.neverLocallyConstantOn (h : HasConstantSpeedOnWith γ I v)
    (hv : v ≠ 0) : NeverLocallyConstantOn γ I := by
  intro a b hab hI
  by_contra hcon
  push Not at hcon
  have h1 := h (hI (left_mem_Icc.2 hab.le)) (hI (right_mem_Icc.2 hab.le))
  rw [inter_eq_right.2 hI, eVariationOn.constant_on] at h1
  · have h2 : 0 < (v : ℝ) * (b - a) :=
      mul_pos (NNReal.coe_pos.2 (pos_iff_ne_zero.2 hv)) (sub_pos.2 hab)
    exact (ENNReal.ofReal_pos.2 h2).ne h1
  · rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
    rw [hcon s hs, hcon t ht]

/-- An affine change of the parameter multiplies the speed: if `γ` has constant speed `v` on the
image of `I` under `t ↦ α t + β`, `α ≥ 0`, then `t ↦ γ (α t + β)` has constant speed `v α` on `I`.
-/
theorem _root_.HasConstantSpeedOnWith.comp_affine {α : ℝ≥0} {β : ℝ}
    (h : HasConstantSpeedOnWith γ ((fun t => (α : ℝ) * t + β) '' I) v) :
    HasConstantSpeedOnWith (fun t => γ (α * t + β)) I (v * α) := by
  have hm : MonotoneOn (fun t => (α : ℝ) * t + β) I := fun s _ t _ hst => by
    dsimp only
    gcongr
  intro s hs t ht
  have h1 := eVariationOn.comp_inter_Icc_eq_of_monotoneOn γ (fun t => (α : ℝ) * t + β) hm hs ht
  rw [← Function.comp_def, h1, h (mem_image_of_mem _ hs) (mem_image_of_mem _ ht)]
  congr 1
  push_cast
  ring

/-- **Uniqueness of the natural parametrization**: if two naturally parametrized paths on the
intervals `I` and `J` are related by a nondecreasing change of variable, then the change is a
translation. -/
theorem eq_add_of_hasUnitSpeedOn {φ : ℝ → ℝ} (hγ : HasUnitSpeedOn γ I)
    (hδ : HasUnitSpeedOn δ (φ '' I)) (hφ : MonotoneOn φ I) (he : EqOn γ (δ ∘ φ) I) {a : ℝ}
    (ha : a ∈ I) : ∀ t ∈ I, φ t = t + (φ a - a) := fun t ht => by
  have h1 : HasUnitSpeedOn (δ ∘ φ) I := fun s hs t ht => by
    rw [← hγ hs ht]
    exact eVariationOn.eq_of_eqOn (he.symm.mono inter_subset_left)
  rw [unique_unit_speed hφ h1 hδ ha ht]
  ring

end Speed

/-- The image of `[0, r]` under `t ↦ v t`. -/
theorem image_mul_Icc_zero {v r : ℝ} (hv : 0 ≤ v) (hr : 0 ≤ r) :
    (fun t => v * t) '' Icc 0 r = Icc 0 (v * r) := by
  have h : ContinuousOn (fun t => v * t) (Icc 0 r) := by fun_prop
  rw [h.image_Icc_of_monotoneOn hr fun _ _ _ _ hst => mul_le_mul_of_nonneg_left hst hv, mul_zero]

section Natural

variable {X : Type*} [EMetricSpace X] {γ : ℝ → X} {I : Set ℝ}

/-- **Every path of locally finite length has a natural parametrization.** Let `γ` be continuous on
the interval `I`, with finite length on each `[s, t] ⊆ I`, and let `a ∈ I`. Then `γ` is the natural
path `naturalParameterization γ I a` after the change of variable `t ↦ ± L(γ, a, t)`. -/
theorem isReparam_naturalParameterization (hγ : ContinuousOn γ I)
    (hf : LocallyBoundedVariationOn γ I) {a : ℝ} (ha : a ∈ I) :
    IsReparam γ I (naturalParameterization γ I a) (variationOnFromTo γ I a '' I) := by
  refine ⟨variationOnFromTo γ I a, fun t ht => ?_, variationOnFromTo.monotoneOn hf ha, rfl,
    fun t ht => ?_⟩
  · exact (hf.continuousWithinAt_variationOnFromTo_iff ha ht).2 (hγ t ht)
  · exact (edist_eq_zero.1 (edist_naturalParameterization_eq_zero hf ha ht)).symm

/-- The path `c` has finite length on every compact interval in its domain. -/
def ParamCurve.IsLocallyRectifiable (c : ParamCurve X) : Prop :=
  LocallyBoundedVariationOn c.toFun c.dom

/-- A path of locally finite length has a natural parametrization. -/
theorem ParamCurve.IsLocallyRectifiable.exists_natural {c : ParamCurve X}
    (hc : c.IsLocallyRectifiable) :
    ∃ d : ParamCurve X, c.IsReparam d ∧ HasUnitSpeedOn d.toFun d.dom := by
  obtain ⟨a, ha⟩ := c.nonempty
  have h := isReparam_naturalParameterization c.continuousOn hc ha
  have h1 := has_unit_speed_naturalParameterization c.toFun hc ha
  have h2 : ContinuousOn (variationOnFromTo c.toFun c.dom a) c.dom := fun t ht =>
    (hc.continuousWithinAt_variationOnFromTo_iff ha ht).2 (c.continuousOn t ht)
  exact ⟨⟨_, _, c.nonempty.image _, (c.ordConnected.isPreconnected.image _ h2).ordConnected,
    (HasConstantSpeedOnWith.lipschitzOnWith h1).continuousOn⟩, h, h1⟩

/-- **The natural parametrization of a curve is unique up to a translation.** If two naturally
parametrized paths represent the same curve, then `J = I + b` and `γ(t) = δ(t + b)` on `I` for
some `b`. -/
theorem exists_forall_eq_add_of_hasUnitSpeedOn {c d : ParamCurve X}
    (hc : HasUnitSpeedOn c.toFun c.dom) (hd : HasUnitSpeedOn d.toFun d.dom)
    (h : Curve.mk c = Curve.mk d) :
    ∃ b : ℝ, (fun t => t + b) '' c.dom = d.dom ∧ ∀ t ∈ c.dom, c.toFun t = d.toFun (t + b) := by
  obtain ⟨e, hn, ⟨φ, hφ, hφm, hφi, hφe⟩, ψ, hψ, hψm, hψi, hψe⟩ :=
    Curve.mk_eq_mk_iff_exists_neverLocallyConstantOn.1 h
  -- Both natural paths are related with `e` by increasing maps, and `d` is a change of `c`.
  have hcn := HasConstantSpeedOnWith.neverLocallyConstantOn hc one_ne_zero
  have hdn := HasConstantSpeedOnWith.neverLocallyConstantOn hd one_ne_zero
  have key {c e : ParamCurve X} {φ : ℝ → ℝ} (hcn : NeverLocallyConstantOn c.toFun c.dom)
      (hφ : ContinuousOn φ c.dom) (hφm : MonotoneOn φ c.dom) (hφi : φ '' c.dom = e.dom)
      (hφe : EqOn c.toFun (e.toFun ∘ φ) c.dom) (hn : NeverLocallyConstantOn e.toFun e.dom) :
      ∃ θ, ContinuousOn θ e.dom ∧ MonotoneOn θ e.dom ∧ θ '' e.dom = c.dom ∧
        EqOn e.toFun (c.toFun ∘ θ) e.dom := by
    obtain ⟨θ, h1, h2, -, h4, h5⟩ := exists_monotoneOn_factor c.ordConnected hφ hφm
      continuousOn_id (monotoneOn_id (s := c.dom)) hφe (fun _ _ => rfl) (by rwa [image_id])
    rw [hφi] at h1 h2 h4 h5
    exact ⟨θ, h1, h2, h4.trans (image_id _), h5⟩
  obtain ⟨θ, h1, h2, h3, h4⟩ := key hdn hψ hψm hψi hψe hn
  have hi : (θ ∘ φ) '' c.dom = d.dom := by rw [image_comp, hφi, h3]
  have hmaps : MapsTo φ c.dom e.dom := hφi ▸ mapsTo_image φ c.dom
  obtain ⟨a, ha⟩ := c.nonempty
  have hall := eq_add_of_hasUnitSpeedOn (φ := θ ∘ φ) hc (by rwa [hi]) (h2.comp hφm hmaps)
    (fun t ht => (hφe ht).trans (h4 (hmaps ht))) ha
  refine ⟨(θ ∘ φ) a - a, ?_, fun t ht => ?_⟩
  · rw [← hi]
    exact (EqOn.image_eq fun t ht => hall t ht).symm
  · rw [← hall t ht]
    exact (hφe ht).trans (h4 (hmaps ht))

/-! ### Compact intervals -/

/-- **The natural parametrization of a path of finite length on `[a, b]`**: `γ = δ ∘ φ` for a
natural path `δ` on `[0, L]`, where `L` is the length of `γ` and `φ` is a nondecreasing continuous
map from `[a, b]` onto `[0, L]`. -/
theorem exists_natural_Icc {a b : ℝ} (hab : a ≤ b) (hγ : ContinuousOn γ (Icc a b))
    (hf : BoundedVariationOn γ (Icc a b)) : ∃ δ : ℝ → X,
      IsReparam γ (Icc a b) δ (Icc 0 (eVariationOn γ (Icc a b)).toReal) ∧
        HasUnitSpeedOn δ (Icc 0 (eVariationOn γ (Icc a b)).toReal) := by
  have ha : a ∈ Icc a b := left_mem_Icc.2 hab
  have hf' := hf.locallyBoundedVariationOn
  have hc : ContinuousOn (variationOnFromTo γ (Icc a b) a) (Icc a b) := fun t ht =>
    (hf'.continuousWithinAt_variationOnFromTo_iff ha ht).2 (hγ t ht)
  have hi : variationOnFromTo γ (Icc a b) a '' Icc a b =
      Icc 0 (eVariationOn γ (Icc a b)).toReal := by
    rw [hc.image_Icc_of_monotoneOn hab (variationOnFromTo.monotoneOn hf' ha),
      variationOnFromTo.self, variationOnFromTo.eq_of_le _ _ hab, inter_self]
  exact ⟨naturalParameterization γ (Icc a b) a, hi ▸ isReparam_naturalParameterization hγ hf' ha,
    hi ▸ has_unit_speed_naturalParameterization γ hf' ha⟩

/-- **Constant speed `v`**: a path of finite length `L` on `[a, b]` is a change of variable of a
path with constant speed `v > 0` on `[0, L / v]`. -/
theorem exists_constantSpeed {a b : ℝ} (hab : a ≤ b) (hγ : ContinuousOn γ (Icc a b))
    (hf : BoundedVariationOn γ (Icc a b)) {v : ℝ≥0} (hv : v ≠ 0) : ∃ δ : ℝ → X,
      IsReparam γ (Icc a b) δ (Icc 0 ((eVariationOn γ (Icc a b)).toReal / v)) ∧
        HasConstantSpeedOnWith δ (Icc 0 ((eVariationOn γ (Icc a b)).toReal / v)) v := by
  obtain ⟨δ, ⟨φ, h1, h2, h3, h4⟩, hδ⟩ := exists_natural_Icc hab hγ hf
  set L := (eVariationOn γ (Icc a b)).toReal
  have hv0 : 0 < (v : ℝ) := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hv)
  have hi : (fun t => (v : ℝ) * t + 0) '' Icc 0 (L / v) = Icc 0 L := by
    simp only [add_zero]
    rw [image_mul_Icc_zero hv0.le (div_nonneg ENNReal.toReal_nonneg hv0.le),
      mul_div_cancel₀ _ hv0.ne']
  refine ⟨fun t => δ (v * t + 0), ⟨fun t => φ t / v, h1.div_const _, fun s hs t ht hst => ?_, ?_,
    fun t ht => ?_⟩, ?_⟩
  · have := h2 hs ht hst
    dsimp only
    gcongr
  · rw [show (fun t => φ t / v) = (fun t => t / (v : ℝ)) ∘ φ from rfl, image_comp, h3,
      show (fun t => t / (v : ℝ)) = fun t => (v : ℝ)⁻¹ * t from funext fun t => div_eq_inv_mul t _,
      image_mul_Icc_zero (inv_nonneg.2 hv0.le) ENNReal.toReal_nonneg, div_eq_inv_mul]
  · rw [h4 ht, Function.comp_apply, Function.comp_apply, add_zero, mul_div_cancel₀ _ hv0.ne']
  · rw [← hi] at hδ
    have := HasConstantSpeedOnWith.comp_affine hδ
    rwa [one_mul] at this

/-- **Constant speed on `[0, 1]`**: a path of finite length `L` on `[a, b]` is a change of variable
of a path with constant speed `L` on `[0, 1]`. This path has the same end points and the same
image. -/
theorem exists_constantSpeed_unitInterval {a b : ℝ} (hab : a ≤ b) (hγ : ContinuousOn γ (Icc a b))
    (hf : BoundedVariationOn γ (Icc a b)) : ∃ δ : ℝ → X,
      (∃ d : ParamCurve X, d.toFun = δ ∧ d.dom = Icc 0 1 ∧
        ∀ c : ParamCurve X, c.toFun = γ → c.dom = Icc a b → Curve.mk c = Curve.mk d) ∧
      HasConstantSpeedOnWith δ (Icc 0 1) (eVariationOn γ (Icc a b)).toNNReal ∧
      δ 0 = γ a ∧ δ 1 = γ b ∧ δ '' Icc 0 1 = γ '' Icc a b := by
  obtain ⟨σ, hr, hσ⟩ := exists_natural_Icc hab hγ hf
  obtain ⟨φ, h1, h2, h3, h4⟩ := id hr
  set L := (eVariationOn γ (Icc a b)).toReal with hL
  have hL0 : 0 ≤ L := ENNReal.toReal_nonneg
  have hi : (fun t => ((eVariationOn γ (Icc a b)).toNNReal : ℝ) * t + 0) '' Icc 0 1 = Icc 0 L := by
    change (fun t => L * t + 0) '' Icc 0 1 = Icc 0 L
    simp only [add_zero]
    rw [image_mul_Icc_zero hL0 zero_le_one, mul_one]
  have hφa : φ a = 0 := by
    have h5 := h1.image_Icc_of_monotoneOn hab h2
    rw [h3] at h5
    exact ((Icc_eq_Icc_iff hL0).1 h5).1.symm
  have hφb : φ b = L := by
    have h5 := h1.image_Icc_of_monotoneOn hab h2
    rw [h3] at h5
    exact ((Icc_eq_Icc_iff hL0).1 h5).2.symm
  have hδ : HasConstantSpeedOnWith (fun t => σ (L * t + 0)) (Icc 0 1)
      (eVariationOn γ (Icc a b)).toNNReal := by
    rw [← hi] at hσ
    have := HasConstantSpeedOnWith.comp_affine hσ
    rwa [one_mul] at this
  refine ⟨fun t => σ (L * t + 0), ⟨⟨_, Icc 0 1, nonempty_Icc.2 zero_le_one, ordConnected_Icc,
    (HasConstantSpeedOnWith.lipschitzOnWith hδ).continuousOn⟩, rfl, rfl, fun c hc hcI => ?_⟩, hδ,
    ?_, ?_, ?_⟩
  · refine Curve.mk_eq_mk_iff_exists_common.2 ⟨⟨σ, Icc 0 L, nonempty_Icc.2 hL0, ordConnected_Icc,
      (HasConstantSpeedOnWith.lipschitzOnWith hσ).continuousOn⟩, ?_, ?_⟩
    · change IsReparam c.toFun c.dom σ (Icc 0 L)
      rw [hc, hcI]
      exact hr
    · refine ⟨fun t => L * t + 0, by fun_prop, fun s _ t _ hst => ?_, hi, fun _ _ => rfl⟩
      dsimp only
      gcongr
  · have := h4 (left_mem_Icc.2 hab)
    simpa [hφa] using this.symm
  · have := h4 (right_mem_Icc.2 hab)
    simpa [hφb] using this.symm
  · rw [show (fun t => σ (L * t + 0)) = σ ∘ (fun t => L * t + 0) from rfl, image_comp]
    change σ '' ((fun t => ((eVariationOn γ (Icc a b)).toNNReal : ℝ) * t + 0) '' Icc 0 1) = _
    rw [hi, hr.image_eq]

end Natural

/-! ### Length spaces homeomorphic to a segment -/

/-- **A length space that is homeomorphic to a segment is isometric to a segment** (D. Burago,
Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Exercise 2.5.12). The distance is allowed
to be infinite a priori; it is finite because the space is connected. -/
theorem exists_isometryEquiv_Icc_of_homeomorph {X : Type*} [EMetricSpace X] [IsLengthSpace X]
    {a b : ℝ} (hab : a ≤ b) (e : X ≃ₜ Icc a b) : ∃ L : ℝ, 0 ≤ L ∧ Nonempty (X ≃ᵢ Icc 0 L) := by
  have : CompactSpace X := e.symm.compactSpace
  have : PreconnectedSpace (Icc a b) := Subtype.preconnectedSpace isPreconnected_Icc
  have hpre : IsPreconnected (univ : Set X) := by
    rw [← e.symm.surjective.range_eq]
    exact isPreconnected_range e.symm.continuous
  have := LengthStructures.isStrictlyIntrinsic_of_completeSpace (X := X)
  set x := e.symm ⟨a, left_mem_Icc.2 hab⟩ with hx
  set y := e.symm ⟨b, right_mem_Icc.2 hab⟩ with hy
  have hfin : edist x y ≠ ∞ :=
    LengthStructures.edist_ne_top_of_isPreconnected hpre (mem_univ x) (mem_univ y)
  obtain ⟨σ, h0, h1, hσ⟩ := LengthStructures.IsStrictlyIntrinsic.exists_unit_speed hfin
  set L := (edist x y).toReal
  have hL : 0 ≤ L := ENNReal.toReal_nonneg
  let f : Icc 0 L → X := fun t => σ t
  have hf : Isometry f := fun s t => by
    rw [hσ s s.2 t t.2, Subtype.edist_eq, edist_dist, Real.dist_eq]
  -- The shortest path between the ends passes through all points.
  have hsurj : Function.Surjective f := by
    intro z
    have hc : ContinuousOn (fun t => (e (σ t) : ℝ)) (Icc 0 L) := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact continuous_subtype_val.comp (e.continuous.comp hf.continuous)
    obtain ⟨t, ht, htz⟩ := intermediate_value_Icc hL hc (show (e z : ℝ) ∈ _ by
      rw [h0, h1, hx, hy, e.apply_symm_apply, e.apply_symm_apply]
      exact (e z).2)
    exact ⟨⟨t, ht⟩, e.injective (Subtype.ext htz)⟩
  exact ⟨L, hL, ⟨(IsometryEquiv.mk (Equiv.ofBijective f ⟨hf.injective, hsurj⟩) hf).symm⟩⟩

end TopComb.MetricCurves

module

public import TopComb.LengthStructures.Constructions
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Function.JacobianOneDim
import TauCeti.Analysis.Calculus.MetricVariation
import TauCeti.Topology.MetricSpace.Length
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Finsler length structures and conformal length structures

Let `E` be a normed space and let `F : E → E → [0, ∞]` satisfy `F(x, k v) = |k| F(x, v)`. The length
of a piecewise continuously differentiable path `γ` is the integral of `F(γ(t), γ'(t))`. This is a
length structure (`LengthStructure.finsler`). It is compatible with the topology if `F` is bounded
from below by a multiple of the norm near each point, for instance if `F` is a continuous function
with `F(x, v) > 0` for `v ≠ 0` and `E` has finite dimension. For `F(x, v) = f(x) ‖v‖` it is the
conformal length structure with the factor `f` (`LengthStructure.conformal`).

No measurability of `F` is needed for the axioms, because the lower integral is additive with
respect to the domain of integration for all functions.

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, AMS, 2001, Examples 2.2.2, 2.2.4
  and 2.2.5.
-/

@[expose] public section

open Set Filter TauCeti MeasureTheory
open scoped Topology ENNReal NNReal

namespace TopComb.LengthStructures

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {γ δ : ℝ → E} {a b c d : ℝ}

/-! ### Piecewise continuously differentiable paths -/

/-- The path `γ` on `[a, b]` is piecewise continuously differentiable. -/
def IsPiecewiseC1 (γ : ℝ → E) (a b : ℝ) : Prop :=
  Piecewise (fun γ a b => ContDiffOn ℝ 1 γ (Icc a b)) γ a b

theorem isPathClass_isPiecewiseC1 : IsPathClass (IsPiecewiseC1 (E := E)) := by
  refine Piecewise.isPathClass (fun _ _ _ _ h e => h.congr e.symm) (fun _ _ _ _ => contDiffOn_const)
    (fun _ _ _ _ _ h hac _ hdb => h.mono (Icc_subset_Icc hac hdb)) (fun γ α β c d hα h => ?_)
    fun γ c d h => ?_
  · refine h.comp (f := fun t => α * t + β) (by fun_prop) fun t ht => ⟨?_, ?_⟩
    · have := mul_le_mul_of_nonneg_left ht.1 hα.le
      linarith
    · have := mul_le_mul_of_nonneg_left ht.2 hα.le
      linarith
  · exact h.comp (f := fun t => -t) (by fun_prop) fun t ht => ⟨neg_le_neg ht.2, neg_le_neg ht.1⟩

theorem IsPiecewiseC1.continuousOn (h : IsPiecewiseC1 γ a b) : ContinuousOn γ (Icc a b) :=
  Piecewise.continuousOn (fun _ _ _ h => h.continuousOn) h

/-- The length of a piecewise continuously differentiable path is the integral of the norm of the
derivative. -/
theorem IsPiecewiseC1.eVariationOn_eq (h : IsPiecewiseC1 γ a b) :
    eVariationOn γ (Icc a b) = ∫⁻ t in Ioc a b, ‖deriv γ t‖ₑ := by
  induction h with
  | @of a b hab h =>
    rw [eVariationOn_eq_lintegral_enorm_derivWithin h,
      setLIntegral_congr (Ioc_ae_eq_Icc (a := a) (b := b)).symm]
    refine setLIntegral_congr_fun_ae measurableSet_Ioc ?_
    filter_upwards [volume.ae_ne b] with t htb ht
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 (ht.2.lt_of_ne htb))]
  | @trans a c b h h' ih ih' =>
    have h1 := eVariationOn.Icc_add_Icc γ h.le h'.le (mem_univ c)
    simp only [univ_inter] at h1
    rw [← h1, ih, ih', ← Ioc_union_Ioc_eq_Ioc h.le h'.le,
      lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl)]

/-! ### Integrals over intervals -/

/-- If the lower integral of `f` over `(a, b]` is finite, then the integral over `(a, t]` depends
continuously on `t`. -/
theorem continuousOn_lintegral_Ioc {f : ℝ → ℝ≥0∞} (hfin : ∫⁻ t in Ioc a b, f t ≠ ∞) :
    ContinuousOn (fun t => ∫⁻ s in Ioc a t, f s) (Icc a b) := by
  intro t ht
  have hne (s : ℝ) (hs : s ∈ Icc a b) : ∫⁻ r in Ioc a s, f r ≠ ∞ :=
    ne_top_of_le_ne_top hfin (lintegral_mono_set (Ioc_subset_Ioc_right hs.2))
  -- The integral between `t` and `s` tends to `0`.
  have hlim : Tendsto (fun s => ∫⁻ r in uIoc t s, f r ∂(volume.restrict (Ioc a b))) (𝓝 t)
      (𝓝 0) := by
    refine tendsto_setLIntegral_zero hfin ?_
    have h1 : Tendsto (fun s : ℝ => ENNReal.ofReal |s - t|) (𝓝 t) (𝓝 0) := by
      have : Tendsto (fun s : ℝ => ENNReal.ofReal |s - t|) (𝓝 t) (𝓝 (ENNReal.ofReal |t - t|)) :=
        (ENNReal.continuous_ofReal.comp (by fun_prop : Continuous fun s : ℝ => |s - t|)).tendsto t
      simpa using this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le)
      fun s => ?_
    exact (Measure.restrict_apply_le _ _).trans_eq Real.volume_uIoc
  have hsub (p q : ℝ) (hp : p ∈ Icc a b) (hq : q ∈ Icc a b) (hpq : p ≤ q) :
      ∫⁻ r in Ioc a q, f r = (∫⁻ r in Ioc a p, f r) +
        ∫⁻ r in Ioc p q, f r ∂(volume.restrict (Ioc a b)) := by
    rw [Measure.restrict_restrict_of_subset (Ioc_subset_Ioc hp.1 hq.2),
      ← Ioc_union_Ioc_eq_Ioc hp.1 hpq,
      lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl)]
  refine (ENNReal.tendsto_nhds (hne t ht)).2 fun ε hε => ?_
  filter_upwards [nhdsWithin_le_nhds (hlim.eventually_lt_const hε), self_mem_nhdsWithin]
    with s hs hsI
  rcases le_total t s with hts | hst
  · rw [uIoc_of_le hts] at hs
    rw [hsub t s ht hsI hts]
    exact ⟨tsub_le_self.trans le_self_add, add_le_add le_rfl hs.le⟩
  · rw [uIoc_of_ge hst] at hs
    rw [hsub s t hsI ht hst]
    exact ⟨tsub_le_iff_right.2 (add_le_add le_rfl hs.le), le_self_add.trans le_self_add⟩

/-- **Affine changes of the variable** in the integral of `F(γ, γ')`. -/
theorem lintegral_image_affine {F : E → E → ℝ≥0∞} (hF : ∀ x (k : ℝ) v, F x (k • v) = ‖k‖ₑ * F x v)
    (γ : ℝ → E) {α : ℝ} (hα : α ≠ 0) (β : ℝ) {s : Set ℝ} (hs : MeasurableSet s) :
    ∫⁻ t in (fun t => α * t + β) '' s, F (γ t) (deriv γ t) =
      ∫⁻ t in s, F (γ (α * t + β)) (deriv (fun t => γ (α * t + β)) t) := by
  rw [lintegral_image_eq_lintegral_abs_deriv_mul (f' := fun _ => α) hs (fun t _ => by
    simpa using (((hasDerivAt_id t).const_mul α).add_const β).hasDerivWithinAt)
    (fun p _ q _ h => mul_left_cancel₀ hα (add_right_cancel h))]
  refine lintegral_congr fun t => ?_
  have h1 : deriv (fun t => γ (α * t + β)) t = α • deriv γ (α * t + β) := by
    rw [deriv_comp_mul_left α (fun s => γ (s + β)) t, deriv_comp_add_const]
  rw [h1, hF, Real.eNorm_eq_ofReal_abs]

namespace LengthStructure

/-! ### The Finsler length structure -/

/-- **The Finsler length structure** (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric
Geometry*, 2001, Example 2.2.5). For a function `F` with `F(x, k v) = |k| F(x, v)` the length of a
piecewise continuously differentiable path `γ` is the integral of `F(γ(t), γ'(t))`. -/
noncomputable def finsler (F : E → E → ℝ≥0∞) (hF : ∀ x (k : ℝ) v, F x (k • v) = ‖k‖ₑ * F x v) :
    LengthStructure E where
  Adm := IsPiecewiseC1
  len γ a b := ∫⁻ t in Ioc a b, F (γ t) (deriv γ t)
  le_of_adm h := h.le
  continuousOn_of_adm h := h.continuousOn
  adm_congr := isPathClass_isPiecewiseC1.congr
  len_congr {γ δ a b} _ e := by
    refine setLIntegral_congr_fun_ae measurableSet_Ioc ?_
    filter_upwards [volume.ae_ne b] with t htb ht
    have h1 : γ =ᶠ[𝓝 t] δ :=
      e.eventuallyEq_of_mem (Icc_mem_nhds ht.1 (ht.2.lt_of_ne htb))
    rw [h1.deriv_eq, e (Ioc_subset_Icc_self ht)]
  adm_const := isPathClass_isPiecewiseC1.const
  len_const x a b _ := by
    have h0 : F x 0 = 0 := by simpa using hF x 0 0
    simp [h0]
  adm_mono := isPathClass_isPiecewiseC1.mono
  adm_trans := isPathClass_isPiecewiseC1.trans
  adm_comp_affine := isPathClass_isPiecewiseC1.comp_affine
  adm_comp_neg := isPathClass_isPiecewiseC1.comp_neg
  len_add_len _ hab hbc := by
    rw [← Ioc_union_Ioc_eq_Ioc hab hbc,
      lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl)]
  continuousOn_len _ hfin := continuousOn_lintegral_Ioc hfin
  len_comp_affine {γ α β c d} hα _ := by
    rw [← lintegral_image_affine hF γ hα.ne' β measurableSet_Ioc]
    congr 2
    ext t
    refine ⟨?_, fun ht => ⟨(t - β) / α, ⟨?_, ?_⟩, by field_simp; ring⟩⟩
    · rintro ⟨s, hs, rfl⟩
      have h1 := mul_lt_mul_of_pos_left hs.1 hα
      have h2 := mul_le_mul_of_nonneg_left hs.2 hα.le
      exact ⟨by linarith, by linarith⟩
    · rw [lt_div_iff₀ hα]
      linarith [ht.1]
    · rw [div_le_iff₀ hα]
      linarith [ht.2]
  len_comp_neg {γ c d} _ := by
    have h := lintegral_image_affine hF γ (neg_ne_zero.2 one_ne_zero) 0
      (measurableSet_Ioc (a := c) (b := d))
    simp only [neg_mul, one_mul, add_zero] at h
    rw [← h, image_neg_eq_neg, neg_Ioc]
    exact setLIntegral_congr Ico_ae_eq_Ioc

variable {F : E → E → ℝ≥0∞} {hF : ∀ x (k : ℝ) v, F x (k • v) = ‖k‖ₑ * F x v}

theorem finsler_adm_iff : (finsler F hF).Adm γ a b ↔ IsPiecewiseC1 γ a b := Iff.rfl

theorem finsler_len : (finsler F hF).len γ a b = ∫⁻ t in Ioc a b, F (γ t) (deriv γ t) := rfl

/-- **Compatibility with the topology.** The Finsler length structure is compatible with the
topology if `F` is bounded from below by a positive multiple of the norm near each point. -/
theorem isCompatible_finsler
    (h : ∀ x, ∃ c > 0, ∀ᶠ y in 𝓝 x, ∀ v, c * ‖v‖ₑ ≤ F y v) : (finsler F hF).IsCompatible := by
  intro x U hU
  obtain ⟨c, hc, h⟩ := h x
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem hU h)
  refine ⟨c * ENNReal.ofReal r, ENNReal.mul_pos hc.ne' (ENNReal.ofReal_pos.2 hr).ne',
    fun γ a b hγ hx hb => ?_⟩
  have hab := hγ.le
  have hcont : ContinuousOn (fun t => dist (γ t) x) (Icc a b) :=
    (continuous_id.dist continuous_const).comp_continuousOn hγ.continuousOn
  have hrb : r ≤ dist (γ b) x := by
    by_contra hlt
    exact hb (hball (Metric.mem_ball.2 (not_le.1 hlt))).1
  -- The first parameter `T` for which the path is at distance `r` from `x`.
  have hS : IsCompact (Icc a b ∩ (fun t => dist (γ t) x) ⁻¹' Ici r) :=
    isCompact_Icc.of_isClosed_subset
      (hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici) inter_subset_left
  obtain ⟨T, ⟨hT, hTr⟩, hmin⟩ := hS.exists_isLeast ⟨b, right_mem_Icc.2 hab, hrb⟩
  have hin (t : ℝ) (ht : t ∈ Ioc a T) (htT : t ≠ T) : ∀ v, c * ‖v‖ₑ ≤ F (γ t) v := by
    refine (hball (Metric.mem_ball.2 ?_)).2
    by_contra hle
    exact htT (le_antisymm ht.2 (hmin ⟨⟨ht.1.le, ht.2.trans hT.2⟩, not_lt.1 hle⟩))
  have h1 : ENNReal.ofReal r ≤ ∫⁻ t in Ioc a T, ‖deriv γ t‖ₑ := by
    rw [← (isPathClass_isPiecewiseC1.mono hγ le_rfl hT.1 hT.2).eVariationOn_eq]
    refine le_trans ?_
      (eVariationOn.edist_le γ (right_mem_Icc.2 hT.1) (left_mem_Icc.2 hT.1))
    rw [hx, edist_dist]
    exact ENNReal.ofReal_le_ofReal hTr
  calc c * ENNReal.ofReal r ≤ c * ∫⁻ t in Ioc a T, ‖deriv γ t‖ₑ := by gcongr
    _ ≤ ∫⁻ t in Ioc a T, c * ‖deriv γ t‖ₑ := lintegral_const_mul_le _ _
    _ ≤ ∫⁻ t in Ioc a T, F (γ t) (deriv γ t) := by
        refine lintegral_mono_ae ((ae_restrict_iff' measurableSet_Ioc).2 ?_)
        filter_upwards [volume.ae_ne T] with t htT ht using hin t ht htT _
    _ ≤ ∫⁻ t in Ioc a b, F (γ t) (deriv γ t) := lintegral_mono_set (Ioc_subset_Ioc_right hT.2)

/-- On a finite-dimensional space a continuous real function `G` with `G(x, k v) = |k| G(x, v)` and
`G(x, v) > 0` for `v ≠ 0` is bounded from below by a positive multiple of the norm near each
point. In particular this holds if the functions `G(x, ·)` are norms that depend continuously
on `x`. -/
theorem exists_mul_enorm_le_of_continuous [FiniteDimensional ℝ E] {G : E → E → ℝ}
    (hG : Continuous fun p : E × E => G p.1 p.2) (hhom : ∀ x (k : ℝ) v, G x (k • v) = |k| * G x v)
    (hpos : ∀ x v, v ≠ 0 → 0 < G x v) (x : E) :
    ∃ c > 0, ∀ᶠ y in 𝓝 x, ∀ v, c * ‖v‖ₑ ≤ ENNReal.ofReal (G y v) := by
  have := FiniteDimensional.proper ℝ E
  have hK : IsCompact (Metric.closedBall x 1 ×ˢ Metric.sphere (0 : E) 1) :=
    (isCompact_closedBall x 1).prod (isCompact_sphere 0 1)
  obtain ⟨c, hc, h⟩ : ∃ c : ℝ, 0 < c ∧ ∀ p ∈ Metric.closedBall x 1 ×ˢ Metric.sphere (0 : E) 1,
      c ≤ G p.1 p.2 := by
    refine hK.exists_forall_le' hG.continuousOn fun p hp => hpos _ _ ?_
    rintro h0
    simpa [h0] using hp.2
  refine ⟨ENNReal.ofReal c, ENNReal.ofReal_pos.2 hc, ?_⟩
  filter_upwards [Metric.closedBall_mem_nhds x one_pos] with y hy v
  rw [← ofReal_norm, ← ENNReal.ofReal_mul hc.le]
  refine ENNReal.ofReal_le_ofReal ?_
  rcases eq_or_ne v 0 with rfl | hv
  · have := hhom y 0 0
    simp_all
  · have hv' : 0 < ‖v‖ := norm_pos_iff.2 hv
    have h1 := h (y, ‖v‖⁻¹ • v) ⟨hy, by simp [norm_smul, hv'.ne']⟩
    rw [hhom, abs_of_pos (inv_pos.2 hv')] at h1
    calc c * ‖v‖ ≤ ‖v‖⁻¹ * G y v * ‖v‖ := by gcongr
      _ = G y v := by field_simp

/-! ### The conformal length structure -/

/-- **The conformal length structure** with the factor `f` (D. Burago, Y. Burago, S. Ivanov,
*A Course in Metric Geometry*, 2001, Example 2.2.4): the length of a piecewise continuously
differentiable path `γ` is the integral of `f(γ(t)) ‖γ'(t)‖`. -/
noncomputable def conformal (f : E → ℝ≥0∞) : LengthStructure E :=
  finsler (fun x v => f x * ‖v‖ₑ) fun x k v => by rw [eNorm_smul]; ring

theorem conformal_adm_iff {f : E → ℝ≥0∞} : (conformal f).Adm γ a b ↔ IsPiecewiseC1 γ a b := Iff.rfl

theorem conformal_len {f : E → ℝ≥0∞} :
    (conformal f).len γ a b = ∫⁻ t in Ioc a b, f (γ t) * ‖deriv γ t‖ₑ := rfl

/-- The conformal length structure is compatible with the topology if the factor is bounded from
below by a positive number near each point. -/
theorem isCompatible_conformal {f : E → ℝ≥0∞} (h : ∀ x, ∃ c > 0, ∀ᶠ y in 𝓝 x, c ≤ f y) :
    (conformal f).IsCompatible :=
  isCompatible_finsler fun x => by
    obtain ⟨c, hc, h⟩ := h x
    refine ⟨c, hc, ?_⟩
    filter_upwards [h] with y hy v
    gcongr

/-- The conformal length structure with a continuous positive factor is compatible with the
topology. -/
theorem isCompatible_conformal_of_continuous {f : E → ℝ} (hf : Continuous f) (hpos : ∀ x, 0 < f x) :
    (conformal fun x => ENNReal.ofReal (f x)).IsCompatible := by
  refine isCompatible_conformal fun x => ⟨ENNReal.ofReal (f x / 2),
    ENNReal.ofReal_pos.2 (half_pos (hpos x)), ?_⟩
  filter_upwards [hf.continuousAt.eventually_const_lt (half_lt_self (hpos x))] with y hy
  exact ENNReal.ofReal_le_ofReal hy.le

/-- With the factor `1` the length is the length for the norm. -/
theorem conformal_one_len (h : IsPiecewiseC1 γ a b) :
    (conformal fun _ : E => 1).len γ a b = eVariationOn γ (Icc a b) := by
  rw [h.eVariationOn_eq, conformal_len]
  simp only [one_mul]

/-- **Convex regions** (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001,
Example 2.2.2). For a convex subset `A` of a normed space, the infimum of the lengths of the
piecewise continuously differentiable paths in `A` is the distance of the norm. -/
theorem pathEDist_comap_conformal_one_of_convex {A : Set E} (hA : Convex ℝ A) (x y : A) :
    ((conformal fun _ : E => 1).comap ((↑) : A → E)).pathEDist x y = edist x y := by
  refine le_antisymm ?_ (le_pathEDist_iff.2 fun γ a b hγ hx hy => ?_)
  · let σ : ℝ → A := fun t => ⟨AffineMap.lineMap (x : E) y (projIcc (0 : ℝ) 1 zero_le_one t : ℝ),
      hA.lineMap_mem x.2 y.2 (projIcc (0 : ℝ) 1 zero_le_one t).2⟩
    have hσ : EqOn (Subtype.val ∘ σ) (AffineMap.lineMap (x : E) y : ℝ → E) (Icc 0 1) := by
      intro t ht
      simp only [σ, Function.comp_apply, projIcc_of_mem _ ht]
    have h1 : IsPiecewiseC1 (AffineMap.lineMap (x : E) y : ℝ → E) 0 1 := by
      refine .of zero_le_one ?_
      have e : (AffineMap.lineMap (x : E) y : ℝ → E) = fun t => t • ((y : E) - x) + x := by
        ext t
        exact AffineMap.lineMap_apply_module' _ _ _
      rw [e]
      fun_prop
    have h2 : IsPiecewiseC1 (Subtype.val ∘ σ) 0 1 := isPathClass_isPiecewiseC1.congr h1 hσ.symm
    have h3 : ((conformal fun _ : E => 1).comap ((↑) : A → E)).Adm σ 0 1 := by
      refine ⟨Continuous.continuousOn (Continuous.subtype_mk ?_ _), h2⟩
      exact AffineMap.lineMap_continuous.comp (continuous_subtype_val.comp continuous_projIcc)
    have h4 := pathEDist_le_len h3
    rw [comap_len, conformal_one_len h2, eVariationOn.eq_of_eqOn hσ,
      (isGeodesicSegment_lineMap (x : E) y).eVariationOn_eq] at h4
    have e0 : σ 0 = x := Subtype.ext (by simp [σ])
    have e1 : σ 1 = y := Subtype.ext (by simp [σ])
    rwa [e0, e1] at h4
  · have h1 : IsPiecewiseC1 (Subtype.val ∘ γ) a b := hγ.2
    rw [comap_len, conformal_one_len h1, ← hx, ← hy]
    exact eVariationOn.edist_le (Subtype.val ∘ γ) (left_mem_Icc.2 h1.le) (right_mem_Icc.2 h1.le)

end LengthStructure

end TopComb.LengthStructures

module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.MeasureTheory.Measure.Lebesgue.BrunnMinkowski.Basic

/-!
# Superlevel volumes of a concave function

The n-th root of the superlevel volume is concave on any interval where all
the superlevel sets are nonempty. For a function taking values in [0,1], two
layer cake identities give its first and second moments from those volumes.
-/

@[expose] public section

noncomputable section

open MeasureTheory Module Set

open scoped Pointwise

namespace TopComb

variable {ι : Type*} [Fintype ι] {K : Set (ι → ℝ)} {f : (ι → ℝ) → ℝ}

/-- The volume in K where f is at least t. -/
def concaveTail (K : Set (ι → ℝ)) (f : (ι → ℝ) → ℝ) (t : ℝ) : ℝ :=
  volume.real {x ∈ K | t ≤ f x}

theorem concaveTail_nonneg (K : Set (ι → ℝ)) (f : (ι → ℝ) → ℝ) (t : ℝ) :
    0 ≤ concaveTail K f t := measureReal_nonneg

theorem concaveTail_antitone (hKc : IsCompact K) (f : (ι → ℝ) → ℝ) :
    Antitone (concaveTail K f) := by
  intro s t hst
  exact measureReal_mono (fun _ hx => ⟨hx.1, hst.trans hx.2⟩)
    (ne_top_of_le_ne_top hKc.measure_lt_top.ne (measure_mono (sep_subset _ _)))

theorem concaveTail_zero (h0 : ∀ x ∈ K, 0 ≤ f x) : concaveTail K f 0 = volume.real K := by
  unfold concaveTail
  rw [show {x ∈ K | 0 ≤ f x} = K from Set.ext fun x =>
    ⟨fun hx => hx.1, fun hx => ⟨hx, h0 x hx⟩⟩]

theorem concaveTail_eq_zero_of_one_lt (h1 : ∀ x ∈ K, f x ≤ 1) {t : ℝ} (ht : 1 < t) :
    concaveTail K f t = 0 := by
  have he : {x ∈ K | t ≤ f x} = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun x hx => ht.not_ge (hx.2.trans (h1 x hx.1))
  simp [concaveTail, he]

/-- Brunn–Minkowski applied to the superlevel sets of a continuous concave
function attaining 1, in dimension n ≥ 1. -/
theorem concaveOn_concaveTail_rpow [Nonempty ι] (hKc : IsCompact K) (hf : ConcaveOn ℝ K f)
    (hfc : ContinuousOn f K) (hone : ∃ x ∈ K, f x = 1) :
    ConcaveOn ℝ (Icc (0 : ℝ) 1) fun t => concaveTail K f t ^ (Fintype.card ι : ℝ)⁻¹ := by
  obtain ⟨x, hx, he⟩ := hone
  let L := PiLp.continuousLinearEquiv 2 ℝ fun _ : ι => ℝ
  have hL : MeasurePreserving L := PiLp.volume_preserving_ofLp ι
  have hvol (A : Set (ι → ℝ)) : volume.real (L ⁻¹' A) = volume.real A := by
    rw [measureReal_def, hL.measure_preimage_emb L.toHomeomorph.measurableEmbedding,
      measureReal_def]
  have hKc' : IsCompact (L ⁻¹' K) := L.toHomeomorph.isCompact_preimage.2 hKc
  refine ⟨convex_Icc _ _, ?_⟩
  intro s hs t ht c d hc hd hcd
  simp only [smul_eq_mul, concaveTail]
  have hsub : c • (L ⁻¹' {z ∈ K | s ≤ f z}) + d • (L ⁻¹' {z ∈ K | t ≤ f z}) ⊆
      L ⁻¹' {z ∈ K | c * s + d * t ≤ f z} := by
    rintro _ ⟨_, ⟨u, hu, rfl⟩, _, ⟨w, hw, rfl⟩, rfl⟩
    rw [mem_preimage, map_add, map_smul, map_smul]
    refine ⟨hf.1 hu.1 hw.1 hc hd hcd, ?_⟩
    exact (add_le_add (mul_le_mul_of_nonneg_left hu.2 hc)
      (mul_le_mul_of_nonneg_left hw.2 hd)).trans (hf.2 hu.1 hw.1 hc hd hcd)
  have hfin : volume (L ⁻¹' {z ∈ K | c * s + d * t ≤ f z}) ≠ ⊤ :=
    ne_top_of_le_ne_top hKc'.measure_lt_top.ne (measure_mono (preimage_mono (sep_subset _ _)))
  have hm : MeasurableSet {z ∈ K | t ≤ f z} :=
    (hfc.preimage_isClosed_of_isClosed hKc.isClosed (isClosed_Ici (a := t))).measurableSet
  have h := TauCeti.mul_volume_real_rpow_add_mul_volume_real_rpow_le
    (by rw [finrank_euclideanSpace]; exact Fintype.card_ne_zero)
    (A := L ⁻¹' {z ∈ K | s ≤ f z}) (B := L ⁻¹' {z ∈ K | t ≤ f z})
    ⟨L.symm x, by simpa [hx, he] using hs.2⟩ ⟨L.symm x, by simpa [hx, he] using ht.2⟩
    (hm.preimage L.continuous.measurable).nullMeasurableSet hc hd
    (ne_top_of_le_ne_top hfin (measure_mono hsub))
  rw [finrank_euclideanSpace, hvol, hvol] at h
  refine h.trans (Real.rpow_le_rpow measureReal_nonneg ?_ (by positivity))
  exact (measureReal_mono hsub hfin).trans_eq (hvol _)

/-- The first moment as the integral of the superlevel volumes. -/
theorem integral_concaveTail (hKc : IsCompact K) (hfc : ContinuousOn f K)
    (h0 : ∀ x ∈ K, 0 ≤ f x) (h1 : ∀ x ∈ K, f x ≤ 1) {b : ℝ} (hb : 1 ≤ b) :
    (∫ t in Ioc (0 : ℝ) b, concaveTail K f t) = ∫ x in K, f x := by
  have hKm := hKc.isClosed.measurableSet
  have hfi : IntegrableOn f K := hfc.integrableOn_compact hKc
  rw [hfi.integral_eq_integral_Ioc_meas_le (M := b)
    ((ae_restrict_iff' hKm).2 (ae_of_all _ fun x hx => h0 x hx))
    ((ae_restrict_iff' hKm).2 (ae_of_all _ fun x hx => (h1 x hx).trans hb))]
  refine setIntegral_congr_fun measurableSet_Ioc fun t _ => ?_
  rw [measureReal_restrict_apply' hKm, inter_comm]
  rfl

/-- The second moment follows from the layer cake formula with weight 2t. -/
theorem two_mul_integral_mul_concaveTail (hKc : IsCompact K) (hfc : ContinuousOn f K)
    (h0 : ∀ x ∈ K, 0 ≤ f x) (h1 : ∀ x ∈ K, f x ≤ 1) {b : ℝ} (hb : 1 ≤ b) :
    2 * (∫ t in Ioc (0 : ℝ) b, t * concaveTail K f t) = ∫ x in K, (f x) ^ 2 := by
  have hKm := hKc.isClosed.measurableSet
  have hn : 0 ≤ᵐ[volume.restrict K] f :=
    (ae_restrict_iff' hKm).2 (ae_of_all _ fun x hx => h0 x hx)
  have h := lintegral_comp_eq_lintegral_meas_le_mul (g := fun t => 2 * t)
    (volume.restrict K) hn (hfc.aemeasurable hKm)
    (fun t _ => (continuous_const.mul continuous_id).intervalIntegrable _ _)
    ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t ht =>
      mul_nonneg zero_le_two (le_of_lt ht)))
  have hi (y : ℝ) : (∫ t in (0 : ℝ)..y, 2 * t) = y ^ 2 := by
    rw [intervalIntegral.integral_const_mul, integral_id]
    ring
  simp_rw [hi] at h
  have hm : Measurable (fun t => 2 * (t * concaveTail K f t)) :=
    measurable_const.mul (measurable_id.mul (concaveTail_antitone hKc f).measurable)
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] fun t => 2 * (t * concaveTail K f t) :=
    (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t ht =>
      mul_nonneg zero_le_two (mul_nonneg (le_of_lt ht) (concaveTail_nonneg K f t)))
  have hsq : 0 ≤ᵐ[volume.restrict K] fun x => (f x) ^ 2 := ae_of_all _ fun x => sq_nonneg _
  have hcut : (∫ t in Ioi (0 : ℝ), 2 * (t * concaveTail K f t)) =
      ∫ t in Ioc (0 : ℝ) b, 2 * (t * concaveTail K f t) := by
    apply setIntegral_eq_of_subset_of_ae_sdiff_eq_zero nullMeasurableSet_Ioi Ioc_subset_Ioi_self
    refine ae_of_all _ fun t ht => ?_
    have hbt : b < t := lt_of_not_ge fun hle => ht.2 ⟨ht.1, hle⟩
    rw [concaveTail_eq_zero_of_one_lt h1 (hb.trans_lt hbt), mul_zero, mul_zero]
  rw [← integral_const_mul, ← hcut, integral_eq_lintegral_of_nonneg_ae hnn hm.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae hsq ((hfc.pow 2).aestronglyMeasurable hKm), h]
  congr 1
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro t _
  have hfin : volume {x ∈ K | t ≤ f x} ≠ ⊤ :=
    ne_top_of_le_ne_top hKc.measure_lt_top.ne (measure_mono (sep_subset _ _))
  dsimp only
  rw [← mul_assoc, mul_comm, ENNReal.ofReal_mul (concaveTail_nonneg K f t),
    Measure.restrict_apply' hKm, inter_comm, concaveTail, measureReal_def,
    ENNReal.ofReal_toReal hfin]
  rfl

end TopComb

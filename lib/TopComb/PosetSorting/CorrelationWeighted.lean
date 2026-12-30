module

public import TopComb.PosetSorting.OrderWeightedSlices
public import TopComb.Convex.ConcaveEnvelope
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weighted cuts of an order polytope

To bound a quadratic form on weights, impose the lower bound `t * w a` on
every coordinate `a`. Taking an nth root makes the volume concave in `t`.
Comparison at zero with the separate simplex bounds controls the quadratic
coefficient without differentiating a piecewise polynomial.
-/

@[expose] public section
noncomputable section
open Finset MeasureTheory
open scoped Classical Nat

namespace TopComb.PosetSorting.Slice

variable {X : Type*} [Fintype X] (r : X → X → Prop)
    (w : X → ℝ) (hw : ∀ a, w a ∈ Set.Icc (0:ℝ) 1)

private def scale (z : X → ℝ) (a : X) := z a / w a
private def cap (z : X → ℝ) := minCoord {a | 0 < w a} (scale w z)

private theorem cap_concave : ConcaveOn ℝ (orderPolytope r) (cap w) := by
  refine ⟨convex_orderPolytope r, ?_⟩
  intro z _ y _ c d hc hd hcd
  unfold cap
  rw [show scale w (c • z + d • y) = c • scale w z + d • scale w y by
    ext i
    simp only [scale, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring]
  exact (concaveOn_minCoord _ (convex_univ : Convex ℝ (Set.univ : Set (X → ℝ)))).2
    (Set.mem_univ _) (Set.mem_univ _) hc hd hcd

include hw in
private theorem cap_cut {t : ℝ} (ht : t ≤ 1) :
    orderPolytope r ∩ {z | t ≤ cap w z} = orderPolytope r ∩ lowerBounds w t := by
  ext z
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, cap, le_minCoord_iff]
  refine and_congr_right fun hz => ⟨fun h a => ?_, fun h => ⟨ht, ?_⟩⟩
  · rcases (hw a).1.eq_or_lt with ha|ha
    · rw [← ha, mul_zero]; exact (hz.1 a).1
    · exact (le_div_iff₀ ha).mp (h.2 a ha)
  · intro a ha
    exact (le_div_iff₀ ha).mpr (h a)

private def F (t : ℝ) :=
  (Fintype.card X)! * concaveTail (orderPolytope r) (cap w) t

variable [Nonempty X]

include hw in
private theorem F_concave :
    ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) fun t => F r w t ^ (Fintype.card X : ℝ)⁻¹ := by
  have h₁ : cap w 1 = 1 := by
    refine le_antisymm (minCoord_le_one _ _) (le_minCoord_iff.mpr ⟨le_rfl, fun a ha => ?_⟩)
    exact (le_div_iff₀ ha).mpr (by rw [one_mul]; exact (hw a).2)
  have h₂ : Continuous (cap w) := (continuous_minCoord _).comp
    (show Continuous (scale w) by unfold scale; fun_prop)
  have hc := concaveOn_concaveTail_rpow (isCompact_orderPolytope r) (cap_concave r w)
    h₂.continuousOn ⟨1,one_mem_orderPolytope r,h₁⟩
  simpa only [F, Real.mul_rpow (by positivity : (0:ℝ) ≤ (Fintype.card X)!)
      (concaveTail_nonneg _ _ _), Pi.smul_apply, smul_eq_mul] using
    hc.smul (Real.rpow_nonneg (by positivity : (0:ℝ) ≤ (Fintype.card X)!) (Fintype.card X : ℝ)⁻¹)


variable [IsPartialOrder X r]

omit [Nonempty X] in
include hw in
private theorem F_eq {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    F r w t = ∑ s ∈ linearExtensions r,
      (Fintype.card X)! * volume.real (orderPolytope s ∩ lowerBounds w t) := by
  change (Fintype.card X)! * volume.real (orderPolytope r ∩ {z | t ≤ cap w z}) = _
  rw [cap_cut r w hw ht.2, split_volume r (lowerBounds_measurable w t), mul_sum]

include hw in
theorem weighted_bound (hn : 2 ≤ Fintype.card X) :
    (#(linearExtensions r) : ℝ) *
      ((∑ s ∈ linearExtensions r, w (rankAt s 1)^2) -
        ∑ s ∈ linearExtensions r, penalty w s) ≤
      (∑ s ∈ linearExtensions r, w (rankAt s 1))^2 := by
  refine concave_envelope hn (linearExtensions r) (linearExtensions_nonempty r)
    (fun s => w (rankAt s 1)) (F r w) (∑ s ∈ linearExtensions r, penalty w s)
    ((#(linearExtensions r) : ℝ) * (Fintype.card X).choose 3)
    (fun t _ => mul_nonneg (by positivity) (concaveTail_nonneg _ _ _))
    (F_concave r w hw) ?_ ?_
  · intro t ht
    rw [F_eq r w hw ht]
    refine sum_le_sum fun s hs => ?_
    have := (mem_linearExtensions.mp hs).1
    exact simple_upper s w hw ht
  · intro t ht
    rw [F_eq r w hw ht]
    have h := sum_le_sum (s := linearExtensions r) fun s hs => by
      have := (mem_linearExtensions.mp hs).1
      exact simple_lower s w hw hn ht
    rw [sum_sub_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, ← sum_mul, ← mul_sum,
      ← mul_assoc] at h
    exact h

end TopComb.PosetSorting.Slice

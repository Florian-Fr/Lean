module

public import TopComb.WheelPartitions.Triangles

/-!
# Dual ray directions and coordinates of a quartering pair
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace

namespace TopComb.WheelPartitions.Cobweb

variable {μ : Measure Plane} {u : Idx → Plane} {b : Idx → ℝ}

/-- Consecutive linear coordinates. -/
def chart (u : Idx → Plane) (i : Idx) : Plane →ₗ[ℝ] ℝ × ℝ :=
  (innerSL ℝ (u i)).toLinearMap.prod (innerSL ℝ (u (i+1))).toLinearMap

theorem Transverse.bijective (h : Transverse u) (i : Idx) :
    Function.Bijective (chart u i) := by
  have hd : Module.finrank ℝ (ℝ × ℝ) = Module.finrank ℝ Plane := by
    rw [Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace_fin]
  let g := ((LinearMap.fst ℝ ℝ ℝ).smulRight (u i)) +
    ((LinearMap.snd ℝ ℝ ℝ).smulRight (u (i+1)))
  have hg : Function.Surjective g := by
    rw [← LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd,
      ← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨a,b⟩ he
    exact Prod.ext (h i a b he).1 (h i a b he).2
  suffices hin : Function.Injective (chart u i) from
    ⟨hin, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd.symm).mp hin⟩
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro p hp
  obtain ⟨⟨a,b⟩, he⟩ := hg p
  have hp1 : ⟪u i, p⟫ = 0 := congrArg Prod.fst hp
  have hp2 : ⟪u (i+1), p⟫ = 0 := congrArg Prod.snd hp
  change a • u i + b • u (i+1) = p at he
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  conv_lhs => lhs; rw [← he]
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hp1, hp2]
  ring

/-- A common center and ray directions dual to the oriented half-planes. -/
structure Axes (u : Idx → Plane) (b : Four) (w : Plane) (e : Idx → Plane) : Prop where
  center : ∀ i, ⟪u i, w⟫ = b i
  dual : ∀ i, ⟪u i, e i⟫ = 1
  perp : ∀ i, ⟪u (i+1), e i⟫ = 0
  other : ∀ i, ⟪u i, e (i+1)⟫ = 0
  opposite : ∀ i, e (i+2) = -e i
  inj : ∀ i, Function.Injective (chart u i)

theorem Quarters.axes (h : Quarters μ u b) (ha : μ ≪ volume) :
    ∃ w e, Axes u b w e := by
  have ht := h.transverse ha
  obtain ⟨w, hw⟩ := (ht.bijective 0).2 (b 0, b 1)
  choose e he using fun i => (ht.bijective i).2 (1,0)
  have hp (i : Idx) : ⟪u (i+1), e i⟫ = 0 := congrArg Prod.snd (he i)
  refine ⟨w, e, ?_, fun i => congrArg Prod.fst (he i), hp, ?_, ?_,
    fun i => (ht.bijective i).1⟩
  · have h0 : ⟪u 0, w⟫ = b 0 := congrArg Prod.fst hw
    have h1 : ⟪u 1, w⟫ = b 1 := congrArg Prod.snd hw
    intro i
    fin_cases i
    · exact h0
    · exact h1
    · change ⟪u (0+2), w⟫ = b (0+2)
      rw [h.1, h.2.1, inner_neg_left, h0]
    · change ⟪u (1+2), w⟫ = b (1+2)
      rw [h.1, h.2.1, inner_neg_left, h1]
  · intro i
    have he' := hp (i+1)
    rwa [show i+1+1=i+2 by abel, h.1, inner_neg_left, neg_eq_zero] at he'
  · intro i
    apply (ht.bijective (i+2)).1
    rw [he]
    apply Prod.ext
    · change 1 = ⟪u (i+2), -e i⟫
      rw [h.1, inner_neg_right, inner_neg_left, neg_neg]
      exact (congrArg Prod.fst (he i)).symm
    · change 0 = ⟪u (i+2+1), -e i⟫
      rw [show i+2+1=i+1+2 by abel, h.1, inner_neg_right, inner_neg_left, neg_neg, hp]

namespace Axes

variable {w : Plane} {e : Idx → Plane} (h : Axes u b w e)
include h

theorem transverse : Transverse e := by
  intro i x y he
  have hh (j : Idx) := congrArg (fun v => ⟪u j, v⟫) he
  constructor
  · simpa only [inner_add_right, real_inner_smul_right, h.dual, h.other,
      inner_zero_right, mul_one, mul_zero, add_zero] using hh i
  · simpa only [inner_add_right, real_inner_smul_right, h.dual, h.perp,
      inner_zero_right, mul_one, mul_zero, zero_add] using hh (i+1)

theorem eval (i : Idx) (s t : ℝ) :
    side u b i (w + s • e i + t • e (i+1)) = s ∧
    side u b (i+1) (w + s • e i + t • e (i+1)) = t := by
  simp [side, inner_add_right, real_inner_smul_right, h.dual, h.other, h.perp, h.center]

theorem reconstruct (i : Idx) (p : Plane) :
    w + side u b i p • e i + side u b (i+1) p • e (i+1) = p := by
  apply h.inj i
  exact Prod.ext (sub_left_inj.mp (h.eval i _ _).1) (sub_left_inj.mp (h.eval i _ _).2)

end Axes
end TopComb.WheelPartitions.Cobweb

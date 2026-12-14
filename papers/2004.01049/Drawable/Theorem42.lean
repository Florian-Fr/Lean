module

public import Drawable.Curvature

/-! # Regions bounded by curves of small curvature

Theorem 4.2 of arXiv:2004.01049: the closed region bounded by a `C²` Jordan loop, parametrized
by arc length, with signed curvature strictly between `-1` and `1` is locally drawable and
locally closed-disk drawable. The same holds for the open region.
-/

@[expose] public section

noncomputable section

open Set

namespace Drawable

/-- Theorem 4.2 of arXiv:2004.01049: the closed region bounded by a `C²` Jordan loop
parametrized by arc length with signed curvature strictly between `-1` and `1` is locally
drawable and locally closed-disk drawable. -/
theorem theorem_4_2 {γ : ℝ → P} (hγ : IsJordanLoop γ) (hC2 : ContDiff ℝ 2 γ)
    (hunit : ∀ s, ‖deriv γ s‖ = 1) (hκ : ∀ s, |curv γ s| < 1) :
    LocallyDrawable (closure (interiorRegion γ)) ∧
      LocallyDrawableLe (closure (interiorRegion γ)) := by
  obtain ⟨-, L, hL, hper, -⟩ := id hγ
  have hR := hasRollingDisks_of_contDiff hL hper hC2 hunit hκ
  have h := locallyDrawable_of_hasRollingDisks hγ (hC2.of_le (by norm_num)) hunit hR
  exact ⟨h.2.2.1, h.2.2.2⟩

/-- The open region in Theorem 4.2 of arXiv:2004.01049 is locally drawable and locally
closed-disk drawable as well. -/
theorem theorem_4_2_open {γ : ℝ → P} (hγ : IsJordanLoop γ) (hC2 : ContDiff ℝ 2 γ)
    (hunit : ∀ s, ‖deriv γ s‖ = 1) (hκ : ∀ s, |curv γ s| < 1) :
    LocallyDrawable (interiorRegion γ) ∧ LocallyDrawableLe (interiorRegion γ) := by
  obtain ⟨-, L, hL, hper, -⟩ := id hγ
  have hR := hasRollingDisks_of_contDiff hL hper hC2 hunit hκ
  have h := locallyDrawable_of_hasRollingDisks hγ (hC2.of_le (by norm_num)) hunit hR
  exact ⟨h.1, h.2.1⟩

end Drawable

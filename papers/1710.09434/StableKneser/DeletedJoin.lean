import TopComb.Kneser.SphereTransfer

/-!
# The deleted-join sphere map

Theorem 5.4 of arXiv:1710.09434, for a continuous map on the smaller deleted join.
-/

noncomputable section

open TopComb Metric

namespace StableKneser

/-- Theorem 5.4 of arXiv:1710.09434: a free linear sphere map on the smaller deleted join
extends, with the color representation, to a free sphere of dimension `N + (r - 1) * c`. -/
theorem theorem_5_4 {r c n N : ℕ} (hr : r.Prime)
    (ρ : Multiplicative (ZMod r) →*
      (EuclideanSpace ℝ (Fin (N + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (N + 1))))
    (hρ : FreeLinearSphereAction ρ) {K L : Cx n}
    (hKL : K.faces ⊆ L.faces) (hc : KGColorable r c K L)
    (f : (Fin r → Fin (n + 1) → ℝ) → EuclideanSpace ℝ (Fin (N + 1)))
    (hf : ContinuousOn f (deletedJoin r K))
    (hfs : ∀ z ∈ deletedJoin r K, ‖f z‖ = 1)
    (he : ∀ g z, z ∈ deletedJoin r K →
      f (tupAct (cyclicLabelPerm hr.pos g) z) = ρ g (f z)) :
    ∃ (τ : Multiplicative (ZMod r) →*
        (sphere (0 : EuclideanSpace ℝ (Fin (N + (r - 1) * c + 1))) 1 ≃ₜ
          sphere (0 : EuclideanSpace ℝ (Fin (N + (r - 1) * c + 1))) 1))
      (F : deletedJoin r L →
        sphere (0 : EuclideanSpace ℝ (Fin (N + (r - 1) * c + 1))) 1),
      (∀ g x, τ g x = x → g = 1) ∧ Continuous F ∧
        ∀ g z, F (cyclicDeletedJoinAction hr.pos L g z) = τ g (F z) :=
  exists_deletedJoin_sphereMap hr ρ hρ hKL hc f hf hfs he

end StableKneser

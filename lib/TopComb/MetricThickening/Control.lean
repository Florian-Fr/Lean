module

public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Linear control of bounded continuous functions near a finite set

At a finite set of base points, a bounded continuous function has a common estimate
`|f x - f y| ≤ ε + K dist x y`. The estimate separates nearby points, controlled by
continuity, from distant points, controlled by boundedness.
-/

noncomputable section

namespace TopComb.FiniteProbability

variable {X : Type*} [MetricSpace X]

/-- A common approximate Lipschitz estimate around finitely many base points. -/
theorem exists_linear_control {f : X → ℝ} (hf : Continuous f) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ x, |f x| ≤ C) (s : Finset X) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x ∈ s, ∀ y, |f x - f y| ≤ ε + K * dist x y := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, le_rfl, by simp⟩
  | @insert x s _ ih =>
    obtain ⟨K, hK, hKs⟩ := ih
    obtain ⟨δ, hδ, hcont⟩ := Metric.continuous_iff.mp hf x ε hε
    let L := 2 * C / δ
    have hL : 0 ≤ L := div_nonneg (mul_nonneg (by norm_num) hC) hδ.le
    have hLδ : L * δ = 2 * C := div_mul_cancel₀ _ (ne_of_gt hδ)
    have hx (y : X) : |f x - f y| ≤ ε + L * dist x y := by
      by_cases hxy : dist x y < δ
      · have hc : |f x - f y| < ε := by
          simpa only [Real.dist_eq, abs_sub_comm] using
            hcont y (show dist y x < δ by simpa only [dist_comm] using hxy)
        exact hc.le.trans (le_add_of_nonneg_right (mul_nonneg hL dist_nonneg))
      · have hd := mul_le_mul_of_nonneg_left (le_of_not_gt hxy) hL
        rw [hLδ] at hd
        have hab : |f x - f y| ≤ 2 * C :=
          (abs_sub (f x) (f y)).trans (by linarith [hb x, hb y])
        exact hab.trans (hd.trans (le_add_of_nonneg_left hε.le))
    refine ⟨max K L, hK.trans (le_max_left _ _), ?_⟩
    intro y hy z
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact (hx z).trans (add_le_add le_rfl
        (mul_le_mul_of_nonneg_right (le_max_right K L) dist_nonneg))
    · exact (hKs y hy z).trans (add_le_add le_rfl
        (mul_le_mul_of_nonneg_right (le_max_left K L) dist_nonneg))

end TopComb.FiniteProbability

module

public import TopComb.OddMaps.RipsUpper
public import ProjectiveCodes.Rips

@[expose] public section

/-!
# The topological route through Vietoris–Rips complexes

Theorem 4 of arXiv:2106.14677 for the weak geometric realization of the sphere's
Vietoris–Rips complex. Together with its lower coindex bound, it gives a second,
topological proof of Theorem 1. These statements make no identification between
the weak realization and the paper's Wasserstein metric thickening.
-/

noncomputable section
open TopComb TopComb.Rips TopComb.OddMaps

namespace ProjectiveCodes

/-- Theorem 4 of arXiv:2106.14677 for the Vietoris–Rips complex of the sphere, including
scale zero. -/
theorem theorem_4_vr {d n : ℕ} (hn : 1 ≤ n) {δ : ℝ}
    (h₀ : 0 ≤ δ) (hδ : δ < Real.pi) (V : Submodule ℝ C(S d, ℝ))
    (hodd : ∀ f ∈ V, ∀ x, f (-x) = -f x) (hdim : Module.finrank ℝ V = n)
    (hpos : ∀ A : Set (S d), (∀ a ∈ A, ∀ b ∈ A, θ a b ≤ δ) →
      ∃ f ∈ V, ∀ a ∈ A, 0 < f a) :
    IndexLE (action (whole d) hδ h₀) (n-1) := by
  let : Module.Finite ℝ V := Module.finite_of_finrank_pos (by omega)
  exact rips_indexLE_of_positive h₀ hδ V (by omega) hodd hpos

/-- Theorem 1 of arXiv:2106.14677 by the paper's route: the coindex lower bound and the
positive-test upper bound, for Vietoris–Rips complexes. -/
theorem theorem_1_vr {d n : ℕ} (hn : 1 ≤ n) (V : Submodule ℝ C(S d, ℝ))
    (hodd : ∀ f ∈ V, ∀ x, f (-x) = -f x) (hdim : Module.finrank ℝ V = n) :
    ∃ A : Set (S d), (∀ a ∈ A, ∀ b ∈ A, θ a b ≤ Real.pi - projCode d (n+1)) ∧
      ∀ f ∈ V, ¬ ∀ a ∈ A, 0 < f a := by
  classical
  by_cases hp : 0 < projCode d (n+1)
  · have h₀ : 0 ≤ Real.pi - projCode d (n+1) := by
      have := projCode_le_pi_div_two d (show 2 ≤ n+1 by omega)
      linarith [Real.pi_pos]
    have hδ : Real.pi - projCode d (n+1) < Real.pi := by linarith
    by_contra h
    push Not at h
    have hlo := (theorem_2_vr hn h₀ hδ le_rfl).le_index
    have hhi := (theorem_4_vr hn h₀ hδ V hodd hdim h).index_le (r := (n : ℝ)-1)
      (by rw [Nat.cast_sub hn, Nat.cast_one])
    have hbad := WithTop.coe_le_coe.mp (hlo.trans hhi)
    linarith
  · have hz : projCode d (n+1) = 0 := le_antisymm (le_of_not_gt hp) (projCode_nonneg d _)
    obtain ⟨x⟩ := sphere_nonempty d
    refine ⟨Set.univ, ?_, fun f hf hpos => ?_⟩
    · intro a _ b _
      simpa only [θ, hz, sub_zero] using InnerProductGeometry.angle_le_pi a.val b.val
    · have hx := hpos x (Set.mem_univ _)
      have hnx := hpos (-x) (Set.mem_univ _)
      rw [hodd f hf x] at hnx
      linarith

end ProjectiveCodes

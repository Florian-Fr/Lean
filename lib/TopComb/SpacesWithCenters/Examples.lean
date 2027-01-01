module

public import TopComb.SpacesWithCenters.Finiteness

/-!
# The constants for `λ = 1/2`, `λ = 3/4` and `λ = 1/√2`

The reconstruction and stability theorems for the three values of `λ` in the examples of
R. Komendarczyk, *Homotopy stability and Vietoris–Rips reconstruction for spaces with centers*,
arXiv:2612.46767. Every statement is about a space with `λ`-centers below `D₀`.

* `λ = 1/2` (the value for metric graphs, with `D₀ = ℓ(G)/3`, Example 8.1): Corollary 6.4 needs
  `η ≤ β/6` and `β + 2η < D₀`; Corollary 6.5 gives stability for `d_GH < ℓ₀/24`.
* `λ = 3/4` (the value for spaces with curvature `≤ κ`, with `D₀ = Δ(X)`, Example 8.3):
  Corollary 6.4 with `η = ξ β` needs `ξ ≤ 1/14` and `(1 + 2ξ) β < Δ`; stability for
  `d_GH < Δ/16`.
* `λ = 1/√2` (the value for CAT(0) spaces, Example 8.4): Corollary 6.4 needs
  `η ≤ (√2 - 1)/(2 (√2 + 1)) · β`, a constant between `0.085` and `0.086`.
* Samples inside the space (Theorem 9.1, Remark 9.2): `η ≤ β/4` for `λ = 1/2` and `η ≤ β/8` for
  `λ = 3/4`.
-/

@[expose] public section

noncomputable section

open Metric AbstractSimplicialComplex GromovHausdorff

namespace TopComb.SpacesWithCenters.HasCenters

universe u v

variable {X : Type u} [MetricSpace X] {D₀ : ℝ} {S : Type v} [MetricSpace S]

/-- Example 8.1 of arXiv:2612.46767: Corollary 6.4 for `λ = 1/2`. -/
theorem nonempty_homotopyEquiv_of_areClose_half (h : HasCenters X (1 / 2) D₀)
    (hX : HasRipsModelBelow X D₀) {η R β : ℝ} (hη : 0 ≤ η) (hS : AreClose η R X S) (hβ : 0 < β)
    (hβR : β ≤ R) (hD : β + 2 * η < D₀) (hηβ : η ≤ β / 6) :
    Nonempty (ContinuousMap.HomotopyEquiv (Realization (ripsComplex S hβ)) X) :=
  h.nonempty_homotopyEquiv_of_areClose hX hη hS hβ hβR hD (by linarith)

/-- Example 8.1 of arXiv:2612.46767: Corollary 6.5 for `λ = 1/2` and `D₀ = ℓ₀ / 3`. -/
theorem nonempty_homotopyEquiv_of_ghDist_lt_half {X' : Type v} [MetricSpace X'] [CompactSpace X]
    [Nonempty X] [CompactSpace X'] [Nonempty X'] {l : ℝ} (h : HasCenters X (1 / 2) (l / 3))
    (h' : HasCenters X' (1 / 2) (l / 3)) (hXX' : ghDist X X' < l / 24) :
    Nonempty (ContinuousMap.HomotopyEquiv X X') :=
  h.nonempty_homotopyEquiv_of_ghDist_lt h' (by linarith)

/-- Example 8.3 of arXiv:2612.46767: Corollary 6.4 for `λ = 3/4`, `η = ξ β` and `R = β`. -/
theorem nonempty_homotopyEquiv_of_areClose_threeQuarters (h : HasCenters X (3 / 4) D₀)
    (hX : HasRipsModelBelow X D₀) {ξ β : ℝ} (hξ : 0 ≤ ξ) (hξ' : ξ ≤ 1 / 14) (hβ : 0 < β)
    (hS : AreClose (ξ * β) β X S) (hD : (1 + 2 * ξ) * β < D₀) :
    Nonempty (ContinuousMap.HomotopyEquiv (Realization (ripsComplex S hβ)) X) :=
  h.nonempty_homotopyEquiv_of_areClose hX (mul_nonneg hξ hβ.le) hS hβ le_rfl (by linarith)
    (by nlinarith)

/-- Example 8.3 of arXiv:2612.46767: Corollary 6.5 for `λ = 3/4`. -/
theorem nonempty_homotopyEquiv_of_ghDist_lt_threeQuarters {X' : Type v} [MetricSpace X']
    [CompactSpace X] [Nonempty X] [CompactSpace X'] [Nonempty X'] (h : HasCenters X (3 / 4) D₀)
    (h' : HasCenters X' (3 / 4) D₀) (hXX' : ghDist X X' < D₀ / 16) :
    Nonempty (ContinuousMap.HomotopyEquiv X X') :=
  h.nonempty_homotopyEquiv_of_ghDist_lt h' (by linarith)

/-- Example 8.4 of arXiv:2612.46767: Corollary 6.4 for `λ = 1/√2`. -/
theorem nonempty_homotopyEquiv_of_areClose_one_div_sqrt_two (h : HasCenters X (1 / √2) D₀)
    (hX : HasRipsModelBelow X D₀) {η R β : ℝ} (hη : 0 ≤ η) (hS : AreClose η R X S) (hβ : 0 < β)
    (hβR : β ≤ R) (hD : β + 2 * η < D₀) (hηβ : η ≤ (√2 - 1) / (2 * (√2 + 1)) * β) :
    Nonempty (ContinuousMap.HomotopyEquiv (Realization (ripsComplex S hβ)) X) := by
  have h2 : 0 < √2 := by positivity
  refine h.nonempty_homotopyEquiv_of_areClose hX hη hS hβ hβR hD ?_
  calc 2 * (1 + 1 / √2) * η ≤ 2 * (1 + 1 / √2) * ((√2 - 1) / (2 * (√2 + 1)) * β) :=
        mul_le_mul_of_nonneg_left hηβ (by positivity)
    _ = (1 - 1 / √2) * β := by
        field_simp

/-- The numerical value of the constant in Example 8.4 of arXiv:2612.46767, about `0.086`. -/
theorem abs_constant_one_div_sqrt_two_sub_le :
    |(√2 - 1) / (2 * (√2 + 1)) - 0.086| ≤ 0.0005 := by
  have h1 : √2 < 1.4143 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have h2 : 1.4142 < √2 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have h3 : 0 < 2 * (√2 + 1) := by positivity
  rw [abs_le]
  constructor
  · rw [neg_le_sub_iff_le_add, ← sub_le_iff_le_add, le_div_iff₀ h3]
    linarith
  · rw [sub_le_iff_le_add, div_le_iff₀ h3]
    linarith

/-- Remark 9.2 of arXiv:2612.46767: Theorem 9.1 for `λ = 1/2`. -/
theorem nonempty_homotopyEquiv_of_subset_half (h : HasCenters X (1 / 2) D₀)
    (hX : HasRipsModelBelow X D₀) {A : Set X} {η β : ℝ} (hη : 0 < η)
    (hA : ∀ x, ∃ a ∈ A, dist x a ≤ η) (hβ : 0 < β) (hηβ : η ≤ β / 4) (hD : β + 2 * η < D₀) :
    Nonempty (ContinuousMap.HomotopyEquiv (Realization (ripsComplex A hβ)) X) :=
  h.nonempty_homotopyEquiv_of_subset hX hη hA hβ (by linarith) hD

/-- Remark 9.2 of arXiv:2612.46767: Theorem 9.1 for `λ = 3/4`. -/
theorem nonempty_homotopyEquiv_of_subset_threeQuarters (h : HasCenters X (3 / 4) D₀)
    (hX : HasRipsModelBelow X D₀) {A : Set X} {η β : ℝ} (hη : 0 < η)
    (hA : ∀ x, ∃ a ∈ A, dist x a ≤ η) (hβ : 0 < β) (hηβ : η ≤ β / 8) (hD : β + 2 * η < D₀) :
    Nonempty (ContinuousMap.HomotopyEquiv (Realization (ripsComplex A hβ)) X) :=
  h.nonempty_homotopyEquiv_of_subset hX hη hA hβ (by linarith) hD

end TopComb.SpacesWithCenters.HasCenters

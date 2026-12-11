module

public import TopComb.MW.LinearFrame.SurgeryData

@[expose] public section

/-!
# The relative local model lemma

The annulus is part of the input. Its terminal collar must be the specified fibre ray in
the fixed sheet and the earlier half-open annulus must miss the entire model box.
-/

namespace TopComb.MW

open LinearFrame

/-- The pointwise conclusion of LML for a specified surgery datum and annulus. -/
def HasRelativeLocalModel {d ni nr k : ℕ} (D : SurgeryData d ni nr k)
    (A : (Fin (k + 1) → ℝ) × ℝ → Fin nr → ℝ) : Prop :=
  ∃ Θ ΘQ ψ ρ, LMLFConclusion D Θ ΘQ ψ ρ ∧
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 4 ∧
      -- (R1) the end collar of `A` is a fibre ray of the tube (through the twist `ρ` of (Θ2))
      (∀ x : CubeBd (k + 1), ∀ t ∈ Set.Icc (0 : ℝ) 2,
        ΘQ ((x : Fin (k + 1) → ℝ), t • (fun _ => (1 : ℝ)), 0) =
          A ((ρ.toHomeomorph x : Fin (k + 1) → ℝ), 1 - ε * t)) ∧
      -- (R2) the model misses the rest of `A`
      Disjoint (Θ '' modelBox k D.q' D.ca D.β)
        ((fun p => (A p, (0 : Fin (d - nr) → ℝ))) '' (CubeBd (k + 1) ×ˢ Set.Ico 0 (1 - 2 * ε)))

/-- **LML(k)**, with the push-off collar. Every surgery datum with `2k + 3 ≤ nᵢ + n_r − d` and
`d − n_r ≤ q′` has a fiberwise local model (`LMLFConclusion`). Given in addition a PL embedded
annulus `A` in `M ∩ int I^{n_r}` ending at the sphere `u` and missing the obstacle off its other
end, the model can be chosen so that
* (R1) the end collar of `A` is the ray of `ŷ₁ = (1, …, 1)` in the tube, and
* (R2) the model misses the rest of `A`. -/
def LMLInput (k : ℕ) : Prop :=
  ∀ {d ni nr : ℕ} (D : SurgeryData d ni nr k),
    2 * k + 3 ≤ ni + nr - d → d - nr ≤ D.q' →
  ∀ A : (Fin (k + 1) → ℝ) × ℝ → Fin nr → ℝ,
    TauCeti.IsPiecewiseAffineOn A (CubeBd (k + 1) ×ˢ Set.Icc 0 1) →
    Set.InjOn A (CubeBd (k + 1) ×ˢ Set.Icc 0 1) →
    (∀ x ∈ CubeBd (k + 1), A (x, 1) = D.u x) →
    Set.MapsTo A (CubeBd (k + 1) ×ˢ Set.Icc 0 1) (D.M ∩ Metric.ball 0 1) →
    (∀ p ∈ CubeBd (k + 1) ×ˢ Set.Ioc (0 : ℝ) 1, (A p, (0 : Fin (d - nr) → ℝ)) ∉ D.Ξ) →
    HasRelativeLocalModel D A

end TopComb.MW

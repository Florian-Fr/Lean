module

public import QuantifyingDiscontinuity.Tverberg
public import QuantifyingDiscontinuity.RepresentationTwo

@[expose] public section

/-!
# The critical thickening scale for two factors

The exact critical scale in Lemma 4.8 of arXiv:2511.07636 is the regular-simplex angle when
there are two factors. The lower bound follows from the prime-power obstruction, and the
upper bound is realized by an equivariant map at that angle.
-/

noncomputable section

open Set TopComb TopComb.Discontinuity

namespace QuantifyingDiscontinuity

/-- Lemma 4.8 of arXiv:2511.07636, the exact value for `r = 2`. -/
theorem lemma_4_8_two {d : ℕ} (hd : 1 ≤ d) :
    sInf {ρ : ℝ | 0 ≤ ρ ∧
      ∃ g : C(X 2 (d + 1) (d + 1), MetricThickening (AngSphere (SumZero 2 d)) ρ),
        ∀ π x, g (deletedPerm π x) = thickeningPerm π (g x)} =
      Real.arccos (-1 / (d : ℝ)) := by
  have hmem : Real.arccos (-1 / (d : ℝ)) ∈ {ρ : ℝ | 0 ≤ ρ ∧
      ∃ g : C(X 2 (d + 1) (d + 1), MetricThickening (AngSphere (SumZero 2 d)) ρ),
        ∀ π x, g (deletedPerm π x) = thickeningPerm π (g x)} :=
    ⟨Real.arccos_nonneg _, exists_equivariant_thickening_two hd⟩
  have hbd : BddBelow {ρ : ℝ | 0 ≤ ρ ∧
      ∃ g : C(X 2 (d + 1) (d + 1), MetricThickening (AngSphere (SumZero 2 d)) ρ),
        ∀ π x, g (deletedPerm π x) = thickeningPerm π (g x)} :=
    ⟨0, fun ρ hρ => hρ.1⟩
  apply le_antisymm (csInf_le hbd hmem)
  apply le_csInf ⟨_, hmem⟩
  intro ρ hρ
  by_contra h
  have hsmall : ρ < tverbergAngle 2 d := by
    simpa [tverbergAngle] using lt_of_not_ge h
  have hno := lemma_4_8_le Nat.prime_two.isPrimePow hd hsmall
  have hN : (2 - 1) * (d + 1) = d + 1 := by omega
  rw [hN] at hno
  exact hno hρ.2

end QuantifyingDiscontinuity

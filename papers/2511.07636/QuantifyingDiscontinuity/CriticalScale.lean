module

public import QuantifyingDiscontinuity.Tverberg
public import QuantifyingDiscontinuity.RepresentationTwo
public import QuantifyingDiscontinuity.RegularSimplex

@[expose] public section

/-!
# The critical thickening scale for two factors and for `d = 1`

The exact critical scale in Lemma 4.8 of arXiv:2511.07636 is the regular-simplex angle when
there are two factors, and when `d = 1`. The lower bound follows from the prime-power
obstruction, and the upper bound is realized by an equivariant map at that angle: for two
factors from the deleted square of the simplex, for `d = 1` by a constant map at the uniform law
on an `𝔖_r`-invariant regular simplex.
-/

noncomputable section

open Set TopComb TopComb.Discontinuity

namespace QuantifyingDiscontinuity

/-- The scales `ρ ≥ 0` at which the deleted product `X r N N` has an `𝔖_r`-map into the
thickening of the angular sphere of `W_r^{⊕d}`. -/
def equivariantScales (r N d : ℕ) : Set ℝ :=
  {ρ : ℝ | 0 ≤ ρ ∧
    ∃ g : C(X r N N, MetricThickening (AngSphere (SumZero r d)) ρ),
      ∀ π x, g (deletedPerm π x) = thickeningPerm π (g x)}

/-- If the scale `ρ₀ ≥ 0` admits an `𝔖_r`-map and no smaller scale does, the infimum of the
scales is `ρ₀`. -/
theorem sInf_equivariantScales_eq {r N d : ℕ} {ρ₀ : ℝ} (hρ₀ : 0 ≤ ρ₀)
    (hex : ∃ g : C(X r N N, MetricThickening (AngSphere (SumZero r d)) ρ₀),
      ∀ π x, g (deletedPerm π x) = thickeningPerm π (g x))
    (hlt : ∀ ρ < ρ₀, ¬ ∃ g : C(X r N N, MetricThickening (AngSphere (SumZero r d)) ρ),
      ∀ π x, g (deletedPerm π x) = thickeningPerm π (g x)) :
    sInf (equivariantScales r N d) = ρ₀ :=
  IsLeast.csInf_eq ⟨⟨hρ₀, hex⟩, fun ρ hρ => not_lt.mp fun h => hlt ρ h hρ.2⟩

/-- Lemma 4.8 of arXiv:2511.07636, the exact value for `r = 2`. -/
theorem lemma_4_8_two {d : ℕ} (hd : 1 ≤ d) :
    sInf {ρ : ℝ | 0 ≤ ρ ∧
      ∃ g : C(X 2 (d + 1) (d + 1), MetricThickening (AngSphere (SumZero 2 d)) ρ),
        ∀ π x, g (deletedPerm π x) = thickeningPerm π (g x)} =
      Real.arccos (-1 / (d : ℝ)) := by
  refine sInf_equivariantScales_eq (Real.arccos_nonneg _) (exists_equivariant_thickening_two hd)
    fun ρ hρ => ?_
  have hno := lemma_4_8_le Nat.prime_two.isPrimePow hd (ρ := ρ) (by simpa [tverbergAngle] using hρ)
  have hN : (2 - 1) * (d + 1) = d + 1 := by omega
  rwa [hN] at hno

/-- Lemma 4.8 of arXiv:2511.07636, the exact value for `d = 1`: for a prime power `r` the
infimum of the scales is `r_{r−2} = arccos(−1/(r − 1))`. -/
theorem lemma_4_8_one {r : ℕ} (hpp : IsPrimePow r) :
    sInf {ρ : ℝ | 0 ≤ ρ ∧
      ∃ g : C(X r ((r - 1) * 2) ((r - 1) * 2), MetricThickening (AngSphere (SumZero r 1)) ρ),
        ∀ π x, g (deletedPerm π x) = thickeningPerm π (g x)} =
      Real.arccos (-1 / ((r : ℝ) - 1)) := by
  refine sInf_equivariantScales_eq (Real.arccos_nonneg _)
    (exists_equivariant_thickening_one hpp.two_le) fun ρ hρ => ?_
  have hcast : ((1 * (r - 1) : ℕ) : ℝ) = (r : ℝ) - 1 := by
    rw [one_mul, Nat.cast_sub hpp.one_lt.le, Nat.cast_one]
  exact lemma_4_8_le hpp le_rfl (by rwa [tverbergAngle, hcast])

end QuantifyingDiscontinuity

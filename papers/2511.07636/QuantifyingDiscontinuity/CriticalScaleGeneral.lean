module

public import QuantifyingDiscontinuity.CriticalSphereTransport
public import QuantifyingDiscontinuity.ThickeningExtension

@[expose] public section

/-!
# The critical thickening scale for prime powers

At the regular-simplex angle the sphere thickening is sufficiently connected to extend over
the free staircase triangulation of the deleted product. For prime powers the obstruction at
every smaller scale then gives the exact value in Lemma 4.8 of arXiv:2511.07636.
-/

noncomputable section

open TopComb TopComb.Discontinuity

namespace QuantifyingDiscontinuity

/-- The regular-simplex angle admits an equivariant map for every `r ≥ 2` and `d ≥ 1`. -/
theorem tverbergAngle_mem_equivariantScales {r d : ℕ} (hr : 2 ≤ r) (hd : 1 ≤ d) :
    tverbergAngle r d ∈ equivariantScales r ((r - 1) * (d + 1)) d := by
  have hdim : (r - 1) * (d + 1) + 1 - r = d * (r - 1) := by
    rw [Nat.mul_succ, Nat.mul_comm (r - 1) d]
    omega
  refine mem_equivariantScales_of_isConnBelow (by omega) (Real.arccos_nonneg _) ?_
  rw [hdim]
  exact (isConnBelow_tverbergThickening hr hd).mono (Nat.le_succ _)

/-- The exact critical scale in Lemma 4.8 for every prime power and `d ≥ 1`. -/
theorem lemma_4_8 {r d : ℕ} (hpp : IsPrimePow r) (hd : 1 ≤ d) :
    sInf (equivariantScales r ((r - 1) * (d + 1)) d) = tverbergAngle r d := by
  have hmem := tverbergAngle_mem_equivariantScales hpp.two_le hd
  exact sInf_equivariantScales_eq hmem.1 hmem.2 fun ρ hρ => lemma_4_8_le hpp hd hρ

end QuantifyingDiscontinuity

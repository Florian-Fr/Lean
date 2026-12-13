module

public import TopComb.Discontinuity.Normalization

/-!
# Radial normalization and the modulus of discontinuity

Lemmas 4.10 and 4.11 of arXiv:2511.07636 relate vector distances to distances between their
normalizations and compare the corresponding moduli of discontinuity. The infimum of the
norms is a real number, with value zero when the domain is empty.
-/

@[expose] public section

noncomputable section

open TopComb.Rips TopComb.Discontinuity
open scoped ENNReal

namespace QuantifyingDiscontinuity

variable {X E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Lemma 4.10 of arXiv:2511.07636. -/
theorem lemma_4_10 {x y : E} (hx : x ≠ 0) (hy : y ≠ 0) :
    min ‖x‖ ‖y‖ * ‖‖x‖⁻¹ • x - ‖y‖⁻¹ • y‖ ≤ ‖x - y‖ :=
  norm_sub_normalize_mul_min_le hx hy

/-- Lemma 4.11 of arXiv:2511.07636. The sphere uses angular distance. -/
theorem lemma_4_11 [TopologicalSpace X] (g : X → E) (hg : ∀ x, g x ≠ 0) :
    ENNReal.ofReal (2 * Real.sin
      ((modDisc (fun x => AngSphere.normalize (g x) (hg x))).toReal / 2) *
        (⨅ x, ‖g x‖)) ≤ modDisc g :=
  two_mul_sin_modDisc_normalize_mul_le g hg

end QuantifyingDiscontinuity

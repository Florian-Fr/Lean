module

public import QuantifyingDiscontinuity.Configuration
public import TopComb.Discontinuity.AngularSphere

/-!
# The scale-invariant modulus of discontinuity

The normalized difference function on the configuration space of two points and its modulus,
as in Definition 3.2 of arXiv:2511.07636. Angular distance makes the invariant insensitive to
the scale of distances in the target.
-/

@[expose] public section

noncomputable section

open TopComb TopComb.Rips TopComb.Discontinuity
open scoped ENNReal

namespace QuantifyingDiscontinuity

variable {X E : Type*} [NormedAddCommGroup E]

/-- The difference of the images of an ordered pair of distinct points. -/
def difference (f : X → E) (z : Conf₂ X) : E := f z.1.1 - f z.1.2

theorem difference_ne_zero (f : X → E) (hf : Function.Injective f) (z : Conf₂ X) :
    difference f z ≠ 0 := fun h => z.2 (hf (sub_eq_zero.mp h))

@[simp] theorem difference_swap (f : X → E) (z : Conf₂ X) :
    difference f (Conf₂.swap z) = -difference f z := by
  simp [difference, Conf₂.swap]

variable [InnerProductSpace ℝ E]

/-- The normalized difference function `Φ_f` of equation (3.1) of arXiv:2511.07636. -/
def normalizedDiff (f : X → E) (hf : Function.Injective f) : Conf₂ X → AngSphere E :=
  fun z => AngSphere.normalize (difference f z) (difference_ne_zero f hf z)

@[simp] theorem coe_normalizedDiff (f : X → E) (hf : Function.Injective f) (z : Conf₂ X) :
    (normalizedDiff f hf z : E) = ‖f z.1.1 - f z.1.2‖⁻¹ • (f z.1.1 - f z.1.2) := rfl

@[simp] theorem normalizedDiff_swap (f : X → E) (hf : Function.Injective f) (z : Conf₂ X) :
    normalizedDiff f hf (Conf₂.swap z) = -normalizedDiff f hf z := by
  apply AngSphere.ext
  change ‖difference f (Conf₂.swap z)‖⁻¹ • difference f (Conf₂.swap z) =
    -(‖difference f z‖⁻¹ • difference f z)
  rw [difference_swap, norm_neg, smul_neg]

theorem continuous_normalizedDiff [TopologicalSpace X] (f : X → E) (hf : Function.Injective f)
    (hc : Continuous f) : Continuous (normalizedDiff f hf) := by
  have h : Continuous (fun z : Conf₂ X => difference f z) :=
    (hc.comp continuous_subtype_val.fst).sub (hc.comp continuous_subtype_val.snd)
  exact AngSphere.continuous_normalize.comp (h.subtype_mk (difference_ne_zero f hf))

/-- Definition 3.2 of arXiv:2511.07636: the scale-invariant modulus of discontinuity. -/
def alpha [TopologicalSpace X] (f : X → E) (hf : Function.Injective f) : ℝ≥0∞ :=
  modDisc (normalizedDiff f hf)

theorem alpha_eq_zero_iff_continuous_normalizedDiff [TopologicalSpace X]
    (f : X → E) (hf : Function.Injective f) : alpha f hf = 0 ↔ Continuous (normalizedDiff f hf) :=
  modDisc_eq_zero_iff_continuous _

/-- The observation preceding Theorem 3.7 of arXiv:2511.07636: continuous injections have
vanishing scale-invariant modulus of discontinuity. -/
theorem alpha_eq_zero_of_continuous [TopologicalSpace X]
    (f : X → E) (hf : Function.Injective f) (hc : Continuous f) : alpha f hf = 0 :=
  (alpha_eq_zero_iff_continuous_normalizedDiff f hf).mpr (continuous_normalizedDiff f hf hc)

end QuantifyingDiscontinuity

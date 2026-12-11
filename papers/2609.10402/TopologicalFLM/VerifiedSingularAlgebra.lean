module

public import TopologicalFLM.SingularFaceIsomorphism

@[expose] public section
noncomputable section
namespace TopologicalFLM.Algorithms.TapeMachine.OrderedFaces
open TopComb

variable (F : Type) [Field F] [DecidableEq F] [Fintype F]

/-- The facet program prints the algebra generated through degree r and its maximum
cup length over a fixed finite field, with the quasipolynomial bit bound of Theorem 29(2).
The field encoding and the singular cohomology unit are supplied by the construction. -/
theorem theorem29_algebra_verified (r : ℕ) (hr : 1 ≤ r) :
    letI : Wire F := finiteWire F
    Faithful (Output F) ∧ ∃ p k, ∀ {V : Type} [Fintype V] [DecidableEq V] {K : AbstractSimplicialComplex V},
    2 ≤ Fintype.card V → ∀ (e : V → Label), Function.Injective e → ∀ fs, Presents K fs →
      ∃ z : Output F, Executes p (coeff r) k (ringInput e fs) z ∧
      CorrectRing (linearKit (finiteWire_faithful F)) (canonicalUnit F K.Realization) r z ∧
      Realizes (coho (canonicalUnit F K.Realization)) r z ∧
      Maximum (LengthAt (coho (canonicalUnit F K.Realization)) ((coho (canonicalUnit F K.Realization)).space r 1)) z.2.2 ∧
      (Full (coho (canonicalUnit F K.Realization)) r → Whole (coho (canonicalUnit F K.Realization)) z ∧
        Maximum (LengthAt (coho (canonicalUnit F K.Realization)) (fun _ => ⊤)) z.2.2) := by
  let : Wire F := finiteWire F
  exact theorem29_algebra_of_positive_detection (finiteWire_faithful F) (positiveDetection F) r hr

end TopologicalFLM.Algorithms.TapeMachine.OrderedFaces

module

public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

/-!
# Euclidean neighborhood retracts

A space is a Euclidean neighborhood retract if it embeds in some `ℝ^N` as a retract of an open
neighborhood of its image. Compact Euclidean neighborhood retracts are the compact metric absolute
neighborhood retracts of finite dimension; examples are compact polyhedra and compact smooth
submanifolds of Euclidean spaces.
-/

open Set Topology

namespace TopComb

/-- **Euclidean neighborhood retracts.** `P` is a Euclidean neighborhood retract if there are an
embedding `e : P → ℝ^N`, an open set `U ⊇ e(P)` and a map `r : ℝ^N → P`, continuous on `U`, with
`r ∘ e = id`. Then `e ∘ r` is a retraction of `U` onto `e(P)`. -/
def IsEuclideanNeighborhoodRetract (P : Type*) [TopologicalSpace P] : Prop :=
  ∃ (N : ℕ) (e : P → EuclideanSpace ℝ (Fin N)) (U : Set (EuclideanSpace ℝ (Fin N)))
    (r : EuclideanSpace ℝ (Fin N) → P),
    IsEmbedding e ∧ IsOpen U ∧ range e ⊆ U ∧ ContinuousOn r U ∧ ∀ p, r (e p) = p

end TopComb

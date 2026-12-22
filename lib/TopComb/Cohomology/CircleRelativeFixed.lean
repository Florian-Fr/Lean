module

public import TopComb.Cohomology.CircleRelativeTrivial
public import TopComb.Cohomology.BorelLocalizationCyclic

/-!
# Parity count for a fixed pair

For any invariant pair, take the ordinary pair of fixed spaces and
apply the split Thom calculation with its trivial circle action.
-/

@[expose] public section

noncomputable section

open Module
open scoped DirectSum

namespace TopComb.CircleRelative

open CircleBorel (Degrees)

variable {X : Type} [TopologicalSpace X] [MulAction Circle X] (A : SubMulAction Circle X)

/-- The fixed subspace of A regarded as an invariant subspace of the
fixed space of X. -/
def fixed : SubMulAction Circle (fixedSetSubMulAction Circle X) where
  carrier := {x | x.val ∈ A}
  smul_mem' g _ hx := A.smul_mem g hx

omit [TopologicalSpace X] in
theorem mem_fixed (x : fixedSetSubMulAction Circle X) : x ∈ fixed A ↔ x.val ∈ A := Iff.rfl

/-- **tom Dieck III(4.19)** for the fixed pair of a circle action. -/
theorem finrank_fixed {k : Type} [Field k] [ContinuousSMul Circle X]
    (h : ∀ i, FiniteDimensional k (Coh k (underlying (fixed A)) i)) (n : ℕ) :
    finrank k (Coh k (borel (fixed A)) n) =
      finrank k (⨁ i : Degrees n, ↥(Coh k (underlying (fixed A)) i.val)) :=
  finrank_trivial (fixed A)
    (fun g x => Subtype.ext ((mem_fixedSetSubMulAction _ _).mp x.2 g)) h n

end TopComb.CircleRelative

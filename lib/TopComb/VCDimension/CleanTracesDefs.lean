module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.EquivFin

/-!
# Traces of Boolean rows with marks: definitions

`cleanTraces x M ω` is the set of traces on the tests `ω` of the rows without a mark at `ω`, and
`PartialVC x M v` says that no `v + 1` tests are shattered in this sense.

Source: M. Kim, A. Lopez, J. Seo, P. Soberón, *Topological Tverberg theorems with tolerance*,
arXiv:2612.30206.
-/

@[expose] public section

open Finset

namespace TopComb.VCDimension

variable {R Ω : Type} [Fintype R]

open Classical in
/-- The traces on a tuple of tests of the rows that are unmarked at all these tests. -/
noncomputable def cleanTraces (x : R → Ω → Bool) (M : R → Ω → Prop) {l : ℕ} (ω : Fin l → Ω) :
    Finset (Fin l → Bool) :=
  ({i | ∀ j, ¬ M i (ω j)} : Finset R).image fun i j => x i (ω j)

/-- The rows with marks shatter no `v + 1` tests. -/
def PartialVC (x : R → Ω → Bool) (M : R → Ω → Prop) (v : ℕ) : Prop :=
  ∀ ω : Fin (v + 1) → Ω, cleanTraces x M ω ≠ univ

end TopComb.VCDimension

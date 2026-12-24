module

public import TopComb.TransformationGroups.ExercisesIIIPeriodicity

/-!
# Chapter III: Exercise 11

Bredon, *Introduction to Compact Transformation Groups*, p. 168.

* Exercise III.11 for odd `n`: `exercise_III_11`.
* The same isomorphism for all `n > 0`, with the coefficients `Ȟⁿ(Σⁿ; ℤ)` on the left:
  `exercise_III_11_coefficients`.

Encodings. A finite group `G` acts freely by homeomorphisms on the compact Hausdorff space `S`,
which has the integral Čech cohomology of `𝕊ⁿ` (`TopComb.Cech.IsIntCohomologySphere`). `Hⁱ(G; ℤ)` is
Mathlib's `groupCohomology` of the trivial representation on `ℤ`.

`exercise_III_11` is stated for odd `n`. Then `G` acts trivially on `Ȟⁿ(S; ℤ) ≅ ℤ`. For even `n` the
action can be nontrivial, and then the coefficients on the left are twisted: for the antipodal
action of `G = ℤ₂` on `𝕊²` one has `H¹(G; ℤ) = 0` and `H⁴(G; ℤ) ≅ ℤ₂`. This is the form of
`exercise_III_11_coefficients`, where `G` acts on `Ȟⁿ(S; ℤ)` by `TopComb.Cech.cohomologyRep`.
-/

@[expose] public section

open TopComb MulAction
open scoped Pointwise

namespace CompactTransformationGroups

variable {G : Type} [Group G] [Finite G] {S : Type} [TopologicalSpace S] [T2Space S]
  [CompactSpace S] [MulAction G S] [ContinuousConstSMul G S]

/-- **Exercise III.11 for odd `n`** (p. 168): if the finite group `G` acts freely on a compact
integral cohomology `n`-sphere, `n` odd, then `G` has periodic cohomology of period `n + 1`:
`Hⁱ(G; ℤ) ≅ Hⁱ⁺ⁿ⁺¹(G; ℤ)` for all `i > 0`. -/
theorem exercise_III_11 {n : ℕ} (hn : Odd n) (hS : Cech.IsIntCohomologySphere S n)
    (hfree : ∀ (g : G) (x : S), g • x = x → g = 1) (i : ℕ) (hi : 0 < i) :
    Nonempty (groupCohomology (Rep.trivial ℤ G ℤ) i ≃ₗ[ℤ]
      groupCohomology (Rep.trivial ℤ G ℤ) (i + n + 1)) :=
  Cech.nonempty_groupCohomology_linearEquiv_of_free_of_odd hfree hn hS hi

/-- **Exercise III.11 with the coefficients `Ȟⁿ(S; ℤ)`** (p. 168): if the finite group `G` acts
freely on a compact integral cohomology `n`-sphere `S`, `n > 0`, then
`Hⁱ(G; Ȟⁿ(S; ℤ)) ≅ Hⁱ⁺ⁿ⁺¹(G; ℤ)` for all `i > 0`, with the action of `G` on
`Ȟⁿ(S; ℤ) ≅ ℤ` induced by the action on `S`. -/
theorem exercise_III_11_coefficients {n : ℕ} (hn : 0 < n) (hS : Cech.IsIntCohomologySphere S n)
    (hfree : ∀ (g : G) (x : S), g • x = x → g = 1) (i : ℕ) (hi : 0 < i) :
    Nonempty (groupCohomology (Rep.of (Cech.cohomologyRep (X := S) (A := ∅) Cech.intCoeff n
        fun g : G => (Set.smul_set_empty (a := g)).subset)) i ≃ₗ[ℤ]
      groupCohomology (Rep.trivial ℤ G ℤ) (i + n + 1)) :=
  Cech.nonempty_groupCohomology_linearEquiv_of_isIntCohomologySphere hfree hn.ne' hS _ hi

end CompactTransformationGroups

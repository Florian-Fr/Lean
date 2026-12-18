module

public import TopComb.Cech.RootsQuotPair
public import TopComb.Cech.QuotientIntegral

/-!
# Integral Čech cohomology of `X/μ_N` above a degree

Bredon, *Introduction to Compact Transformation Groups*, proofs of Proposition III.10.7 (p. 162,
"for any finite subgroup `K` of `T` we have `Ȟⁱ(X/K, A/K) = 0` for `i > n`") and Theorem III.10.13
(p. 165, "`Ȟ*(X/ℤ_p, A/ℤ_p; ℤ)` is finitely generated for each cyclic subgroup"). For a continuous
action of the circle on a paracompact Hausdorff finitistic space `X` and `A ⊆ X` closed and
invariant, with `A/μ_N = rootsMk '' A`:

* `Cech.subsingleton_rootsQuot_intCohomology`: if `Ȟⁱ(X, A; ℤ) = 0` for `i > n`, then
  `Ȟⁱ(X/μ_N, A/μ_N; ℤ) = 0` for `i > n`;
* `Cech.finite_rootsQuot_intCohomology`: if moreover every `Ȟⁱ(X, A; ℤ)` is finitely generated,
  so is every `Ȟⁱ(X/μ_N, A/μ_N; ℤ)`.

Both are the case `G = μ_N` of `Cech.subsingleton_quotient_intCohomology_of_finitistic` and
`Cech.finite_quotient_intCohomology_of_finitistic`, which proceed one prime at a time.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction Pointwise

universe u

namespace TopComb.Cech

variable {X : Type u} [TopologicalSpace X] [MulAction Circle X] [ContinuousSMul Circle X]
  [T2Space X] [ParacompactSpace X] {N : ℕ} [NeZero N] (hX : Finitistic X) {A : Set X}
  (hAc : IsClosed A) (hA : ∀ g : Circle, g • A ⊆ A)

include hX hAc hA in
/-- **Integral vanishing above a degree passes to `X/μ_N`** (Bredon, proof of Proposition
III.10.7, p. 162): for a continuous action of the circle on a paracompact Hausdorff finitistic
space `X` and `A ⊆ X` closed and invariant, if `Ȟⁱ(X, A; ℤ) = 0` for `i > n`, then
`Ȟⁱ(X/μ_N, A/μ_N; ℤ) = 0` for `i > n`. -/
theorem subsingleton_rootsQuot_intCohomology {n : ℕ}
    (h : ∀ i, n < i → Subsingleton (cohomology PUnit.{1} X A intCoeff.{u} i)) :
    ∀ i, n < i → Subsingleton (cohomology PUnit.{1} (RootsQuot X N)
      (rootsMk '' A : Set (RootsQuot X N)) intCoeff.{u} i) :=
  haveI := finite_circleRoots (Nat.pos_of_neZero N)
  subsingleton_quotient_intCohomology_of_finitistic (G := circleRoots N) hX hAc
    (fun g => hA g) h

include hX hAc hA in
/-- **Finite generation passes to `X/μ_N`** (Bredon, proof of Theorem III.10.13, p. 165): for a
continuous action of the circle on a paracompact Hausdorff finitistic space `X` and `A ⊆ X`
closed and invariant, if every `Ȟⁱ(X, A; ℤ)` is finitely generated and `Ȟⁱ(X, A; ℤ) = 0` for
`i > n`, then every `Ȟⁱ(X/μ_N, A/μ_N; ℤ)` is finitely generated. -/
theorem finite_rootsQuot_intCohomology {n : ℕ}
    (hfg : ∀ i, Module.Finite ℤ (cohomology PUnit.{1} X A intCoeff.{u} i))
    (h : ∀ i, n < i → Subsingleton (cohomology PUnit.{1} X A intCoeff.{u} i)) (i : ℕ) :
    Module.Finite ℤ (cohomology PUnit.{1} (RootsQuot X N)
      (rootsMk '' A : Set (RootsQuot X N)) intCoeff.{u} i) :=
  haveI := finite_circleRoots (Nat.pos_of_neZero N)
  finite_quotient_intCohomology_of_finitistic (G := circleRoots N) hX hAc (fun g => hA g) hfg h i

end TopComb.Cech

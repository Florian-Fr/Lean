module

public import TopComb.Cech.SmithGysinVanishing
public import TopComb.Cech.RootsQuotPair
public import TopComb.Cech.RootsQuotIntegral

/-!
# Proposition III.10.7 and Theorem III.10.13

Bredon, *Introduction to Compact Transformation Groups*, Proposition III.10.7 (p. 162) and
Theorem III.10.13 (p. 165). The circle `T` acts on a paracompact Hausdorff space `X` with finitely
many orbit types (finitely many isotropy groups), the orbit space `X*` is finitistic and `A ⊆ X`
is closed and invariant. As in the book, a cyclic subgroup `μ_N` of `T` contains the isotropy
groups other than `T` (`TopComb.Cech.exists_stabilizer_le_circleRoots`), the circle acts
semifreely on `X/μ_N` (`TopComb.Cech.rootsQuot_semifree`) with the same orbit space and fixed set,
and the semifree case (`Cech/SmithGysinVanishing.lean`) applies to `(X/μ_N, A/μ_N)`.

* `TopComb.Cech.subsingleton_of_rootsQuot`, `TopComb.Cech.cohomologyFG_of_rootsQuot`: the
  passage back from `X/μ_N` to `X^T` and `X*`.
* `TopComb.Cech.subsingleton_fixed_orbit_of_vanishing_rational`,
  `TopComb.Cech.subsingleton_fixed_orbit_of_vanishing_integral`: Proposition III.10.7 with
  coefficients in a module over a `ℚ`-algebra and with integral coefficients.
* `TopComb.Cech.cohomologyFG_fixed_orbit_of_intCohomologyFG`: Theorem III.10.13.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction CategoryTheory Pointwise

universe u v

namespace TopComb.Cech

variable {X : Type u} [TopologicalSpace X] [MulAction Circle X] [ContinuousSMul Circle X]
  [T2Space X] [ParacompactSpace X] {A : Set X} (hA : ∀ g : Circle, g • A ⊆ A) (hAc : IsClosed A)
  (hB : Finitistic (orbitRel.Quotient Circle X))

section Reduction

variable {N : ℕ} [NeZero N]
  (hH : ∀ x : X, stabilizer Circle x ≠ ⊤ → stabilizer Circle x ≤ circleRoots N)
  {R : Type v} [CommRing R] (M : ModuleCat.{max u v} R)

include hA hAc hB hH in
/-- **Vanishing on `X^T` and `X*` from vanishing on `X/μ_N`** (Bredon, proof of Proposition
III.10.7, p. 162, "this reduces the proposition to the semifree case"): if `μ_N` contains the
isotropy groups other than `T` and `Ȟⁱ(X/μ_N, A/μ_N; M) = 0` for `i > n`, then
`Ȟⁱ(X^T, A^T; M) = 0` for `i > n` and `Ȟⁱ(X*, A* ∪ X^T; M) = 0` for `i ≥ n`. -/
theorem subsingleton_of_rootsQuot {n : ℕ}
    (hY : ∀ i, n < i → Subsingleton (cohomology PUnit.{1} (RootsQuot X N)
      (rootsMk '' A : Set (RootsQuot X N)) M i)) :
    (∀ i, n < i →
      Subsingleton (cohomology PUnit.{1} (fixedPoints Circle X) (Subtype.val ⁻¹' A) M i)) ∧
    ∀ i, n ≤ i → Subsingleton (cohomology PUnit.{1} (orbitRel.Quotient Circle X)
      (orbitMk Circle X '' A ∪ orbitMk Circle X '' fixedPoints Circle X) M i) := by
  have := t2Space_rootsQuot (X := X) (N := N)
  have := paracompactSpace_rootsQuot (X := X) (N := N)
  have := t2Space_rootsQuot_orbit (X := X) (N := N)
  have := paracompactSpace_rootsQuot_orbit (X := X) (N := N)
  have hfree := rootsQuot_semifree (N := N) hH
  have hB' := finitistic_rootsQuot_orbit (N := N) hB
  have hA' := smul_image_rootsMk_subset (N := N) hA
  have hAc' := isClosed_image_rootsMk (N := N) hAc hA
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · have := subsingleton_cohomology_fixed_of_vanishing M hfree hB' hA' hAc' hY i hi
    exact (rootsFixedCohomologyIso (N := N) M i hA).symm.toLinearEquiv.injective.subsingleton
  · have := subsingleton_cohomology_orbit_of_vanishing M hfree hB' hA' hAc' hY i hi
    exact (rootsQuotOrbitFixedCohomologyIso (N := N) M i A).toLinearEquiv.injective.subsingleton

include hA hAc hB hH in
/-- **Finite generation on `X^T` and `X*` from finite generation on `X/μ_N`** (Bredon, proof of
Theorem III.10.13, p. 165): if `μ_N` contains the isotropy groups other than `T` and
`Ȟ*(X/μ_N, A/μ_N; M)` is finitely generated over a Noetherian ring, then so are
`Ȟ*(X^T, A^T; M)` and `Ȟ*(X*, A*; M)`. -/
theorem cohomologyFG_of_rootsQuot [IsNoetherianRing R]
    (hY : CohomologyFG (RootsQuot X N) (rootsMk '' A : Set (RootsQuot X N)) M) :
    CohomologyFG (fixedPoints Circle X) (Subtype.val ⁻¹' A) M ∧
      CohomologyFG (orbitRel.Quotient Circle X) (orbitMk Circle X '' A) M := by
  have := t2Space_rootsQuot (X := X) (N := N)
  have := paracompactSpace_rootsQuot (X := X) (N := N)
  have := t2Space_rootsQuot_orbit (X := X) (N := N)
  have := paracompactSpace_rootsQuot_orbit (X := X) (N := N)
  have hfree := rootsQuot_semifree (N := N) hH
  have hB' := finitistic_rootsQuot_orbit (N := N) hB
  have hA' := smul_image_rootsMk_subset (N := N) hA
  have hAc' := isClosed_image_rootsMk (N := N) hAc hA
  exact ⟨(cohomologyFG_fixed_of_semifree M hfree hB' hA' hAc' hY).of_linearEquiv
      fun i => (rootsFixedCohomologyIso (N := N) M i hA).toLinearEquiv,
    (cohomologyFG_orbit_of_semifree M hfree hB' hA' hAc' hY).of_linearEquiv
      fun i => (rootsQuotOrbitCohomologyIso (N := N) M i A).symm.toLinearEquiv⟩

end Reduction

variable (hfin : (range fun x : X => stabilizer Circle x).Finite)

include hA hAc hB hfin in
/-- **Proposition III.10.7, rational coefficients** (Bredon, *Introduction to Compact
Transformation Groups*, Proposition III.10.7, p. 162): let the circle act with finitely many
orbit types on a paracompact Hausdorff space `X` with `X*` finitistic, and let `A ⊆ X` be closed
and invariant. For a module `M` over a commutative `ℚ`-algebra, if `Ȟⁱ(X, A; M) = 0` for `i > n`,
then `Ȟⁱ(X^T, A^T; M) = 0` for `i > n` and `Ȟⁱ(X*, A* ∪ X^T; M) = 0` for `i ≥ n`. -/
theorem subsingleton_fixed_orbit_of_vanishing_rational {R : Type v} [CommRing R] [Algebra ℚ R]
    (M : ModuleCat.{max u v} R) {n : ℕ}
    (hX : ∀ i, n < i → Subsingleton (cohomology PUnit.{1} X A M i)) :
    (∀ i, n < i →
      Subsingleton (cohomology PUnit.{1} (fixedPoints Circle X) (Subtype.val ⁻¹' A) M i)) ∧
    ∀ i, n ≤ i → Subsingleton (cohomology PUnit.{1} (orbitRel.Quotient Circle X)
      (orbitMk Circle X '' A ∪ orbitMk Circle X '' fixedPoints Circle X) M i) := by
  obtain ⟨N, hN, hH⟩ := exists_stabilizer_le_circleRoots hfin
  have : NeZero N := ⟨hN.ne'⟩
  refine subsingleton_of_rootsQuot hA hAc hB hH M fun i hi => ?_
  have := hX i hi
  exact (rootsMkCohomologyIso (N := N) M i hA).toLinearEquiv.injective.subsingleton

include hA hAc hB hfin in
/-- **Proposition III.10.7, integral coefficients** (Bredon, *Introduction to Compact
Transformation Groups*, Proposition III.10.7, p. 162): let the circle act with finitely many
orbit types on a paracompact Hausdorff space `X` with `X` and `X*` finitistic, and let `A ⊆ X` be
closed and invariant. If `Ȟⁱ(X, A; ℤ) = 0` for `i > n`, then `Ȟⁱ(X^T, A^T; ℤ) = 0` for `i > n`
and `Ȟⁱ(X*, A* ∪ X^T; ℤ) = 0` for `i ≥ n`. -/
theorem subsingleton_fixed_orbit_of_vanishing_integral (hXf : Finitistic X) {n : ℕ}
    (hX : ∀ i, n < i → Subsingleton (cohomology PUnit.{1} X A intCoeff.{u} i)) :
    (∀ i, n < i → Subsingleton
      (cohomology PUnit.{1} (fixedPoints Circle X) (Subtype.val ⁻¹' A) intCoeff.{u} i)) ∧
    ∀ i, n ≤ i → Subsingleton (cohomology PUnit.{1} (orbitRel.Quotient Circle X)
      (orbitMk Circle X '' A ∪ orbitMk Circle X '' fixedPoints Circle X) intCoeff.{u} i) := by
  obtain ⟨N, hN, hH⟩ := exists_stabilizer_le_circleRoots hfin
  have : NeZero N := ⟨hN.ne'⟩
  exact subsingleton_of_rootsQuot hA hAc hB hH intCoeff.{u}
    (subsingleton_rootsQuot_intCohomology hXf hAc hA hX)

include hA hAc hB hfin in
/-- **Theorem III.10.13** (Bredon, *Introduction to Compact Transformation Groups*,
Theorem III.10.13, p. 165): let the circle act with finitely many orbit types on a paracompact
Hausdorff space `X` with `X` and `X*` finitistic, and let `A ⊆ X` be closed and invariant. If
`Ȟ*(X, A; ℤ)` is finitely generated, then so are `Ȟ*(X^T, A^T; ℤ)` and `Ȟ*(X*, A*; ℤ)`. -/
theorem cohomologyFG_fixed_orbit_of_intCohomologyFG (hXf : Finitistic X)
    (h : CohomologyFG X A intCoeff.{u}) :
    CohomologyFG (fixedPoints Circle X) (Subtype.val ⁻¹' A) intCoeff.{u} ∧
      CohomologyFG (orbitRel.Quotient Circle X) (orbitMk Circle X '' A) intCoeff.{u} := by
  obtain ⟨N, hN, hH⟩ := exists_stabilizer_le_circleRoots hfin
  have : NeZero N := ⟨hN.ne'⟩
  obtain ⟨hf, n, hn⟩ := h
  exact cohomologyFG_of_rootsQuot hA hAc hB hH intCoeff.{u}
    ⟨finite_rootsQuot_intCohomology hXf hAc hA hf hn, n,
      subsingleton_rootsQuot_intCohomology hXf hAc hA hn⟩

end TopComb.Cech

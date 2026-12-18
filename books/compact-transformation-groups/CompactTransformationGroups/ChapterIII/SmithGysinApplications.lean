module

public import TopComb.Cech.SmithGysinGeneral
public import TopComb.Cech.FloydTorus

/-!
# Chapter III, Section 10: applications of the Smith–Gysin sequence

Bredon, *Introduction to Compact Transformation Groups*, pp. 162–166, in Čech cohomology:
Proposition III.10.7, Theorem III.10.9, Corollaries III.10.10 and III.10.11, Theorem III.10.13 and
Corollary III.10.14.

The circle `T` (`Circle`) acts continuously on a paracompact Hausdorff space `X`;
`X* = MulAction.orbitRel.Quotient Circle X` is the orbit space with the orbit map `π`, and `X^T`
is regarded as the subspace `π(X^T)` of `X*`. For a closed invariant `A ⊆ X`, `A* = π(A)` and
`Ȟⁿ(X^T, A^T; M)` is the Čech cohomology of the subspace `X^T` relative to `A ∩ X^T`. `Ȟⁿ = 0` is
stated as `Subsingleton`. The action is semifree when `T` acts freely on `X ∖ X^T`; the orbit
space `X*` is assumed finitistic (`TopComb.Cech.Finitistic`). Finitely many orbit types is stated
as finitely many isotropy groups (the circle and the torus being commutative).

Rational coefficients are modules over a commutative `ℚ`-algebra in Proposition III.10.7 and
`Smith.fieldCoeff ℚ` elsewhere; integral coefficients are `TopComb.Cech.intCoeff`. `rk` is the
rank in `ℕ∞` (`rankENat ℚ`), infinite ranks being `⊤`, and the sums are sums in `ℕ∞`.
`Ȟ*(Y, B; M)` is finitely generated (`TopComb.Cech.CohomologyFG`) when every `Ȟⁱ(Y, B; M)` is a
finitely generated module and `Ȟⁱ(Y, B; M) = 0` for all large `i`; `χ(Y, B)` is
`TopComb.gradedEulerChar ℚ` of the graded Čech cohomology.

A rational Čech cohomology `n`-sphere is `TopComb.Cech.IsRatCohomologySphere X n` (ranks
`1, 0, …, 0, 1` of `Ȟⁱ(X; ℚ)`, rank `2` in degree `0` for `n = 0`), a rational Čech cohomology
`n`-disk is `TopComb.Cech.IsRatCohomologyDisk X A n` (`Ȟⁱ(X, A; ℚ)` of rank `1` for `i = n` and
zero otherwise); the empty fixed set (`r = −1`) is `IsEmpty (fixedPoints Circle X)`. Integral
Čech cohomology spheres and disks are those of
`CompactTransformationGroups/ChapterIII/ToralActions.lean`.
The torus `Tᵏ` is `Fin k → Circle`; `X` is `Tᵏ`-finitistic (`TopComb.Cech.TorusFinitistic`) when
the orbit spaces `X/S` are finitistic for all subtori `S` (closed connected subgroups, the trivial
one included).

In its proofs the book reduces to the semifree case by passing to `X/K` for a finite subgroup `K`
of `T`; the semifree case is stated separately, and holds for any coefficient module (over a
Noetherian ring for finite generation) in Proposition III.10.7 and Theorem III.10.13.

* Proposition III.10.7: `proposition_III_10_7`; semifree case: `proposition_III_10_7_semifree`.
* Theorem III.10.9: `theorem_III_10_9`; semifree case: `theorem_III_10_9_semifree`.
* Corollary III.10.10: `corollary_III_10_10_sphere`, `corollary_III_10_10_disk`; for a semifree
  circle action: `corollary_III_10_10_semifree_sphere`, `corollary_III_10_10_semifree_disk`.
* Corollary III.10.11: `corollary_III_10_11`; semifree case: `corollary_III_10_11_semifree`.
* Theorem III.10.13: `theorem_III_10_13`; semifree case: `theorem_III_10_13_semifree`.
* Corollary III.10.14: `corollary_III_10_14_sphere`, `corollary_III_10_14_disk`.
-/

@[expose] public section

noncomputable section

open Set MulAction TopComb TopComb.Cech
open scoped Pointwise

namespace CompactTransformationGroups

universe u v

variable {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] [MulAction Circle X]
  [ContinuousSMul Circle X]

/-- **Proposition III.10.7** (p. 162), semifree case. Let the circle `T` act semifreely on `X`
with `X*` finitistic, let `A ⊆ X` be closed and invariant, and assume that `Ȟⁱ(X, A; M) = 0` for
`i > n`. Then also `Ȟⁱ(X^T, A^T; M) = 0` for `i > n` and `Ȟⁱ(X*, A* ∪ X^T; M) = 0` for `i ≥ n`,
for any coefficient module `M`. -/
theorem proposition_III_10_7_semifree
    (hfree : ∀ (g : Circle) (x : X), x ∉ fixedPoints Circle X → g • x = x → g = 1)
    (hB : Finitistic (orbitRel.Quotient Circle X)) {A : Set X} (hA : ∀ g : Circle, g • A ⊆ A)
    (hAc : IsClosed A) {R : Type v} [CommRing R] (M : ModuleCat.{max u v} R) {n : ℕ}
    (hX : ∀ i, n < i → Subsingleton (cohomology PUnit.{1} X A M i)) :
    (∀ i, n < i →
      Subsingleton (cohomology PUnit.{1} (fixedPoints Circle X) (Subtype.val ⁻¹' A) M i)) ∧
    ∀ i, n ≤ i → Subsingleton (cohomology PUnit.{1} (orbitRel.Quotient Circle X)
      (orbitMk Circle X '' A ∪ orbitMk Circle X '' fixedPoints Circle X) M i) := by
  have := t2Space_orbitRel_quotient (G := Circle) (X := X)
  have := paracompactSpace_orbitRel_quotient (G := Circle) (X := X)
  exact ⟨subsingleton_cohomology_fixed_of_vanishing M hfree hB hA hAc hX,
    subsingleton_cohomology_orbit_of_vanishing M hfree hB hA hAc hX⟩

/-- **Proposition III.10.7** (p. 162). Let the circle group `T` act with only finitely many orbit
types on `X` with `X` and `X*` both finitistic. Let `A ⊆ X` be closed and invariant and assume that
`Ȟⁱ(X, A) = 0` for `i > n`. Then also `Ȟⁱ(X^T, A^T) = 0` for `i > n` and
`Ȟⁱ(X*, A* ∪ X^T) = 0` for `i ≥ n`. This holds for either rational (a module `M` over a
commutative `ℚ`-algebra) or integral coefficients. -/
theorem proposition_III_10_7 (hfin : (range fun x : X => stabilizer Circle x).Finite)
    (hX : Finitistic X) (hB : Finitistic (orbitRel.Quotient Circle X)) {A : Set X}
    (hA : ∀ g : Circle, g • A ⊆ A) (hAc : IsClosed A) {n : ℕ} :
    (∀ {R : Type v} [CommRing R] [Algebra ℚ R] (M : ModuleCat.{max u v} R),
      (∀ i, n < i → Subsingleton (cohomology PUnit.{1} X A M i)) →
      (∀ i, n < i →
        Subsingleton (cohomology PUnit.{1} (fixedPoints Circle X) (Subtype.val ⁻¹' A) M i)) ∧
      ∀ i, n ≤ i → Subsingleton (cohomology PUnit.{1} (orbitRel.Quotient Circle X)
        (orbitMk Circle X '' A ∪ orbitMk Circle X '' fixedPoints Circle X) M i)) ∧
    ((∀ i, n < i → Subsingleton (cohomology PUnit.{1} X A intCoeff.{u} i)) →
      (∀ i, n < i → Subsingleton
        (cohomology PUnit.{1} (fixedPoints Circle X) (Subtype.val ⁻¹' A) intCoeff.{u} i)) ∧
      ∀ i, n ≤ i → Subsingleton (cohomology PUnit.{1} (orbitRel.Quotient Circle X)
        (orbitMk Circle X '' A ∪ orbitMk Circle X '' fixedPoints Circle X) intCoeff.{u} i)) :=
  ⟨fun M h => subsingleton_fixed_orbit_of_vanishing_rational hA hAc hB hfin M h,
    fun h => subsingleton_fixed_orbit_of_vanishing_integral hA hAc hB hfin hX h⟩

/-- **Theorem III.10.9** (p. 163), semifree case. Let the circle `T` act semifreely on `X` with
`X*` finitistic, and let `A ⊆ X` be closed and invariant. Then, for coefficients in `ℚ`,
`rk Ȟⁿ⁻¹(X*, A* ∪ X^T) + ∑ᵢ rk Ȟⁿ⁺²ⁱ(X^T, A^T) ≤ ∑ᵢ rk Ȟⁿ⁺²ⁱ(X, A)` for `n ≥ 1`, and
`∑ᵢ rk Ȟ²ⁱ(X^T, A^T) ≤ ∑ᵢ rk Ȟ²ⁱ(X, A)` (the case `n = 0`, `Ȟ⁻¹ = 0`). If `Ȟ*(X, A; ℚ)` is
finitely generated, then so are `Ȟ*(X^T, A^T; ℚ)` and `Ȟ*(X*, A*; ℚ)`, and
`χ(X, A) = χ(X^T, A^T)`. -/
theorem theorem_III_10_9_semifree
    (hfree : ∀ (g : Circle) (x : X), x ∉ fixedPoints Circle X → g • x = x → g = 1)
    (hB : Finitistic (orbitRel.Quotient Circle X)) {A : Set X} (hA : ∀ g : Circle, g • A ⊆ A)
    (hAc : IsClosed A) :
    (∀ n, 1 ≤ n →
      rankENat ℚ (cohomology PUnit.{1} (orbitRel.Quotient Circle X)
          (orbitMk Circle X '' A ∪ orbitMk Circle X '' fixedPoints Circle X)
          (Smith.fieldCoeff.{0, u} ℚ) (n - 1)) +
        ∑' i, rankENat ℚ (cohomology PUnit.{1} (fixedPoints Circle X) (Subtype.val ⁻¹' A)
          (Smith.fieldCoeff.{0, u} ℚ) (n + 2 * i)) ≤
      ∑' i, rankENat ℚ (cohomology PUnit.{1} X A (Smith.fieldCoeff.{0, u} ℚ) (n + 2 * i))) ∧
    ∑' i, rankENat ℚ (cohomology PUnit.{1} (fixedPoints Circle X) (Subtype.val ⁻¹' A)
        (Smith.fieldCoeff.{0, u} ℚ) (2 * i)) ≤
      ∑' i, rankENat ℚ (cohomology PUnit.{1} X A (Smith.fieldCoeff.{0, u} ℚ) (2 * i)) ∧
    (CohomologyFG X A (Smith.fieldCoeff.{0, u} ℚ) →
      CohomologyFG (fixedPoints Circle X) (Subtype.val ⁻¹' A) (Smith.fieldCoeff.{0, u} ℚ) ∧
      CohomologyFG (orbitRel.Quotient Circle X) (orbitMk Circle X '' A)
        (Smith.fieldCoeff.{0, u} ℚ) ∧
      gradedEulerChar ℚ (fun i => cohomology PUnit.{1} X A (Smith.fieldCoeff.{0, u} ℚ) i) =
        gradedEulerChar ℚ (fun i => cohomology PUnit.{1} (fixedPoints Circle X)
          (Subtype.val ⁻¹' A) (Smith.fieldCoeff.{0, u} ℚ) i)) := by
  have := t2Space_orbitRel_quotient (G := Circle) (X := X)
  have := paracompactSpace_orbitRel_quotient (G := Circle) (X := X)
  refine ⟨fun n hn => ?_, tsum_fixed_even_le _ hfree hB hA hAc, fun h =>
    ⟨cohomologyFG_fixed_of_semifree _ hfree hB hA hAc h,
      cohomologyFG_orbit_of_semifree _ hfree hB hA hAc h,
      gradedEulerChar_eq_of_semifree _ hfree hB hA hAc h⟩⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact shiftRank_add_tsum_fixed_le _ hfree hB hA hAc (m + 1)

/-- **Theorem III.10.9** (p. 163). Let the circle group `T` act with only finitely many orbit
types on `X` with both `X` and `X*` finitistic, and let `A ⊆ X` be closed and invariant. Then, for
coefficients in `ℚ`, `rk Ȟⁿ⁻¹(X*, A* ∪ X^T) + ∑ᵢ rk Ȟⁿ⁺²ⁱ(X^T, A^T) ≤ ∑ᵢ rk Ȟⁿ⁺²ⁱ(X, A)` for
`n ≥ 1`, and `∑ᵢ rk Ȟ²ⁱ(X^T, A^T) ≤ ∑ᵢ rk Ȟ²ⁱ(X, A)` (the case `n = 0`, `Ȟ⁻¹ = 0`). If
`Ȟ*(X, A; ℚ)` is finitely generated, then so are `Ȟ*(X^T, A^T; ℚ)` and `Ȟ*(X*, A*; ℚ)`, and
`χ(X, A) = χ(X^T, A^T)`. -/
theorem theorem_III_10_9 (hfin : (range fun x : X => stabilizer Circle x).Finite)
    (_hX : Finitistic X) (hB : Finitistic (orbitRel.Quotient Circle X)) {A : Set X}
    (hA : ∀ g : Circle, g • A ⊆ A) (hAc : IsClosed A) :
    (∀ n, 1 ≤ n →
      rankENat ℚ (cohomology PUnit.{1} (orbitRel.Quotient Circle X)
          (orbitMk Circle X '' A ∪ orbitMk Circle X '' fixedPoints Circle X)
          (Smith.fieldCoeff.{0, u} ℚ) (n - 1)) +
        ∑' i, rankENat ℚ (cohomology PUnit.{1} (fixedPoints Circle X) (Subtype.val ⁻¹' A)
          (Smith.fieldCoeff.{0, u} ℚ) (n + 2 * i)) ≤
      ∑' i, rankENat ℚ (cohomology PUnit.{1} X A (Smith.fieldCoeff.{0, u} ℚ) (n + 2 * i))) ∧
    ∑' i, rankENat ℚ (cohomology PUnit.{1} (fixedPoints Circle X) (Subtype.val ⁻¹' A)
        (Smith.fieldCoeff.{0, u} ℚ) (2 * i)) ≤
      ∑' i, rankENat ℚ (cohomology PUnit.{1} X A (Smith.fieldCoeff.{0, u} ℚ) (2 * i)) ∧
    (CohomologyFG X A (Smith.fieldCoeff.{0, u} ℚ) →
      CohomologyFG (fixedPoints Circle X) (Subtype.val ⁻¹' A) (Smith.fieldCoeff.{0, u} ℚ) ∧
      CohomologyFG (orbitRel.Quotient Circle X) (orbitMk Circle X '' A)
        (Smith.fieldCoeff.{0, u} ℚ) ∧
      gradedEulerChar ℚ (fun i => cohomology PUnit.{1} X A (Smith.fieldCoeff.{0, u} ℚ) i) =
        gradedEulerChar ℚ (fun i => cohomology PUnit.{1} (fixedPoints Circle X)
          (Subtype.val ⁻¹' A) (Smith.fieldCoeff.{0, u} ℚ) i)) := by
  refine ⟨fun n hn => ?_, tsum_fixed_even_le_of_finite hB hfin hA hAc _, fun h =>
    ⟨(cohomologyFG_fixed_orbit_of_rational hB hfin hA hAc _ h).1,
      (cohomologyFG_fixed_orbit_of_rational hB hfin hA hAc _ h).2,
      gradedEulerChar_eq_of_finite hB hfin hA hAc _ h⟩⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact shiftRank_add_tsum_fixed_le_of_finite hB hfin hA hAc _ (m + 1)

/-- **Corollary III.10.10** (p. 164), for a semifree circle action, spheres. Let the circle `T`
act semifreely on a rational Čech cohomology `n`-sphere `X` with `X*` finitistic. Then `X^T` is a
rational Čech cohomology `r`-sphere for some `−1 ≤ r ≤ n` and `n − r` is even: either `X^T` is
empty (`r = −1`) and `n` is odd, or `X^T` is a rational Čech cohomology `r`-sphere with
`0 ≤ r ≤ n` and `n − r` even. -/
theorem corollary_III_10_10_semifree_sphere
    (hfree : ∀ (g : Circle) (x : X), x ∉ fixedPoints Circle X → g • x = x → g = 1)
    (hB : Finitistic (orbitRel.Quotient Circle X)) {n : ℕ} (hS : IsRatCohomologySphere X n) :
    (IsEmpty (fixedPoints Circle X) ∧ Odd n) ∨
      ∃ r ≤ n, IsRatCohomologySphere (fixedPoints Circle X) r ∧ Even (n - r) := by
  have := t2Space_orbitRel_quotient (G := Circle) (X := X)
  have := paracompactSpace_orbitRel_quotient (G := Circle) (X := X)
  exact circle_fixed_isRatCohomologySphere_of_semifree hfree hB hS

/-- **Corollary III.10.10** (p. 164), for a semifree circle action, disks. Let the circle `T` act
semifreely on `X` with `X*` finitistic, let `A ⊆ X` be closed and invariant, and let `(X, A)` be a
rational Čech cohomology `n`-disk. Then `(X^T, A^T)` is a rational Čech cohomology `r`-disk for
some `0 ≤ r ≤ n`, and `n − r` is even. -/
theorem corollary_III_10_10_semifree_disk
    (hfree : ∀ (g : Circle) (x : X), x ∉ fixedPoints Circle X → g • x = x → g = 1)
    (hB : Finitistic (orbitRel.Quotient Circle X)) {A : Set X} (hA : ∀ g : Circle, g • A ⊆ A)
    (hAc : IsClosed A) {n : ℕ} (hD : IsRatCohomologyDisk X A n) :
    ∃ r ≤ n, IsRatCohomologyDisk (fixedPoints Circle X) (Subtype.val ⁻¹' A) r ∧
      Even (n - r) := by
  have := t2Space_orbitRel_quotient (G := Circle) (X := X)
  have := paracompactSpace_orbitRel_quotient (G := Circle) (X := X)
  exact circle_fixed_isRatCohomologyDisk_of_semifree hfree hB hA hAc hD

/-- **Corollary III.10.11** (p. 164), semifree case. Let the circle `T` act semifreely on `X`
with `X*` finitistic, and let `A ⊆ X` be closed and invariant. Suppose that `Ȟʲ(X, A; ℚ) = 0`
for all odd `j` (respectively, even `j`). Then `Ȟʲ(X^T, A^T; ℚ) = 0` for all odd `j`
(respectively, even `j`), and `∑ rk Ȟⁱ(X^T, A^T; ℚ) = ∑ rk Ȟⁱ(X, A; ℚ)`. -/
theorem corollary_III_10_11_semifree
    (hfree : ∀ (g : Circle) (x : X), x ∉ fixedPoints Circle X → g • x = x → g = 1)
    (hB : Finitistic (orbitRel.Quotient Circle X)) {A : Set X} (hA : ∀ g : Circle, g • A ⊆ A)
    (hAc : IsClosed A) :
    ((∀ j, Odd j → Subsingleton (cohomology PUnit.{1} X A (Smith.fieldCoeff.{0, u} ℚ) j)) →
      (∀ j, Odd j → Subsingleton (cohomology PUnit.{1} (fixedPoints Circle X)
        (Subtype.val ⁻¹' A) (Smith.fieldCoeff.{0, u} ℚ) j)) ∧
      ∑' i, rankENat ℚ (cohomology PUnit.{1} (fixedPoints Circle X) (Subtype.val ⁻¹' A)
          (Smith.fieldCoeff.{0, u} ℚ) i) =
        ∑' i, rankENat ℚ (cohomology PUnit.{1} X A (Smith.fieldCoeff.{0, u} ℚ) i)) ∧
    ((∀ j, Even j → Subsingleton (cohomology PUnit.{1} X A (Smith.fieldCoeff.{0, u} ℚ) j)) →
      (∀ j, Even j → Subsingleton (cohomology PUnit.{1} (fixedPoints Circle X)
        (Subtype.val ⁻¹' A) (Smith.fieldCoeff.{0, u} ℚ) j)) ∧
      ∑' i, rankENat ℚ (cohomology PUnit.{1} (fixedPoints Circle X) (Subtype.val ⁻¹' A)
          (Smith.fieldCoeff.{0, u} ℚ) i) =
        ∑' i, rankENat ℚ (cohomology PUnit.{1} X A (Smith.fieldCoeff.{0, u} ℚ) i)) := by
  have := t2Space_orbitRel_quotient (G := Circle) (X := X)
  have := paracompactSpace_orbitRel_quotient (G := Circle) (X := X)
  exact ⟨fixed_odd_of_semifree _ hfree hB hA hAc, fixed_even_of_semifree _ hfree hB hA hAc⟩

/-- **Corollary III.10.11** (p. 164). Let the circle group `T` act on the finitistic space `X`
with `X*` finitistic and with only finitely many orbit types, and let `A` be an invariant closed
subspace. Suppose that `Ȟʲ(X, A; ℚ) = 0` for all odd `j` (respectively, even `j`). Then
`Ȟʲ(X^T, A^T; ℚ) = 0` for all odd `j` (respectively, even `j`), and
`∑ rk Ȟⁱ(X^T, A^T; ℚ) = ∑ rk Ȟⁱ(X, A; ℚ)`. -/
theorem corollary_III_10_11 (_hX : Finitistic X) (hB : Finitistic (orbitRel.Quotient Circle X))
    (hfin : (range fun x : X => stabilizer Circle x).Finite) {A : Set X}
    (hA : ∀ g : Circle, g • A ⊆ A) (hAc : IsClosed A) :
    ((∀ j, Odd j → Subsingleton (cohomology PUnit.{1} X A (Smith.fieldCoeff.{0, u} ℚ) j)) →
      (∀ j, Odd j → Subsingleton (cohomology PUnit.{1} (fixedPoints Circle X)
        (Subtype.val ⁻¹' A) (Smith.fieldCoeff.{0, u} ℚ) j)) ∧
      ∑' i, rankENat ℚ (cohomology PUnit.{1} (fixedPoints Circle X) (Subtype.val ⁻¹' A)
          (Smith.fieldCoeff.{0, u} ℚ) i) =
        ∑' i, rankENat ℚ (cohomology PUnit.{1} X A (Smith.fieldCoeff.{0, u} ℚ) i)) ∧
    ((∀ j, Even j → Subsingleton (cohomology PUnit.{1} X A (Smith.fieldCoeff.{0, u} ℚ) j)) →
      (∀ j, Even j → Subsingleton (cohomology PUnit.{1} (fixedPoints Circle X)
        (Subtype.val ⁻¹' A) (Smith.fieldCoeff.{0, u} ℚ) j)) ∧
      ∑' i, rankENat ℚ (cohomology PUnit.{1} (fixedPoints Circle X) (Subtype.val ⁻¹' A)
          (Smith.fieldCoeff.{0, u} ℚ) i) =
        ∑' i, rankENat ℚ (cohomology PUnit.{1} X A (Smith.fieldCoeff.{0, u} ℚ) i)) :=
  ⟨fixed_odd_of_finite hB hfin hA hAc _, fixed_even_of_finite hB hfin hA hAc _⟩

/-- **Theorem III.10.13** (p. 165), semifree case. Let the circle `T` act semifreely on `X` with
`X*` finitistic and let `A ⊆ X` be closed and invariant. If `Ȟ*(X, A; M)` is finitely generated,
then so are `Ȟ*(X^T, A^T; M)` and `Ȟ*(X*, A*; M)`, for a module `M` over a Noetherian ring (for
instance `ℤ`). -/
theorem theorem_III_10_13_semifree
    (hfree : ∀ (g : Circle) (x : X), x ∉ fixedPoints Circle X → g • x = x → g = 1)
    (hB : Finitistic (orbitRel.Quotient Circle X)) {A : Set X} (hA : ∀ g : Circle, g • A ⊆ A)
    (hAc : IsClosed A) {R : Type v} [CommRing R] [IsNoetherianRing R]
    (M : ModuleCat.{max u v} R) (h : CohomologyFG X A M) :
    CohomologyFG (fixedPoints Circle X) (Subtype.val ⁻¹' A) M ∧
      CohomologyFG (orbitRel.Quotient Circle X) (orbitMk Circle X '' A) M := by
  have := t2Space_orbitRel_quotient (G := Circle) (X := X)
  have := paracompactSpace_orbitRel_quotient (G := Circle) (X := X)
  exact ⟨cohomologyFG_fixed_of_semifree M hfree hB hA hAc h,
    cohomologyFG_orbit_of_semifree M hfree hB hA hAc h⟩

/-- **Theorem III.10.13** (p. 165). Let the circle group `T` act with only finitely many orbit
types on `X` with `X` and `X*` finitistic. Let `A ⊆ X` be closed and invariant. If `Ȟ*(X, A; ℤ)`
is finitely generated, then so are `Ȟ*(X^T, A^T; ℤ)` and `Ȟ*(X*, A*; ℤ)`. -/
theorem theorem_III_10_13 (hfin : (range fun x : X => stabilizer Circle x).Finite)
    (hX : Finitistic X) (hB : Finitistic (orbitRel.Quotient Circle X)) {A : Set X}
    (hA : ∀ g : Circle, g • A ⊆ A) (hAc : IsClosed A) (h : CohomologyFG X A intCoeff.{u}) :
    CohomologyFG (fixedPoints Circle X) (Subtype.val ⁻¹' A) intCoeff.{u} ∧
      CohomologyFG (orbitRel.Quotient Circle X) (orbitMk Circle X '' A) intCoeff.{u} :=
  cohomologyFG_fixed_orbit_of_intCohomologyFG hA hAc hB hfin hX h

end CompactTransformationGroups

namespace CompactTransformationGroups

universe u

variable {k : ℕ} {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X]
  [MulAction (Fin k → Circle) X] [ContinuousSMul (Fin k → Circle) X]

/-- **Corollary III.10.10** (p. 164), spheres: Theorem III.10.2 with rational coefficients. Let
`G = Tᵏ` act on a `Tᵏ`-finitistic rational Čech cohomology `n`-sphere `X` with only a finite
number of orbit types. Then `X^G` is a rational Čech cohomology `r`-sphere for some `−1 ≤ r ≤ n`
and `n − r` is even: either `X^G` is empty (`r = −1`) and `n` is odd, or `X^G` is a rational Čech
cohomology `r`-sphere with `0 ≤ r ≤ n` and `n − r` even. -/
theorem corollary_III_10_10_sphere (hX : TorusFinitistic k X) {n : ℕ}
    (hS : IsRatCohomologySphere X n)
    (hfin : (range fun x : X => stabilizer (Fin k → Circle) x).Finite) :
    (IsEmpty (fixedPoints (Fin k → Circle) X) ∧ Odd n) ∨
      ∃ r ≤ n, IsRatCohomologySphere (fixedPoints (Fin k → Circle) X) r ∧ Even (n - r) :=
  torus_fixed_isRatCohomologySphere hX hfin hS

/-- **Corollary III.10.10** (p. 164), disks: Theorem III.10.3 with rational coefficients. Let
`G = Tᵏ` act on a `Tᵏ`-finitistic space `X` with only finitely many orbit types, let `A ⊆ X` be
closed and invariant, and let `(X, A)` be a rational Čech cohomology `n`-disk. Then `(X^G, A^G)`
is a rational Čech cohomology `r`-disk for some `0 ≤ r ≤ n`, and `n − r` is even. -/
theorem corollary_III_10_10_disk (hX : TorusFinitistic k X) {A : Set X} (hAc : IsClosed A)
    (hA : ∀ g : Fin k → Circle, g • A ⊆ A) {n : ℕ} (hD : IsRatCohomologyDisk X A n)
    (hfin : (range fun x : X => stabilizer (Fin k → Circle) x).Finite) :
    ∃ r ≤ n, IsRatCohomologyDisk (fixedPoints (Fin k → Circle) X) (Subtype.val ⁻¹' A) r ∧
      Even (n - r) :=
  torus_fixed_isRatCohomologyDisk hX hfin hAc hA hD

/-- **Corollary III.10.14** (p. 166), spheres: Theorem III.10.2 without the condition of finite
type. Let `G = Tᵏ` act on a `Tᵏ`-finitistic integral Čech cohomology `n`-sphere `X` with only a
finite number of orbit types. Then `X^G` is an integral Čech cohomology `r`-sphere for some
`−1 ≤ r ≤ n` and `n − r` is even. -/
theorem corollary_III_10_14_sphere (hX : TorusFinitistic k X) {n : ℕ}
    (hS : IsIntCohomologySphere X n)
    (hfin : (range fun x : X => stabilizer (Fin k → Circle) x).Finite) :
    (IsEmpty (fixedPoints (Fin k → Circle) X) ∧ Odd n) ∨
      ∃ r ≤ n, IsIntCohomologySphere (fixedPoints (Fin k → Circle) X) r ∧ Even (n - r) :=
  torus_fixed_isIntCohomologySphere_of_torusFinitistic hX hfin hS

/-- **Corollary III.10.14** (p. 166), disks: Theorem III.10.3 without the condition of finite
type. Let `G = Tᵏ` act on a `Tᵏ`-finitistic space `X` with only finitely many orbit types, let
`A ⊆ X` be closed and invariant, and let `(X, A)` be an integral Čech cohomology `n`-disk. Then
`(X^G, A^G)` is an integral Čech cohomology `r`-disk for some `0 ≤ r ≤ n`, and `n − r` is
even. -/
theorem corollary_III_10_14_disk (hX : TorusFinitistic k X) {A : Set X} (hAc : IsClosed A)
    (hA : ∀ g : Fin k → Circle, g • A ⊆ A) {n : ℕ} (hD : IsIntCohomologyDisk X A n)
    (hfin : (range fun x : X => stabilizer (Fin k → Circle) x).Finite) :
    ∃ r ≤ n, IsIntCohomologyDisk (fixedPoints (Fin k → Circle) X) (Subtype.val ⁻¹' A) r ∧
      Even (n - r) :=
  torus_fixed_isIntCohomologyDisk_of_torusFinitistic hX hfin hAc hA hD

end CompactTransformationGroups

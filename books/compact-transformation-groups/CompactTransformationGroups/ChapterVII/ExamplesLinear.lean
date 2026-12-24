module

public import TopComb.CechBorel.FixedPointExercises.RealProjectiveCohomology
public import TopComb.CechBorel.InvolutionExamples.FourSphere
public import TopComb.CechBorel.InvolutionExamples.SpecialUnitaryCohomology
public import TopComb.CechBorel.InvolutionExamples.SpecialUnitaryInverse
public import TopComb.CechBorel.InvolutionExamples.TangentSpheres
public import TopComb.CechBorel.InvolutionExamples.TwoSpheres
public import TopComb.KTheory.FixedPointRepresentationExamples.SpecialUnitaryManifold
public import TopComb.TransformationGroups.ProjectiveActions.OrbitComplement
public import TopComb.TransformationGroups.ProjectiveActions.ProjectiveRings
public import TopComb.TransformationGroups.ProjectiveActions.QuaternionicLinear

/-!
# Chapter VII: examples of linear actions and of involutions on `Sⁿ × Sᵐ`

Examples of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972),
Section VII.4 (pp. 388–391) and Section VII.8 (pp. 413–415).

Encodings.

* The spheres are the unit spheres of the Euclidean spaces with their standard smooth structures,
  and `S⁻¹` is the empty unit sphere of `ℝ⁰`. An involution is a map `T` with `T ∘ T = 1`, and its
  fixed point set is `{p | T p = p}`.
* The number `Φ(n)` of the integers `i ≡ 0, 1, 2, 4 mod 8` with `1 ≤ i ≤ n` (p. 363) is
  `TauCeti.adamsCliffordExp n`.
* The spaces `ℝPʰ`, `ℂPʰ`, `ℚPʰ` are the orbit spaces of the unit spheres, and `mk h x` is the line
  of the unit vector `x`; `ℚPʰ` is the right projective space. The circle group is
  `S¹ = {z ∈ ℂ | |z| = 1}`, and `Cech.circleRoots m` is its subgroup of the `z` with `zᵐ = 1`: the
  cyclic group `ℤ_m` for `m ≥ 1`, and the circle for `m = 0`.
* `X ∼ Pʰ(n)` over a ring `R` is `Cech.IsCohomologyProjectiveSpace R X h n`.

The results:

* Section VII.3 (p. 378): `example_VII_3_projective_spaces`, the cohomology rings of `ℝPʰ`, `ℂPʰ`,
  `ℚPʰ`.
* Section VII.4 (p. 388): the linear actions on projective spaces and their fixed point sets,
  `example_VII_4_linear_real`, `example_VII_4_linear_complex`,
  `example_VII_4_linear_complex_circle`, `example_VII_4_linear_quaternionic`,
  `example_VII_4_linear_quaternionic_circle`; the involution on `ℚPʰ` with `F ≈ ℂPʰ`,
  `example_VII_4_quaternionic_involution`; the conjugation of `ℂPʰ` with `F ≈ ℝPʰ`,
  `example_VII_4_conjugation`.
* Section VII.4 (p. 391): `example_VII_4_four_sphere`, the action of the circle on `S⁴` without one
  free orbit, and the degrees of the fixed point sets of `ℤ_p` and `ℤ_q`.
* Section VII.8, case (3) (pp. 413–414): `example_VII_8_case_3_real` with `F ≈ ℝP³`, and
  `example_VII_8_case_3_complex` with `F ≈ ℂP³`.
* Section VII.8 (p. 414): `example_VII_8_special_unitary`, the involution `A ↦ A⁻¹` on `SU(3)`.
* Section VII.8, case (5) (p. 415): `example_VII_8_case_5`, and `example_VII_8_case_6` for one
  sphere.
-/

@[expose] public section

noncomputable section

open TauCeti (adamsCliffordExp ComplexProjectiveSpace QuaternionicProjectiveSpace
  RealProjectiveSpace)
open MulAction (fixedPoints)
open Metric TopComb
open scoped Manifold ContDiff RealInnerProductSpace Quaternion

namespace CompactTransformationGroups

/-- The unit sphere `Sⁿ` of `ℝⁿ⁺¹`. -/
local notation "𝕊" n:max => sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1

/-! ### Section VII.4: linear actions on projective spaces -/

/-- **Section VII.3, the examples of the spaces `X ∼ Pʰ(n)`** (p. 378): `ℝPʰ ∼₂ Pʰ(1)` for `h ≥ 1`,
and over every commutative ring `R`, so for the integers and modulo every prime, `ℂPʰ ∼ Pʰ(2)` and
`ℚPʰ ∼ Pʰ(4)`. -/
theorem example_VII_3_projective_spaces (h : ℕ) :
    (1 ≤ h → Cech.IsCohomologyProjectiveSpace (ZMod 2) (RealProjectiveSpace h) h 1) ∧
      ∀ (R : Type) [CommRing R],
        Cech.IsCohomologyProjectiveSpace R (ComplexProjectiveSpace h) h 2 ∧
          Cech.IsCohomologyProjectiveSpace R (QuaternionicProjectiveSpace h) h 4 :=
  ⟨CechBorel.isCohomologyProjectiveSpace_realProjectiveSpace, fun R _ =>
    ⟨Cech.isCohomologyProjectiveSpace_complexProjectiveSpace R h,
      Cech.isCohomologyProjectiveSpace_quaternionicProjectiveSpace R h⟩⟩

/-- **Section VII.4, the linear involutions of `ℝPʰ`** (p. 388). For signs `s₀, …, s_h` there is an
involution `(x₀ : ⋯ : x_h) ↦ (s₀ x₀ : ⋯ : s_h x_h)` of `ℝPʰ`. Its fixed point set is the disjoint
union of the spaces `ℝP^{n_c - 1}` for the signs `c` that occur, where `n_c` is the number of the
`i` with `s_i = c`. -/
theorem example_VII_4_linear_real {h : ℕ} (s : Fin (h + 1) → ℤˣ) :
    ∃ T : RealProjectiveSpace h → RealProjectiveSpace h, Continuous T ∧ Function.Involutive T ∧
      (∀ x y : sphere (0 : EuclideanSpace ℝ (Fin (h + 1))) 1,
        (∀ i, y.1 i = (((s i : ℤˣ) : ℤ) : ℝ) * x.1 i) →
          T (RealProjectiveSpace.mk h x) = RealProjectiveSpace.mk h y) ∧
      Nonempty ({p | T p = p} ≃ₜ
        Σ c : Set.range s, RealProjectiveSpace (Nat.card {i // s i = c} - 1)) :=
  ⟨realSignMap s, continuous_realSignMap s, involutive_realSignMap s, fun x _ hy =>
    (realSignMap_mk s x).trans (congrArg _ (Subtype.ext (PiLp.ext fun i => (hy i).symm))),
    nonempty_fixed_realSignMap s⟩

/-- **Section VII.4, the linear actions on `ℂPʰ`** (p. 388). For integers `a₀, …, a_h` there is an
action `z (z₀ : ⋯ : z_h) = (z^{a₀} z₀ : ⋯ : z^{a_h} z_h)` of the circle on `ℂPʰ`. For every `m`, the
fixed point set of the group of the `z` with `zᵐ = 1` is the disjoint union of the spaces
`ℂP^{n_c - 1}`, where `c` runs through the values of `a_i mod m` and `n_c` is the number of the `i`
with `a_i ≡ c mod m`. -/
theorem example_VII_4_linear_complex {h : ℕ} (a : Fin (h + 1) → ℤ) :
    ∃ _ : MulAction Circle (ComplexProjectiveSpace h),
      ContinuousSMul Circle (ComplexProjectiveSpace h) ∧
      (∀ (z : Circle) (x y : sphere (0 : EuclideanSpace ℂ (Fin (h + 1))) 1),
        (∀ i, y.1 i = (z : ℂ) ^ a i * x.1 i) →
          z • ComplexProjectiveSpace.mk h x = ComplexProjectiveSpace.mk h y) ∧
      ∀ m : ℕ, Nonempty (fixedPoints (Cech.circleRoots m) (ComplexProjectiveSpace h) ≃ₜ
        Σ c : Set.range fun i => (a i : ZMod m),
          ComplexProjectiveSpace (Nat.card {i // (a i : ZMod m) = c} - 1)) :=
  ⟨linearComplexAction a, continuousSMul_linearComplexAction a, fun z x _ hy =>
    (linearComplexAction_smul_mk a z x).trans (congrArg _ (Subtype.ext (PiLp.ext fun i =>
      (congrArg (· * x.1 i) (Circle.coe_zpow z (a i))).trans (hy i).symm))),
    nonempty_fixedPoints_linearComplexAction a⟩

/-- **Section VII.4, the linear circle actions on `ℂPʰ`** (p. 388): the fixed point set of the
circle for the action `z (z₀ : ⋯ : z_h) = (z^{a₀} z₀ : ⋯ : z^{a_h} z_h)` is the disjoint union of
the spaces `ℂP^{n_c - 1}`, where `c` runs through the values of `a_i` and `n_c` is the number of the
`i` with `a_i = c`. -/
theorem example_VII_4_linear_complex_circle {h : ℕ} (a : Fin (h + 1) → ℤ) :
    ∃ _ : MulAction Circle (ComplexProjectiveSpace h),
      ContinuousSMul Circle (ComplexProjectiveSpace h) ∧
      (∀ (z : Circle) (x y : sphere (0 : EuclideanSpace ℂ (Fin (h + 1))) 1),
        (∀ i, y.1 i = (z : ℂ) ^ a i * x.1 i) →
          z • ComplexProjectiveSpace.mk h x = ComplexProjectiveSpace.mk h y) ∧
      Nonempty (fixedPoints Circle (ComplexProjectiveSpace h) ≃ₜ
        Σ c : Set.range a, ComplexProjectiveSpace (Nat.card {i // a i = c} - 1)) :=
  ⟨linearComplexAction a, continuousSMul_linearComplexAction a, fun z x _ hy =>
    (linearComplexAction_smul_mk a z x).trans (congrArg _ (Subtype.ext (PiLp.ext fun i =>
      (congrArg (· * x.1 i) (Circle.coe_zpow z (a i))).trans (hy i).symm))),
    nonempty_fixedPoints_circle_linearComplexAction a⟩

/-- **Section VII.4, the linear actions on `ℚPʰ`** (p. 388). For integers `a₀, …, a_h` there is an
action `z (q₀ : ⋯ : q_h) = (z^{a₀} q₀ : ⋯ : z^{a_h} q_h)` of the circle on `ℚPʰ`. Let `m ≥ 0` and
let `absResidue m n` be the number `c` with `n ≡ ±c mod m`, `0 ≤ c ≤ m / 2` (`c = |n|` for `m = 0`).
The fixed point set of the group of the `z` with `zᵐ = 1` is the disjoint union of the spaces
`ℚP^{n_c - 1}` for the residues `c` with `2 c ≡ 0 mod m`, that is, `c = 0` and `c = m / 2`, and the
spaces `ℂP^{n_c - 1}` for the other residues `c`, where `n_c` is the number of the `i` with
`a_i ≡ ±c mod m`, for the `c` with `n_c ≥ 1`. -/
theorem example_VII_4_linear_quaternionic {h : ℕ} (a : Fin (h + 1) → ℤ) :
    ∃ _ : MulAction Circle (QuaternionicProjectiveSpace h),
      ContinuousSMul Circle (QuaternionicProjectiveSpace h) ∧
      (∀ (z : Circle) (x y : sphere (0 : PiLp 2 fun _ : Fin (h + 1) => ℍ[ℝ]) 1),
        (∀ i, y.1 i = ((z ^ a i : Circle) : ℂ) * x.1 i) →
          z • QuaternionicProjectiveSpace.mk h x = QuaternionicProjectiveSpace.mk h y) ∧
      ∀ m : ℕ, Nonempty (fixedPoints (Cech.circleRoots m) (QuaternionicProjectiveSpace h) ≃ₜ
        (Σ c : {c : ℕ // (m : ℤ) ∣ 2 * c ∧ ∃ i, absResidue m (a i) = c},
          QuaternionicProjectiveSpace (Nat.card {i // absResidue m (a i) = c} - 1)) ⊕
        (Σ c : {c : ℕ // ¬(m : ℤ) ∣ 2 * c ∧ ∃ i, absResidue m (a i) = c},
          ComplexProjectiveSpace (Nat.card {i // absResidue m (a i) = c} - 1))) :=
  ⟨linearQuaternionicAction a, continuousSMul_linearQuaternionicAction a, fun z x _ hy =>
    (linearQuaternionicAction_smul_mk a z x).trans (congrArg _ (Subtype.ext (PiLp.ext fun i =>
      (hy i).symm))), nonempty_fixedPoints_linearQuaternionicAction a⟩

/-- **Section VII.4, the linear circle actions on `ℚPʰ`** (p. 388): the fixed point set of the
circle for the action `z (q₀ : ⋯ : q_h) = (z^{a₀} q₀ : ⋯ : z^{a_h} q_h)` is the disjoint union of
`ℚP^{n₀ - 1}`, if some `a_i` is zero, and of the spaces `ℂP^{n_c - 1}` for the values `c > 0` of
`|a_i|`, where `n_c` is the number of the `i` with `|a_i| = c`. -/
theorem example_VII_4_linear_quaternionic_circle {h : ℕ} (a : Fin (h + 1) → ℤ) :
    ∃ _ : MulAction Circle (QuaternionicProjectiveSpace h),
      ContinuousSMul Circle (QuaternionicProjectiveSpace h) ∧
      (∀ (z : Circle) (x y : sphere (0 : PiLp 2 fun _ : Fin (h + 1) => ℍ[ℝ]) 1),
        (∀ i, y.1 i = ((z ^ a i : Circle) : ℂ) * x.1 i) →
          z • QuaternionicProjectiveSpace.mk h x = QuaternionicProjectiveSpace.mk h y) ∧
      Nonempty (fixedPoints Circle (QuaternionicProjectiveSpace h) ≃ₜ
        (Σ c : {c : ℕ // c = 0 ∧ ∃ i, (a i).natAbs = c},
          QuaternionicProjectiveSpace (Nat.card {i // (a i).natAbs = c} - 1)) ⊕
        (Σ c : {c : ℕ // ¬c = 0 ∧ ∃ i, (a i).natAbs = c},
          ComplexProjectiveSpace (Nat.card {i // (a i).natAbs = c} - 1))) :=
  ⟨linearQuaternionicAction a, continuousSMul_linearQuaternionicAction a, fun z x _ hy =>
    (linearQuaternionicAction_smul_mk a z x).trans (congrArg _ (Subtype.ext (PiLp.ext fun i =>
      (hy i).symm))), nonempty_fixedPoints_circle_linearQuaternionicAction a⟩

/-- **Section VII.4, an involution on `ℚPʰ` with `F = ℂPʰ`** (p. 388):
`(q₀ : ⋯ : q_h) ↦ (i q₀ : ⋯ : i q_h)`. -/
theorem example_VII_4_quaternionic_involution (h : ℕ) :
    ∃ T : QuaternionicProjectiveSpace h → QuaternionicProjectiveSpace h,
      Continuous T ∧ Function.Involutive T ∧
      (∀ x y : sphere (0 : PiLp 2 fun _ : Fin (h + 1) => ℍ[ℝ]) 1,
        (∀ i, y.1 i = (Complex.I : ℂ) * x.1 i) →
          T (QuaternionicProjectiveSpace.mk h x) = QuaternionicProjectiveSpace.mk h y) ∧
      Nonempty ({p | T p = p} ≃ₜ ComplexProjectiveSpace h) :=
  ⟨leftIMap h, continuous_leftIMap h, involutive_leftIMap h, fun x _ hy =>
    (leftIMap_mk h x).trans (congrArg _ (Subtype.ext (PiLp.ext fun i =>
      (congrArg (· * x.1 i) coeComplex_I).symm.trans (hy i).symm))), nonempty_fixed_leftIMap h⟩

/-- **Section VII.4, an involution on `ℂPʰ` with `F = ℝPʰ`** (p. 388): the conjugation
`(z₀ : ⋯ : z_h) ↦ (z̄₀ : ⋯ : z̄_h)`. -/
theorem example_VII_4_conjugation (h : ℕ) :
    ∃ T : ComplexProjectiveSpace h → ComplexProjectiveSpace h,
      Continuous T ∧ Function.Involutive T ∧
      (∀ x y : sphere (0 : EuclideanSpace ℂ (Fin (h + 1))) 1, (∀ i, y.1 i = star (x.1 i)) →
        T (ComplexProjectiveSpace.mk h x) = ComplexProjectiveSpace.mk h y) ∧
      Nonempty ({p | T p = p} ≃ₜ RealProjectiveSpace h) :=
  ⟨conjugationMap h, continuous_conjugationMap h, involutive_conjugationMap h, fun x _ hy =>
    (conjugationMap_mk h x).trans (congrArg _ (Subtype.ext (PiLp.ext fun i => (hy i).symm))),
    nonempty_fixed_conjugationMap h⟩

/-- **Section VII.4, the action on `S⁴` without a free orbit** (p. 391): let `p, q ≥ 2` be
relatively prime. On `WeightedSphere p q`, the unit sphere `S⁴` of `ℂ² ⊕ ℝ`, the circle acts by
`z (w₁, w₂, t) = (zᵖ w₁, z^q w₂, t)`; the first example of the book is `p = 2`, `q = 3`. Let
`X = OrbitComplement p q` be the complement of the orbit of `(1/√2, 1/√2, 0)`. Then `X` has the
integral cohomology of `S²`, the fixed point sets of `ℤ_p` and `ℤ_q` on `X` are 2-spheres, and the
restrictions of `Ȟ²(X; ℤ) ≅ ℤ` to them are the multiplications by `q` and by `p`. -/
theorem example_VII_4_four_sphere {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (h : p.Coprime q) :
    Cech.IsIntCohomologySphere (OrbitComplement p q) 2 ∧
      Nonempty (fixedPoints (Cech.circleRoots p) (OrbitComplement p q) ≃ₜ 𝕊 2) ∧
      Nonempty (fixedPoints (Cech.circleRoots q) (OrbitComplement p q) ≃ₜ 𝕊 2) ∧
      ∃ (φ : Cech.IntCohomology (OrbitComplement p q) 2 ≃+ ℤ)
        (ψ₁ : Cech.IntCohomology
          (fixedPoints (Cech.circleRoots p) (OrbitComplement p q)) 2 ≃+ ℤ)
        (ψ₂ : Cech.IntCohomology
          (fixedPoints (Cech.circleRoots q) (OrbitComplement p q)) 2 ≃+ ℤ),
        (∀ x, ψ₁ (Cech.intPull ⟨Subtype.val, continuous_subtype_val⟩ 2 x) = q * φ x) ∧
          ∀ x, ψ₂ (Cech.intPull ⟨Subtype.val, continuous_subtype_val⟩ 2 x) = p * φ x :=
  ⟨isIntCohomologySphere_orbitComplement (by omega) (by omega) h,
    (nonempty_fixedPoints_orbitComplement hp hq h).1,
    (nonempty_fixedPoints_orbitComplement hp hq h).2, exists_degree_orbitComplement hp hq h⟩

/-! ### Section VII.8: involutions on products of spheres -/

/-- **Section VII.8, an example of case (3)** (p. 413, J. C. Su). Let `2 ≤ n` and `m = n + k`,
`k ≥ 0`. There is a smooth involution `T(x, y) = (s x, s(y - 2⟨x, y⟩ x))` on `Sⁿ × Sᵐ`, where `s`
fixes the first three coordinates and changes the signs of the others, and `Sⁿ ⊂ Sᵐ` is the sphere
of the first `n + 1` coordinates. It is the differential of `s` on the sphere bundle of `τ ⊕ ε`,
where `τ` is the tangent bundle of `Sⁿ`. The fixed points are the orthonormal pairs `(x, y)` in
`ℝ³`, the unit tangent vectors of `S²`, and `F ≈ ℝP³`. -/
theorem example_VII_8_case_3_real {n m : ℕ} (hn : 2 ≤ n) (h : n ≤ m) :
    ∃ T : 𝕊 n × 𝕊 m → 𝕊 n × 𝕊 m,
      ContMDiff ((𝓡 n).prod (𝓡 m)) ((𝓡 n).prod (𝓡 m)) ∞ T ∧ Function.Involutive T ∧
      (∀ p, T p = p ↔ (∀ i : Fin (n + 1), 3 ≤ (i : ℕ) → p.1.1 i = 0) ∧
        (∀ i : Fin (m + 1), 3 ≤ (i : ℕ) → p.2.1 i = 0) ∧
        ⟪initialIncl (Nat.succ_le_succ h) p.1.1, p.2.1⟫ = 0) ∧
      Nonempty ({p | T p = p} ≃ₜ RealProjectiveSpace 3) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) = m + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  let D := tangentInvolution (Nat.succ_le_succ h)
  exact ⟨D.toMap, D.contMDiff_toMap, D.involutive_toMap, tangentInvolution_toMap_eq_self_iff _,
    ⟨(fixedTangentHomeomorph (Nat.succ_le_succ hn) _).symm⟩⟩

/-- **Section VII.8, an example of case (3)** (p. 414, Su). For `m ≥ 5` there is a smooth involution
on `S⁴ × Sᵐ`, trivial on `S⁴`, with `F ≈ ℂP³`. -/
theorem example_VII_8_case_3_complex {m : ℕ} (hm : 5 ≤ m) :
    ∃ T : 𝕊 4 × 𝕊 m → 𝕊 4 × 𝕊 m,
      ContMDiff ((𝓡 4).prod (𝓡 m)) ((𝓡 4).prod (𝓡 m)) ∞ T ∧ Function.Involutive T ∧
      (∀ p, (T p).1 = p.1) ∧ Nonempty ({p | T p = p} ≃ₜ ComplexProjectiveSpace 3) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (4 + 1))) = 4 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) = m + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨D, h, e⟩ := exists_fourSphereInvolution hm
  exact ⟨D.toMap, D.contMDiff_toMap, D.involutive_toMap, fun p => Subtype.ext (h _), e⟩

/-- **Section VII.8, the inversion of `SU(3)`** (p. 414). The group `SU(3)` has the integral
cohomology ring of `S³ × S⁵`, that is, `SU(3) ∼_ℤ S³ × S⁵`, and `SU(3) ∼₂ S³ × S⁵` in the form of
Theorem VII.8.1. The map `A ↦ A⁻¹` is a smooth involution on the Lie group `SU(3)`, and its fixed
point set is homeomorphic to the disjoint union of a point and `ℂP²`. -/
theorem example_VII_8_special_unitary :
    Cech.IsOddSphereProduct ℤ (Matrix.specialUnitaryGroup (Fin 3) ℂ) ![3, 5] ∧
      Cech.IsCohomologySphereProduct (ZMod 2) (Matrix.specialUnitaryGroup (Fin 3) ℂ) 3 5 ∧
      (∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (_ : FiniteDimensional ℝ E)
        (_ : ChartedSpace E (Matrix.specialUnitaryGroup (Fin 3) ℂ)),
        LieGroup 𝓘(ℝ, E) ∞ (Matrix.specialUnitaryGroup (Fin 3) ℂ) ∧
          ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ fun A : Matrix.specialUnitaryGroup (Fin 3) ℂ => A⁻¹) ∧
      (Function.Involutive fun A : Matrix.specialUnitaryGroup (Fin 3) ℂ => A⁻¹) ∧
      Nonempty ({A : Matrix.specialUnitaryGroup (Fin 3) ℂ | A⁻¹ = A} ≃ₜ
        PUnit.{1} ⊕ ComplexProjectiveSpace 2) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨E, i₁, i₂, i₃, i₄, hE, -⟩ := exists_lieGroup_specialUnitaryGroup 3
  refine ⟨Cech.isOddSphereProduct_specialUnitaryGroup_three,
    Cech.isCohomologySphereProduct_specialUnitaryGroup_three 2,
    ⟨E, i₁, i₂, i₃, i₄, hE, ?_⟩, inv_involutive, ⟨fixedInverseHomeomorph.symm⟩⟩
  exact @contMDiff_inv ℝ _ E _ E _ _ 𝓘(ℝ, E) ∞ _ _ i₄ _ hE

/-- **Section VII.8, examples of case (5)** (p. 415). Let `-1 ≤ q, r ≤ m` such that `r - q` is
divisible by `2 ^ Φ(n)`, and let `τ(x₀, x₁, …, x_n) = (x₀, -x₁, …, -x_n)` on `Sⁿ`, with the fixed
points `w₀ = e₀` and `w₁ = -e₀`. There is a map `φ` from `Sⁿ` to the orthogonal maps of `ℝᵐ⁺¹` with
`φ(τ x) = φ(x)⁻¹`, such that `φ(w₀)` is the identity on the first `q + 1` coordinates and `-1` on
the others, `φ(w₁)` is the identity on the first `r + 1` coordinates and `-1` on the others, and
`T(x, y) = (τ x, φ(x) y)` is a smooth involution on `Sⁿ × Sᵐ` with `F ≈ S^q + S^r`. -/
theorem example_VII_8_case_5 {n m : ℕ} {q r : ℤ} (hq : -1 ≤ q) (hqm : q ≤ m) (hr : -1 ≤ r)
    (hrm : r ≤ m) (h : (2 : ℤ) ^ adamsCliffordExp n ∣ r - q) :
    ∃ (φ : 𝕊 n → EuclideanSpace ℝ (Fin (m + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m + 1)))
      (T : 𝕊 n × 𝕊 m → 𝕊 n × 𝕊 m),
      (∀ p i, (T p).1.1 i = if i = 0 then p.1.1 i else -p.1.1 i) ∧
      (∀ p, (T p).2.1 = φ p.1 p.2.1) ∧ (∀ p, φ (T p).1 = (φ p.1).symm) ∧
      (∀ y i, φ (firstPole n) y i = if (i : ℤ) ≤ q then y i else -y i) ∧
      (∀ y i, φ (-firstPole n) y i = if (i : ℤ) ≤ r then y i else -y i) ∧
      ContMDiff ((𝓡 n).prod (𝓡 m)) ((𝓡 n).prod (𝓡 m)) ∞ T ∧ Function.Involutive T ∧
      Nonempty ({p | T p = p} ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (q + 1).toNat)) 1 ⊕
        sphere (0 : EuclideanSpace ℝ (Fin (r + 1).toNat)) 1) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) = m + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have ha : (q + 1).toNat ≤ m + 1 := by omega
  have hb : (r + 1).toNat ≤ m + 1 := by omega
  obtain ⟨D, h1, h2, h5, h3, h4⟩ := exists_twoSpheresInvolution (n := n) ha hb
    (by rwa [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega),
      add_sub_add_right_eq_sub])
  choose φ hφ using fun x : 𝕊 n => h2 x (norm_eq_of_mem_sphere x)
  refine ⟨φ, D.toMap, fun p i => ?_, fun p => (hφ _ _).symm, fun p => ?_, fun y i => ?_,
    fun y i => ?_, D.contMDiff_toMap, D.involutive_toMap,
    ⟨(fixedTwoSpheresHomeomorph ha hb h1 h3 h4).symm⟩⟩
  · rw [D.coe_toMap_fst, h1, signIsometry_apply]
  · refine LinearIsometryEquiv.ext fun y => ?_
    obtain ⟨z, rfl⟩ := (φ p.1).surjective y
    rw [LinearIsometryEquiv.symm_apply_apply, hφ, hφ]
    exact h5 _ (norm_eq_of_mem_sphere p.1) z
  · rw [hφ]
    refine (congrArg (· i) (h3 y)).trans ?_
    rw [signIsometry_apply]
    exact if_congr (by omega) rfl rfl
  · rw [hφ]
    refine (congrArg (· i) (h4 y)).trans ?_
    rw [signIsometry_apply]
    exact if_congr (by omega) rfl rfl

/-- **Section VII.8, examples of case (6)** (p. 415). If `q + 1` is divisible by `2 ^ Φ(n)` and
`-1 ≤ q ≤ m`, then there is a smooth involution on `Sⁿ × Sᵐ` with `F ≈ S^q`: the case `r = -1` of
`example_VII_8_case_5`. -/
theorem example_VII_8_case_6 {n m : ℕ} {q : ℤ} (hq : -1 ≤ q) (hqm : q ≤ m)
    (h : (2 : ℤ) ^ adamsCliffordExp n ∣ q + 1) :
    ∃ T : 𝕊 n × 𝕊 m → 𝕊 n × 𝕊 m,
      ContMDiff ((𝓡 n).prod (𝓡 m)) ((𝓡 n).prod (𝓡 m)) ∞ T ∧ Function.Involutive T ∧
      Nonempty ({p | T p = p} ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (q + 1).toNat)) 1) := by
  obtain ⟨-, T, -, -, -, -, -, h1, h2, ⟨e⟩⟩ := example_VII_8_case_5 (n := n) hq hqm le_rfl
    (by omega : (-1 : ℤ) ≤ m) (by rw [show (-1 : ℤ) - q = -(q + 1) by ring]; exact dvd_neg.2 h)
  have : Subsingleton (EuclideanSpace ℝ (Fin ((-1 : ℤ) + 1).toNat)) :=
    inferInstanceAs (Subsingleton (EuclideanSpace ℝ (Fin 0)))
  have : IsEmpty (sphere (0 : EuclideanSpace ℝ (Fin ((-1 : ℤ) + 1).toNat)) 1) :=
    sphere_isEmpty_of_subsingleton
  exact ⟨T, h1, h2, ⟨e.trans (Homeomorph.sumEmpty _ _)⟩⟩

end CompactTransformationGroups

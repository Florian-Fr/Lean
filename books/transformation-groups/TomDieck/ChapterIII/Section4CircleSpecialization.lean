module

public import Mathlib.RingTheory.Localization.Away.Basic
public import TopComb.ClassifyingSpaces.Circle.CircleSpecialization

/-!
# Chapter III, Section 4. Specialization for the circle

T. tom Dieck, *Transformation Groups*, III.(4.11)–(4.15), pp. 199–200, in the case `p = 0`: the
group is the circle and `K` is a field of characteristic zero (`K = ℚ` in the book). We use singular
cohomology of single spaces, and `H*_G(X)` is the cohomology of the Borel construction
`(ES¹ × X)/S¹` with Milnor's countable join. The hypotheses for the fixed point set are those of the
localization theorem: the fixed point set is taut, and its complement has a finite open invariant
cover by sets with equivariant maps to orbits `S¹/H`, `H` finite. The isomorphism (4.15) is an
isomorphism of `K`-algebras; the `ℤ/2`-grading is recorded by the parity of the degrees.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti TopComb TopComb.CircleBorel TensorProduct

namespace TomDieck

/-- **Convention (4.11)** (p. 200) for the zero ideal of `ℤ`: the group `S¹` and the prime field `ℚ`
of characteristic zero. -/
abbrev convention_III_4_11_circle : Type × Type := (Circle, ℚ)

/-- A homomorphism of commutative rings with `η(t) = 1` extends uniquely to the localization at the
powers of `t`. -/
private theorem existsUnique_away_lift {R S : Type} [CommRing R] [CommRing S] (η : R →+* S) (t : R)
    (h : η t = 1) : ∃! φ : Localization.Away t →+* S, ∀ x, φ (algebraMap _ _ x) = η x := by
  have hu : IsUnit (η t) := h ▸ isUnit_one
  refine ⟨IsLocalization.Away.lift t hu, fun x ↦ IsLocalization.Away.lift_eq t hu x,
    fun φ hφ ↦ IsLocalization.ringHom_ext (Submonoid.powers t) (RingHom.ext fun x ↦ ?_)⟩
  exact (hφ x).trans (IsLocalization.Away.lift_eq t hu x).symm

section Classifying

variable (K : Type) [CommRing K]

/-- **Display (4.12)** (p. 200) for `p = 0`: `H*(BS¹; K) ≅ K[t]` with `t ∈ H²(BS¹; K)`. The
statement holds for every commutative ring `K`. -/
theorem display_III_4_12_circle :
    ∃ e : Polynomial K ≃ₐ[K] CohomologyRing K (TopCat.of (MilnorJoin.Base Circle)),
      e Polynomial.X = cohomologyOf 2 (circleChern K) :=
  ⟨circleRingEquiv K, circleRingEquiv_X K⟩

/-- **Display (4.13)** (p. 200) for `p = 0`: there is a unique homomorphism of `K`-algebras
`η : H*(BS¹; K) → K` with `η(t) = 1`, and it vanishes on the classes of odd degree. -/
theorem display_III_4_13_circle :
    ∃ η : CohomologyRing K (TopCat.of (MilnorJoin.Base Circle)) →ₐ[K] K,
      η (cohomologyOf 2 (circleChern K)) = 1 ∧
      (∀ φ : CohomologyRing K (TopCat.of (MilnorJoin.Base Circle)) →ₐ[K] K,
        φ (cohomologyOf 2 (circleChern K)) = 1 → φ = η) ∧
      ∀ n, Odd n → ∀ x, η (cohomologyOf n x) = 0 :=
  ⟨circleEta K, circleEta_chern K, circleEta_unique K, fun _ ↦ circleEta_of_odd K⟩

/-- **Display (4.14)** (p. 200) for `p = 0`: the homomorphism `η` extends uniquely to the
localization `S⁻¹H*(BS¹; K)` at the powers of `t`. -/
theorem display_III_4_14_circle :
    ∃! φ : Localization.Away (cohomologyOf 2 (circleChern K)) →+* K,
      ∀ x, φ (algebraMap _ _ x) = circleEta K x :=
  existsUnique_away_lift (circleEta K).toRingHom _ (circleEta_chern K)

end Classifying

section Fixed

variable {K : Type} [Field K] [CharZero K] {X : Type} [TopologicalSpace X] [MulAction Circle X]
  [ContinuousSMul Circle X] [T2Space X]
  (htaut : IsCircleTaut K (fixedSetSubMulAction Circle X))
  (hfin : IsFiniteSubgroupType (subMulActionCompl (fixedSetSubMulAction Circle X)))

local notation "F" => (fixedSetSubMulAction Circle X)

include htaut hfin

/-- **The localization theorem used in (4.15)** (p. 200) for the circle: some power of `t`
annihilates the kernel and the cokernel of the restriction `H*_G(X; K) → H*_G(X^G; K)`, so the
restriction is an isomorphism after inverting `t`. -/
theorem display_III_4_15_circle_localization :
    ∃ r, (∀ x, cohomologyRingMap (K := K) (TopCat.ofHom (CircleRelative.incl F)) x = 0 →
      baseClass K X ^ r * x = 0) ∧
    ∀ y, ∃ x, cohomologyRingMap (K := K) (TopCat.ofHom (CircleRelative.incl F)) x =
      baseClass K F ^ r * y :=
  isCircleLocalIso_fixedSet htaut hfin

/-- **Display (4.15)** (p. 200) for `p = 0`: there is an isomorphism of `K`-algebras
`H*_G(X; K) ⊗_{H*(BG; K)} K_η ≅ H*(X^G; K)`, where `K_η` is `K` as a module along `η`. It maps `x ⊗
1` to `Θ(x)`, the restriction of `x` to `H*_G(X^G; K) ≅ H*(X^G; K)[t]` evaluated at `t = 1`. -/
theorem display_III_4_15_circle :
    ∃ e : (CohomologyRing K (TopCat.of (Base X)) ⊗[CohomologyRing K
        (TopCat.of (MilnorJoin.Base Circle))] EtaModule K) ≃ₐ[K] CohomologyRing K (TopCat.of F),
      ∀ x, e (x ⊗ₜ 1) = fixedSpecialization K X x :=
  exists_tensorSpecializationEquiv (isCircleLocalIso_fixedSet htaut hfin)

/-- **Display (4.15)** (p. 200) for `p = 0`, as a presentation: the homomorphism of `K`-algebras
`Θ : H*_G(X; K) → H*(X^G; K)` is surjective, its kernel is `(t - 1) H*_G(X; K)`, and it preserves
the parity of degrees. -/
theorem display_III_4_15_circle_kernel :
    Function.Surjective (fixedSpecialization K X) ∧
    (∀ x, fixedSpecialization K X x = 0 ↔ ∃ z, x = (baseClass K X - 1) * z) ∧
    ∀ (n i : ℕ) (y : CohomologyGroup K (TopCat.of (Base X)) n), i % 2 ≠ n % 2 →
      fixedSpecialization K X (cohomologyOf n y) i = 0 :=
  ⟨surjective_fixedSpecialization htaut hfin, fixedSpecialization_eq_zero_iff htaut hfin,
    fun _ _ y hi ↦ fixedSpecialization_parity K y hi⟩

end Fixed

/-- **Naturality in (4.15)** (p. 200) for `p = 0`: the homomorphisms `Θ` commute with the maps
induced by an equivariant map `f : X → Y`. -/
theorem display_III_4_15_circle_natural (K : Type) [CommRing K] {X Y : Type} [TopologicalSpace X]
    [MulAction Circle X] [ContinuousSMul Circle X] [TopologicalSpace Y] [MulAction Circle Y]
    [ContinuousSMul Circle Y] (f : EquivariantMap Circle X Y)
    (y : CohomologyRing K (TopCat.of (Base Y))) :
    fixedSpecialization K X (cohomologyRingMap (TopCat.ofHom (borelInduced f)) y) =
      cohomologyRingMap (TopCat.ofHom (fixedInduced f)) (fixedSpecialization K Y y) :=
  fixedSpecialization_natural K f y

end TomDieck

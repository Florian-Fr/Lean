module

public import TopComb.ClassifyingSpaces.CircleActions.CircleComplexes

/-!
# T. tom Dieck, *Transformation Groups*, Section III.4: (4.15) for circle actions on complexes

Let `G = S¹` and let the coefficients be a field `K` of characteristic zero. The hypotheses of the
localization theorem used in (4.15) (p. 200) hold for `S¹`-complexes `X` of finite dimension and
finite orbit type: the fixed point set is a subcomplex, hence taut, and its complement has a finite
cover by open invariant sets with equivariant maps to orbits with finite isotropy group. So (4.15)
holds for such complexes without further hypotheses. The number of cells is not restricted.

The dimension is bounded by `L.skeletonLT d = univ`: all cells have dimension less than `d`. The
group `S¹` is abelian, so finite orbit type says that finitely many isotropy groups occur.
-/

@[expose] public section

open Set MulAction TopComb TopComb.CircleBorel
open scoped TensorProduct

namespace TomDieck

variable {K : Type} [Field K] [CharZero K] {X : Type} [TopologicalSpace X] [MulAction Circle X]
  [ContinuousSMul Circle X] (L : GCWComplex Circle (univ : Set X)) {d : ℕ}
  (hd : L.skeletonLT d = univ)
  (hfin : (range (stabilizer Circle : X → Subgroup Circle)).Finite)

local notation "F" => (fixedSetSubMulAction Circle X)

include hd hfin

omit [CharZero K] in
/-- **The hypotheses of (4.15)** (p. 200) for the circle: in an `S¹`-complex of finite dimension and
finite orbit type the fixed point set is taut for Borel cohomology, and its complement has finite
subgroup type. -/
theorem display_III_4_15_circle_complex_hypotheses :
    IsCircleTaut K F ∧ IsFiniteSubgroupType (subMulActionCompl F) :=
  ⟨isCircleTaut_fixedSet_of_complex L K, isFiniteSubgroupType_compl_of_complex L hd hfin⟩

/-- **The localization theorem used in (4.15)** (p. 200) for an `S¹`-complex of finite dimension and
finite orbit type: some power of `t` annihilates the kernel and the cokernel of the restriction
`H*_G(X; K) → H*_G(X^G; K)`. -/
theorem display_III_4_15_circle_complex_localization :
    ∃ r, (∀ x, cohomologyRingMap (K := K) (TopCat.ofHom (CircleRelative.incl F)) x = 0 →
      baseClass K X ^ r * x = 0) ∧
    ∀ y, ∃ x, cohomologyRingMap (K := K) (TopCat.ofHom (CircleRelative.incl F)) x =
      baseClass K F ^ r * y :=
  isCircleLocalIso_of_complex L K hd hfin

/-- **Display (4.15)** (p. 200) for `p = 0` and an `S¹`-complex of finite dimension and finite orbit
type: there is an isomorphism of `K`-algebras `H*_G(X; K) ⊗_{H*(BG; K)} K_η ≅ H*(X^G; K)`. It maps
`x ⊗ 1` to `Θ(x)`, the restriction of `x` to `H*_G(X^G; K) ≅ H*(X^G; K)[t]` evaluated at
`t = 1`. -/
theorem display_III_4_15_circle_complex :
    ∃ e : (CohomologyRing K (TopCat.of (Base X)) ⊗[CohomologyRing K
        (TopCat.of (MilnorJoin.Base Circle))] EtaModule K) ≃ₐ[K] CohomologyRing K (TopCat.of F),
      ∀ x, e (x ⊗ₜ 1) = fixedSpecialization K X x :=
  exists_tensorSpecializationEquiv (isCircleLocalIso_of_complex L K hd hfin)

/-- **Display (4.15)** (p. 200) for `p = 0` and an `S¹`-complex of finite dimension and finite orbit
type, as a presentation: the homomorphism of `K`-algebras `Θ : H*_G(X; K) → H*(X^G; K)` is
surjective, its kernel is `(t - 1) H*_G(X; K)`, and it preserves the parity of degrees. -/
theorem display_III_4_15_circle_complex_kernel :
    Function.Surjective (fixedSpecialization K X) ∧
    (∀ x, fixedSpecialization K X x = 0 ↔ ∃ z, x = (baseClass K X - 1) * z) ∧
    ∀ (n i : ℕ) (y : CohomologyGroup K (TopCat.of (Base X)) n), i % 2 ≠ n % 2 →
      fixedSpecialization K X (cohomologyOf n y) i = 0 :=
  ⟨(fixedSpecialization_of_localIso (isCircleLocalIso_of_complex L K hd hfin)).1,
    (fixedSpecialization_of_localIso (isCircleLocalIso_of_complex L K hd hfin)).2,
    fun _ _ y hi ↦ fixedSpecialization_parity K y hi⟩

end TomDieck

module

public import TopComb.CechBorel.FixedPointModules.HighDegreeQuotient
public import TopComb.CechBorel.FixedPointModules.QuaternionInvariants
public import TopComb.CechBorel.FixedPointModules.TorusExample

/-!
# Chapter III, Section 4. Display (4.34) for pairs and for nontrivial actions on the cohomology

T. tom Dieck, *Transformation Groups*, III, pp. 204–205. Let `G` be a generalized quaternion group
with centre `C` of order two. There is a homomorphism of algebras `η : H^*(BG; 𝔽₂) → 𝔽₂` that has
the value one on a class of degree four and vanishes in the degrees not divisible by four, and
(4.34) is the isomorphism of `ℤ/4`-graded spaces

`H_G^*(X, A; 𝔽₂) ⊗_{H^*(BG; 𝔽₂)} (𝔽₂)_η ≅ H^*(X^C, A^C; 𝔽₂)`.

The case `A = ∅` under a lifting condition is in `TomDieck.ChapterIII.Section4BorelFormula`. This
file contains the statement for pairs and the description of the left side for a nontrivial action
of `G/C` on `H^*(X^C, A^C; 𝔽₂)`. Throughout, `X` is a finitistic paracompact Hausdorff space, `A` is
closed and invariant, and `X^C` and `A^C` are taut in `X` and `A`.

The homomorphism `Θ` from the left to the right side is defined for every action
(`TopComb.FixedPointModules.quaternionSpecialized`): restriction to `(X^C, A^C)` and to `C`,
followed by the evaluation of `H_C^*(X^C, A^C) = 𝔽₂[s] ⊗ H^*(X^C, A^C)` at `s = 1`.

* `TomDieck.display_III_4_34_pair_character`: `η` exists and is unique.
* `TomDieck.display_III_4_34_pair_restriction`: the restriction to `(X^C, A^C)` is an isomorphism of
  graded spaces after extension of scalars, for every action.
* `TomDieck.display_III_4_34_pair_products`, `TomDieck.display_III_4_34_pair_relative_products`,
  `TomDieck.display_III_4_34_pair_natural`, `TomDieck.display_III_4_34_pair_boundary`: products,
  naturality and connecting homomorphisms.
* `TomDieck.display_III_4_34_pair`: (4.34) for a trivial action of `G` on `X^C`.
* `TomDieck.display_III_4_34_pair_lifts`: (4.34) if `H_G^*(X^C, A^C) → H^*(X^C, A^C)` is surjective.
* `TomDieck.display_III_4_34_pair_invariants`: the values of `Θ` are invariant under `G/C`, and if
  `Θ` is surjective, then `G/C` acts trivially on `H^*(X^C, A^C)`.
* `TomDieck.display_III_4_34_pair_projective`: if the groups `H^n(X^C, A^C)` are projective modules
  over `𝔽₂[G/C]`, the part of degree `d` of the left side is `H^*(X^C, A^C)^{G/C}`, for every
  `d ∈ ℤ/4`.
* `TomDieck.display_III_4_34_pair_periodicity`, `TomDieck.display_III_4_34_pair_high_degrees`: for
  every action, if `H^i(X^C, A^C) = 0` for `i > N`, the product with the class of degree four is
  bijective on `H_G^n(X^C, A^C)` for `n > N`, and for `m > N + 3` the part of the left side in the
  residue class of `m` is the quotient of `H_G^m(X^C, A^C)` by the products with the classes of `BG`
  of degree not divisible by four.
* `TomDieck.example_III_4_34_torus`: an action on the torus `X = X^C = S¹ × S¹` for which `G` acts
  trivially on `H^*(X^C; 𝔽₂)` and the two sides are not isomorphic in degree three.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti AlgebraicTopology TopComb TopComb.FixedPointModules
open TopComb.QuaternionAction TopComb.CyclicPairs TopComb.RelativeDouble
open TopComb.Volovikov.Periodicity (Cg Fp)

namespace TomDieck

variable {G : Type} [Group G] [Finite G] {k : ℕ} (e : G ≃* QuaternionGroup (2 ^ (k + 1)))

include e in
/-- **Page 204**: there is exactly one homomorphism of algebras `η : H^*(BG; 𝔽₂) → 𝔽₂` that has the
value one on some class of degree four and vanishes in the degrees not divisible by four. -/
theorem display_III_4_34_pair_character :
    ∃! η : BaseRing (ZMod 2) G →ₐ[ZMod 2] ZMod 2, IsPeriodicCharacter η :=
  existsUnique_isPeriodicCharacter e

variable {X : Type} [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X]
  (A : SubMulAction G X)

/-! ### Products, naturality and connecting homomorphisms -/

/-- **Display (4.34)**, products: `Θ(a x) = Θ(a) Θ(x)` for `a ∈ H_G^*(X; 𝔽₂)` and
`x ∈ H_G^*(X, A; 𝔽₂)`. -/
theorem display_III_4_34_pair_products
    (a : CohomologyRing (ZMod 2) (TopCat.of (borelSpace G X))) (x : PairTotal (ZMod 2) A) :
    quaternionEvaluation e A ((show CohomologyRing (ZMod 2) (borelPair A).fst from a) • x) =
      (show CohomologyRing (ZMod 2) (pair (centralPart e A : Set (fixedSpace e X))).fst from
        quaternionRingEvaluation e X a) • quaternionEvaluation e A x :=
  fixedPairEvaluation_smul _ _ _ A _ _ a x

/-- **Display (4.34)**, products of relative classes: `Θ(x y) = Θ(x) Θ(y)` for
`x, y ∈ H_G^*(X, A; 𝔽₂)`. -/
theorem display_III_4_34_pair_relative_products (x y : PairTotal (ZMod 2) A) :
    quaternionEvaluation e A (PairCohomology.forget (ZMod 2) (borelPair A) x • y) =
      PairCohomology.forget (ZMod 2) (pair (centralPart e A : Set (fixedSpace e X)))
        (quaternionEvaluation e A x) • quaternionEvaluation e A y :=
  fixedPairEvaluation_relative_product _ _ _ A _ _ x y

/-- **Display (4.34)**, naturality for an equivariant map `f : (Y, B) → (X, A)`. -/
theorem display_III_4_34_pair_natural {Y : Type} [TopologicalSpace Y] [MulAction G Y]
    [ContinuousConstSMul G Y] {B : SubMulAction G Y} (f : EquivariantMap G Y X)
    (hB : ∀ y ∈ B, f y ∈ A) (hf : ∀ y ∈ fixedSpace e Y, f y ∈ fixedSpace e X)
    (x : PairTotal (ZMod 2) A) :
    quaternionEvaluation e B (pairPullback (ZMod 2) f hB x) =
      PairCohomology.map (pairMap (B := (centralPart e B : Set (fixedSpace e Y)))
          (B' := (centralPart e A : Set (fixedSpace e X)))
          (restrictSubspace f hf).toContinuousMap fun y hy ↦ hB y.1 hy)
        (quaternionEvaluation e A x) :=
  fixedPairEvaluation_natural _ _ _ A _ _ _ f hB hf x

/-- **Display (4.34)**, the connecting homomorphisms: `Θ(δ y) = δ(Θ(y))` for `y ∈ H_G^*(A; 𝔽₂)`,
where `Θ(y) ∈ H^*(A^C; 𝔽₂)` is the restriction of `y` to `A^C` and `C` with the evaluation at
`s = 1`. -/
theorem display_III_4_34_pair_boundary
    (y : CohomologyRing (ZMod 2) (TopCat.of (borelSpace G A))) :
    quaternionEvaluation e A (PairCohomology.delta (ZMod 2) (borelPair A) y) =
      PairCohomology.delta (ZMod 2) (pair (centralPart e A : Set (fixedSpace e X)))
        (centralEvaluation (centralHom e) orderTwoT_ne orderTwoS_ne (F := centralPart e A)
          (fun a x ↦ Subtype.ext (smul_subspace _ (centralHom_smul e) a x.1))
          (cohomologyRingMap (TopCat.ofHom (borelMap (subsetMap (A := A) (B := centralPart e A)
            (Volovikov.subMulActionIncl (fixedSpace e X)) fun _ h ↦ h))) y)) :=
  fixedPairEvaluation_delta _ _ _ A _ _ y

variable {η : BaseRing (ZMod 2) G →ₐ[ZMod 2] ZMod 2} (hη : IsPeriodicCharacter η)

/-- **Display (4.34) and invariant classes.** The values of `Θ` are invariant under the action of
`G/C` on `H^*(X^C, A^C; 𝔽₂)`. If `Θ` is surjective, then `G/C` acts trivially on this space. -/
theorem display_III_4_34_pair_invariants :
    (∀ q, quaternionSpecialized e A hη q ∈ plainInvariants (ZMod 2) (centralPart e A)) ∧
      (Function.Surjective (quaternionSpecialized e A hη) → ∀ n g, centralRep e A n g = 1) :=
  ⟨quaternionSpecialized_mem_invariants e A hη, plainRep_eq_one_of_quaternionSpecialized e A hη⟩

/-! ### The isomorphisms -/

variable [T2Space X] [ParacompactSpace X] {A} (hfin : Cech.Finitistic X)
  (hA : IsClosed (A : Set X)) (hx : IsBorelTaut (Fp 2) (fixedSpace e X))
  (ha : IsBorelTaut (Fp 2) (fixedSpace e A))

include hη hfin hA hx ha

/-- **Display (4.34)**, the restriction to the fixed points of `C`, for every action: the map
`H_G^*(X, A) ⊗_{H^*(BG)} (𝔽₂)_η → H_G^*(X^C, A^C) ⊗_{H^*(BG)} (𝔽₂)_η` is an isomorphism, and it maps
the part of degree `d ∈ ℤ/4` onto the part of degree `d`. -/
theorem display_III_4_34_pair_restriction :
    Function.Bijective (PairSpecialized.map (ZMod 2) (η := η.toLinearMap) (A := A)
        (B := centralPart e A) (Volovikov.subMulActionIncl (fixedSpace e X)) fun _ h ↦ h) ∧
      ∀ d : ZMod 4, (PairSpecialized.part (ZMod 2) (A := A) (η := η.toLinearMap) 4 d).map
          (PairSpecialized.map (ZMod 2) (B := centralPart e A)
            (Volovikov.subMulActionIncl (fixedSpace e X)) fun _ h ↦ h) =
        PairSpecialized.part (ZMod 2) (A := centralPart e A) 4 d := by
  obtain ⟨u, hu⟩ := hη.period
  exact ⟨bijective_restrictCentral e hu hfin hA hx ha, restrictCentral_part e hη hfin hA hx ha⟩

/-- **Display (4.34) for pairs and nontrivial actions.** Let the groups `H^n(X^C, A^C; 𝔽₂)` be
projective modules over the group ring `𝔽₂[G/C]`. For every `d ∈ ℤ/4` the homomorphism `Θ` maps the
part of degree `d` of `H_G^*(X, A; 𝔽₂) ⊗_{H^*(BG; 𝔽₂)} (𝔽₂)_η` isomorphically onto the space
`H^*(X^C, A^C; 𝔽₂)^{G/C}` of the invariant classes of all degrees. -/
theorem display_III_4_34_pair_projective
    (hP : ∀ n, Module.Projective (MonoidAlgebra (ZMod 2) (G ⧸ (centralHom e).range))
      ((centralRep e A n).ofQuotient (centralHom e).range).asModule) (d : ZMod 4) :
    ∃ E : PairSpecialized.part (ZMod 2) (A := A) (η := η.toLinearMap) 4 d ≃ₗ[ZMod 2]
        plainInvariants (ZMod 2) (centralPart e A),
      ∀ q, (E q : PlainTotal 2 (centralPart e A)) = quaternionSpecialized e A hη q :=
  exists_quaternionInvariantEquiv_of_projective e hη hfin hA hx ha hP d

variable (hfd : ∀ n, Module.Finite (ZMod 2) (PlainGroup (ZMod 2) (centralPart e A) n))

include hfd

/-- **Display (4.34) for pairs** if the restriction `H_G^*(X^C, A^C; 𝔽₂) → H^*(X^C, A^C; 𝔽₂)` to the
fibre is surjective and the groups `H^n(X^C, A^C; 𝔽₂)` are finite. The homomorphism `Θ` is an
isomorphism, and there is an isomorphism that maps the part of degree `d ∈ ℤ/4` onto the sum of the
groups `H^n(X^C, A^C; 𝔽₂)` with `n ≡ d` modulo four. -/
theorem display_III_4_34_pair_lifts
    (h : ∀ n, Function.Surjective (fibreRestriction (ZMod 2) (centralPart e A) n)) :
    Function.Bijective (quaternionSpecialized e A hη) ∧
      ∃ E : PairSpecialized (ZMod 2) A η.toLinearMap ≃ₗ[ZMod 2] PlainTotal 2 (centralPart e A),
        ∀ d : ZMod 4, (PairSpecialized.part (ZMod 2) (A := A) 4 d).map E.toLinearMap =
          LinearMap.range
            (residueProjection (K := ZMod 2) 4 (PlainGroup (ZMod 2) (centralPart e A)) d) :=
  ⟨bijective_quaternionSpecialized e hη hfin hA hx ha hfd h,
    exists_quaternionGradedEquiv e hη hfin hA hx ha hfd h⟩

/-- **Display (4.34) for pairs** if `G` acts trivially on `X^C` and the groups `H^n(X^C, A^C; 𝔽₂)`
are finite: `Θ` is an isomorphism
`H_G^*(X, A; 𝔽₂) ⊗_{H^*(BG; 𝔽₂)} (𝔽₂)_η ≅ H^*(X^C, A^C; 𝔽₂)`, and it maps the part of degree
`d ∈ ℤ/4` onto the sum of the groups `H^n(X^C, A^C; 𝔽₂)` with `n ≡ d` modulo four. -/
theorem display_III_4_34_pair (hG : ∀ (g : G) (x : fixedSpace e X), g • x = x) :
    Function.Bijective (quaternionSpecialized e A hη) ∧
      ∀ d : ZMod 4, (PairSpecialized.part (ZMod 2) (A := A) 4 d).map
          (quaternionSpecialized e A hη) =
        LinearMap.range
          (residueProjection (K := ZMod 2) 4 (PlainGroup (ZMod 2) (centralPart e A)) d) :=
  ⟨bijective_quaternionSpecialized_of_trivial e hη hfin hA hx ha hfd hG,
    quaternionSpecialized_part_of_trivial e hη hfin hA hx ha hfd hG⟩

omit hη hfin hA hx ha hfd

/-- **Display (4.34), the left side for every action, I.** Let `u ∈ H^4(BG; 𝔽₂)` be the class with
`η(u) = 1`. If `H^i(X^C, A^C; 𝔽₂) = 0` for `i > N`, the product with `u` is a bijection
`H_G^n(X^C, A^C; 𝔽₂) → H_G^{n+4}(X^C, A^C; 𝔽₂)` for all `n > N`. -/
theorem display_III_4_34_pair_periodicity {η : BaseRing (ZMod 2) G →ₐ[ZMod 2] ZMod 2}
    (hη : IsPeriodicCharacter η) {u : DegreeFour G} (hu : η (cohomologyOf 4 u) = 1)
    {X : Type} [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X]
    (A : SubMulAction G X) {N : ℕ}
    (hN : ∀ i, N < i → Subsingleton (PlainGroup (ZMod 2) (centralPart e A) i)) {n : ℕ}
    (hn : N < n) : Function.Bijective (baseCup (centralPart e A) (add_comm 4 n) u) :=
  bijective_baseCup_central e hη A hu hN hn

/-- **Display (4.34), the left side for every action, II.** If `H^i(X^C, A^C; 𝔽₂) = 0` for `i > N`
and `m > N + 3`, the part of `H_G^*(X, A; 𝔽₂) ⊗_{H^*(BG; 𝔽₂)} (𝔽₂)_η` in the residue class of `m`
modulo four is isomorphic to the quotient of `H_G^m(X^C, A^C; 𝔽₂)` by the span of the products
`b x`, where `b` is a class of `BG` of degree not divisible by four. The isomorphism maps the class
of `x ∈ H_G^m(X, A; 𝔽₂)` to the class of its restriction. -/
theorem display_III_4_34_pair_high_degrees {η : BaseRing (ZMod 2) G →ₐ[ZMod 2] ZMod 2}
    (hη : IsPeriodicCharacter η) {X : Type} [TopologicalSpace X] [MulAction G X]
    [ContinuousConstSMul G X] {A : SubMulAction G X} [T2Space X] [ParacompactSpace X]
    (hfin : Cech.Finitistic X) (hA : IsClosed (A : Set X))
    (hx : IsBorelTaut (Fp 2) (fixedSpace e X)) (ha : IsBorelTaut (Fp 2) (fixedSpace e A)) {N : ℕ}
    (hN : ∀ i, N < i → Subsingleton (PlainGroup (ZMod 2) (centralPart e A) i)) {m : ℕ}
    (hm : N + 3 < m) :
    ∃ Φ : PairSpecialized.part (ZMod 2) (A := A) (η := η.toLinearMap) 4 (m : ZMod 4) ≃ₗ[ZMod 2]
        PairCohomology.Group (ZMod 2) (borelPair (centralPart e A)) m ⧸
          offProducts (centralPart e A) m,
      ∀ x : PairCohomology.Group (ZMod 2) (borelPair A) m,
        Φ ⟨_, mk_mem_residuePart m x⟩ = Submodule.Quotient.mk
          (PairLocalization.rel (ModuleCat.of (ZMod 2) (ZMod 2)) (inducedPairMap
            (A := A) (B := centralPart e A) (Volovikov.subMulActionIncl (fixedSpace e X))
              fun _ h ↦ h) m x) :=
  exists_highDegreeEquiv e hη hfin hA hx ha hN hm

/-! ### An example -/

/-- **Display (4.34), an example with a trivial action on the cohomology.** Let `G` be the
generalized quaternion group with the elements `a i` and `xa i`, `i ∈ ℤ/2n`, `n = 2 ^ (k + 1)`, and
let `ζ i = exp(2πi/2n · i)`. On the torus `X = S¹ × S¹` let `a i · (p, q) = ((ζ i)² p, q)` and
`xa i · (p, q) = (-((ζ i)² p)⁻¹, -q)`. Then `X^C = X`, every element of `G` induces the identity of
`H^*(X; 𝔽₂)`, and for every `η` as on p. 204 the two sides of (4.34) are not isomorphic in degree
three. -/
theorem example_III_4_34_torus (k : ℕ) {u : DegreeFour (TorusGroup k)}
    (η : Specialization.Evaluation (TorusGroup k) u) :
    (∀ z, z ∈ fixedSpace (MulEquiv.refl (TorusGroup k)) (QuaternionTorus (2 ^ (k + 1)))) ∧
      (∀ (g : TorusGroup k)
        (x : CohomologyRing (ZMod 2) (TopCat.of (QuaternionTorus (2 ^ (k + 1))))),
        cohomologyRingMap (TopCat.ofHom (⟨fun z ↦ g • z, continuous_const_smul g⟩ :
          C(QuaternionTorus (2 ^ (k + 1)), QuaternionTorus (2 ^ (k + 1))))) x = x) ∧
      IsEmpty (LinearMap.range (Specialization.specializedGrade (TorusGroup k) η
          (QuaternionTorus (2 ^ (k + 1))) 3) ≃ₗ[ZMod 2]
        LinearMap.range (Specialization.ordinaryGrade (fixedSpace (MulEquiv.refl (TorusGroup k))
          (QuaternionTorus (2 ^ (k + 1)))) 3)) :=
  ⟨mem_fixedSpace_torus k, cohomologyRingMap_quaternionTorus _, isEmpty_gradedEquiv_torus k η⟩

end TomDieck

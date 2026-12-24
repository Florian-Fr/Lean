module

public import TopComb.KTheory.EquivariantPeriodicity.IntegralDegrees
public import TopComb.KTheory.EquivariantPeriodicity.SphereProduct

/-!
# Chapter IV, Section 10. Periodicity of `K_G` and the groups `K_G^m(X, A)`, `m ∈ ℤ`

T. tom Dieck, *Transformation Groups*, (10.21), p. 291, uses that equivariant K-theory is a
cohomology theory with periodicity. For a finite group `G` this file has Bott periodicity for
arbitrary actions on compact Hausdorff spaces, the groups `K_G^m(X, A)` in all integral degrees with
the exact sequence which is infinite in both directions, and the splitting (10.21) in these degrees.

* `K_G(X) = ContinuousK G X`, and `K_G^{-n}(X, A) = degreeK n P = K̃_G(Sⁿ ∧ X/A)` for a pair
  `P = (X, A)`, `n ≥ 0`, as in `TomDieck.definition_IV_10_21_degrees`. The connecting homomorphisms
  are those of `TomDieck.long_exact_sequence_IV_10_21`.
* `SphereProd G X` is the product `X × S²` with the trivial action on `S²`, and
  `bottClass G X ∈ K_G(X × S²)` is the pullback of the Bott class `bottK = [H] - 1` of the 2-sphere,
  for the Hopf bundle `H`.
* `K_G^m(X, A) = integralK m P`, `m ∈ ℤ`, is `K_G^m(X, A)` for `m ≤ 0`, and
  `K_G^{m - 2m}(X, A) = K_G^{-m}(X, A)` for `m ≥ 0`.

Compare M. F. Atiyah, *Bott periodicity and the index of elliptic operators*, Quart. J. Math. 19
(1968), 113–140, and G. Segal, *Equivariant K-theory*, Publ. Math. IHÉS 34 (1968), §3.
-/

@[expose] public section

noncomputable section

namespace TomDieck

open CategoryTheory TauCeti TopComb TopComb.BurnsideRing TopComb.PointedGSpace
open KTheory (Sphere2)
open scoped TensorProduct

universe u v w

/-! ### The product theorem -/

/-- For **IV(10.21)**, the Bott class `b = [H] - 1` of the 2-sphere. The Hopf bundle `H` is the
image of the idempotent `½ (1 + x · σ)`, `x ∈ S²`, on the product bundle with fibre `ℂ²`. The class
`b` restricts to zero on each point, and each element of `K(S²)` has the form `m + n b` with
integers `m` and `n`. -/
theorem bott_class_IV_10_21 :
    bottK = (SplitK0.of hopfBundle : ComplexK Sphere2) - 1 ∧
    (∀ x : Sphere2, hopfIncl x ≫ hopfProj x = idemFun hopfBundle x ∧
      hopfProj x ≫ hopfIncl x = ofOp (hopfOp x)) ∧
    (∀ x : Sphere2, pullContinuousK (spherePoint x) (continuous_spherePoint x) bottK = 0) ∧
      ∀ c : ComplexK Sphere2, ∃ m n : ℤ, c = m + n * bottK :=
  ⟨rfl, fun x ↦ ⟨hopfPresentation.incl_proj x, hopfPresentation.proj_incl x⟩,
    pull_spherePoint_bottK, exists_eq_add_mul_bottK⟩

section Product

variable (G : Type u) [Group G] [Finite G] (X : Type v) [TopologicalSpace X] [MulAction G X]
  [CompactSpace X] [T2Space X] [ContinuousConstSMul G X]

/-- For **IV(10.21)**, **the product theorem** `K_G(X) ⊗ K(S²) ≅ K_G(X × S²)` for a finite group `G`
and a compact Hausdorff `G`-space `X`, with the trivial action on `S²`. The isomorphism is the
external product; it is a homomorphism of rings and linear over `R(G)`. -/
theorem product_IV_10_21 :
    ∃ e : ContinuousK G X ⊗[ℤ] ComplexK Sphere2 ≃+* ContinuousK G (SphereProd G X),
      (∀ a c, e (a ⊗ₜ c) = pullContinuousK (sphereFst G X) continuous_sphereFst a *
        resK (sphereSnd G X) (continuous_sphereSnd G X) c) ∧
      ∀ (r : repRing ℂ G) t, e (r • t) = r • e t :=
  ⟨sphereProductEquiv G X, sphereProductEquiv_tmul G X, sphereProductEquiv_smul G X⟩

/-- For **IV(10.21)**: each element of `K_G(X × S²)` has a unique expression `a + a' b` with `a` and
`a'` in `K_G(X)`. -/
theorem product_IV_10_21_basis (u : ContinuousK G (SphereProd G X)) :
    ∃! a : ContinuousK G X × ContinuousK G X,
      pullContinuousK (sphereFst G X) continuous_sphereFst a.1 +
        pullContinuousK (sphereFst G X) continuous_sphereFst a.2 * bottClass G X = u :=
  (sphereSplit_bijective G X).existsUnique u

variable {G X} {X' : Type w} [TopologicalSpace X'] [MulAction G X'] [CompactSpace X'] [T2Space X']
  [ContinuousConstSMul G X']

/-- For **IV(10.21)**: the isomorphism of the product theorem is natural in `X`. -/
theorem product_IV_10_21_natural (f : X' →[G] X) (hf : Continuous f)
    (t : ContinuousK G X ⊗[ℤ] ComplexK Sphere2) :
    pullContinuousK (sphereMap f) (continuous_sphereMap f hf) (sphereProductEquiv G X t) =
      sphereProductEquiv G X' (Algebra.TensorProduct.map
        (pullContinuousK f hf).toIntAlgHom (AlgHom.id ℤ (ComplexK Sphere2)) t) :=
  sphereProductEquiv_natural f hf t

end Product

/-! ### Periodicity in the degrees `-n` -/

section Periodicity

variable {G : Type u} [Group G] [Finite G]

/-- For **IV(10.21)**, **periodicity** `K̃_G(Y) ≅ K̃_G(S² ∧ Y)` for a pointed compact Hausdorff
`G`-space `Y`: the pullback of the image of `y` to `Y × S²` is the external product `y × b`, and
this pullback is injective. -/
theorem periodicity_IV_10_21_reduced {Y : PointedGSpace.{v} G} (hY : IsCompactT2 Y) :
    (∃ e : reducedContinuousK Y ≃ₗ[repRing ℂ G]
        reducedContinuousK ((suspension (TrivialRep G 2)).obj Y),
      ∀ y, pullContinuousK (sphereQuot Y) (continuous_sphereQuot Y) (e y).1 =
        pullContinuousK (sphereFst G Y) continuous_sphereFst y.1 * bottClass G Y) ∧
    ∀ z z' : reducedContinuousK ((suspension (TrivialRep G 2)).obj Y),
      pullContinuousK (sphereQuot Y) (continuous_sphereQuot Y) z.1 =
        pullContinuousK (sphereQuot Y) (continuous_sphereQuot Y) z'.1 → z = z' :=
  ⟨⟨bottEquiv hY, pull_bottEquiv hY⟩, fun _ _ ↦ pull_sphereQuot_injective hY⟩

variable [TopologicalSpace G] (n : ℕ) (P : GTopPair G) [CompactSpace P.carrier]
  [T2Space P.carrier] (hP : IsClosed (P.sub : Set P.carrier))

/-- For **IV(10.21)**, **Bott periodicity** `K_G^{-n}(X, A) ≅ K_G^{-n-2}(X, A)`, `n ≥ 0`, for a
finite group `G`, a compact Hausdorff `G`-space `X` and a closed `G`-subspace `A`. The isomorphism
`degreeKBott n P hP` is linear over `R(G)`, and it is the product with the Bott class: the pullback
of the image of `y` along `(Sⁿ ∧ X/A) × S² → S² ∧ Sⁿ ∧ X/A ≅ Sⁿ⁺² ∧ X/A` is `y × b`. -/
theorem periodicity_IV_10_21 :
    ∃ e : degreeK n P ≃ₗ[repRing ℂ G] degreeK (n + 2) P,
      (∀ y, e y = degreeKBott n P hP y) ∧
      ∀ y, pullContinuousK (sphereQuot (suspendedPair n P)) (continuous_sphereQuot _)
        (reducedKMap (planeSuspension n P.quotSpace) (e y)).1 =
          pullContinuousK (sphereFst G (suspendedPair n P)) continuous_sphereFst y.1 *
            bottClass G (suspendedPair n P) :=
  ⟨degreeKBott n P hP, fun _ ↦ rfl, pull_degreeKBott n hP⟩

variable {P}

/-- For **IV(10.21)**: the periodicity isomorphisms are natural for maps of pairs. -/
theorem periodicity_IV_10_21_natural {Q : GTopPair G} [CompactSpace Q.carrier] [T2Space Q.carrier]
    (hQ : IsClosed (Q.sub : Set Q.carrier)) (f : P ⟶ Q) (y : degreeK n Q) :
    degreeKBott n P hP (degreeKMap n f y) = degreeKMap (n + 2) f (degreeKBott n Q hQ y) :=
  degreeKBott_natural n hP hQ f y

/-- For **IV(10.21)**: the periodicity isomorphisms commute with the connecting homomorphisms
`K_G^{-n-1}(A) → K_G^{-n}(X, A)` and `K_G^{-n-3}(A) → K_G^{-n-2}(X, A)`. -/
theorem periodicity_IV_10_21_boundary [CompactSpace P.sub]
    (z : degreeK (n + 1) (GTopPair.ofSpace P.sub : GTopPair G)) :
    degreeKBoundary (n + 2) P hP
        (degreeKBott (n + 1) (GTopPair.ofSpace P.sub) isClosed_empty z) =
      degreeKBott n P hP (degreeKBoundary n P hP z) :=
  degreeKBoundary_degreeKBott n hP z

end Periodicity

/-! ### Integral degrees -/

section Integral

variable {G : Type u} [Group G] [TopologicalSpace G]

/-- For **IV(10.21)**: the groups `K_G^m(X, A)`, `m ∈ ℤ`. In the degrees `m = -n ≤ 0` they are the
groups `K_G^{-n}(X, A)`, and in the degrees `m = n ≥ 0` they are defined by periodicity as
`K_G^{n - 2n}(X, A)`. They form a homotopy invariant functor on compact pairs. -/
theorem definition_IV_10_21_integral (m : ℤ) {P Q R : GTopPair G} :
    integralK m P = degreeK m.natAbs P ∧ integralKMap m (𝟙 P) = LinearMap.id ∧
      (∀ (f : P ⟶ Q) (g : Q ⟶ R),
        integralKMap m (f ≫ g) = (integralKMap m f).comp (integralKMap m g)) ∧
      ∀ [CompactSpace P.carrier] {f g : P ⟶ Q}, GTopPair.GHomotopic f g →
        integralKMap m f = integralKMap m g :=
  ⟨rfl, integralKMap_id m P, integralKMap_comp m, integralKMap_homotopic m⟩

variable [Finite G] (P : GTopPair G) [CompactSpace P.carrier] [T2Space P.carrier]
  (hP : IsClosed (P.sub : Set P.carrier))

/-- For **IV(10.21)**: the periodicity isomorphisms `K_G^{m+2}(X, A) ≅ K_G^m(X, A)` and the
connecting homomorphisms `K_G^m(A) → K_G^{m+1}(X, A)`, `m ∈ ℤ`, in terms of the groups
`K_G^{-n}(X, A)`. -/
theorem periodicity_IV_10_21_integral :
    (∀ (n : ℕ) (y : degreeK n P),
      integralKBott P hP (n : ℤ) (degreeKBott n P hP y) = y) ∧
    (∀ y : degreeK 1 P, integralKBott P hP (-1) y = y) ∧
    (∀ y : degreeK 0 P, integralKBott P hP (-2) y = degreeKBott 0 P hP y) ∧
    (∀ (n : ℕ) (y : degreeK (n + 1) P),
      integralKBott P hP (.negSucc (n + 2)) y = degreeKBott (n + 1) P hP y) ∧
    (∀ (n : ℕ) (z : degreeK n (GTopPair.ofSpace P.sub : GTopPair G)),
      integralKBoundary P hP (n : ℤ) z = degreeKBoundary (n + 1) P hP (subBott P hP n z)) ∧
    (∀ z : degreeK 1 (GTopPair.ofSpace P.sub : GTopPair G),
      integralKBoundary P hP (-1) z = degreeKBoundary 0 P hP z) ∧
    ∀ (n : ℕ) (z : degreeK (n + 2) (GTopPair.ofSpace P.sub : GTopPair G)),
      integralKBoundary P hP (.negSucc (n + 1)) z = degreeKBoundary (n + 1) P hP z :=
  ⟨fun n ↦ (degreeKBott n P hP).symm_apply_apply, fun _ ↦ rfl, fun _ ↦ rfl, fun _ _ ↦ rfl,
    integralKBoundary_natCast P hP, integralKBoundary_neg_one P hP,
    integralKBoundary_negSucc_succ P hP⟩

/-- For **IV(10.21)**: **the long exact sequence**
`⋯ → K_G^m(X, A) → K_G^m(X) → K_G^m(A) → K_G^{m+1}(X, A) → K_G^{m+1}(X) → ⋯`, `m ∈ ℤ`, of a compact
Hausdorff `G`-space `X` and a closed `G`-subspace `A`; it is infinite in both directions. -/
theorem long_exact_sequence_IV_10_21_integral (m : ℤ) :
    Function.Exact (integralKMap m P.toPair) (integralKMap m P.fromSub) ∧
      Function.Exact (integralKMap m P.fromSub) (integralKBoundary P hP m) ∧
        Function.Exact (integralKBoundary P hP m) (integralKMap (m + 1) P.toPair) :=
  ⟨exact_integralK_space P hP m, exact_integralK_sub P hP m, exact_integralK_pair P hP m⟩

/-- For **IV(10.21)**: the connecting homomorphisms and the periodicity isomorphisms in integral
degrees commute with each other. -/
theorem boundary_periodicity_IV_10_21_integral (m : ℤ)
    (z : integralK (m + 2) (GTopPair.ofSpace P.sub : GTopPair G)) :
    integralKBoundary P hP m (integralSubBott P hP m z) =
      integralKBott P hP (m + 1)
        (integralKCongr (add_right_comm m 2 1) P (integralKBoundary P hP (m + 2) z)) :=
  integralKBoundary_integralKBott P hP m z

/-- For **IV(10.21)**: **the exact sequence of six terms**
`K_G^0(X, A) → K_G^0(X) → K_G^0(A) → K_G^{-1}(X, A) → K_G^{-1}(X) → K_G^{-1}(A) → K_G^0(X, A)`. The
homomorphism `K_G^0(A) → K_G^{-1}(X, A)` is the composite of the periodicity isomorphism
`K_G^0(A) ≅ K_G^{-2}(A)` and the connecting homomorphism. -/
theorem six_term_sequence_IV_10_21 :
    Function.Exact (degreeKMap 0 P.toPair) (degreeKMap 0 P.fromSub) ∧
    Function.Exact (degreeKMap 0 P.fromSub) (evenBoundary P hP) ∧
    Function.Exact (evenBoundary P hP) (degreeKMap 1 P.toPair) ∧
    Function.Exact (degreeKMap 1 P.toPair) (degreeKMap 1 P.fromSub) ∧
    Function.Exact (degreeKMap 1 P.fromSub) (degreeKBoundary 0 P hP) ∧
    Function.Exact (degreeKBoundary 0 P hP) (degreeKMap 0 P.toPair) :=
  exact_hexagon P hP

variable {P} {Q : GTopPair G} [CompactSpace Q.carrier] [T2Space Q.carrier]
  (hQ : IsClosed (Q.sub : Set Q.carrier))

/-- For **IV(10.21)**: the periodicity isomorphisms and the connecting homomorphisms in integral
degrees are natural for maps of pairs. -/
theorem natural_IV_10_21_integral (f : P ⟶ Q) (m : ℤ) :
    (∀ y : integralK (m + 2) Q, integralKBott P hP m (integralKMap (m + 2) f y) =
      integralKMap m f (integralKBott Q hQ m y)) ∧
    ∀ z : integralK m (GTopPair.ofSpace Q.sub : GTopPair G),
      integralKBoundary P hP m (integralKMap m (GTopPair.ofMap (GTopPair.subMap f)) z) =
        integralKMap (m + 1) f (integralKBoundary Q hQ m z) :=
  ⟨integralKBott_natural hP hQ f m, integralKBoundary_natural hP hQ f m⟩

variable {p : ℕ} [Fact p.Prime]

omit [CompactSpace P.carrier] [T2Space P.carrier] in
variable (P) in
/-- **Corollary (10.21)**, p. 291, in all integral degrees and for pairs: the canonical map from
`K_G^m(X, A)_(p)` to the product of the localizations `K_G^m(X, A)_q`, `q = q(H, p)`, over the
`p`-regular Cartan classes `(H)` is an isomorphism. -/
theorem corollary_IV_10_21_integral (m : ℤ) :
    ∃ e : LocalizedModule (pSubmonoid G p) (integralK m P) ≃ₗ[BurnsideRing G]
        ∀ i : RegularCartanClass G p,
          LocalizedModule (primeIdeal i.val.out p).primeCompl (integralK m P),
      (∀ y, e y = pToCartan G p (integralK m P) y) ∧
        ∀ (y : integralK m P) i, e (LocalizedModule.mk y 1) i = LocalizedModule.mk y 1 :=
  ⟨integralKCartanEquiv p m P, fun _ ↦ rfl, fun y i ↦ cartanProductEquiv_mk _ ℂ p y 1 i⟩

/-- For **Corollary (10.21)** in integral degrees: the splitting commutes with the periodicity
isomorphisms and with the connecting homomorphisms. -/
theorem corollary_IV_10_21_integral_natural (m : ℤ) (i : RegularCartanClass G p) :
    (∀ y : LocalizedModule (pSubmonoid G p) (integralK (m + 2) P),
      pToCartan G p (integralK m P) (LocalizedModule.map _
          ((integralKBott P hP m).toLinearMap.restrictScalars (BurnsideRing G)) y) i =
        LocalizedModule.map _ ((integralKBott P hP m).toLinearMap.restrictScalars (BurnsideRing G))
          (pToCartan G p (integralK (m + 2) P) y i)) ∧
    ∀ y : LocalizedModule (pSubmonoid G p) (integralK m (GTopPair.ofSpace P.sub : GTopPair G)),
      pToCartan G p (integralK (m + 1) P) (LocalizedModule.map _
          ((integralKBoundary P hP m).restrictScalars (BurnsideRing G)) y) i =
        LocalizedModule.map _ ((integralKBoundary P hP m).restrictScalars (BurnsideRing G))
          (pToCartan G p (integralK m (GTopPair.ofSpace P.sub : GTopPair G)) y i) :=
  ⟨fun y ↦ integralKCartanEquiv_bott p P hP m y i,
    fun y ↦ integralKCartanEquiv_boundary p P hP m y i⟩

end Integral

end TomDieck

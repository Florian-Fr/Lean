module

public import TopComb.KTheory.EquivariantDegrees.DegreeZero

/-!
# Chapter IV, Section 10. The splitting of `K_G^{-n}(X, A)`

T. tom Dieck, *Transformation Groups*, Corollary (10.21), p. 291, for a finite group `G`, in the
degrees `-n`, `n ≥ 0`, and for pairs. The statements for `K_G(X)` are in
`TomDieck.ChapterIV.Section10Continuous` and `TomDieck.ChapterIV.Section10Bundle`.

* `K_G(X) = ContinuousK G X` is the Grothendieck ring of complex `G`-bundles over `X`, presented as
  equivariant retracts of product bundles. For compact Hausdorff spaces `X` this comprises all
  `G`-bundles (`TomDieck.bundle_ring_IV_10_21`).
* For a pair `P = (X, A)` of `G`-spaces, `P : GTopPair G`, the space `X/A` is pointed, with a
  disjoint base point if `A = ∅`. The groups `K_G^{-n}(X, A) = degreeK n P` are the reduced groups
  `K̃_G(Sⁿ ∧ X/A)`, the kernels of the restriction to the base point. They are modules over `R(G)`.
* Localization is that of `A(G)`-modules at `(p)`, `pSubmonoid G p`, and at the prime ideals
  `q(H, p)`. The index set `RegularCartanClass G p` consists of the conjugacy classes `(H)` of
  the `p`-regular Cartan subgroups, as in `TomDieck.corollary_IV_10_21_continuous`.
-/

@[expose] public section

noncomputable section

namespace TomDieck

open CategoryTheory TauCeti TopComb TopComb.BurnsideRing TopComb.PointedGSpace

universe u

variable {G : Type u} [Group G] [TopologicalSpace G]

/-- The definition of the groups `K_G^{-n}(X, A)`: they are the kernels of the restriction
`K_G(Sⁿ ∧ X/A) → K_G(pt)`. If `X` is a compact Hausdorff space and `A` is closed, then `Sⁿ ∧ X/A` is
a compact Hausdorff space. -/
theorem definition_IV_10_21_degrees (n : ℕ) (P : GTopPair G) :
    (∀ y, y ∈ degreeK n P ↔ pullContinuousK (baseMap (suspendedPair n P)) continuous_const y = 0) ∧
      ∀ [CompactSpace P.carrier] [T2Space P.carrier], IsClosed (P.sub : Set P.carrier) →
        CompactSpace (suspendedPair n P) ∧ T2Space (suspendedPair n P) :=
  ⟨fun _ ↦ mem_reducedContinuousK, fun hP ↦ ⟨inferInstance, t2Space_suspendedPair n P hP⟩⟩

/-- The groups `K_G^{-n}(X, A)` are a homotopy invariant functor on the pairs of compact
`G`-spaces with values in the `R(G)`-modules. -/
theorem functor_IV_10_21_degrees (n : ℕ) {P Q R : GTopPair G} :
    degreeKMap n (𝟙 P) = LinearMap.id ∧
      (∀ (f : P ⟶ Q) (g : Q ⟶ R),
        degreeKMap n (f ≫ g) = (degreeKMap n f).comp (degreeKMap n g)) ∧
      ∀ [CompactSpace P.carrier] {f g : P ⟶ Q}, GTopPair.GHomotopic f g →
        degreeKMap n f = degreeKMap n g :=
  ⟨degreeKMap_id n P, degreeKMap_comp n, degreeKMap_homotopic n⟩

/-- In degree zero the group `K_G^0(X) = K_G^0(X, ∅)` is `K_G(X)`: the restriction along the map
`X → S⁰ ∧ X/∅`, `x ↦ 0 ∧ x`, is an isomorphism of `R(G)`-modules, `degreeZeroEquiv X`, and it is
natural in `X`. -/
theorem degree_zero_IV_10_21 (X : Type u) [TopologicalSpace X] [MulAction G X]
    [ContinuousSMul G X] :
    (∀ y : degreeK 0 (GTopPair.ofSpace X : GTopPair G),
      degreeZeroEquiv X y = pullContinuousK (zeroIncl X) (continuous_zeroIncl X) y.1) ∧
    ∀ {X' : Type u} [TopologicalSpace X'] [MulAction G X'] [ContinuousSMul G X']
      (f : EquivariantMap G X X') (y : degreeK 0 (GTopPair.ofSpace X' : GTopPair G)),
      degreeZeroEquiv X (degreeKMap 0 (GTopPair.ofMap f) y) =
        pullContinuousK ⟨f, f.map_smul⟩ f.continuous (degreeZeroEquiv X' y) :=
  ⟨degreeZeroEquiv_apply X, degreeZeroEquiv_natural⟩

variable [Finite G] {p : ℕ} [Fact p.Prime]

/-- **Corollary (10.21)**, p. 291, in the degree `-n` and for pairs: the canonical map from
`K_G^{-n}(X, A)_(p)` to the product of the localizations `K_G^{-n}(X, A)_q`, `q = q(H, p)`, over the
`p`-regular Cartan classes `(H)` is an isomorphism. -/
theorem corollary_IV_10_21_degrees (n : ℕ) (P : GTopPair G) :
    ∃ e : LocalizedModule (pSubmonoid G p) (degreeK n P) ≃ₗ[BurnsideRing G]
        ∀ i : RegularCartanClass G p,
          LocalizedModule (primeIdeal i.val.out p).primeCompl (degreeK n P),
      (∀ y, e y = pToCartan G p (degreeK n P) y) ∧
        ∀ (y : degreeK n P) i, e (LocalizedModule.mk y 1) i = LocalizedModule.mk y 1 :=
  ⟨degreeKCartanEquiv p n P, fun _ ↦ rfl, fun y i ↦ cartanProductEquiv_mk _ ℂ p y 1 i⟩

/-- **Corollary (10.21)** for `K_G^{-n}(X)`, the case `A = ∅`. -/
theorem corollary_IV_10_21_degrees_space (n : ℕ) (X : Type u) [TopologicalSpace X] [MulAction G X]
    [ContinuousSMul G X] : Function.Bijective
      (pToCartan G p (degreeK n (GTopPair.ofSpace X : GTopPair G))) :=
  (degreeKCartanEquiv p n (GTopPair.ofSpace X)).bijective

/-- **Naturality** of the splitting for `G`-maps of pairs. -/
theorem corollary_IV_10_21_degrees_natural (n : ℕ) {P Q : GTopPair G} (f : P ⟶ Q)
    (y : LocalizedModule (pSubmonoid G p) (degreeK n Q)) (i : RegularCartanClass G p) :
    pToCartan G p (degreeK n P) (LocalizedModule.map _
        ((degreeKMap n f).restrictScalars (BurnsideRing G)) y) i =
      LocalizedModule.map _ ((degreeKMap n f).restrictScalars (BurnsideRing G))
        (pToCartan G p (degreeK n Q) y i) :=
  degreeKCartanEquiv_natural n f y i

omit [TopologicalSpace G] in
/-- The splitting commutes with all `A(G)`-linear maps between `R(G)`-modules, in particular with
the `R(G)`-linear maps between groups `K_G^{-n}(X, A)` and `K_G^{-m}(X', A')` of different
degrees. -/
theorem corollary_IV_10_21_linear_natural {M N : Type*} [AddCommGroup M]
    [Module (BurnsideRing G) M] [AddCommGroup N] [Module (BurnsideRing G) N]
    (f : M →ₗ[BurnsideRing G] N) (x : LocalizedModule (pSubmonoid G p) M)
    (i : RegularCartanClass G p) :
    pToCartan G p N (LocalizedModule.map _ f x) i =
      LocalizedModule.map _ f (pToCartan G p M x i) :=
  pToCartan_natural M f x i

end TomDieck

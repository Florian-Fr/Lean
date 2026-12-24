module

public import TomDieck.ChapterIV.Section1Projective
public import TopComb.AdditiveInvariant.PointedClassesLie.ComponentClass

/-!
# Chapter IV, Section 1: the isomorphism `K(𝔄_G(1)) ≅ K₀(ℤ[G/G₀])`, compact Lie groups

T. tom Dieck, *Transformation Groups*, IV (1.34), remark after Exercise 8, p. 240:
`K(𝔄_G(1)) ≅ K₀(ℤ(G/G₀))`, where `K₀(ℤπ)` is the Grothendieck group of the finitely generated
projective `ℤπ`-modules, for a compact Lie group `G` with the component `G₀` of the unit element.
The statements for finite groups are in `Section1ExercisesMore` and `Section1Projective`.

* `𝔄_G(1)` is `TopComb.IsFreeFiniteTypeGComplex`: the objects of the category `𝔄_G` (see
  `Section1ExercisesLie`) on which `G` acts freely away from the base point.
* `K(𝔄_G(1))` is `TopComb.ConeGroup IsFreeFiniteTypeGComplex`, the value group of the universal
  additive invariant `k` for `𝔄_G(1)`.
* `G₀` is `Subgroup.connectedComponentOfOne G`, and `K₀(ℤ[G/G₀])` is
  `TopComb.ProjectiveClassGroup ℤ[G ⧸ G₀]`, for left modules.
* The orbit space `X/G₀` is `TopComb.PointedGSpace.orbit G₀ X`, a pointed `G/G₀`-space. The
  isomorphism maps `k(X)` to the class of the reduced singular chains of `X/G₀`. For a finite group
  `X/G₀ = X`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidAlgebra TauCeti TopComb TopComb.PointedGSpace

namespace TomDieck

variable {G : Type} [Group G] [TopologicalSpace G] [CompactSpace G] [IsTopologicalGroup G]
  (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)

local notation "G₀" => Subgroup.connectedComponentOfOne G

include hG

/-- **The remark after IV(1.34)** (p. 240), for a compact Lie group `G`:
`K(𝔄_G(1)) ≅ K₀(ℤ[G/G₀])`. For `X` in `𝔄_G(1)` the orbit space `X/G₀` is an object of
`𝔄_{G/G₀}(1)`, and the isomorphism has the following values. If a bounded complex `P` of finitely
generated projective `ℤ[G/G₀]`-modules has a quasi-isomorphism to the singular chains
`S(X/G₀, *; ℤ)`, then `k(X)` corresponds to `∑ (-1)ⁿ [Pₙ]`. If the reduced homology of `X/G₀` is
concentrated in degree `n` and isomorphic to the finitely generated projective module `P`, then
`k(X)` corresponds to `(-1)ⁿ [P]`. -/
theorem remark_IV_1_34_isomorphism_lie :
    (∀ X : PointedGSpace.{0} G, IsFreeFiniteTypeGComplex X →
      IsFreeFiniteTypeGComplex (orbit G₀ X)) ∧
    ∃ e : ConeGroup (IsFreeFiniteTypeGComplex (G := G)) ≃+ ProjectiveClassGroup ℤ[G ⧸ G₀],
      (∀ (X : (IsFreeFiniteTypeGComplex (G := G)).FullSubcategory) [ContinuousSMul G X.obj]
        {P : CochainComplex (finiteProjectiveModules ℤ[G ⧸ G₀]).FullSubcategory ℤ} {s : Finset ℤ}
        (f : forgetProjective.obj P ⟶ (groupRingComplex (G ⧸ G₀)).obj (pairActionComplex
          (GTopPair.spaceAction (⟨orbit G₀ X.obj, ptSub _⟩ : GTopPair (G ⧸ G₀))) ℤ)),
        (∀ n ∉ s, IsZero (P.X n)) → QuasiIso f →
          e ((ConeGroup.univ _).k X) = SplitK0.eulerChar.{0} P s) ∧
      ∀ (X : (IsFreeFiniteTypeGComplex (G := G)).FullSubcategory) [ContinuousSMul G X.obj] (n : ℕ)
        (P : (finiteProjectiveModules ℤ[G ⧸ G₀]).FullSubcategory),
        (∀ q ≠ n, Subsingleton (reducedHomology (orbit G₀ X.obj) q)) →
        (reducedHomology (orbit G₀ X.obj) n ≃ₗ[ℤ[G ⧸ G₀]] P.obj) →
          e ((ConeGroup.univ _).k X) =
            (-1) ^ n • (SplitK0.of.{0} P : ProjectiveClassGroup ℤ[G ⧸ G₀]) :=
  ⟨fun _ hX => hX.component hG, ConeGroup.componentClassEquiv hG,
    fun X _ _ _ f hs hf => ConeGroup.componentClassEquiv_eulerChar hG X hs f hf,
    fun X _ n P h e => ConeGroup.componentClassEquiv_of_concentrated hG X n P h e⟩

/-- **The remark after IV(1.34)** (p. 240), the realization for a compact Lie group `G`: every
finitely generated projective `ℤ[G/G₀]`-module is the only non-zero reduced homology group, in
degree `2`, of the orbit space `X/G₀` of an object `X` of `𝔄_G(1)`. -/
theorem remark_IV_1_34_realization_lie (P : Type) [AddCommGroup P] [Module ℤ[G ⧸ G₀] P]
    [Module.Finite ℤ[G ⧸ G₀] P] [Module.Projective ℤ[G ⧸ G₀] P] :
    ∃ (X : PointedGSpace.{0} G) (_ : ContinuousSMul G X), IsFreeFiniteTypeGComplex X ∧
      (∀ q ≠ 2, Subsingleton (reducedHomology (orbit G₀ X) q)) ∧
        Nonempty (reducedHomology (orbit G₀ X) 2 ≃ₗ[ℤ[G ⧸ G₀]] P) :=
  exists_isFreeFiniteTypeGComplex_component hG P

/-- **The remark after IV(1.34)** (p. 240), the injectivity on objects for a compact Lie group `G`:
let the reduced homology of `X/G₀` and `Y/G₀`, `X` and `Y` in `𝔄_G(1)`, be concentrated in degree
`n`, where it is the finitely generated projective `ℤ[G/G₀]`-module `P` and `Q`, respectively. Then
`k(X) = k(Y)` if and only if `P ⊕ ℤ[G/G₀]^m ≅ Q ⊕ ℤ[G/G₀]^m` for some `m`. -/
theorem remark_IV_1_34_stable_lie
    (X Y : (IsFreeFiniteTypeGComplex (G := G)).FullSubcategory) [ContinuousSMul G X.obj]
    [ContinuousSMul G Y.obj] (n : ℕ)
    (P Q : (finiteProjectiveModules ℤ[G ⧸ G₀]).FullSubcategory)
    (hX : ∀ q ≠ n, Subsingleton (reducedHomology (orbit G₀ X.obj) q))
    (hY : ∀ q ≠ n, Subsingleton (reducedHomology (orbit G₀ Y.obj) q))
    (eX : reducedHomology (orbit G₀ X.obj) n ≃ₗ[ℤ[G ⧸ G₀]] P.obj)
    (eY : reducedHomology (orbit G₀ Y.obj) n ≃ₗ[ℤ[G ⧸ G₀]] Q.obj) :
    (ConeGroup.univ _).k X = (ConeGroup.univ _).k Y ↔
      ∃ m : ℕ, Nonempty ((P.obj × (Fin m → ℤ[G ⧸ G₀])) ≃ₗ[ℤ[G ⧸ G₀]]
        (Q.obj × (Fin m → ℤ[G ⧸ G₀]))) := by
  rw [← (ConeGroup.componentClassEquiv hG).injective.eq_iff,
    ConeGroup.componentClassEquiv_of_concentrated hG X n P hX eX,
    ConeGroup.componentClassEquiv_of_concentrated hG Y n Q hY eY, ← stableEquivalent_iff,
    ← SplitK0.of_eq_of_iff_stableEquivalent]
  constructor
  · intro h
    have h' := congrArg (fun x => (-1 : ℤ) ^ n • x) h
    simpa only [smul_smul, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_smul] using h'
  · exact fun h => congrArg _ h

end TomDieck

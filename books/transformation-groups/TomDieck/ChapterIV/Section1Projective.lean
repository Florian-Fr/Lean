module

public import TomDieck.ChapterIV.Section1ExercisesMore
public import TopComb.AdditiveInvariant.ProjectiveInjectivity.Injectivity

/-!
# Chapter IV, Section 1: the isomorphism `K(𝔄_G(1)) ≅ K₀(ℤ[G])` of the remark on p. 240

T. tom Dieck, *Transformation Groups*, IV (1.34), remark after Exercise 8, p. 240:
`K(𝔄_G(1)) ≅ K₀(ℤ(G/G₀))`, where `K₀(ℤπ)` is the Grothendieck group of the finitely generated
projective `ℤπ`-modules. Here `G` is a finite group, so `G/G₀ = G`.

* `𝔄_G(1)` is `TopComb.IsFreeFiniteTypeGComplex`: the pointed `G`-complexes of finite type (the
  category `𝔄_G`, see `Section1ExercisesMore`) on which `G` acts freely away from the base point.
* `K(𝔄_G(1))` is `TopComb.ConeGroup IsFreeFiniteTypeGComplex`, the value group of the universal
  additive invariant `k` for `𝔄_G(1)`.
* `K₀(ℤ[G])` is `TopComb.ProjectiveClassGroup ℤ[G]`, for left modules.

The homomorphism and its surjectivity are `remark_IV_1_34` and `remark_IV_1_34_realization` in
`Section1ExercisesMore`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidAlgebra TauCeti TopComb TopComb.PointedGSpace

namespace TomDieck

variable (G : Type) [Group G] [TopologicalSpace G] [DiscreteTopology G] [Finite G]

/-- **The remark after IV(1.34)** (p. 240), for a finite group `G`: `K(𝔄_G(1)) ≅ K₀(ℤ[G])`. The
isomorphism has the following values. If a bounded complex `P` of finitely generated projective
`ℤ[G]`-modules has a quasi-isomorphism to the singular chains `S(X, *; ℤ)`, then `k(X)` corresponds
to `∑ (-1)ⁿ [Pₙ]`. If the reduced homology of `X` is concentrated in degree `n` and isomorphic to
the finitely generated projective module `P`, then `k(X)` corresponds to `(-1)ⁿ [P]`. -/
theorem remark_IV_1_34_isomorphism :
    ∃ e : ConeGroup (IsFreeFiniteTypeGComplex (G := G)) ≃+ ProjectiveClassGroup ℤ[G],
      (∀ (X : (IsFreeFiniteTypeGComplex (G := G)).FullSubcategory) [ContinuousSMul G X.obj]
        {P : CochainComplex (finiteProjectiveModules ℤ[G]).FullSubcategory ℤ} {s : Finset ℤ}
        (f : forgetProjective.obj P ⟶ (groupRingComplex G).obj
          (pairActionComplex (GTopPair.spaceAction (⟨X.obj, ptSub X.obj⟩ : GTopPair G)) ℤ)),
        (∀ n ∉ s, IsZero (P.X n)) → QuasiIso f →
          e ((ConeGroup.univ _).k X) = SplitK0.eulerChar.{0} P s) ∧
      ∀ (X : (IsFreeFiniteTypeGComplex (G := G)).FullSubcategory) [ContinuousSMul G X.obj] (n : ℕ)
        (P : (finiteProjectiveModules ℤ[G]).FullSubcategory),
        (∀ q ≠ n, Subsingleton (reducedHomology X.obj q)) →
        (reducedHomology X.obj n ≃ₗ[ℤ[G]] P.obj) →
          e ((ConeGroup.univ _).k X) = (-1) ^ n • (SplitK0.of.{0} P : ProjectiveClassGroup ℤ[G]) :=
  ⟨ConeGroup.projectiveClassEquiv G,
    fun X _ _ _ f hs hf => (ConeGroup.projectiveClassEquiv_univ X).trans
      (projectiveClass_eq_eulerChar X hs f hf),
    fun X _ n P h e => (ConeGroup.projectiveClassEquiv_univ X).trans
      (projectiveClass_eq_of_concentrated X n h P e)⟩

variable {G}

/-- **The remark after IV(1.34)** (p. 240), the injectivity on objects: let the reduced homology of
the objects `X` and `Y` of `𝔄_G(1)` be concentrated in degree `n`, where it is the finitely
generated projective `ℤ[G]`-module `P` and `Q`, respectively. Then `k(X) = k(Y)` if and only if
`P ⊕ ℤ[G]^m ≅ Q ⊕ ℤ[G]^m` for some `m`. -/
theorem remark_IV_1_34_stable
    (X Y : (IsFreeFiniteTypeGComplex (G := G)).FullSubcategory) [ContinuousSMul G X.obj]
    [ContinuousSMul G Y.obj] (n : ℕ) (P Q : (finiteProjectiveModules ℤ[G]).FullSubcategory)
    (hX : ∀ q ≠ n, Subsingleton (reducedHomology X.obj q))
    (hY : ∀ q ≠ n, Subsingleton (reducedHomology Y.obj q))
    (eX : reducedHomology X.obj n ≃ₗ[ℤ[G]] P.obj) (eY : reducedHomology Y.obj n ≃ₗ[ℤ[G]] Q.obj) :
    (ConeGroup.univ _).k X = (ConeGroup.univ _).k Y ↔
      ∃ m : ℕ, Nonempty ((P.obj × (Fin m → ℤ[G])) ≃ₗ[ℤ[G]] (Q.obj × (Fin m → ℤ[G]))) := by
  rw [ConeGroup.univ_eq_iff_projectiveClass_eq, projectiveClass_eq_of_concentrated X n hX P eX,
    projectiveClass_eq_of_concentrated Y n hY Q eY, ← stableEquivalent_iff,
    ← SplitK0.of_eq_of_iff_stableEquivalent]
  constructor
  · intro h
    have h' := congrArg (fun x => (-1 : ℤ) ^ n • x) h
    simpa only [smul_smul, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_smul] using h'
  · exact fun h => congrArg _ h

end TomDieck

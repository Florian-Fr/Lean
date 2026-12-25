module

public import TopComb.TransformationGroups.InvolutionOrder.ArcsCollar
public import TopComb.TransformationGroups.InvolutionOrder.ArcsSectors
public import TopComb.Cohomology.AlexanderDuality.Complement
public import TopComb.Cech.ManifoldSingularIso
public import TopComb.Cech.InvolutionParity.RestrictScalars
public import TopComb.GCW.LefschetzCompact.DualTrace
public import TauCeti.AlgebraicTopology.Singular.Coefficients.MapCoefficients

@[expose] public section

/-!
# Extension of cohomology classes between open subsets of a manifold

Let `Y` be a compact Hausdorff space, `B ⊆ Y` closed, and let `N = Y ∖ B` be a second countable
oriented `n`-manifold. Let `U ⊆ V` be open subsets of `N` with complements `R ⊇ C` in `Y`, and let
`k` be a field.

* `TopComb.AlexanderDuality.injective_singularHomologyMap_of_restrictMap`: if the restriction
  `Ȟ^p(Y, R; F) → Ȟ^p(Y, C; F)` is injective, then so is `H_q(U; F) → H_q(V; F)`, `p + q = n`.
* `TopComb.surjective_singularMap_of_injective`: if `f_* : H_q(X; k) → H_q(X'; k)` is injective,
  then `f^* : H^q(X'; k) → H^q(X; k)` is surjective.
* `TopComb.AlexanderDuality.surjective_cechMap_of_restrictMap`: if the restriction
  `Ȟ^p(Y, R; k) → Ȟ^p(Y, C; k)` is injective, then every class of `Ȟ^q(U; k)` extends to `V`.
-/

noncomputable section

open CategoryTheory Limits TopologicalSpace Set Topology Module TauCeti AlgebraicTopology

namespace TopComb

open Cech

section Field

variable (k : Type) [Field k] (q : ℕ)

/-- The abelian group of a field `k` as a coefficient module over `ℤ`. -/
abbrev intField : ModuleCat.{0} ℤ :=
  (restrictInt k).obj (ModuleCat.of k k)

/-- **Injective homomorphisms in homology and surjective homomorphisms in cohomology**: if
`f_* : H_q(X; k) → H_q(X'; k)` is injective for a field `k`, then
`f^* : H^q(X'; k) → H^q(X; k)` is surjective. -/
theorem surjective_singularMap_of_injective {X X' : TopCat.{0}} (f : X ⟶ X')
    (h : Function.Injective (AlexanderDuality.singularHomologyMap (intField k) q f)) :
    Function.Surjective (singularMap k (ModuleCat.of k k) q f) := by
  let G := restrictInt.{0} k
  let η := Functor.singularHomologyFunctorObjCompIso G (ModuleCat.of k k) q
  have h' : Function.Injective
      (((singularHomologyFunctor (ModuleCat.{0} k) q).obj (ModuleCat.of k k)).map f) := by
    have : Mono (((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj (intField k)).map f) :=
      (ModuleCat.mono_iff_injective _).2 h
    have hm : Mono ((((singularHomologyFunctor (ModuleCat.{0} k) q).obj (ModuleCat.of k k)) ⋙
        G).map f) := by
      have hm' : Mono ((((singularHomologyFunctor (ModuleCat.{0} k) q).obj (ModuleCat.of k k)) ⋙
          G).map f ≫ η.hom.app X') := by
        rw [η.hom.naturality f]
        exact mono_comp _ _
      exact mono_of_mono _ (η.hom.app X')
    exact (ModuleCat.mono_iff_injective (G.map (((singularHomologyFunctor (ModuleCat.{0} k)
      q).obj (ModuleCat.of k k)).map f))).1 hm
  let C := fun T : TopCat.{0} => ((singularChainComplexFunctor (ModuleCat.{0} k)).obj
    (ModuleCat.of k k)).obj T
  let φ : C X ⟶ C X' := ((singularChainComplexFunctor (ModuleCat.{0} k)).obj
    (ModuleCat.of k k)).map f
  intro x
  obtain ⟨l, hl⟩ := LinearMap.exists_leftInverse_of_injective
    (HomologicalComplex.homologyMap φ q).hom (LinearMap.ker_eq_bot.2 h')
  obtain ⟨y, hy⟩ := (bijective_evalHomology (C X') (ModuleCat.of k k) q).2
    (ModuleCat.ofHom l ≫ evalHomology (C X) (ModuleCat.of k k) q x)
  refine ⟨y, (bijective_evalHomology (C X) (ModuleCat.of k k) q).1 ?_⟩
  refine (evalHomology_cohomologyMap (ModuleCat.of k k) q φ y).trans ?_
  have hl' : HomologicalComplex.homologyMap φ q ≫ ModuleCat.ofHom l = 𝟙 _ := ModuleCat.hom_ext hl
  refine (congrArg (HomologicalComplex.homologyMap φ q ≫ ·) hy).trans ?_
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hl').trans (Category.id_comp _))

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- **Coefficients in a field and in its abelian group, vanishing**: if `Ȟ^q(X; k) = 0` over the
field `k`, then `Ȟ^q(X; k) = 0` with `k` as an abelian group. -/
theorem subsingleton_cohomology_intField (h : Subsingleton (FieldCohomology k q X)) :
    Subsingleton (cohomology PUnit.{1} X ∅ (intField k) q) :=
  (integralCohomologyIso (G := PUnit.{1}) (X := X) (ModuleCat.of k k) .rel ∅
    q).toLinearEquiv.symm.injective.subsingleton (β := FieldCohomology k q X)

variable {k q}

/-- **Coefficients in a field and in its abelian group, vanishing of maps**: if
`f^* : Ȟ^q(Y; k) → Ȟ^q(X; k)` vanishes over the field `k`, it vanishes with `k` as an abelian
group. -/
theorem cohomologyMap_intField_eq_zero (f : C(X, Y)) (h : ∀ x, pullClass k q f x = 0)
    (x : cohomology PUnit.{1} Y ∅ (intField k) q) :
    (cohomologyMap .rel (intField k) q f.continuous (punit_equivariant f)
      (empty_subset _)).hom x = 0 := by
  obtain ⟨y, rfl⟩ := (integralCohomologyIso (G := PUnit.{1}) (X := Y) (ModuleCat.of k k) .rel ∅
    q).toLinearEquiv.surjective x
  have e := ConcreteCategory.congr_hom (integralCohomologyIso_naturality (G := PUnit.{1})
    (ModuleCat.of k k) (k := .rel) (n := q) f.continuous (punit_equivariant f)
    (empty_subset (f ⁻¹' ∅))) y
  refine e.symm.trans ?_
  refine (congrArg (integralCohomologyIso (G := PUnit.{1}) (X := X) (ModuleCat.of k k) .rel ∅
    q).hom (h y)).trans ?_
  exact map_zero _

end Field

namespace AlexanderDuality

variable {Y E : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] {B : Set Y}
  (hB : IsClosed B) [SecondCountableTopology (complOpens hB)]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [ChartedSpace E (complOpens hB)] {n : ℕ} (o : HomologicalOrientation (complOpens hB) E n)
  (hn : finrank ℝ E = n) {U V : Opens (complOpens hB)} (hUV : U ≤ V) {C R : Set Y}
  (hC : Subtype.val '' (V : Set (complOpens hB)) = Cᶜ)
  (hR : Subtype.val '' (U : Set (complOpens hB)) = Rᶜ) (hCR : C ⊆ R) (p q : ℕ) (hpq : p + q = n)

include o hn hC hR hpq in
/-- **Injectivity in homology from relative cohomology**: let `U ⊆ V` be open subsets of the
oriented `n`-manifold `Y ∖ B` with complements `R ⊇ C` in the compact space `Y`. If the restriction
`Ȟ^p(Y, R; F) → Ȟ^p(Y, C; F)` is injective, then `H_q(U; F) → H_q(V; F)` is injective,
`p + q = n`. -/
theorem injective_singularHomologyMap_of_restrictMap (F : ModuleCat.{0} ℤ)
    (h : Function.Injective (restrictMap F p hCR)) :
    Function.Injective (singularHomologyMap F q
      (TopCat.ofHom ⟨Set.inclusion hUV, continuous_inclusion hUV⟩ :
        TopCat.of U ⟶ TopCat.of V)) := by
  let j : TopCat.of V ⟶ TopCat.of Y :=
    TopCat.ofHom ⟨fun x => x.1.1, continuous_subtype_val.comp continuous_subtype_val⟩
  have hj : IsOpenEmbedding j :=
    hB.isOpen_compl.isOpenEmbedding_subtypeVal.comp V.isOpenEmbedding'
  have hjC : (range j)ᶜ = C := by
    rw [← compl_compl C, ← hC]
    congr 1
    ext y
    exact ⟨fun ⟨x, hx⟩ => ⟨x.1, x.2, hx⟩, fun ⟨x, hx, hxy⟩ => ⟨⟨x, hx⟩, hxy⟩⟩
  let i : C(U, V) := ⟨Set.inclusion hUV, continuous_inclusion hUV⟩
  have hi : IsOpenEmbedding i := .of_comp _ V.isOpenEmbedding' U.isOpenEmbedding'
  have hij : IsOpenEmbedding (TopCat.ofHom i ≫ j) := hj.comp hi
  have hiR : (range (TopCat.ofHom i ≫ j))ᶜ = R := by
    rw [← compl_compl R, ← hR]
    congr 1
    ext y
    exact ⟨fun ⟨x, hx⟩ => ⟨x.1, x.2, hx⟩, fun ⟨x, hx, hxy⟩ => ⟨⟨x, hx⟩, hxy⟩⟩
  have e := duality_naturality (o.comap V.isOpenEmbedding') hn F hj hjC p q hi hij hiR hCR hpq
  have b₁ := bijective_duality (o.comap V.isOpenEmbedding') hn F hj hjC p q hpq
  have b₂ := bijective_duality ((o.comap V.isOpenEmbedding').comap hi) hn F hij hiR p q hpq
  refine (Function.Injective.of_comp_iff' _ b₂).1 ?_
  have e' : (singularHomologyMap F q (TopCat.ofHom i)) ∘
      (duality ((o.comap V.isOpenEmbedding').comap hi) hn F hij hiR p q hpq) =
      (duality (o.comap V.isOpenEmbedding') hn F hj hjC p q hpq) ∘ (restrictMap F p hCR) := by
    funext x
    exact (ConcreteCategory.congr_hom e x).symm
  rw [e']
  exact b₁.1.comp h

include o hn hC hR hpq in
/-- **Extension of classes between open sets from relative cohomology**: let `U ⊆ V` be open subsets
of the oriented `n`-manifold `Y ∖ B` with complements `R ⊇ C` in the compact space `Y`, and `k` a
field. If the restriction `Ȟ^p(Y, R; k) → Ȟ^p(Y, C; k)` is injective, then the restriction
`Ȟ^q(V; k) → Ȟ^q(U; k)` is surjective, `p + q = n`. -/
theorem surjective_cechMap_of_restrictMap (k : Type) [Field k]
    (h : Function.Injective (restrictMap (intField k) p hCR)) :
    Function.Surjective (cechMap k (ModuleCat.of k k) q
      (TopCat.ofHom ⟨Set.inclusion hUV, continuous_inclusion hUV⟩ :
        TopCat.of U ⟶ TopCat.of V)) := by
  have hs := surjective_singularMap_of_injective k q _
    (injective_singularHomologyMap_of_restrictMap hB o hn hUV hC hR hCR p q hpq (intField k) h)
  have iU := isIso_cechToSingular_of_chartedSpace_of_isOpen k (ModuleCat.of k k) E U.isOpen q
  have iV := isIso_cechToSingular_of_chartedSpace_of_isOpen k (ModuleCat.of k k) E V.isOpen q
  have bU := (ConcreteCategory.isIso_iff_bijective _).1 iU
  have bV := (ConcreteCategory.isIso_iff_bijective _).1 iV
  intro x
  obtain ⟨y, hy⟩ := hs (cechToSingular (TopCat.of U) k (ModuleCat.of k k) q x)
  obtain ⟨z, rfl⟩ := bV.2 y
  refine ⟨z, bU.1 ?_⟩
  refine Eq.trans ?_ hy
  exact ConcreteCategory.congr_hom (cechMap_comp_cechToSingular k (ModuleCat.of k k) q
    (TopCat.ofHom ⟨Set.inclusion hUV, continuous_inclusion hUV⟩ :
      TopCat.of U ⟶ TopCat.of V)) z

end AlexanderDuality

end TopComb

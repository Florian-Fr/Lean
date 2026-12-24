module

public import TopComb.Index.EquivHopf.CircleDegree
public import TopComb.Cohomology.PairLocalization
public import TauCeti.AlgebraicTopology.Cohomology.Sphere.Product
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Smooth
public import TauCeti.Geometry.Manifold.DeRham.Circle
public import TauCeti.Geometry.Sphere.Circle

/-!
# Power maps of the circle on the cohomology of a product

Let `k ≥ 0` and let `c : S¹ × B → S¹ × B` be the map `(z, b) ↦ (zᵏ, b)`. In the decomposition of
`Hⁿ⁺¹(S¹ × B; ℤ)` as `Hⁿ⁺¹(B; ℤ) × Hⁿ(B; ℤ)` the induced map is the identity on the first factor and
the multiplication by `k` on the second factor. In particular `c^*` is the identity of
`Hⁿ⁺¹(S¹ × B; ℤ)` if `k - 1` annihilates `Hⁿ(B; ℤ)`.

* `TopComb.CirclePower.power k`: the power map of the circle `TopCat.sphere 1`;
* `TopComb.CirclePower.map_power`: the power map is the multiplication by `k` on `H₁(S¹; ℤ)`;
* `TopComb.CirclePower.pull_power_prod`: the power map on the cohomology of a product;
* `TopComb.CirclePower.exists_prod_class`: the classes of `H^{n+1}(S¹ × B; ℤ)` that come from
  `Hⁿ(B; ℤ)`.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory TauCeti AlgebraicTopology Module
open TopComb.PairLocalization (H pull)

namespace TopComb.CirclePower

/-- The homeomorphism of the unit circle with the sphere of dimension one. -/
def circleSphere : Circle ≃ₜ TopCat.sphere.{0} 1 :=
  EuclideanSpace.sphereHomeomorphCircle.symm.trans Homeomorph.ulift.symm

/-- The power map `z ↦ zᵏ` of the sphere of dimension one. -/
def power (k : ℕ) : TopCat.sphere.{0} 1 ⟶ TopCat.sphere.{0} 1 :=
  TopCat.ofHom ⟨fun x ↦ circleSphere (circleSphere.symm x ^ k),
    circleSphere.continuous.comp (circleSphere.symm.continuous.pow k)⟩

/-- The power map fixes the base point. -/
theorem power_one (k : ℕ) : power k (circleSphere 1) = circleSphere 1 := by
  change circleSphere (circleSphere.symm (circleSphere 1) ^ k) = _
  rw [Homeomorph.symm_apply_apply, one_pow]

/-- The first homology with coefficients in `A`, as a functor. -/
private abbrev homol (A : ModuleCat.{0} ℤ) : TopCat.{0} ⥤ ModuleCat.{0} ℤ :=
  (singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj A

/-- **The power map on homology**: `z ↦ zᵏ` is the multiplication by `k` on `H₁(S¹; ℤ)`. -/
theorem map_power (k : ℕ)
    (γ : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (𝟙_ _)).obj (TopCat.sphere.{0} 1)) :
    ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (𝟙_ _)).map (power k) γ = (k : ℤ) • γ := by
  let i : 𝟙_ (ModuleCat.{0} ℤ) ≅ ModuleCat.of ℤ (ULift.{0} ℤ) :=
    (ULift.moduleEquiv.symm : ℤ ≃ₗ[ℤ] ULift.{0} ℤ).toModuleIso
  let e : TopCat.of Circle ≅ TopCat.sphere.{0} 1 := TopCat.isoOfHomeo circleSphere
  let j : (homol (𝟙_ _)).obj (TopCat.sphere.{0} 1) ≅
      (homol (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of Circle) :=
    ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).mapIso i).app _ ≪≫
      (homol (ModuleCat.of ℤ (ULift.{0} ℤ))).mapIso e.symm
  let q : TopCat.of Circle ⟶ TopCat.of Circle :=
    TopCat.ofHom ⟨fun z : Circle ↦ z ^ k, continuous_pow k⟩
  have hq : power k ≫ e.inv = e.inv ≫ q := by
    refine TopCat.ext fun x ↦ ?_
    exact circleSphere.symm_apply_apply _
  have hj : (homol (𝟙_ _)).map (power k) ≫ j.hom =
      j.hom ≫ (homol (ModuleCat.of ℤ (ULift.{0} ℤ))).map q := by
    change _ ≫ ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).map i.hom).app _ ≫
      (homol _).map e.inv = (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).map i.hom).app _ ≫
        (homol _).map e.inv) ≫ _
    rw [NatTrans.naturality_assoc, ← Functor.map_comp, hq, Functor.map_comp, Category.assoc]
  let o : HomologicalOrientation Circle (EuclideanSpace ℝ (Fin 1)) 1 :=
    circleOrientation.toHomologicalOrientation finrank_euclideanSpace_fin
  apply (ConcreteCategory.bijective_of_isIso j.hom).1
  refine (ConcreteCategory.congr_hom hj γ).trans ?_
  have h := o.singularHomologyMap_eq_degree_smul finrank_euclideanSpace_fin
    ⟨fun z : Circle ↦ z ^ k, continuous_pow k⟩ (j.hom γ)
  rw [EquivHopf.degree_circle_pow] at h
  exact h.trans (map_zsmul j.hom.hom _ _).symm

section Product

attribute [local instance 2000] ModuleCat.instLinear

/-- The integers as a module over themselves. -/
private abbrev ints : ModuleCat.{0} ℤ := 𝟙_ (ModuleCat.{0} ℤ)

variable (B : TopCat.{0})

/-- The map `(z, b) ↦ (zᵏ, b)` of `S¹ × B`. -/
abbrev powerProd (k : ℕ) : TopCat.sphere.{0} 1 ⊗ B ⟶ TopCat.sphere.{0} 1 ⊗ B :=
  power k ⊗ₘ 𝟙 B

variable {B} {n : ℕ}

/-- **The power map on the cohomology of a product**: if `k` annihilates `Hⁿ(B; ℤ)`, then the map
`(z, b) ↦ (zᵏ⁺¹, b)` induces the identity of `Hⁿ⁺¹(S¹ × B; ℤ)`. -/
theorem pull_power_prod {k : ℕ} (hB : ∀ x : H (ModuleCat.of ℤ ℤ) B n, k • x = 0)
    (φ : H (ModuleCat.of ℤ ℤ) (TopCat.sphere.{0} 1 ⊗ B) (n + 1)) :
    pull (ModuleCat.of ℤ ℤ) (powerProd B (k + 1)) (n + 1) φ = φ := by
  apply (TopCat.singularCohomologySphereProdSlantEquiv (k := ℤ) ints B (d := 0)
    (circleSphere 1) n).injective
  change TopCat.singularCohomologySphereProdSlantEquiv (k := ℤ) ints B (d := 0) _ n
    (TopCat.singularCohomologyMap (powerProd B (k + 1)) (n + 1) φ) = _
  rw [TopCat.singularCohomologySphereProdSlantEquiv_singularCohomologyMap_tensorHom,
    TopCat.singularCohomologySphereProdSlantEquiv_apply]
  refine Prod.ext ?_ ?_
  · dsimp only
    rw [power_one, TopCat.singularSlant_singularHomology₀Section ints _ _ _ _ _ _ (fun s ↦ by simp)]
  · dsimp only
    rw [map_power, map_zsmul, TopCat.singularCohomologyMap_id]
    have h (y : H (ModuleCat.of ℤ ℤ) B n) : ((k + 1 : ℕ) : ℤ) • y = y := by
      rw [natCast_zsmul, add_nsmul, hB, zero_add, one_nsmul]
    exact h _

/-- A nonzero element of `Hⁿ(B; ℤ)` gives a nonzero element of `Hⁿ⁺¹(S¹ × B; ℤ)`, and it is
annihilated by the integers that annihilate the given element. -/
theorem exists_prod_class {k : ℕ} {x : H (ModuleCat.of ℤ ℤ) B n} (hx : x ≠ 0)
    (hk : k • x = 0) :
    ∃ y : H (ModuleCat.of ℤ ℤ) (TopCat.sphere.{0} 1 ⊗ B) (n + 1), y ≠ 0 ∧ k • y = 0 := by
  let e := TopCat.singularCohomologySphereProdSlantEquiv (k := ℤ) ints B (d := 0) (circleSphere 1) n
  refine ⟨e.symm (0, x), fun h ↦ hx ?_, ?_⟩
  · exact congrArg Prod.snd ((e.apply_symm_apply (0, x)).symm.trans
      ((congrArg e h).trans (map_zero e)))
  · rw [← map_nsmul, Prod.smul_mk, hk, smul_zero]
    exact map_zero _

end Product

end TopComb.CirclePower

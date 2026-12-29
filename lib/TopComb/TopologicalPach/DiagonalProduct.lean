module

public import TopComb.TopologicalPach.DiagonalSphere
public import TauCeti.AlgebraicTopology.Cohomology.Cup.Relative
public import TauCeti.AlgebraicTopology.Cohomology.Sphere.Product
public import TauCeti.AlgebraicTopology.Cohomology.Point
public import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient.Field

/-! # A diagonal-supported class on the product of two two-spheres

The two sphere diagonal classes have a relative cup product on the complement of the
product diagonal. Its ordinary image restricts on each slice to the nonzero top class
of the product. These properties supply the supported intersection class for the
cochain-map proof of topological overlap. -/

@[expose] public section
noncomputable section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Set TauCeti AlgebraicTopology Module
open TopComb.Postnikov (H pull pull_comp pull_id)

namespace TopComb.TopologicalPach

variable {X : Type} [TopologicalSpace X]

/-- A constant map has zero pullback in positive degree. -/
theorem pull_const_pos_zero {Y : Type} [TopologicalSpace Y] {n : ℕ} (hn : 0 < n)
    (y : Y) (a : H Y K₂ n) : pull (ContinuousMap.const X y) K₂ n a = 0 := by
  let f : C(X,PUnit.{1}) := ContinuousMap.const _ PUnit.unit
  let g : C(PUnit.{1},Y) := ContinuousMap.const _ y
  have hs : Subsingleton (H PUnit.{1} K₂ n) := ModuleCat.subsingleton_of_isZero
    (TauCeti.isZero_singularCohomology_of_contractibleSpace K₂ F₂ K₂ (TopCat.of PUnit.{1}) hn.ne')
  change pull (g.comp f) K₂ n a = 0
  rw [pull_comp, Subsingleton.elim (pull g K₂ n a) 0, map_zero]

set_option backward.isDefEq.respectTransparency false in
/-- A map to the left slice of the sphere square pulls the ordinary diagonal class back
to the sphere generator pulled back along its free coordinate. -/
theorem pull_sphere2Diagonal_left (f : C(X,Sphere2)) (y : Sphere2) :
    pull (⟨fun x => (f x,y), f.continuous.prodMk continuous_const⟩ : C(X,Sphere2Square))
        K₂ 2 sphere2DiagonalAmbient = pull f K₂ 2 sphere2Class := by
  change pull _ K₂ 2 (pull (fst Sphere2 Sphere2).hom K₂ 2 sphere2Class +
    pull (snd Sphere2 Sphere2).hom K₂ 2 sphere2Class) = _
  rw [map_add, ← pull_comp, ← pull_comp]
  change pull f K₂ 2 sphere2Class + pull (ContinuousMap.const X y) K₂ 2 sphere2Class = _
  rw [pull_const_pos_zero (by decide), add_zero]

set_option backward.isDefEq.respectTransparency false in
/-- The same statement for the right slice of the sphere square. -/
theorem pull_sphere2Diagonal_right (f : C(X,Sphere2)) (y : Sphere2) :
    pull (⟨fun x => (y,f x), continuous_const.prodMk f.continuous⟩ : C(X,Sphere2Square))
        K₂ 2 sphere2DiagonalAmbient = pull f K₂ 2 sphere2Class := by
  change pull _ K₂ 2 (pull (fst Sphere2 Sphere2).hom K₂ 2 sphere2Class +
    pull (snd Sphere2 Sphere2).hom K₂ 2 sphere2Class) = _
  rw [map_add, ← pull_comp, ← pull_comp]
  change pull (ContinuousMap.const X y) K₂ 2 sphere2Class + pull f K₂ 2 sphere2Class = _
  rw [pull_const_pos_zero (by decide), zero_add]

/-- The target space `S² × S²`. -/
abbrev SphereProduct := Sphere2Square
/-- The square of `S² × S²`. -/
abbrev SphereProductSquare := (SphereProduct ⊗ SphereProduct : TopCat.{0})

/-- Pair the first sphere coordinates of the two points of the product. -/
def firstSpherePair : C(SphereProductSquare,Sphere2Square) :=
  ⟨fun z => (z.1.1,z.2.1), (continuous_fst.comp continuous_fst).prodMk
    (continuous_fst.comp continuous_snd)⟩

/-- Pair their second sphere coordinates. -/
def secondSpherePair : C(SphereProductSquare,Sphere2Square) :=
  ⟨fun z => (z.1.2,z.2.2), (continuous_snd.comp continuous_fst).prodMk
    (continuous_snd.comp continuous_snd)⟩

theorem offDiag_sphereProduct_subset : offDiag SphereProduct ⊆
    firstSpherePair ⁻¹' offDiag Sphere2 ∪ secondSpherePair ⁻¹' offDiag Sphere2 := by
  intro z hz
  change z.1 ≠ z.2 at hz
  change z.1.1 ≠ z.2.1 ∨ z.1.2 ≠ z.2.2
  by_contra h
  push Not at h
  exact hz (Prod.ext h.1 h.2)

theorem isOpen_sphere2OffDiag : IsOpen (offDiag Sphere2) := by
  have : T2Space Sphere2 := inferInstanceAs (T2Space (ULift.{0} (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)))
  exact isOpen_offDiag Sphere2

/-- The relative cup product of the two pulled-back sphere diagonal classes. -/
def sphereProductDiagonalClass : (DiagonalPair SphereProduct).singularCohomology K₂ F₂ K₂ 4 :=
  SphereProductSquare.singularRelativeCupPullback F₂ (λ_ K₂).inv (λ_ K₂).hom
    (TopCat.ofHom firstSpherePair) (TopCat.ofHom secondSpherePair)
    isOpen_sphere2OffDiag isOpen_sphere2OffDiag offDiag_sphereProduct_subset
    2 2 4 rfl sphere2DiagonalClass sphere2DiagonalClass

/-- Its ordinary image. -/
def sphereProductDiagonalAmbient : H SphereProductSquare K₂ 4 :=
  (DiagonalPair SphereProduct).singularCohomologyπ K₂ F₂ K₂ 4 sphereProductDiagonalClass

set_option backward.isDefEq.respectTransparency false in
/-- The ambient diagonal class is computed by the ordinary cup product. -/
theorem sphereProductDiagonalAmbient_eq : sphereProductDiagonalAmbient =
    SphereProductSquare.singularCup F₂ (λ_ K₂).inv (λ_ K₂).hom 2 2 4 rfl
      (pull firstSpherePair K₂ 2 sphere2DiagonalAmbient)
      (pull secondSpherePair K₂ 2 sphere2DiagonalAmbient) := by
  unfold sphereProductDiagonalAmbient sphereProductDiagonalClass
  rw [TopCat.singularCohomologyπ_singularRelativeCupPullback]
  exact congrArg₂ (fun a b => SphereProductSquare.singularCup F₂ (λ_ K₂).inv
    (λ_ K₂).hom 2 2 4 rfl a b)
    (congrArg (fun a => pull firstSpherePair K₂ 2 a) sphere2DiagonalClass_image)
    (congrArg (fun a => pull secondSpherePair K₂ 2 a) sphere2DiagonalClass_image)

/-- The top class of the product of spheres. -/
def sphereProductTopClass : H SphereProduct K₂ 4 :=
  SphereProduct.singularCup F₂ (λ_ K₂).inv (λ_ K₂).hom 2 2 4 rfl
    (TopCat.singularCohomologyMap (fst Sphere2 Sphere2) 2 sphere2Class)
    (TopCat.singularCohomologyMap (snd Sphere2 Sphere2) 2 sphere2Class)

/-- The product top class corresponds to the nonzero sphere class in the slant decomposition. -/
theorem sphereProductTopClass_slant (x₀ : Sphere2) :
    TopCat.singularCohomologySphereProdSlantEquiv K₂ Sphere2 x₀ 2 sphereProductTopClass =
      (0,sphere2Class) := by
  let e := TopCat.singularCohomologySphereProdSlantEquiv K₂ Sphere2 x₀ 2
  have h : e.symm (0,sphere2Class) = sphereProductTopClass := by
    rw [TopCat.singularCohomologySphereProdSlantEquiv_symm_apply, map_zero, zero_add]
    have hg : TauCeti.singularCohomologyTopCatSphereGenerator F₂ 1 = sphere2Class := by
      apply (TauCeti.singularCohomologyTopCatSphereEquiv F₂ K₂ 1).injective
      rw [sphere2Class, LinearEquiv.apply_symm_apply]
      exact (TauCeti.singularCohomologyTopCatSphereEquiv_apply F₂ K₂ 1 _).trans
        (TauCeti.singularKronecker_singularCohomologyTopCatSphereGenerator F₂ 1)
    rw [hg]
    rfl
  exact h ▸ e.apply_symm_apply _

/-- The top class of the product is nonzero, by the sphere-product decomposition. -/
theorem sphereProductTopClass_ne_zero : sphereProductTopClass ≠ 0 := by
  let x₀ : Sphere2 := ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩
  intro hz
  have h := sphereProductTopClass_slant x₀
  rw [hz, map_zero] at h
  exact sphere2Class_ne_zero (by simpa using (congrArg Prod.snd h).symm)

/-- The product has exactly one nonzero top cohomology class over F₂. -/
theorem sphereProductTopClass_unique (a : H SphereProduct K₂ 4) :
    a = 0 ∨ a = sphereProductTopClass := by
  let x₀ : Sphere2 := ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩
  let e := TopCat.singularCohomologySphereProdSlantEquiv K₂ Sphere2 x₀ 2
  let e₂ := TauCeti.singularCohomologyTopCatSphereEquiv F₂ K₂ 1
  have hs : Subsingleton (H Sphere2 K₂ 4) := ModuleCat.subsingleton_of_isZero
    (TauCeti.isZero_singularCohomology_topCatSphere_of_ne F₂ K₂ 2 3 (by decide))
  have hf : (e a).1 = 0 := Subsingleton.elim _ _
  rcases (show ∀ b : F₂, b = 0 ∨ b = 1 by decide) (e₂ (e a).2) with h | h
  · left
    apply e.injective
    rw [map_zero]
    exact Prod.ext hf (e₂.injective (h.trans (e₂.map_zero).symm))
  · right
    apply e.injective
    rw [sphereProductTopClass_slant]
    exact Prod.ext hf (e₂.injective (h.trans (e₂.apply_symm_apply 1).symm))

/-- The top singular homology of the product, with mod-two coefficients. -/
abbrev SphereProductH4 := ((singularHomologyFunctor (ModuleCat.{0} F₂) 4).obj K₂).obj SphereProduct

/-- The nonzero top cohomology class evaluates to one on every nonzero top homology class. -/
theorem sphereProductTopClass_eval_one (μ : SphereProductH4) (hμ : μ ≠ 0) :
    SphereProduct.singularKronecker F₂ 4 sphereProductTopClass μ = 1 := by
  obtain ⟨l, hl⟩ := Module.Projective.exists_dual_eq_one F₂ hμ
  let e := SphereProduct.singularCohomologyDualEquiv (k := F₂) 4
  let a := e.symm l
  have hEval : SphereProduct.singularKronecker F₂ 4 a μ = 1 := by
    rw [show a = e.symm l from rfl, TopCat.singularKronecker_singularCohomologyDualEquiv_symm]
    exact hl
  rcases sphereProductTopClass_unique a with ha | ha
  · rw [ha] at hEval
    have hz : SphereProduct.singularKronecker F₂ 4 (0 : H SphereProduct K₂ 4) μ = 0 := by simp
    exact ((zero_ne_one : (0 : F₂) ≠ 1) (hz.symm.trans hEval)).elim
  · exact ha ▸ hEval

/-- There is a nonzero top homology class, seen by the nonzero product top cohomology class. -/
theorem exists_ne_zero_SphereProductH4 : ∃ μ : SphereProductH4, μ ≠ 0 := by
  let e := SphereProduct.singularCohomologyDualEquiv (k := F₂) 4
  have he : e sphereProductTopClass ≠ 0 := e.map_ne_zero_iff.2 sphereProductTopClass_ne_zero
  by_contra! hz
  apply he
  ext μ
  rw [hz μ, map_zero, LinearMap.zero_apply]

/-- The left slice of the product square. -/
def sphereProductLeftSlice (y : SphereProduct) : C(SphereProduct,SphereProductSquare) :=
  ⟨fun x => (x,y), continuous_id.prodMk continuous_const⟩

/-- The right slice of the product square. -/
def sphereProductRightSlice (y : SphereProduct) : C(SphereProduct,SphereProductSquare) :=
  ⟨fun x => (y,x), continuous_const.prodMk continuous_id⟩

set_option backward.isDefEq.respectTransparency false in
/-- Left slice restriction of the diagonal class is the nonzero top class. -/
theorem sphereProductDiagonalClass_sliceLeft (y : SphereProduct) :
    pull (sphereProductLeftSlice y) K₂ 4 sphereProductDiagonalAmbient = sphereProductTopClass := by
  rw [sphereProductDiagonalAmbient_eq, pull, ← TopCat.singularCup_naturality (TopCat.ofHom (sphereProductLeftSlice y))]
  change SphereProduct.singularCup F₂ (λ_ K₂).inv (λ_ K₂).hom 2 2 4 rfl
    (pull (sphereProductLeftSlice y) K₂ 2 (pull firstSpherePair K₂ 2 sphere2DiagonalAmbient))
    (pull (sphereProductLeftSlice y) K₂ 2 (pull secondSpherePair K₂ 2 sphere2DiagonalAmbient)) = _
  rw [← pull_comp, ← pull_comp]
  change SphereProduct.singularCup F₂ (λ_ K₂).inv (λ_ K₂).hom 2 2 4 rfl
    (pull (⟨fun x => (x.1,y.1), continuous_fst.prodMk continuous_const⟩ : C(SphereProduct,Sphere2Square)) K₂ 2 sphere2DiagonalAmbient)
    (pull (⟨fun x => (x.2,y.2), continuous_snd.prodMk continuous_const⟩ : C(SphereProduct,Sphere2Square)) K₂ 2 sphere2DiagonalAmbient) = _
  exact congrArg₂ (fun a b => SphereProduct.singularCup F₂ (λ_ K₂).inv (λ_ K₂).hom 2 2 4 rfl a b)
    (pull_sphere2Diagonal_left (fst Sphere2 Sphere2).hom y.1)
    (pull_sphere2Diagonal_left (snd Sphere2 Sphere2).hom y.2)

set_option backward.isDefEq.respectTransparency false in
/-- Right slice restriction of the diagonal class is the same nonzero top class. -/
theorem sphereProductDiagonalClass_sliceRight (y : SphereProduct) :
    pull (sphereProductRightSlice y) K₂ 4 sphereProductDiagonalAmbient = sphereProductTopClass := by
  rw [sphereProductDiagonalAmbient_eq, pull, ← TopCat.singularCup_naturality (TopCat.ofHom (sphereProductRightSlice y))]
  change SphereProduct.singularCup F₂ (λ_ K₂).inv (λ_ K₂).hom 2 2 4 rfl
    (pull (sphereProductRightSlice y) K₂ 2 (pull firstSpherePair K₂ 2 sphere2DiagonalAmbient))
    (pull (sphereProductRightSlice y) K₂ 2 (pull secondSpherePair K₂ 2 sphere2DiagonalAmbient)) = _
  rw [← pull_comp, ← pull_comp]
  change SphereProduct.singularCup F₂ (λ_ K₂).inv (λ_ K₂).hom 2 2 4 rfl
    (pull (⟨fun x => (y.1,x.1), continuous_const.prodMk continuous_fst⟩ : C(SphereProduct,Sphere2Square)) K₂ 2 sphere2DiagonalAmbient)
    (pull (⟨fun x => (y.2,x.2), continuous_const.prodMk continuous_snd⟩ : C(SphereProduct,Sphere2Square)) K₂ 2 sphere2DiagonalAmbient) = _
  exact congrArg₂ (fun a b => SphereProduct.singularCup F₂ (λ_ K₂).inv (λ_ K₂).hom 2 2 4 rfl a b)
    (pull_sphere2Diagonal_right (fst Sphere2 Sphere2).hom y.1)
    (pull_sphere2Diagonal_right (snd Sphere2 Sphere2).hom y.2)

end TopComb.TopologicalPach

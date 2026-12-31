module

public import TauCeti.AlgebraicTopology.Singular.ModuleChains.HomologyCross
public import TauCeti.AlgebraicTopology.Singular.Reduced

@[expose] public section

/-!
# The cross product with the class of a point

For a point `x` of a space `X`, let `pointClass R x ∈ H₀(X; R)` be its class.

* `singularHomologyMap_snd_pointClass_cross`: the projection `X × Y → Y` maps the cross product
  `[x] × b` to `b`.
* `singularHomologyMap_fst_cross_pointClass`: the projection `X × Y → X` maps `a × [y]` to `a`.
* `pointClass_eq`, `exists_eq_smul_pointClass`, `bijective_smul_pointClass`: in a path-connected
  space all points have the same class, and it is a basis of `H₀(X; R)`.
-/

noncomputable section

open CategoryTheory MonoidalCategory TauCeti Limits AlgebraicTopology HomologicalComplex
open CartesianMonoidalCategory
open TopCat (singularHomologyCrossBilinear)
open ContinuousMap (singularHomologyMap)
open scoped TensorProduct

universe u

namespace TopComb.LoopHomology

variable (R : Type u) [CommRing R] {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- The singular homology `Hₙ(X; R)`. -/
abbrev Homol (X : Type u) [TopologicalSpace X] (n : ℕ) : Type u :=
  ((singularChains R).obj (TopCat.of X)).homology n

/-- The class of a point in `H₀(X; R)`. -/
def pointClass (x : X) : Homol R X 0 :=
  singularHomology₀Section (X := TopCat.of X) (ModuleCat.of R R) x (1 : R)

variable {R}

theorem singularHomologyMap_pointClass (f : C(X, Y)) (x : X) :
    singularHomologyMap R 0 f (pointClass R x) = pointClass R (f x) :=
  ConcreteCategory.congr_hom
    (singularHomology₀Section_naturality (ModuleCat.of R R) (TopCat.ofHom f) x) (1 : R)

theorem pointClass_eq [PathConnectedSpace X] (x y : X) : pointClass R x = pointClass R y :=
  ConcreteCategory.congr_hom
    (singularHomology₀Section_eq_of_pathConnectedSpace (X := TopCat.of X) (ModuleCat.of R R) x y)
    (1 : R)

/-- In a path-connected space the class of a point is a basis of `H₀(X; R)`. -/
theorem bijective_smul_pointClass [PathConnectedSpace X] (x : X) :
    Function.Bijective fun r : R ↦ r • pointClass R x := by
  let ε : Homol R X 0 → R := (TopCat.of X).singularHomology₀ε (ModuleCat.of R R)
  have h1 : ε (pointClass R x) = 1 := ConcreteCategory.congr_hom
    (singularHomology₀Section_singularHomology₀ε (X := TopCat.of X) (ModuleCat.of R R) x) (1 : R)
  refine ⟨fun r s h ↦ ?_, fun z ↦ ⟨ε z,
    (singularHomology₀_eq_smul_singularHomology₀Section (X := TopCat.of X) x z).symm⟩⟩
  have h2 (r : R) : ε (r • pointClass R x) = r := by
    exact (map_smul ((TopCat.of X).singularHomology₀ε (ModuleCat.of R R)).hom r _).trans
      ((congrArg (r • ·) h1).trans (mul_one r))
  rw [← h2 r, ← h2 s]
  exact congrArg ε h

/-- The projection `X × Y → Y` maps `[x] × b` to `b`. -/
theorem singularHomologyMap_snd_pointClass_cross (x : X) {n : ℕ} (b : Homol R Y n) :
    singularHomologyMap R n (ContinuousMap.snd : C(X × Y, Y))
      (singularHomologyCrossBilinear R (TopCat.of X) (TopCat.of Y) 0 n n (zero_add n)
        (pointClass R x) b) = b := by
  let K := (TopCat.toSSet.obj (TopCat.of X)).chainComplex (𝟙_ (ModuleCat.{u} R))
  let L := (TopCat.toSSet.obj (TopCat.of Y)).chainComplex (𝟙_ (ModuleCat.{u} R))
  let φ : HomologicalComplex.tensorObj K L ⟶ L :=
    TopCat.shuffle (TopCat.of X) (TopCat.of Y) (𝟙_ _) (𝟙_ _) ≫
      SSet.chainComplexMap (TopCat.toSSet.map (snd (TopCat.of X) (TopCat.of Y))) _ ≫
        ((SSet.chainComplexFunctor (ModuleCat.{u} R)).map (λ_ (𝟙_ (ModuleCat.{u} R))).hom).app _
  let v := (TopCat.toSSetObj₀Equiv (X := TopCat.of X)).symm x
  let z := K.liftCycles ((TopCat.toSSet.obj (TopCat.of X)).ιChainComplex v) 0 (by simp) (by simp)
    (1 : R)
  have hz : pointClass R x = K.homologyπ 0 z :=
    ConcreteCategory.congr_hom ((singularHomology₀Section_def (X := TopCat.of X)
      (ModuleCat.of R R) x).trans (SSet.ιHomology₀_def _ _)) (1 : R)
  have hiz : K.iCycles 0 z = simplexChain (k := R) v 1 :=
    ConcreteCategory.congr_hom (K.liftCycles_i
      ((TopCat.toSSet.obj (TopCat.of X)).ιChainComplex v) 0 (by simp) (by simp)) (1 : R)
  have hφ (c : L.X n) :
      φ.f n (ιTensorObj K L 0 n n (zero_add n) (simplexChain v 1 ⊗ₜ[R] c)) = c := by
    let Λ : L.X n →ₗ[R] L.X n := (φ.f n).hom ∘ₗ (ιTensorObj K L 0 n n (zero_add n)).hom ∘ₗ
      TensorProduct.mk R (K.X 0) (L.X n) (simplexChain v 1)
    have hΛ : Λ = LinearMap.id := singularChains_linearMap_ext fun σ ↦ by
      have h1 := ConcreteCategory.congr_hom
        (TopCat.ιChainComplex_tensorHom_ιChainComplex_shuffle_f_snd
          (𝟙_ (ModuleCat.{u} R)) (𝟙_ (ModuleCat.{u} R)) v σ) ((1 : R) ⊗ₜ[R] (1 : R))
      have h2 := ConcreteCategory.congr_hom
        (SSet.ιChainComplex_chainComplexFunctor_map_app_f (X := TopCat.toSSet.obj (TopCat.of Y))
          (λ_ (𝟙_ (ModuleCat.{u} R))).hom σ) ((1 : R) ⊗ₜ[R] (1 : R))
      refine Eq.trans (congrArg ((((SSet.chainComplexFunctor (ModuleCat.{u} R)).map
        (λ_ (𝟙_ (ModuleCat.{u} R))).hom).app (TopCat.toSSet.obj (TopCat.of Y))).f n) h1)
          (h2.trans ?_)
      refine congrArg ((TopCat.toSSet.obj (TopCat.of Y)).ιChainComplex (R := ModuleCat.of R R) σ) ?_
      exact (ModuleCat.MonoidalCategory.leftUnitor_hom_apply _ _).trans (one_smul R _)
    exact LinearMap.congr_fun hΛ c
  obtain ⟨w, rfl⟩ : ∃ w, L.homologyπ n w = b :=
    (ModuleCat.epi_iff_surjective (L.homologyπ n)).1 inferInstance b
  have h1 := moduleCat_homologyMap_homologyCross_tmul K L 0 n n (zero_add n) φ z w
  have h2 : (cyclesMap φ n).hom ((cyclesCross K L 0 n n (zero_add n)).hom (z ⊗ₜ w)) = w := by
    apply L.moduleCat_iCycles_injective n
    refine (moduleCat_iCycles_cyclesMap_apply _ _ _ _).trans ?_
    refine Eq.trans (congrArg (φ.f n) ?_) (hφ (L.iCycles n w))
    refine (ConcreteCategory.congr_hom (cyclesCross_iCycles K L 0 n n (zero_add n))
      (z ⊗ₜ[R] w)).trans ?_
    exact congrArg (fun a ↦ ιTensorObj K L 0 n n (zero_add n) (a ⊗ₜ[R] L.iCycles n w)) hiz
  rw [h2] at h1
  refine Eq.trans ?_ h1
  let o := 𝟙_ (ModuleCat.{u} R)
  let t := homologyCross K L 0 n n (zero_add n) (K.homologyπ 0 z ⊗ₜ[R] L.homologyπ n w)
  let l := (singularHomologyFunctor (ModuleCat.{u} R) n).map (λ_ o).hom
  let s := homologyMap (TopCat.shuffle (TopCat.of X) (TopCat.of Y) o o) n t
  have h3 : homologyMap φ n t = l.app (TopCat.of Y) (((singularHomologyFunctor (ModuleCat.{u} R)
      n).obj (o ⊗ o)).map (snd (TopCat.of X) (TopCat.of Y)) s) := by
    simp only [φ, homologyMap_comp]
    rfl
  have h4 : singularHomologyCrossBilinear R (TopCat.of X) (TopCat.of Y) 0 n n (zero_add n)
      (pointClass R x) (L.homologyπ n w) = l.app (TopCat.of X ⊗ TopCat.of Y) s := by
    rw [hz]
    refine (TopCat.singularHomologyCrossBilinear_apply R (TopCat.of X) (TopCat.of Y) 0 n n
      (zero_add n) (K.homologyπ 0 z) (L.homologyπ n w)).trans ?_
    exact congrArg (l.app (TopCat.of X ⊗ TopCat.of Y)) (ConcreteCategory.congr_hom
      (TopCat.singularHomologyCross_def (TopCat.of X) (TopCat.of Y) o o 0 n n (zero_add n))
        (K.homologyπ 0 z ⊗ₜ[R] L.homologyπ n w))
  refine (congrArg _ h4).trans (Eq.trans ?_ h3.symm)
  exact ConcreteCategory.congr_hom (l.naturality (snd (TopCat.of X) (TopCat.of Y))).symm s

/-- The projection `X × Y → X` maps `a × [y]` to `a`. -/
theorem singularHomologyMap_fst_cross_pointClass (y : Y) {n : ℕ} (a : Homol R X n) :
    singularHomologyMap R n (ContinuousMap.fst : C(X × Y, X))
      (singularHomologyCrossBilinear R (TopCat.of X) (TopCat.of Y) n 0 n rfl a
        (pointClass R y)) = a := by
  have h1 := ConcreteCategory.congr_hom
    (TopCat.singularHomologyCross_comp_map_leftUnitor_comp_map_braiding
      (C := ModuleCat.{u} R) (TopCat.of X) (TopCat.of Y) n 0 n rfl) (a ⊗ₜ[R] pointClass R y)
  have h2 : singularHomologyMap R n (ContinuousMap.prodSwap : C(X × Y, Y × X))
      (singularHomologyCrossBilinear R (TopCat.of X) (TopCat.of Y) n 0 n rfl a
        (pointClass R y)) =
      singularHomologyCrossBilinear R (TopCat.of Y) (TopCat.of X) 0 n n (zero_add n)
        (pointClass R y) a := by
    rw [mul_zero, pow_zero, one_smul] at h1
    rw [TopCat.singularHomologyCrossBilinear_apply, TopCat.singularHomologyCrossBilinear_apply]
    exact h1
  have h3 := singularHomologyMap_snd_pointClass_cross y a
  rw [← h2, ← ContinuousMap.singularHomologyMap_comp] at h3
  exact h3

end TopComb.LoopHomology

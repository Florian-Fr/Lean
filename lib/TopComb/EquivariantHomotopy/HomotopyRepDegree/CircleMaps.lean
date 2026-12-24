module

public import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Smooth
public import TauCeti.AlgebraicTopology.UniversalCover.Circle.FreeLoop
public import TauCeti.Geometry.Manifold.DeRham.Circle
public import TopComb.EquivariantHomotopy.HomotopyRepDegree.CohomologyDegree
public import TopComb.Index.EquivHopf.CircleDegree

/-!
# Maps from homotopy circles to the circle

Let `U` be a space homotopy equivalent to the circle. The degree of maps `U → S¹` is additive for
the multiplication of the circle, and maps of degree zero have a continuous logarithm. These facts
replace obstruction theory in the proof of T. tom Dieck, *Transformation Groups*, II(4.11)(ii),
for one-dimensional homotopy representations.

* `TopComb.ConeCohomology.coneBoundary_injective`;
* `TopComb.CircleMaps.coneDegree_circle`: the degree of a self-map of the circle is its winding
  number;
* `TopComb.CircleMaps.coneDegree_mul`, `coneDegree_zpow`, `coneDegree_prod`: additivity;
* `TopComb.CircleMaps.exists_exp_eq`: maps of degree zero are exponentials.
-/

@[expose] public section

noncomputable section

open Set Topology CategoryTheory TauCeti AlgebraicTopology
open ContinuousMap (HomotopyEquiv)
open scoped unitInterval

universe u

namespace TopComb

namespace ConeCohomology

/-- The boundary map `H^{n+1}(X; ℤ) → H^{n+2}(CX, X; ℤ)` is injective, since the cone is
contractible. -/
theorem coneBoundary_injective (X : Type u) [TopologicalSpace X] (n : ℕ) :
    Function.Injective (coneBoundary X (n + 1)) := by
  refine (injective_iff_map_eq_zero _).mpr fun v hv => ?_
  have h := isZero_singularCohomology_of_contractibleSpace Coeff.{u} ℤ Coeff.{u}
      (TopCat.of (PairJoin X Unit)) (Nat.succ_ne_zero n)
  have := ModuleCat.subsingleton_of_isZero h
  obtain ⟨u, hu⟩ := (ShortComplex.moduleCat_exact_iff _).mp
    ((conePair X).singularCohomology_exact_subspace Coeff.{u} ℤ Coeff.{u} (n + 1) (n + 2) rfl) v hv
  rw [← hu, this.elim u 0]
  exact map_zero _

end ConeCohomology

namespace CircleMaps

open HomotopySphere ConeCohomology

/-- The winding number is additive for the multiplication of the circle. -/
theorem circleDegree_mul (f g : C(Circle, Circle)) :
    (f * g).circleDegree = f.circleDegree + g.circleDegree := by
  let P (n : ℤ) : C(Circle, Circle) := ⟨(· ^ n), continuous_zpow n⟩
  have h (f : C(Circle, Circle)) : Joined f (P f.circleDegree) :=
    Circle.joined_iff_circleDegree_eq.mpr (ContinuousMap.circleDegree_zpow _).symm
  have h1 : Joined (f * g) (P f.circleDegree * P g.circleDegree) := (h f).mul (h g)
  have h2 : P f.circleDegree * P g.circleDegree = P (f.circleDegree + g.circleDegree) :=
    ContinuousMap.ext fun z => (zpow_add z _ _).symm
  rw [Circle.joined_iff_circleDegree_eq.mp h1, h2, ContinuousMap.circleDegree_zpow]

/-- The circle is a homotopy sphere of dimension one. -/
theorem hasIndex_circle : HasIndex Circle 2 :=
  ⟨(EuclideanSpace.sphereHomeomorphCircle : Model 2 ≃ₜ Circle).symm.toHomotopyEquiv⟩

section Winding

attribute [local instance 2000] ModuleCat.instLinear

/-- If a self-map of the circle acts by the integer `c` on `H^1(S¹; ℤ)`, then `c` is its winding
number, since it acts by the winding number on the fundamental class. -/
theorem circleDegree_eq_of_forall (f : C(Circle, Circle)) (c : ℤ)
    (h : ∀ v : (TopCat.of Circle).singularCohomology Coeff.{0} ℤ Coeff.{0} 1,
      TopCat.singularCohomologyMap (R := Coeff.{0}) (k := ℤ) (M := Coeff.{0}) (TopCat.ofHom f) 1 v =
        c • v) : c = f.circleDegree := by
  have hE : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1 := finrank_euclideanSpace_fin
  let o : HomologicalOrientation Circle (EuclideanSpace ℝ (Fin 1)) 1 :=
    circleOrientation.toHomologicalOrientation hE
  let H := ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj Coeff.{0}).obj (TopCat.of Circle)
  let e := o.fundamentalClassEquiv hE
  let g : H →ₗ[ℤ] ULift.{0} ℤ :=
    (e.symm.trans (ULift.moduleEquiv.symm : ℤ ≃ₗ[ℤ] ULift.{0} ℤ)).toLinearMap
  obtain ⟨v, hv⟩ := (TopCat.of Circle).singularKronecker_surjective Coeff.{0} Coeff.{0} 1
    (ModuleCat.ofHom g)
  have h1 : e.symm (o.fundamentalClass hE) = 1 := by
    rw [LinearEquiv.symm_apply_eq, HomologicalOrientation.fundamentalClassEquiv_apply, one_smul]
  have h3 := TopCat.singularKronecker_naturality (R := Coeff.{0}) (M := Coeff.{0})
    (TopCat.ofHom f) ℤ 1 v
  rw [h, map_zsmul, hv] at h3
  have h5 := congrArg ULift.down (ConcreteCategory.congr_hom h3 (o.fundamentalClass hE))
  have h6 : e.symm (o.mapFundamentalClass hE f) = f.circleDegree := by
    rw [o.mapFundamentalClass_eq_degree_smul o hE hE f, EquivHopf.degree_circle_eq_circleDegree]
    refine (map_zsmul e.symm _ _).trans ?_
    rw [h1, smul_eq_mul, mul_one]
  have h7 : c * e.symm (o.fundamentalClass hE) = e.symm (o.mapFundamentalClass hE f) := by
    rw [o.mapFundamentalClass_def hE f]
    refine Eq.trans ?_ h5
    have h8 : (c • ModuleCat.ofHom g).hom (o.fundamentalClass hE) =
        c • g (o.fundamentalClass hE) := by
      rw [ModuleCat.hom_zsmul]
      rfl
    exact (congrArg ULift.down h8).symm
  rwa [h1, h6, mul_one] at h7

end Winding

/-- The degree of a self-map of the circle is its winding number. -/
theorem coneDegree_circle (a : ConeOrientation Circle 2) (f : C(Circle, Circle)) :
    coneDegree a a f = f.circleDegree := by
  refine circleDegree_eq_of_forall f _ (singularCohomologyMap_eq_zsmul
    (l₁ := Linear.preadditiveIntLinear) (TopCat.ofHom f) 0 _ fun v => ?_)
  apply coneBoundary_injective Circle 0
  refine (pull_coneBoundary f 1 v).symm.trans ?_
  rw [map_zsmul, pull_eq_smul hasIndex_circle, coneDegree_self hasIndex_circle]

variable {U : Type} [TopologicalSpace U] (b : ConeOrientation U 2) (a : ConeOrientation Circle 2)

include a in
/-- The degree of maps from a homotopy circle to the circle is additive. -/
theorem coneDegree_mul (hU : HasIndex U 2) (u v : C(U, Circle)) :
    coneDegree b a (u * v) = coneDegree b a u + coneDegree b a v := by
  let e : HomotopyEquiv Circle U := hasIndex_circle.some.trans hU.some.symm
  have h (w : C(U, Circle)) :
      coneDegree b a w * coneDegree a b e.toFun = (w.comp e.toFun).circleDegree := by
    rw [← coneDegree_comp a b a, coneDegree_circle]
  refine mul_right_cancel₀ (isUnit_coneDegree a b e).ne_zero ?_
  rw [add_mul, h, h, h, ← circleDegree_mul]
  rfl

/-- The constant map to `1` has degree zero. -/
theorem coneDegree_one : coneDegree b a (1 : C(U, Circle)) = 0 := coneDegree_const b a 1

/-- The degree as a homomorphism from the group of maps `U → S¹`. -/
def degreeHom (hU : HasIndex U 2) : C(U, Circle) →* Multiplicative ℤ where
  toFun u := Multiplicative.ofAdd (coneDegree b a u)
  map_one' := congrArg _ (coneDegree_one b a)
  map_mul' u v := congrArg _ (coneDegree_mul b a hU u v)

/-- The degree of the power `u ^ n` is `n` times the degree of `u`. -/
theorem coneDegree_zpow (hU : HasIndex U 2) (u : C(U, Circle)) (n : ℤ) :
    coneDegree b a (u ^ n) = n * coneDegree b a u :=
  congrArg Multiplicative.toAdd (map_zpow (degreeHom b a hU) u n)

/-- The degree of a finite product is the sum of the degrees. -/
theorem coneDegree_prod (hU : HasIndex U 2) {ι : Type*} (s : Finset ι) (u : ι → C(U, Circle)) :
    coneDegree b a (∏ i ∈ s, u i) = ∑ i ∈ s, coneDegree b a (u i) :=
  (congrArg Multiplicative.toAdd (map_prod (degreeHom b a hU) u s)).trans (toAdd_prod _ _)

/-- **Logarithms.** A map of degree zero from a homotopy circle to the circle is the exponential of
a continuous real function. -/
theorem exists_exp_eq (hU : HasIndex U 2) (u : C(U, Circle)) (h : coneDegree b a u = 0) :
    ∃ r : C(U, ℝ), ∀ x, Circle.exp (r x) = u x := by
  let e : HomotopyEquiv Circle U := hasIndex_circle.some.trans hU.some.symm
  have h1 : (u.comp e.toFun).circleDegree = 0 := by
    rw [← coneDegree_circle a, coneDegree_comp a b a, h, zero_mul]
  have h2 : Joined (u.comp e.toFun) (ContinuousMap.const Circle 1) :=
    Circle.joined_iff_circleDegree_eq.mpr (h1.trans (ContinuousMap.circleDegree_const 1).symm)
  have h3 : (u.comp e.toFun).Homotopic (ContinuousMap.const Circle 1) :=
    ⟨{ toFun := fun p => h2.somePath p.1 p.2
       continuous_toFun := by fun_prop
       map_zero_left := fun z => by rw [h2.somePath.source]
       map_one_left := fun z => by rw [h2.somePath.target] }⟩
  have h4 : (ContinuousMap.const U (1 : Circle)).Homotopic u := by
    have h5 := h3.comp (ContinuousMap.Homotopic.refl e.invFun)
    have h6 := (ContinuousMap.Homotopic.refl u).comp e.right_inv
    exact (h6.symm.trans h5).symm
  obtain ⟨F⟩ := h4
  have h0 : ∀ x, F.toContinuousMap (0, x) = Circle.exp (ContinuousMap.const U (0 : ℝ) x) :=
    fun x => by simp
  let L := Circle.isCoveringMap_exp.liftHomotopy F.toContinuousMap (ContinuousMap.const U 0) h0
  refine ⟨L.comp ⟨fun x => (1, x), by fun_prop⟩, fun x => ?_⟩
  have h5 := congr_fun (Circle.isCoveringMap_exp.liftHomotopy_lifts F.toContinuousMap
    (ContinuousMap.const U 0) h0) (1, x)
  exact h5.trans (F.apply_one x)

/-- Two continuous logarithms of a map on a connected space differ by a constant. -/
theorem eq_of_exp_eq_one [PreconnectedSpace U] {r : U → ℝ} (hr : Continuous r)
    (h : ∀ x, Circle.exp (r x) = 1) (x y : U) : r x = r y := by
  have h1 : r = fun _ => r y := Circle.isCoveringMap_exp.eq_of_comp_eq hr continuous_const
    (funext fun z => (h z).trans (h y).symm) y rfl
  exact congr_fun h1 x

end CircleMaps

end TopComb

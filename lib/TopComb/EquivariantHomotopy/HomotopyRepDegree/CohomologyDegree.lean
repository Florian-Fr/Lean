module

public import TauCeti.AlgebraicTopology.UniversalCover.Circle.FundamentalGroup
public import TopComb.EquivariantHomotopy.HomotopyRepDegree.ModPDegree
public import TopComb.GCW.HopfTheorem.MapDegree
public import TopComb.Homotopy.Sphere
public import TopComb.LensSpace.MapDegree

/-!
# Degrees in the cohomology of the pair `(CX, X)` and in the cohomology of `X`

The orientations of homotopy representations in T. tom Dieck, *Transformation Groups*, II.10, are
generators of `H^{n+1}(CX^H, X^H; ℤ)`, while the equivariant Hopf theorem II(4.11) uses generators
of `H^n(X^H; ℤ)`. For homotopy `n`-spheres of positive dimension `n` the degrees agree.

* `TopComb.HomotopySphere.OrientationsAgree`: corresponding orientations;
* `TopComb.HomotopySphere.mapDegree_eq_coneDegree`: the two degrees agree;
* `TopComb.HomotopySphere.exists_orientationsAgree`: every orientation has a corresponding one;
* `TopComb.HomotopySphere.HasIndex.nonempty_homotopyGroup_mulEquiv`: `π_n(X) ≅ ℤ`.
-/

@[expose] public section

noncomputable section

open Set Topology CategoryTheory TauCeti
open ContinuousMap (HomotopyEquiv)

namespace TopComb.HomotopySphere

open ConeCohomology

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ}

/-- A self-map of the sphere `S^{n+1}` acts by the same integer on the two versions of the
integral cohomology group of degree `n + 1`. -/
theorem exists_sphere_degree_integral (n : ℕ)
    (f : C(TopCat.sphere.{0} (n + 1), TopCat.sphere.{0} (n + 1))) :
    ∃ d : ℤ, (∀ u, spacePull f (n + 1) u = d • u) ∧ ∀ u, integralPullback f (n + 1) u = d • u := by
  obtain ⟨d, hd⟩ := exists_sphere_degree n (TopCat.ofHom f)
  exact ⟨d, spacePull_eq_zsmul (TopCat.ofHom f) d (hd Coeff.{0}), hd (ModuleCat.of ℤ ℤ)⟩

/-- Homotopy equivalences have degree `1` or `-1`. -/
theorem isUnit_mapDegree (a : CohomologyOrientation X n) (b : CohomologyOrientation Y n)
    (e : HomotopyEquiv X Y) : IsUnit (mapDegree a b e.toFun) := by
  refine IsUnit.of_mul_eq_one (mapDegree b a e.invFun) ?_
  rw [mul_comm, ← mapDegree_comp, mapDegree_eq_of_homotopic a a e.left_inv, mapDegree_id]

/-- The generators of `H^{n+1}(X; ℤ)` and of `H^{n+2}(CX, X; ℤ)` **agree** if a homotopy equivalence
from `X` to an oriented sphere has the same degree for both of them. -/
def OrientationsAgree (s : CohomologyOrientation (TopCat.sphere.{0} (n + 1)) (n + 1))
    (t : ConeOrientation (TopCat.sphere.{0} (n + 1)) (n + 2)) (a : CohomologyOrientation X (n + 1))
    (b : ConeOrientation X (n + 2)) : Prop :=
  ∃ e : HomotopyEquiv X (TopCat.sphere.{0} (n + 1)), mapDegree a s e.toFun = coneDegree b t e.toFun

variable (s : CohomologyOrientation (TopCat.sphere.{0} (n + 1)) (n + 1))
  (t : ConeOrientation (TopCat.sphere.{0} (n + 1)) (n + 2))

/-- For self-maps of a sphere, the degree in `H^{n+1}(S^{n+1}; ℤ)` agrees with the degree in the
cohomology of the cone. -/
theorem sphere_mapDegree_eq_coneDegree
    (f : C(TopCat.sphere.{0} (n + 1), TopCat.sphere.{0} (n + 1))) :
    mapDegree s s f = coneDegree t t f := by
  obtain ⟨d, h₁, h₂⟩ := exists_sphere_degree_integral n f
  have h₃ : mapDegree s s f = d := by
    rw [mapDegree, h₂, map_zsmul, CohomologyOrientation.generator, LinearEquiv.apply_symm_apply,
      smul_eq_mul, mul_one]
  obtain ⟨v, hv⟩ := coneBoundary_surjective _ (n + 1) (t.symm 1)
  have h₄ : pull f (n + 2) (t.symm 1) = d • t.symm 1 := by
    rw [← hv, pull_coneBoundary, h₁, map_zsmul]
  rw [h₃, coneDegree, h₄, map_zsmul, LinearEquiv.apply_symm_apply, smul_eq_mul, mul_one]

variable {s t}

/-- **Comparison of degrees.** For corresponding orientations of homotopy spheres of positive
dimension the degree of a map in the cohomology of the pairs `(CX, X)` is the degree in the
cohomology of the spaces. -/
theorem mapDegree_eq_coneDegree {a : CohomologyOrientation X (n + 1)}
    {b : ConeOrientation X (n + 2)} (h : OrientationsAgree s t a b)
    {a' : CohomologyOrientation Y (n + 1)} {b' : ConeOrientation Y (n + 2)}
    (h' : OrientationsAgree s t a' b') (f : C(X, Y)) :
    mapDegree a a' f = coneDegree b b' f := by
  obtain ⟨e, he⟩ := h
  obtain ⟨e', he'⟩ := h'
  let g := (e'.toFun.comp f).comp e.invFun
  have hg : (e'.toFun.comp f).Homotopic (g.comp e.toFun) :=
    ((ContinuousMap.Homotopic.refl (e'.toFun.comp f)).comp e.left_inv).symm
  have h1 : mapDegree a s (e'.toFun.comp f) = coneDegree b t (e'.toFun.comp f) := by
    rw [mapDegree_eq_of_homotopic a s hg, coneDegree_homotopic b t hg, mapDegree_comp a s s,
      coneDegree_comp b t t, he, sphere_mapDegree_eq_coneDegree s t]
  rw [mapDegree_comp a a' s, coneDegree_comp b b' t, he'] at h1
  exact mul_left_cancel₀ (isUnit_coneDegree b' t e').ne_zero h1

variable (s t)

/-- Every orientation in the cohomology of the pair `(CX, X)` has a corresponding orientation in the
cohomology of `X`. -/
theorem exists_orientationsAgree (h : HasIndex X (n + 2)) (b : ConeOrientation X (n + 2)) :
    ∃ a : CohomologyOrientation X (n + 1), OrientationsAgree s t a b := by
  let e : HomotopyEquiv X (TopCat.sphere.{0} (n + 1)) :=
    h.some.trans Homeomorph.ulift.symm.toHomotopyEquiv
  have hl (u : integralCohomology X (n + 1)) :
      integralPullback e.toFun (n + 1) (integralPullback e.invFun (n + 1) u) = u := by
    rw [← integralPullback_comp, integralPullback_eq_of_homotopic e.left_inv, integralPullback_id]
  have hr (u : integralCohomology (TopCat.sphere.{0} (n + 1)) (n + 1)) :
      integralPullback e.invFun (n + 1) (integralPullback e.toFun (n + 1) u) = u := by
    rw [← integralPullback_comp, integralPullback_eq_of_homotopic e.right_inv, integralPullback_id]
  let E : integralCohomology X (n + 1) ≃ₗ[ℤ]
      integralCohomology (TopCat.sphere.{0} (n + 1)) (n + 1) :=
    { integralPullback e.invFun (n + 1) with
      invFun := integralPullback e.toFun (n + 1)
      left_inv := hl
      right_inv := hr }
  let a₀ : CohomologyOrientation X (n + 1) := E.trans s
  have h0 : mapDegree a₀ s e.toFun = 1 := by
    change s (integralPullback e.invFun (n + 1) (integralPullback e.toFun (n + 1) _)) = 1
    rw [hr, CohomologyOrientation.generator, LinearEquiv.apply_symm_apply]
  rcases Int.isUnit_iff.mp (isUnit_coneDegree b t e) with h1 | h1
  · exact ⟨a₀, e, h0.trans h1.symm⟩
  · refine ⟨a₀.trans (LinearEquiv.neg ℤ), e, ?_⟩
    rw [h1, ← h0]
    rfl

/-- The sphere is orientable. -/
theorem nonempty_sphere_cohomologyOrientation (n : ℕ) :
    Nonempty (CohomologyOrientation (TopCat.sphere.{0} (n + 1)) (n + 1)) :=
  ⟨singularCohomologyTopCatSphereEquiv ℤ (ModuleCat.of ℤ ℤ) n⟩

/-- The homotopy group `π_{n+1}` of a homotopy `(n + 1)`-sphere is infinite cyclic. -/
theorem HasIndex.nonempty_homotopyGroup_mulEquiv (h : HasIndex X (n + 2)) (x : X) :
    Nonempty (HomotopyGroup (Fin (n + 1)) X x ≃* Multiplicative ℤ) := by
  let e := h.some
  refine Nonempty.map (HomotopyGroup.mulEquivOfHomotopyEquiv (N := Fin (n + 1)) e x).trans ?_
  cases n with
  | succ n => exact nonempty_sphere_homotopyGroup_mulEquiv (by simp) _
  | zero =>
    let c : Model 2 ≃ₜ Circle := EuclideanSpace.sphereHomeomorphCircle
    exact ⟨(HomotopyGroup.homeomorphMulEquivOfEq c rfl).trans
      (HomotopyGroup.pi1MulEquivFundamentalGroup.trans (Circle.fundamentalGroupMulEquiv _))⟩

end TopComb.HomotopySphere

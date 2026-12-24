module

public import TopComb.EquivariantHomotopy.HomotopyRep.Degree

/-!
# Degrees of maps between oriented homotopy spheres

For a homotopy `(n - 1)`-sphere `X` the group `H^n(CX, X; ℤ)` is infinite cyclic (tom Dieck,
*Transformation Groups*, II §10, p. 168). An orientation is a generator. This file defines the
degree of a map between oriented homotopy spheres, for all `n ≥ 0`, and shows that constant maps
have degree zero if `n > 0`.
-/

@[expose] public section

noncomputable section

open Set Topology CategoryTheory TauCeti
open ContinuousMap (HomotopyEquiv)

namespace TopComb

namespace ConeCohomology

open HomotopySphere PairJoin

universe u

variable {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] {n : ℕ}

/-- An orientation of a homotopy `(n - 1)`-sphere: an isomorphism of `H^n(CX, X; ℤ)` with the
integers. The corresponding generator is the element sent to one. -/
abbrev ConeOrientation (X : Type u) [TopologicalSpace X] (n : ℕ) : Type u := ConeH X n ≃ₗ[ℤ] ℤ

/-- The degree of a map between oriented homotopy spheres `X` and `Y` of the same dimension: the
integer `m` with `f^* z_Y = m z_X` for the generators `z_X` and `z_Y`. -/
def coneDegree (a : ConeOrientation X n) (b : ConeOrientation Y n) (f : C(X, Y)) : ℤ :=
  a (pull f n (b.symm 1))

/-- The map `f^*` in terms of the orientations: multiplication by the degree. -/
theorem pull_symm_apply (a : ConeOrientation X n) (b : ConeOrientation Y n) (f : C(X, Y)) (m : ℤ) :
    pull f n (b.symm m) = a.symm (m * coneDegree a b f) := by
  rw [LinearEquiv.eq_symm_apply, coneDegree, ← smul_eq_mul, ← map_zsmul, ← map_zsmul,
    ← map_zsmul, smul_eq_mul, mul_one]

/-- The defining property of the degree. -/
theorem pull_generator (a : ConeOrientation X n) (b : ConeOrientation Y n) (f : C(X, Y)) :
    pull f n (b.symm 1) = coneDegree a b f • a.symm 1 := by
  rw [pull_symm_apply a, one_mul, ← map_zsmul, smul_eq_mul, mul_one]

/-- The degree is multiplicative. -/
theorem coneDegree_comp (a : ConeOrientation X n) (b : ConeOrientation Y n)
    (c : ConeOrientation Z n) (g : C(Y, Z)) (f : C(X, Y)) :
    coneDegree a c (g.comp f) = coneDegree b c g * coneDegree a b f := by
  rw [coneDegree, pull_comp, LinearMap.comp_apply, pull_symm_apply b, pull_symm_apply a,
    LinearEquiv.apply_symm_apply, one_mul]

/-- Homotopic maps have the same degree. -/
theorem coneDegree_homotopic (a : ConeOrientation X n) (b : ConeOrientation Y n) {f g : C(X, Y)}
    (h : f.Homotopic g) : coneDegree a b f = coneDegree a b g := by
  rw [coneDegree, coneDegree, pull_homotopic h]

/-- The identity has degree one. -/
@[simp] theorem coneDegree_id (a : ConeOrientation X n) :
    coneDegree a a (ContinuousMap.id X) = 1 := by
  rw [coneDegree, pull_id, LinearMap.id_apply, LinearEquiv.apply_symm_apply]

/-- For a self-map, the degree does not depend on the orientation. -/
theorem coneDegree_self (h : HasIndex X n) (a : ConeOrientation X n) (f : C(X, X)) :
    coneDegree a a f = degree n f := by
  rw [coneDegree, pull_eq_smul h, map_zsmul, LinearEquiv.apply_symm_apply, smul_eq_mul, mul_one]

/-- Homotopy equivalences have degree one or minus one. -/
theorem isUnit_coneDegree (a : ConeOrientation X n) (b : ConeOrientation Y n)
    (e : HomotopyEquiv X Y) : IsUnit (coneDegree a b e.toFun) := by
  refine IsUnit.of_mul_eq_one (coneDegree b a e.invFun) ?_
  rw [mul_comm, ← coneDegree_comp, coneDegree_homotopic a a e.left_inv, coneDegree_id]

/-- Transport of an orientation along a homotopy equivalence `X → Y`: the orientation of `Y` for
which the map has degree one. -/
def ConeOrientation.push (a : ConeOrientation X n) (e : HomotopyEquiv X Y) : ConeOrientation Y n :=
  (pullEquiv e n).trans a

/-- A homotopy equivalence has degree one for the transported orientation. -/
theorem ConeOrientation.coneDegree_push (a : ConeOrientation X n) (e : HomotopyEquiv X Y) :
    coneDegree a (a.push e) e.toFun = 1 := by
  rw [coneDegree, ← pullEquiv_apply]
  exact (a.push e).apply_symm_apply 1


/-! ### The boundary map of the cone -/

/-- The integral cohomology `H^n(X; ℤ)`, for spaces in an arbitrary universe. -/
abbrev SpaceH (X : Type u) [TopologicalSpace X] (n : ℕ) : ModuleCat ℤ :=
  (TopCat.of X).singularCohomology Coeff.{u} ℤ Coeff.{u} n

/-- The map `f^*` on `H^n(-; ℤ)`. -/
def spacePull (f : C(X, Y)) (n : ℕ) : SpaceH Y n →ₗ[ℤ] SpaceH X n :=
  (TopCat.singularCohomologyMap (R := Coeff.{u}) (k := ℤ) (M := Coeff.{u})
    (TopCat.ofHom f) n).hom

/-- Functoriality of the maps `f^*` on `H^n(X; ℤ)`. -/
theorem spacePull_comp (g : C(Y, Z)) (f : C(X, Y)) (n : ℕ) (v : SpaceH Z n) :
    spacePull (g.comp f) n v = spacePull f n (spacePull g n v) :=
  ConcreteCategory.congr_hom (TopCat.singularCohomologyMap_comp (R := Coeff.{u}) (k := ℤ)
    (M := Coeff.{u}) (TopCat.ofHom f) (TopCat.ofHom g) n) v

/-- The boundary map `H^n(X; ℤ) → H^{n+1}(CX, X; ℤ)`. -/
def coneBoundary (X : Type u) [TopologicalSpace X] (n : ℕ) :
    SpaceH X n →ₗ[ℤ] ConeH X (n + 1) :=
  ((conePair X).singularCohomologyδ Coeff.{u} ℤ Coeff.{u} n (n + 1) rfl).hom

/-- Naturality of the boundary map. -/
theorem pull_coneBoundary (f : C(X, Y)) (n : ℕ) (v : SpaceH Y n) :
    pull f (n + 1) (coneBoundary Y n v) = coneBoundary X n (spacePull f n v) :=
  ConcreteCategory.congr_hom (TopPair.singularCohomologyδ_naturality (R := Coeff.{u}) (k := ℤ)
    (M := Coeff.{u}) (coneMap f) n (n + 1) rfl) v

/-- The boundary map is onto, since the cone is contractible. -/
theorem coneBoundary_surjective (X : Type u) [TopologicalSpace X] (n : ℕ) :
    Function.Surjective (coneBoundary X n) := fun z => by
  have h : Limits.IsZero ((TopCat.of (PairJoin X Unit)).singularCohomology Coeff.{u} ℤ
      Coeff.{u} (n + 1)) :=
    isZero_singularCohomology_of_contractibleSpace Coeff.{u} ℤ Coeff.{u}
      (TopCat.of (PairJoin X Unit)) (Nat.succ_ne_zero n)
  have := ModuleCat.subsingleton_of_isZero h
  exact (ShortComplex.moduleCat_exact_iff _).mp
    ((conePair X).singularCohomology_exact_relative Coeff.{u} ℤ Coeff.{u} n (n + 1) rfl) z
      (this.elim _ _)

/-- The boundary map vanishes on classes which extend over the cone. -/
theorem coneBoundary_spacePull (n : ℕ) (f : C(PairJoin X Unit, Y)) (v : SpaceH Y n) :
    coneBoundary X n (spacePull (f.comp (inFst X Unit)) n v) = 0 := by
  rw [spacePull_comp]
  exact ConcreteCategory.congr_hom ((conePair X).singularCohomologyMap_comp_singularCohomologyδ
    Coeff.{u} ℤ Coeff.{u} n (n + 1) rfl) (spacePull f n v)

/-- Constant maps induce zero on `H^{n+1}(CX, X; ℤ)`. -/
theorem pull_const (y : Y) (n : ℕ) : pull (ContinuousMap.const X y) (n + 1) = 0 := by
  ext z
  obtain ⟨v, rfl⟩ := coneBoundary_surjective Y n z
  rw [pull_coneBoundary]
  exact coneBoundary_spacePull n (ContinuousMap.const _ y) v

/-- Constant maps to a homotopy sphere which is not empty have degree zero. -/
theorem coneDegree_const (a : ConeOrientation X (n + 1)) (b : ConeOrientation Y (n + 1)) (y : Y) :
    coneDegree a b (ContinuousMap.const X y) = 0 := by
  rw [coneDegree, pull_const, LinearMap.zero_apply, map_zero]

end ConeCohomology

end TopComb

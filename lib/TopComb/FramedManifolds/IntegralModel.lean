module

public import TopComb.ChernClasses.CoefficientRings
public import TopComb.Cohomology.AnnihilatorLocalization.Square
public import TopComb.FramedManifolds.Detection
public import TopComb.FramedManifolds.Transfer

@[expose] public section

/-!
# Cohomology with coefficients in a ring, computed from integral chains

Let `k` be a commutative ring. The cohomology `Hⁿ(X; k)` computed from `k`-linear cochains agrees
with the cohomology of the integral singular chains with values in the abelian group `k`: both are
computed from functions on the singular simplices. This gives a natural isomorphism of groups
`TopComb.FramedManifolds.toInt` that is compatible with cup products, and for a class
`z ∈ Hₙ(X; ℤ)` a `k`-linear functional `a ↦ ⟨a, z⟩` on `Hⁿ(X; k)`
(`TopComb.FramedManifolds.evalInt`).
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory TauCeti Set Topology
open TopComb.SimplexCochains

attribute [local instance] MonoidalPreadditive.monoidalLinearInt

namespace TopComb.SimplexCochains

section Represents

variable {k : Type} [CommRing k] {M N P : ModuleCat.{0} k} {X : TopCat.{0}} {n p q : ℕ}

theorem Represents.neg {φ : Sing X n → M} {x : X.singularCohomology (ModuleCat.of k k) k M n}
    (h : Represents φ x) : Represents (-φ) (-x) := by
  obtain ⟨z, rfl, rfl⟩ := h
  exact ⟨-z, map_neg _ _, (congrArg (cochainValuesEquiv k M (TopCat.toSSet.obj X) n)
    (map_neg _ z)).trans (map_neg (cochainValuesEquiv k M (TopCat.toSSet.obj X) n) _)⟩

/-- The cup product along a pairing `μ : M ⊗ N → P` on cochains. -/
theorem Represents.cup_pairing (μ : M ⊗ N ⟶ P)
    {φ : Sing X p → M} {ψ : Sing X q → N}
    {a : X.singularCohomology (ModuleCat.of k k) k M p}
    {b : X.singularCohomology (ModuleCat.of k k) k N q}
    (hφ : Represents φ a) (hψ : Represents ψ b) (h : p + q = n) :
    Represents (fun σ => μ (φ (face 0 p (by omega) σ) ⊗ₜ[k] ψ (face p q (by omega) σ)))
      (X.singularCup k (λ_ (ModuleCat.of k k)).inv μ p q n h a b) := by
  obtain ⟨y, rfl, rfl⟩ := hφ
  obtain ⟨z, rfl, rfl⟩ := hψ
  refine ⟨_, (TopCat.singularCup_homologyπ X k (λ_ (ModuleCat.of k k)).inv μ p q n h y z).symm,
    funext fun σ ↦ ?_⟩
  rw [TauCeti.ChainComplex.iCycles_cupCycles]
  exact values_cupCochain μ h _ _ σ

end Represents

/-! ### Integral chains

The category of abelian groups has two `ℤ`-linear structures, the one of a category of modules and
the one of a preadditive category. They agree, and the statements below hold for both. -/

section Integral

theorem linear_int_eq (I : Linear ℤ (ModuleCat.{0} ℤ)) : I = ModuleCat.instLinear := by
  have h {A B : ModuleCat.{0} ℤ} (J : Module ℤ (A ⟶ B)) : J = AddCommGroup.toIntModule _ :=
    Subsingleton.elim _ _
  cases I with
  | mk m _ _ =>
    cases hJ : (ModuleCat.instLinear : Linear ℤ (ModuleCat.{0} ℤ)) with
    | mk m' _ _ =>
      have he : m = m' := funext fun X => funext fun Y => (h _).trans (h _).symm
      subst he
      rfl

variable {I : Linear ℤ (ModuleCat.{0} ℤ)} {M N P : ModuleCat.{0} ℤ} {X Y : TopCat.{0}} {n p q : ℕ}

/-- The cochain `φ` is a cocycle of the class `x`, for the cohomology of the integral chains. -/
def RepresentsInt (φ : Sing X n → M) (x : X.singularCohomology (ModuleCat.of ℤ ℤ) ℤ M n) : Prop :=
  ∃ z, (X.singularCochainComplex (ModuleCat.of ℤ ℤ) ℤ M).homologyπ n z = x ∧
    cochainValuesEquiv ℤ M (TopCat.toSSet.obj X) n
      ((X.singularCochainComplex (ModuleCat.of ℤ ℤ) ℤ M).iCycles n z) = φ

theorem exists_representsInt (x : X.singularCohomology (ModuleCat.of ℤ ℤ) ℤ M n) :
    ∃ φ, RepresentsInt φ x := by
  obtain rfl := linear_int_eq I
  exact exists_represents (k := ℤ) x

theorem RepresentsInt.isCocycle {φ : Sing X n → M}
    {x : X.singularCohomology (ModuleCat.of ℤ ℤ) ℤ M n} (h : RepresentsInt φ x) : IsCocycle φ := by
  obtain rfl := linear_int_eq I
  exact Represents.isCocycle (k := ℤ) h

theorem IsCocycle.exists_representsInt {φ : Sing X n → M} (h : IsCocycle φ) :
    ∃ x : X.singularCohomology (ModuleCat.of ℤ ℤ) ℤ M n, RepresentsInt φ x := by
  obtain rfl := linear_int_eq I
  exact IsCocycle.exists_represents (k := ℤ) h

theorem RepresentsInt.eq_zero_iff {φ : Sing X n → M}
    {x : X.singularCohomology (ModuleCat.of ℤ ℤ) ℤ M n} (h : RepresentsInt φ x) :
    x = 0 ↔ IsCoboundary φ := by
  obtain rfl := linear_int_eq I
  exact Represents.eq_zero_iff (k := ℤ) h

theorem RepresentsInt.add {φ ψ : Sing X n → M}
    {x y : X.singularCohomology (ModuleCat.of ℤ ℤ) ℤ M n} (h : RepresentsInt φ x)
    (h' : RepresentsInt ψ y) : RepresentsInt (φ + ψ) (x + y) := by
  obtain rfl := linear_int_eq I
  exact Represents.add (k := ℤ) h h'

theorem RepresentsInt.neg {φ : Sing X n → M}
    {x : X.singularCohomology (ModuleCat.of ℤ ℤ) ℤ M n} (h : RepresentsInt φ x) :
    RepresentsInt (-φ) (-x) := by
  obtain rfl := linear_int_eq I
  exact Represents.neg (k := ℤ) h

theorem RepresentsInt.push {φ : Sing Y n → M}
    {x : Y.singularCohomology (ModuleCat.of ℤ ℤ) ℤ M n} (h : RepresentsInt φ x) (f : X ⟶ Y) :
    RepresentsInt (fun σ ↦ φ (push f σ)) (TopCat.singularCohomologyMap f n x) := by
  obtain rfl := linear_int_eq I
  exact Represents.push (k := ℤ) h f

theorem RepresentsInt.coefficient {φ : Sing X n → M}
    {x : X.singularCohomology (ModuleCat.of ℤ ℤ) ℤ M n} (h : RepresentsInt φ x) (g : M ⟶ N) :
    RepresentsInt (fun σ ↦ g (φ σ)) (HomologicalComplex.homologyMap
      (((TopCat.toSSet.obj X).chainComplex (ModuleCat.of ℤ ℤ)).linearYonedaObjMap ℤ g) n x) := by
  obtain rfl := linear_int_eq I
  exact Represents.coefficient (k := ℤ) h g

theorem RepresentsInt.cup {_ : MonoidalLinear ℤ (ModuleCat.{0} ℤ)} (μ : M ⊗ N ⟶ P)
    {φ : Sing X p → M}
    {ψ : Sing X q → N} {a : X.singularCohomology (ModuleCat.of ℤ ℤ) ℤ M p}
    {b : X.singularCohomology (ModuleCat.of ℤ ℤ) ℤ N q} (hφ : RepresentsInt φ a)
    (hψ : RepresentsInt ψ b) (h : p + q = n) :
    RepresentsInt (fun σ => μ (φ (face 0 p (by omega) σ) ⊗ₜ[ℤ] ψ (face p q (by omega) σ)))
      (X.singularCup ℤ (λ_ (ModuleCat.of ℤ ℤ)).inv μ p q n h a b) := by
  obtain rfl := linear_int_eq I
  exact Represents.cup_pairing (k := ℤ) μ hφ hψ h

end Integral

end TopComb.SimplexCochains

namespace TopComb.FramedManifolds

variable {k : Type} [CommRing k] {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {n p q : ℕ}

/-- The cohomology group `Hⁿ(X; k)`, computed from integral chains. -/
abbrev IntH (k : Type) [CommRing k] (X : Type) [TopologicalSpace X] (n : ℕ) : Type :=
  (TopCat.of X).singularCohomology (ModuleCat.of ℤ ℤ) ℤ (intCoeff k) n

/-- The relation that two classes of `Hⁿ(X; k)`, one computed from `k`-linear cochains and one from
integral chains, are the classes of the same function on the singular simplices. -/
def SameCochain (a : AbsH k X n) (b : IntH k X n) : Prop :=
  ∃ φ : Sing (TopCat.of X) n → k, Represents (k := k) (M := ModuleCat.of k k) φ a ∧
    RepresentsInt (M := intCoeff k) φ b

theorem exists_sameCochain (a : AbsH k X n) : ∃ b : IntH k X n, SameCochain a b := by
  obtain ⟨φ, hφ⟩ := exists_represents (k := k) (M := ModuleCat.of k k) a
  obtain ⟨b, hb⟩ := IsCocycle.exists_representsInt (M := intCoeff k) hφ.isCocycle
  exact ⟨b, φ, hφ, hb⟩

theorem exists_sameCochain' (b : IntH k X n) : ∃ a : AbsH k X n, SameCochain a b := by
  obtain ⟨φ, hφ⟩ := exists_representsInt (M := intCoeff k) b
  obtain ⟨a, ha⟩ := IsCocycle.exists_represents (k := k) (M := ModuleCat.of k k) hφ.isCocycle
  exact ⟨a, φ, ha, hφ⟩

theorem SameCochain.add {a a' : AbsH k X n} {b b' : IntH k X n} (h : SameCochain a b)
    (h' : SameCochain a' b') : SameCochain (a + a') (b + b') := by
  obtain ⟨φ, h₁, h₂⟩ := h
  obtain ⟨ψ, h₁', h₂'⟩ := h'
  exact ⟨φ + ψ, h₁.add h₁', h₂.add h₂'⟩

theorem SameCochain.neg {a : AbsH k X n} {b : IntH k X n} (h : SameCochain a b) :
    SameCochain (-a) (-b) := by
  obtain ⟨φ, h₁, h₂⟩ := h
  exact ⟨-φ, h₁.neg, h₂.neg⟩

theorem SameCochain.eq_zero_iff {a : AbsH k X n} {b : IntH k X n} (h : SameCochain a b) :
    a = 0 ↔ b = 0 := by
  obtain ⟨φ, h₁, h₂⟩ := h
  exact h₁.eq_zero_iff.trans h₂.eq_zero_iff.symm

theorem SameCochain.unique {a : AbsH k X n} {b b' : IntH k X n} (h : SameCochain a b)
    (h' : SameCochain a b') : b = b' := by
  have h₁ := h.add h'.neg
  rw [add_neg_cancel] at h₁
  exact add_neg_eq_zero.1 (h₁.eq_zero_iff.1 rfl)

/-- **The comparison** `Hⁿ(X; k) → Hⁿ(X; k)` of the cohomology computed from `k`-linear cochains
with the cohomology computed from integral chains. -/
def toInt (n : ℕ) : AbsH k X n →+ IntH k X n where
  toFun a := (exists_sameCochain a).choose
  map_zero' := (exists_sameCochain (0 : AbsH k X n)).choose_spec.eq_zero_iff.1 rfl
  map_add' a b := (exists_sameCochain (a + b)).choose_spec.unique
    ((exists_sameCochain a).choose_spec.add (exists_sameCochain b).choose_spec)

theorem sameCochain_toInt (a : AbsH k X n) : SameCochain a (toInt n a) :=
  (exists_sameCochain a).choose_spec

theorem bijective_toInt : Function.Bijective (toInt (k := k) (X := X) n) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun a ha => (sameCochain_toInt a).eq_zero_iff.2 ha,
    fun b => ?_⟩
  obtain ⟨a, ha⟩ := exists_sameCochain' b
  exact ⟨a, (sameCochain_toInt a).unique ha⟩

theorem toInt_absPull (f : C(X, Y)) (a : AbsH k Y n) :
    toInt n (absPull f n a) = TopCat.singularCohomologyMap (TopCat.ofHom f) n (toInt n a) := by
  obtain ⟨φ, h₁, h₂⟩ := sameCochain_toInt a
  exact (sameCochain_toInt _).unique ⟨_, h₁.push (TopCat.ofHom f), h₂.push (TopCat.ofHom f)⟩

theorem toInt_cohomologyCup (h : p + q = n) (a : AbsH k X p) (b : AbsH k X q) :
    toInt n (cohomologyCup h a b) =
      (TopCat.of X).singularCup ℤ (λ_ (ModuleCat.of ℤ ℤ)).inv (mulPairing k) p q n h
        (toInt p a) (toInt q b) := by
  obtain ⟨φ, h₁, h₂⟩ := sameCochain_toInt a
  obtain ⟨ψ, h₁', h₂'⟩ := sameCochain_toInt b
  exact (sameCochain_toInt _).unique ⟨_, h₁.cup h₁' h, h₂.cup (mulPairing k) h₂' h⟩

/-- Multiplication by a scalar, as a homomorphism of the abelian group `k`. -/
def mulLeftInt (c : k) : intCoeff k ⟶ intCoeff k := ModuleCat.ofHom (LinearMap.mulLeft ℤ c)

theorem toInt_smul (c : k) (a : AbsH k X n) :
    toInt n (c • a) =
      HomologicalComplex.homologyMap (((TopCat.toSSet.obj (TopCat.of X)).chainComplex
      (ModuleCat.of ℤ ℤ)).linearYonedaObjMap ℤ (mulLeftInt c)) n (toInt n a) := by
  obtain ⟨φ, h₁, h₂⟩ := sameCochain_toInt a
  exact (sameCochain_toInt _).unique ⟨fun σ => c * φ σ, h₁.smul c, h₂.coefficient (mulLeftInt c)⟩

/-- **Evaluation on an integral homology class**: the functional `a ↦ ⟨a, z⟩` on `Hⁿ(X; k)`. -/
def evalInt (z : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj
    (ModuleCat.of ℤ ℤ)).obj (TopCat.of X)) : AbsH k X n →ₗ[k] k where
  toFun a := (TopCat.of X).singularKronecker ℤ n (toInt n a) z
  map_add' a b := by
    rw [map_add, map_add]
    rfl
  map_smul' c a := by
    rw [toInt_smul]
    exact ConcreteCategory.congr_hom
      ((TopCat.of X).singularKronecker_coefficient_naturality ℤ (mulLeftInt c) n (toInt n a)) z

theorem evalInt_apply (z : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj
    (ModuleCat.of ℤ ℤ)).obj (TopCat.of X)) (a : AbsH k X n) :
    evalInt z a = (TopCat.of X).singularKronecker ℤ n (toInt n a) z := rfl

theorem evalInt_absPull (f : C(X, Y)) (z : ((AlgebraicTopology.singularHomologyFunctor
    (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℤ)).obj (TopCat.of X)) (a : AbsH k Y n) :
    evalInt z (absPull f n a) = evalInt (((AlgebraicTopology.singularHomologyFunctor
      (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℤ)).map (TopCat.ofHom f) z) a := by
  rw [evalInt_apply, toInt_absPull, TopCat.singularKronecker_naturality]
  rfl

end TopComb.FramedManifolds

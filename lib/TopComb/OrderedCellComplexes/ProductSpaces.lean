module

public import TauCeti.AlgebraicTopology.Cohomology.CrossProduct
public import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient.Field
public import TauCeti.AlgebraicTopology.Cohomology.Sphere.Basic
public import TauCeti.Analysis.Complex.Circle
public import TauCeti.Analysis.Normed.Module.Ball.Homeomorph
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import TopComb.OrderedCellComplexes.CupProducts

/-!
# Nonzero cup products in products of spaces

Let `k` be a field and let `γᵢ ∈ H^{dᵢ}(Xᵢ; k)` be nonzero classes. Then the product of the
pullbacks of the `γᵢ` to `∏ Xᵢ` is nonzero.

* `TopComb.cupProd_proj_ne_zero`: the statement above;
* `TopComb.exists_cupProd_ne_zero_pi_sphere`: products of `d`-dimensional unit spheres, `d ≥ 1`;
* `TopComb.exists_cupProd_ne_zero_torus`: the torus `(ℝ/ℤ)ⁿ`, with classes of degree one.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory TauCeti Module Metric

namespace TopComb

section

variable {k : Type u} [Field k]

/-- The unit class of a nonempty space is nonzero. -/
theorem degreeZeroUnit_ne_zero {X : TopCat.{u}} (x : X) {m : ℕ} (h : 0 = m) :
    (degreeZeroUnit h : RingCohomology X k m) ≠ 0 := by
  subst h
  intro h0
  have h1 := singularCohomologyZeroEval_singularCohomologyZeroOne (k := k) x
  rw [show X.singularCohomologyZeroOne = _ from h0, map_zero] at h1
  exact zero_ne_one h1

/-- A nonzero class with coefficients in a field takes the value `1` on some homology class. -/
theorem exists_singularKronecker_eq_one {X : TopCat.{u}} {d : ℕ} {a : RingCohomology X k d}
    (ha : a ≠ 0) :
    ∃ x : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} k) d).obj
      (𝟙_ (ModuleCat.{u} k))).obj X, X.singularKronecker k d a x = 1 := by
  have h1 : X.singularCohomologyDualEquiv d a ≠ 0 :=
    (map_ne_zero_iff _ (X.singularCohomologyDualEquiv d).injective).2 ha
  obtain ⟨x, hx⟩ : ∃ x, X.singularCohomologyDualEquiv d a x ≠ 0 := by
    by_contra! h
    exact h1 (LinearMap.ext h)
  refine ⟨(X.singularCohomologyDualEquiv d a x)⁻¹ • x, ?_⟩
  have h2 : X.singularCohomologyDualEquiv d a
      ((X.singularCohomologyDualEquiv d a x)⁻¹ • x) = 1 := by
    rw [map_smul]
    exact inv_mul_cancel₀ hx
  exact (LinearMap.congr_fun (X.singularCohomologyDualEquiv_apply d a) _).symm.trans h2

/-- The product of the pullbacks of nonzero classes of two spaces to the product space is nonzero,
for coefficients in a field. -/
theorem ringCup_fst_snd_ne_zero {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    {p q n : ℕ} (h : p + q = n) {a : RingCohomology (TopCat.of X) k p}
    {b : RingCohomology (TopCat.of Y) k q} (ha : a ≠ 0) (hb : b ≠ 0) :
    ringCup h (TopCat.singularCohomologyMap (TopCat.ofHom (ContinuousMap.fst : C(X × Y, X))) p a)
      (TopCat.singularCohomologyMap (TopCat.ofHom (ContinuousMap.snd : C(X × Y, Y))) q b) ≠ 0 := by
  obtain ⟨x, hx⟩ := exists_singularKronecker_eq_one ha
  obtain ⟨y, hy⟩ := exists_singularKronecker_eq_one hb
  obtain ⟨z, hz⟩ := TopCat.exists_singularKronecker_singularCup_fst_snd_eq_mul (k := k)
    (TopCat.of X) (TopCat.of Y) h a b x y
  rw [hx, hy, one_mul] at hz
  intro h0
  have h1 : (TopCat.of (X × Y)).singularKronecker k n
      (0 : RingCohomology (TopCat.of (X × Y)) k n) z = 0 := by
    rw [map_zero]
    rfl
  exact zero_ne_one (h1.symm.trans ((congrArg
    (fun c : RingCohomology (TopCat.of (X × Y)) k n ↦
      (TopCat.of (X × Y)).singularKronecker k n c z) h0).symm.trans hz))

/-- The projection of a product to a factor, as a morphism of topological spaces. -/
abbrev projHom {n : ℕ} (X : Fin n → Type u) [∀ i, TopologicalSpace (X i)] (i : Fin n) :
    TopCat.of (∀ i, X i) ⟶ TopCat.of (X i) :=
  TopCat.ofHom ⟨fun x ↦ x i, continuous_apply i⟩

/-- **Products of nonzero classes of the factors of a product space.** Let `k` be a field and let
`γᵢ ∈ H^{dᵢ}(Xᵢ; k)` be nonzero classes. Then the product of the pullbacks of the `γᵢ` to the
product of the spaces `Xᵢ` is nonzero. -/
theorem cupProd_proj_ne_zero : ∀ {n : ℕ} (X : Fin n → Type u) [∀ i, TopologicalSpace (X i)]
    {d : Fin n → ℕ} {γ : ∀ i, RingCohomology (TopCat.of (X i)) k (d i)} (_ : ∀ i, γ i ≠ 0),
    cupProd d (fun i ↦ TopCat.singularCohomologyMap (projHom X i) (d i) (γ i)) ≠ 0
  | 0, _, _, _, _, _ => degreeZeroUnit_ne_zero (X := TopCat.of _) (fun i ↦ i.elim0) _
  | n + 1, X, _, d, γ, hγ => by
    let c : TopCat.of (X 0 × ∀ i : Fin n, X i.succ) ⟶ TopCat.of (∀ i, X i) :=
      TopCat.ofHom ⟨fun x ↦ Fin.cons x.1 x.2, continuous_pi fun i ↦ by
        refine Fin.cases ?_ (fun i ↦ ?_) i
        · exact continuous_fst
        · exact (continuous_apply i).comp continuous_snd⟩
    have h1 (i : Fin (n + 1)) (Z : TopCat.{u}) (f : Z ⟶ TopCat.of (∀ i, X i))
        (g : Z ⟶ TopCat.of (X i)) (h : f ≫ projHom X i = g) :
        TopCat.singularCohomologyMap f (d i)
          (TopCat.singularCohomologyMap (projHom X i) (d i) (γ i)) =
            TopCat.singularCohomologyMap g (d i) (γ i) := by
      subst h
      exact (ConcreteCategory.congr_hom (TopCat.singularCohomologyMap_comp _ _ (d i)) (γ i)).symm
    have h2 := ringCup_fst_snd_ne_zero (Fin.sum_univ_succ d).symm (hγ 0)
      (cupProd_proj_ne_zero (fun i ↦ X i.succ) fun i ↦ hγ i.succ)
    intro h0
    apply h2
    refine Eq.trans ?_
      ((congrArg (TopCat.singularCohomologyMap c (∑ i, d i)) h0).trans (map_zero _))
    rw [singularCohomologyMap_cupProd, cupProd_succ, singularCohomologyMap_ringCup,
      singularCohomologyMap_cupProd]
    congr 1
    · exact (h1 0 _ c (TopCat.ofHom ContinuousMap.fst) rfl).symm
    · congr 1
      funext i
      refine Eq.trans ?_ (h1 i.succ _ c
        (TopCat.ofHom ContinuousMap.snd ≫ projHom (fun i ↦ X i.succ) i) rfl).symm
      exact (ConcreteCategory.congr_hom (TopCat.singularCohomologyMap_comp _ _ _) (γ i.succ)).symm

end

/-! ### Products of spheres and the torus -/

variable (k : Type) [Field k]

/-- Nonzero classes can be transported along homeomorphisms. -/
theorem exists_ne_zero_of_homeomorph {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) {d : ℕ} (h : ∃ γ : RingCohomology (TopCat.of Y) k d, γ ≠ 0) :
    ∃ γ : RingCohomology (TopCat.of X) k d, γ ≠ 0 := by
  obtain ⟨γ, hγ⟩ := h
  have h1 := TopCat.singularCohomologyMap_comp (R := 𝟙_ (ModuleCat.{0} k)) (k := k)
    (M := 𝟙_ (ModuleCat.{0} k)) (TopCat.isoOfHomeo (X := TopCat.of X) (Y := TopCat.of Y) e).inv
    (TopCat.isoOfHomeo (X := TopCat.of X) (Y := TopCat.of Y) e).hom d
  rw [Iso.inv_hom_id, TopCat.singularCohomologyMap_id] at h1
  refine ⟨TopCat.singularCohomologyMap
    (TopCat.isoOfHomeo (X := TopCat.of X) (Y := TopCat.of Y) e).hom d γ, fun h0 ↦ hγ ?_⟩
  have h2 := ConcreteCategory.congr_hom h1 γ
  rw [ConcreteCategory.comp_apply, h0, map_zero] at h2
  exact h2

/-- The unit sphere of a Euclidean space of dimension `d + 1`, where `d ≥ 1`, has a nonzero class
of degree `d`. -/
theorem exists_ne_zero_sphere {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {d : ℕ} (hd : d ≠ 0) (hE : finrank ℝ E = d + 1) :
    ∃ γ : RingCohomology (TopCat.of (sphere (0 : E) 1)) k d, γ ≠ 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd
  refine exists_ne_zero_of_homeomorph k ((sphereHomeomorphOfFinrankEq
    (F := EuclideanSpace ℝ (Fin (d + 2))) (by simp [hE])).trans Homeomorph.ulift.symm) ?_
  exact ⟨(singularCohomologyTopCatSphereEquiv k (ModuleCat.of k k) d).symm 1,
    (LinearEquiv.map_ne_zero_iff _).2 one_ne_zero⟩

/-- A product of `n` unit spheres of dimension `d ≥ 1` has `n` classes of degree `d` with nonzero
product. -/
theorem exists_cupProd_ne_zero_pi_sphere {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {d : ℕ} (hd : d ≠ 0) (hE : finrank ℝ E = d + 1) (n : ℕ) :
    ∃ α : Fin n → RingCohomology (TopCat.of (Fin n → sphere (0 : E) 1)) k d,
      cupProd (fun _ ↦ d) α ≠ 0 := by
  obtain ⟨γ, hγ⟩ := exists_ne_zero_sphere k hd hE
  exact ⟨_, cupProd_proj_ne_zero (fun _ : Fin n ↦ sphere (0 : E) 1) (γ := fun _ ↦ γ) fun _ ↦ hγ⟩

/-- The torus `(ℝ/ℤ)ⁿ` has `n` classes of degree one with nonzero product. -/
theorem exists_cupProd_ne_zero_torus (n : ℕ) :
    ∃ α : Fin n → RingCohomology (TopCat.of (Fin n → UnitAddCircle)) k 1,
      cupProd (fun _ ↦ 1) α ≠ 0 := by
  obtain ⟨γ, hγ⟩ := exists_ne_zero_of_homeomorph k
    ((AddCircle.homeomorphCircle (one_ne_zero (α := ℝ))).trans Circle.homeomorphSphere)
    (exists_ne_zero_sphere k one_ne_zero Complex.finrank_real_complex)
  exact ⟨_, cupProd_proj_ne_zero (fun _ : Fin n ↦ UnitAddCircle) (γ := fun _ ↦ γ) fun _ ↦ hγ⟩

end TopComb

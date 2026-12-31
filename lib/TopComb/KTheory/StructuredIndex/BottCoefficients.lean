module

public import TopComb.KTheory.EquivariantStable.BottProducts
public import TopComb.KTheory.EquivariantStable.SelfMapCoefficients
public import TopComb.KTheory.StructuredIndex.IdempotentBundles

/-!
# The coefficient of the Bott class

Let `V` be a unitary representation of a finite group `G`. Each class `ξ` of `K_G(S^V)` is the sum
of a class which is constant and a unique multiple `r b_V` of the Bott class, `r ∈ R(G)`. The
element `r` is the coefficient `TopComb.EquivariantThom.bottCoeff ξ`.

* `bottCoeff` is linear over `R(G)`, and it is zero on the classes that are pulled back from a point
  (`bottCoeff_pull_const`).
* `bottCoeff_pull`: for a map `f : S^V → S^W` the coefficient of `f^* ξ` is the product of
  the coefficients of `ξ` and of `f^* b_W`.
* `bottCoeff_resK`: the coefficient is natural in the group.
* `fixedCharacter_origin_sub`: the difference of the characters at the origin and at infinity is the
  product of the coefficient and the Euler class.
-/

@[expose] public section

noncomputable section

open TauCeti Topology Module
open scoped OnePoint

namespace TopComb.EquivariantThom

open BurnsideRing EquivariantStable ExteriorCharacters

universe u u'

section Coefficient

variable {G : Type u} [Group G] [Finite G] {V W : Type}
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] [DistribMulAction G V]
  [SMulCommClass G ℂ V] [IsIsometricSMul G V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] [DistribMulAction G W]
  [SMulCommClass G ℂ W] [IsIsometricSMul G W]

omit [Finite G] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] [SMulCommClass G ℂ V]
  [IsIsometricSMul G V] in
variable (V) in
theorem continuous_constInfty (X : Type*) [TopologicalSpace X] [MulAction G X] :
    Continuous (constInfty (G := G) V X) := continuous_const (y := (∞ : OnePoint V))

theorem exists_bottCoeff (ξ : ContinuousK G (OnePoint V)) : ∃ r : repRing ℂ G,
    ξ - pullContinuousK (constInfty V (OnePoint V)) (continuous_constInfty V _) ξ =
      r • repBottK G V := by
  refine exists_smul_repBottK_eq ?_
  rw [map_sub, sub_eq_zero]
  exact (pull_pull (fun _ ↦ rfl) ξ).symm

/-- **The coefficient of the Bott class** in a class of `K_G(S^V)`. -/
def bottCoeff : ContinuousK G (OnePoint V) →ₗ[repRing ℂ G] repRing ℂ G where
  toFun ξ := (exists_bottCoeff ξ).choose
  map_add' ξ η := smul_repBottK_injective (V := V) (by
    refine (exists_bottCoeff (ξ + η)).choose_spec.symm.trans ?_
    dsimp only
    rw [add_smul, ← (exists_bottCoeff ξ).choose_spec, ← (exists_bottCoeff η).choose_spec, map_add]
    abel)
  map_smul' r ξ := smul_repBottK_injective (V := V) (by
    refine (exists_bottCoeff (r • ξ)).choose_spec.symm.trans ?_
    dsimp only
    rw [RingHom.id_apply, smul_eq_mul, mul_smul, ← (exists_bottCoeff ξ).choose_spec, pull_smul,
      smul_sub])

/-- The defining property of the coefficient. -/
theorem bottCoeff_smul_repBottK (ξ : ContinuousK G (OnePoint V)) :
    bottCoeff ξ • repBottK G V =
      ξ - pullContinuousK (constInfty V (OnePoint V)) (continuous_constInfty V _) ξ :=
  (exists_bottCoeff ξ).choose_spec.symm

theorem bottCoeff_eq {ξ : ContinuousK G (OnePoint V)} {r : repRing ℂ G}
    (h : ξ - pullContinuousK (constInfty V (OnePoint V)) (continuous_constInfty V _) ξ =
      r • repBottK G V) :
    bottCoeff ξ = r :=
  smul_repBottK_injective (V := V) ((bottCoeff_smul_repBottK ξ).trans h)

/-- A class is the sum of a constant class and the multiple of the Bott class. -/
theorem eq_add_bottCoeff_smul (ξ : ContinuousK G (OnePoint V)) :
    ξ = pullContinuousK (constInfty V (OnePoint V)) (continuous_constInfty V _) ξ +
      bottCoeff ξ • repBottK G V := by
  rw [bottCoeff_smul_repBottK]
  abel

@[simp] theorem bottCoeff_repBottK : bottCoeff (repBottK G V) = 1 :=
  bottCoeff_eq (by rw [pull_infty_repBottK, sub_zero, one_smul])

/-- The coefficient of a class that is pulled back along a constant map is zero. -/
theorem bottCoeff_pull_const {X : Type*} [TopologicalSpace X] [MulAction G X]
    (k : OnePoint V →[G] X) (hk : Continuous k) (h : ∀ p, k p = k ∞) (ζ : ContinuousK G X) :
    bottCoeff (pullContinuousK k hk ζ) = 0 :=
  bottCoeff_eq (by
    rw [zero_smul, sub_eq_zero]
    exact (pull_pull (fun p ↦ (h p).symm) ζ).symm)

/-- The coefficient of a constant class is zero. -/
@[simp] theorem bottCoeff_productBundleK (r : repRing ℂ G) :
    bottCoeff (productBundleK G (OnePoint V) r) = 0 :=
  bottCoeff_eq (by rw [pullContinuousK_productBundleK, sub_self, zero_smul])

@[simp] theorem bottCoeff_one : bottCoeff (1 : ContinuousK G (OnePoint V)) = 0 := by
  rw [← map_one (productBundleK G (OnePoint V)), bottCoeff_productBundleK]

/-- **The coefficient of a pullback.** -/
theorem bottCoeff_pull (f : OnePoint V →[G] OnePoint W) (hf : Continuous f)
    (ξ : ContinuousK G (OnePoint W)) : bottCoeff (pullContinuousK f hf ξ) =
      bottCoeff ξ * bottCoeff (pullContinuousK f hf (repBottK G W)) := by
  conv_lhs => rw [eq_add_bottCoeff_smul ξ]
  rw [map_add, map_add, pull_smul, map_smul, smul_eq_mul]
  refine (congrArg (· + _) ?_).trans (zero_add _)
  refine (congrArg _ (pull_pull (k := constInfty W (OnePoint V))
    (hk := continuous_constInfty W _)
    (fun _ ↦ rfl) ξ)).trans ?_
  exact bottCoeff_pull_const _ _ (fun _ ↦ rfl) ξ

/-- The pullback of the Bott class along a pointed map is a multiple of the Bott class. -/
theorem pull_repBottK_eq (f : OnePoint V →[G] OnePoint W) (hf : Continuous f) (h : f ∞ = ∞) :
    pullContinuousK f hf (repBottK G W) =
      bottCoeff (pullContinuousK f hf (repBottK G W)) • repBottK G V := by
  rw [bottCoeff_smul_repBottK]
  refine (sub_eq_self.2 ?_).symm
  refine (pull_pull (k := constInfty W (OnePoint V))
    (hk := continuous_constInfty W _) (fun _ ↦ h) _).trans
    ?_
  exact pull_infty_repBottK _

/-- **The character of the coefficient.** If `g` acts trivially at the origin and at infinity, then
the difference of the characters of a class at these points is the product of the characters of the
coefficient and of the Euler class. -/
theorem fixedCharacter_origin_sub (g : G) (h : g • ((0 : V) : OnePoint V) = ((0 : V) : OnePoint V))
    (h' : g • (∞ : OnePoint V) = ∞) (ξ : ContinuousK G (OnePoint V)) :
    fixedCharacter g ((0 : V) : OnePoint V) h ξ - fixedCharacter g ∞ h' ξ =
      atElement ℂ g (bottCoeff ξ) * atElement ℂ g (lambda (repObj G V)) := by
  have h1 := congrArg (fixedCharacter g ((0 : V) : OnePoint V) h) (bottCoeff_smul_repBottK ξ)
  rw [map_sub, fixedCharacter_smul, fixedCharacter_pull] at h1
  refine h1.symm.trans (congrArg (_ * ·) ?_)
  rw [← fixedCharacter_productBundleK g ((0 : V) : OnePoint V) h (lambda (repObj G V)),
    ← pull_origin_repBottK]
  exact (fixedCharacter_pull g _ h (constZero V (OnePoint V)) _ _).symm

end Coefficient

section Restriction

variable {G : Type u} [Group G] [Finite G] {H : Type u'} [Group H] [Finite H] {φ : H →* G}
  {V V' : Type}
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] [DistribMulAction G V]
  [SMulCommClass G ℂ V] [IsIsometricSMul G V]
  [NormedAddCommGroup V'] [InnerProductSpace ℂ V'] [FiniteDimensional ℂ V'] [DistribMulAction H V']
  [SMulCommClass H ℂ V'] [IsIsometricSMul H V']

/-- **The coefficient is natural in the group.** -/
theorem bottCoeff_resK (i : V' ≃ₗᵢ[ℂ] V) (hi : ∀ (h : H) v, i (h • v) = φ h • i v)
    (ξ : ContinuousK G (OnePoint V)) :
    bottCoeff (resK (isoSphereHom i hi) (continuous_isoSphereMap i) ξ) =
      repRingRes ℂ φ (bottCoeff ξ) := by
  let k : OnePoint V' →ₑ[φ] OnePoint V := ⟨fun _ ↦ ∞, fun _ _ ↦ rfl⟩
  refine bottCoeff_eq ?_
  refine Eq.trans ?_ ((resK_smul (isoSphereHom i hi) (continuous_isoSphereMap i) _ _).trans
    (congrArg (_ • ·) (resK_repBottK i hi)))
  rw [bottCoeff_smul_repBottK, map_sub]
  refine congrArg (_ - ·) ?_
  refine (pullContinuousK_resK (isoSphereHom i hi) (continuous_isoSphereMap i) _
    (continuous_constInfty _ _) k continuous_const (fun _ ↦ rfl) ξ).trans ?_
  exact (resK_pullContinuousK (isoSphereHom i hi) (continuous_isoSphereMap i) _
    (continuous_constInfty _ _) k continuous_const (fun _ ↦ rfl) ξ).symm

end Restriction

end TopComb.EquivariantThom

module

public import TopComb.TransformationGroups.BundleGrothendieckGroup.TrivialAction
public import Mathlib.Analysis.Complex.Circle

/-!
# A trivial `S¹`-space for which `R(S¹) ⊗ K(X) → K_{S¹}(X)` is not surjective

An element of the image of `tensorGroup : R(G) ⊗ K(X) → K_G(X)` involves only finitely many
irreducible representations of `G`. Let `X` be a trivial `S¹`-space and `d : X → ℤ` a continuous
function. The line bundle `X × ℂ` with the action `z (x, v) = (x, z ^ d(x) v)` is an `S¹`-vector
bundle over `X`, `circleLineBundle`. If `d` has infinitely many values then its class is not in the
image of `tensorGroup` (`not_surjective_tensorGroup`). So the compactness of `X`
cannot be omitted in `surjective_tensorGroup`.
-/

@[expose] public section

noncomputable section

open Bundle Set Topology CategoryTheory Function Representation TauCeti Algebra
open scoped TensorProduct

namespace TopComb

universe u v w

open LinearBundle

/-- The one-dimensional representation `z ↦ z ^ n` of the circle group. -/
def circleCharacter (n : ℤ) : Representation ℂ Circle ℂ where
  toFun z := LinearMap.lsmul ℂ ℂ ((z ^ n : Circle) : ℂ)
  map_one' := by ext; simp
  map_mul' z z' := by ext; simp [mul_zpow]

/-- The representation `z ↦ z ^ n` is multiplication by `z ^ n`. -/
theorem circleCharacter_apply (n : ℤ) (z : Circle) (v : ℂ) :
    circleCharacter n z v = ((z ^ n : Circle) : ℂ) * v :=
  rfl

/-- The representation `z ↦ z ^ n` is irreducible. -/
theorem isIrreducible_circleCharacter (n : ℤ) : (circleCharacter n).IsIrreducible where
  exists_pair_ne := ⟨⊥, ⊤, fun h => one_ne_zero (α := ℂ) (by
    have h1 : (1 : ℂ) ∈ (⊤ : Subrepresentation (circleCharacter n)) := trivial
    rw [← h] at h1
    exact h1)⟩
  eq_bot_or_eq_top S := (eq_bot_or_eq_top S.toSubmodule).imp
    (fun h => Subrepresentation.toSubmodule_injective h)
    fun h => Subrepresentation.toSubmodule_injective h

/-- The representation `z ↦ z ^ n` is continuous. -/
theorem continuous_circleCharacter (n : ℤ) (ℓ : Module.Dual ℂ ℂ) (v : ℂ) :
    Continuous fun z => ℓ (circleCharacter n z v) :=
  ℓ.continuous_of_finiteDimensional.comp
    ((continuous_zpow n).smul continuous_const)

/-- Different powers of the identity of the circle group are different functions. -/
theorem circle_zpow_injective : Injective fun (n : ℤ) (z : Circle) => z ^ n := by
  intro m n h
  by_contra hmn
  have hk : ((m - n : ℤ) : ℝ) ≠ 0 := Int.cast_ne_zero.2 (sub_ne_zero.2 hmn)
  have h1 : Circle.exp (Real.pi / (m - n : ℤ)) ^ (m - n) = 1 := by
    rw [zpow_sub, show _ ^ m = _ ^ n from congrFun h _, mul_inv_cancel]
  have h3 : Circle.exp ((m - n) • (Real.pi / (m - n : ℤ))) = 1 :=
    (congrArg Additive.toMul (map_zsmul Circle.expHom (m - n) _)).trans h1
  rw [zsmul_eq_mul, mul_div_cancel₀ _ hk] at h3
  have h2 := congrArg (fun z : Circle => (z : ℂ)) h3
  simp only [Circle.coe_exp, Complex.exp_pi_mul_I, Circle.coe_one] at h2
  norm_num at h2

/-- The rank of a vector bundle at a point `x`, as a homomorphism on isomorphism classes. -/
def TopVectorBundle.rankAt {𝕜 : Type w} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] {X : Type u}
    [TopologicalSpace X] (x : X) : IsoClasses.{u, v, w} 𝕜 X →+ ℕ where
  toFun := Quotient.lift (fun F => Module.finrank 𝕜 (F.Fiber x)) fun _ _ ⟨i⟩ =>
    (LinearEquiv.ofBijective (Hom.app i.hom x) (bijective_app_of_isIso i.hom x)).finrank_eq
  map_zero' := Module.finrank_zero_of_subsingleton (M := PUnit)
  map_add' := by
    rintro ⟨F⟩ ⟨F'⟩
    exact Module.finrank_prod (M := F.Fiber x) (M' := F'.Fiber x)

/-- The rank of the class of a bundle. -/
theorem TopVectorBundle.rankAt_cls {𝕜 : Type w} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    {X : Type u} [TopologicalSpace X] (x : X) (F : TopVectorBundle.{u, v, w} 𝕜 X) :
    rankAt x F.cls = Module.finrank 𝕜 (F.Fiber x) :=
  rfl

namespace EquivariantVectorBundle

variable {X : Type u} [TopologicalSpace X]

/-- The action `z (x, v) = (x, z ^ d(x) v)` of the circle group on `X × ℂ`. -/
@[instance_reducible]
def circleLineAction (d : C(X, ℤ)) :
    MulAction Circle (TotalSpace Unit (TopVectorBundle.product ℂ X ℂ).Fiber) :=
  letI : SMul Circle (TotalSpace Unit (TopVectorBundle.product ℂ X ℂ).Fiber) :=
    ⟨fun z e => ⟨e.proj, circleCharacter (d e.proj) z e.2⟩⟩
  { one_smul e := congrArg (TotalSpace.mk e.proj)
      (DFunLike.congr_fun (map_one (circleCharacter (d e.proj))) e.2)
    mul_smul z z' e := congrArg (TotalSpace.mk e.proj)
      (DFunLike.congr_fun (map_mul (circleCharacter (d e.proj)) z z') e.2) }

/-- The line bundle `X × ℂ` over a trivial `S¹`-space `X` with the action
`z (x, v) = (x, z ^ d(x) v)`. -/
def circleLineBundle [MulAction Circle X] (hX : ∀ (z : Circle) (x : X), z • x = x)
    (d : C(X, ℤ)) : EquivariantVectorBundle.{u, 0, 0, 0} ℂ Circle X :=
  { TopVectorBundle.product ℂ X ℂ with
    mulAction := circleLineAction d
    continuousSMul := letI := circleLineAction d; ⟨by
      have h1 : Continuous fun p : Circle × ℤ => p.1 ^ p.2 :=
        continuous_prod_of_discrete_right.2 fun n => continuous_zpow n
      have h2 := (TopVectorBundle.productHomeomorph ℂ X ℂ).continuous
      exact (TopVectorBundle.productHomeomorph ℂ X ℂ).symm.continuous.comp
        ((continuous_fst.comp (h2.comp continuous_snd)).prodMk
          ((h1.comp (continuous_fst.prodMk (d.continuous.comp
            (continuous_fst.comp (h2.comp continuous_snd))))).smul
              (continuous_snd.comp (h2.comp continuous_snd))))⟩
    linearAt_smul z x := by
      rw [hX z x]
      exact ⟨circleCharacter (d x) z, fun _ => rfl⟩ }

variable [MulAction Circle X] (hX : ∀ (z : Circle) (x : X), z • x = x) (d : C(X, ℤ))

/-- The representation of `S¹` on the fibre over `x` is `z ↦ z ^ d(x)`. -/
theorem trivialRep_circleLineBundle (x : X) :
    (circleLineBundle hX d).trivialRep hX x = circleCharacter (d x) :=
  MonoidHom.ext fun z => LinearMap.ext fun v =>
    TotalSpace.mk_injective (F := Unit) (E := (circleLineBundle hX d).Fiber) x
      ((circleLineBundle hX d).mk_trivialRep hX x z v)

/-- **Compactness cannot be omitted.** Let `X` be a trivial `S¹`-space with a continuous function
`d : X → ℤ` which has infinitely many values. Then `R(S¹) ⊗ K(X) → K_{S¹}(X)` is not surjective: the
class of `circleLineBundle` is not in the image. -/
theorem not_surjective_tensorGroup [ContinuousSMul Circle X]
    (hd : (range d).Infinite) : ¬ Surjective (tensorGroup.{u, 0, 0, 0} (𝕜 := ℂ) hX) := by
  let _ : MeasurableSpace Circle := borel Circle
  have _ : BorelSpace Circle := ⟨rfl⟩
  have hm := isIrrepSkeleton_model (𝕜 := ℂ) (G := Circle)
  intro h
  let E := circleLineBundle hX d
  obtain ⟨t, ht⟩ := h (GrothendieckAddGroup.of E.cls)
  obtain ⟨f, rfl⟩ := surjective_irrepSum hm t
  -- The irreducible representations which occur in the fibres of `E` lie in the support of `f`.
  choose j e he using fun n : ℤ => exists_equiv_irrepModel hm (circleCharacter n)
    (isIrreducible_circleCharacter n) (continuous_circleCharacter n)
  have hj (n : ℤ) (hn : n ∈ range d) : j n ∈ f.support := by
    obtain ⟨x, rfl⟩ := hn
    refine Finsupp.mem_support_iff.2 fun h0 => ?_
    have h1 := mapGroup_homIrrepClasses_tensorGroup hX hm (j (d x)) f
    rw [ht, h0, mapGroup_of] at h1
    have h2 := congrArg (mapGroup (TopVectorBundle.rankAt x)) h1
    rw [mapGroup_of, map_zero, ← map_zero GrothendieckAddGroup.of] at h2
    have h3 : Module.finrank ℂ (IntertwiningMap (j (d x)).model.rep.toRepresentation
        (E.trivialRep hX x)) = 0 := GrothendieckAddGroup.of_injective h2
    have h4 := finiteDimensional_intertwiningMap (j (d x)).model.rep.toRepresentation
      (E.trivialRep hX x)
    have h5 := Module.finrank_zero_iff.1 h3
    let φ : IntertwiningMap (j (d x)).model.rep.toRepresentation (E.trivialRep hX x) :=
      (e (d x)).toLinearMap.intertwiningMap_of_isIntertwiningMap _ _ fun z v =>
        (he (d x) z v).trans (DFunLike.congr_fun (DFunLike.congr_fun
          (trivialRep_circleLineBundle hX d x) z) _).symm
    have h6 : (1 : ℂ) = 0 := ((e (d x)).apply_symm_apply 1).symm.trans
      (DFunLike.congr_fun (Subsingleton.elim φ 0) ((e (d x)).symm 1))
    exact one_ne_zero h6
  have hinj : Injective j := fun m n hmn => by
    refine circle_zpow_injective (funext fun z => ?_)
    have hne (n : ℤ) (z : Circle) (v : EuclideanSpace ℂ (Fin (j n).model.dim)) :
        (j n).model.rep z v = ((z ^ n : Circle) : ℂ) • v :=
      (e n).injective ((he n z v).trans ((e n).map_smul _ v).symm)
    have h1 (v : EuclideanSpace ℂ (Fin (j n).model.dim)) :
        ((z ^ m : Circle) : ℂ) • v = ((z ^ n : Circle) : ℂ) • v :=
      (hmn ▸ hne m z : ∀ v : EuclideanSpace ℂ (Fin (j n).model.dim), _) v |>.symm.trans (hne n z v)
    have h2 := congrArg (e n) (h1 ((e n).symm 1))
    rw [map_smul, map_smul, LinearEquiv.apply_symm_apply, smul_eq_mul, smul_eq_mul, mul_one,
      mul_one] at h2
    exact Subtype.ext h2
  exact hd (((f.support.finite_toSet.preimage hinj.injOn)).subset hj)

end EquivariantVectorBundle

end TopComb

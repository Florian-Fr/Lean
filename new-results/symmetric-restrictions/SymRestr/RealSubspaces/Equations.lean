module

public import SymRestr.RealSubspaces.FrameSign
public import SymRestr.RealSubspaces.Finite
public import SymRestr.Lib.SignedCount.Defs

/-!
# The equations of the zero subspaces in complex coordinates

A real linear map `X : ℂˢ → ℝⁿ` is described by the vectors `z_j = (X e_j - i X (i e_j)) / √2` of
`ℂⁿ`. The equations `fᵢ ∘ X = 0` for real forms `fᵢ` of odd degrees `dᵢ` are the equations
`c_{αβ} = 0` for the coefficients of `z^α z̄^β` in `fᵢ ∘ X`, where `(α, β)` are the pairs of
positive weight. They are equations for `(z_1, …, z_s) ∈ (ℂⁿ)ˢ`, equivariant under the torus.

* `SymRestr.frameEquiv`: the real linear isomorphism `(z_j) ↦ X`;
* `SymRestr.formEquation f z`: the coefficients `c_{αβ}` of `fᵢ ∘ X`;
* `SymRestr.complexify Y`: the complex linear extension of a real linear map `Y`;
* `SymRestr.referenceSign Φ`: the sign that compares the isomorphism `Φ` with the complex
  coordinates;
* `SymRestr.zeroSign_system`: Let `X` be an isometry with the image `V`, let `fᵢ ∘ X = 0`, and let
  `z` be the corresponding point. If further equations `G = 0` are added, the sign of the zero `z`
  of the system is the product of `referenceSign Φ`, the local sign `frameSign Φ f X Y` of `V`, and
  the sign of the derivative of `G` and the functionals `⟨z_j, ·⟩` in the directions of `(V ⊗ ℂ)ˢ`.
-/

@[expose] public section

noncomputable section

open Set Topology Module ComplexConjugate
open scoped InnerProductSpace

namespace SymRestr

local notation "𝔼" n => EuclideanSpace ℂ (Fin n)
local notation "ℝ^" n => EuclideanSpace ℝ (Fin n)

variable {s n t m : ℕ} {d : Fin m → ℕ}

/-! ### Real linear maps in complex coordinates -/

/-- The real linear map `X : ℂˢ → ℝⁿ`, `X u = √2 Re (∑ u_j z_j)`, for `z ∈ (ℂⁿ)ˢ`. -/
def frameMap (z : Fin s → 𝔼 n) : CSpace s →L[ℝ] ℝ^n := LinearMap.toContinuousLinearMap
  { toFun := fun u => WithLp.toLp 2 fun k => √2 * (∑ j, u j * z j k).re
    map_add' := fun u v => by
      ext k
      simp [add_mul, Finset.sum_add_distrib, mul_add]
    map_smul' := fun a u => by
      ext k
      simp [mul_assoc, ← Finset.mul_sum, mul_left_comm] }

theorem frameMap_apply (z : Fin s → 𝔼 n) (u : CSpace s) (k : Fin n) :
    frameMap z u k = √2 * (∑ j, u j * z j k).re := rfl

theorem frameMap_coordVec (z : Fin s → 𝔼 n) (j : Fin s) (c : ℂ) (k : Fin n) :
    frameMap z (coordVec j c) k = √2 * (c * z j k).re := by
  rw [frameMap_apply, Finset.sum_eq_single j]
  · simp
  · intro i _ hi
    simp [hi]
  · simp

/-- The real linear isomorphism between `(ℂⁿ)ˢ` and the real linear maps `ℂˢ → ℝⁿ`. -/
def frameEquiv (s n : ℕ) : (Fin s → 𝔼 n) ≃ₗ[ℝ] (CSpace s →L[ℝ] ℝ^n) where
  toFun := frameMap
  map_add' z w := by
    ext u k
    change _ = frameMap z u k + frameMap w u k
    simp only [frameMap_apply, Pi.add_apply, PiLp.add_apply, mul_add, Finset.sum_add_distrib,
      Complex.add_re]
  map_smul' c z := by
    ext u k
    change _ = c * frameMap z u k
    rw [frameMap_apply, frameMap_apply, mul_left_comm]
    refine congrArg (√2 * ·) ?_
    rw [← Complex.re_ofReal_mul, Finset.mul_sum]
    refine congrArg Complex.re (Finset.sum_congr rfl fun j _ => ?_)
    simp only [Pi.smul_apply, PiLp.smul_apply, Complex.real_smul]
    ring
  invFun X j := WithLp.toLp 2 fun k =>
    ((X (coordVec j 1) k : ℂ) - Complex.I * X (coordVec j Complex.I) k) / (√2 : ℝ)
  left_inv z := by
    funext j
    ext k
    have h2 : (√2 : ℂ) ≠ 0 := by exact_mod_cast (by positivity : √2 ≠ 0)
    change ((frameMap z (coordVec j 1) k : ℂ) - Complex.I * frameMap z (coordVec j Complex.I) k) /
      (√2 : ℝ) = z j k
    rw [frameMap_coordVec, frameMap_coordVec, div_eq_iff (by exact_mod_cast h2)]
    apply Complex.ext <;> simp <;> ring
  right_inv X := by
    ext u k
    have h2 : √2 ≠ 0 := by positivity
    rw [frameMap_apply]
    conv_rhs => rw [← sum_coordVec u, map_sum]
    rw [Complex.re_sum, Finset.mul_sum, WithLp.ofLp_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h3 : X (coordVec j (u j)) = (u j).re • X (coordVec j 1) +
        (u j).im • X (coordVec j Complex.I) := by
      rw [← map_smul, ← map_smul, ← map_add]
      congr 1
      ext i
      by_cases h : i = j
      · subst h
        simp
      · simp [h]
    rw [h3, mul_div_assoc', Complex.div_ofReal_re, mul_div_cancel₀ _ h2]
    simp

@[simp] theorem frameEquiv_apply (z : Fin s → 𝔼 n) : frameEquiv s n z = frameMap z := rfl

theorem frameEquiv_symm_isometry (X : CSpace s →ₗᵢ[ℝ] ℝ^n) :
    (frameEquiv s n).symm X.toContinuousLinearMap = frameVec X := rfl

theorem frameMap_frameVec (X : CSpace s →ₗᵢ[ℝ] ℝ^n) :
    frameMap (frameVec X) = X.toContinuousLinearMap :=
  (frameEquiv s n).apply_symm_apply X.toContinuousLinearMap

theorem frameMap_smul (c : Fin s → Circle) (z : Fin s → 𝔼 n) : frameMap (c • z) =
    frameMap z ∘L (torusRotation s c).toLinearIsometry.toContinuousLinearMap := by
  ext u k
  change _ = frameMap z (torusRotation s c u) k
  rw [frameMap_apply, frameMap_apply]
  congr 3
  funext j
  rw [torusRotation_apply]
  change u j * ((c j : ℂ) * z j k) = _
  ring

theorem frameVec_comp_rotation (X : CSpace s →ₗᵢ[ℝ] ℝ^n) (c : Fin s → Circle) :
    frameVec (X.comp (torusRotation s c).toLinearIsometry) = c • frameVec X := by
  refine (frameEquiv s n).injective ?_
  rw [frameEquiv_apply, frameEquiv_apply, frameMap_smul, frameMap_frameVec, frameMap_frameVec]
  rfl

theorem frameVec_injective : Function.Injective (frameVec (s := s) (n := n)) := fun X X' h =>
  LinearIsometry.toContinuousLinearMap_injective (by
    rw [← frameMap_frameVec, h, frameMap_frameVec])

theorem frameVec_mem_unitSpheres (X : CSpace s →ₗᵢ[ℝ] ℝ^n) : frameVec X ∈ unitSpheres (Fin s) n :=
  norm_frameVec X

/-! ### The equations for the forms -/

/-- The coefficients `c_{αβ}` of `fᵢ ∘ X` for the pairs `(α, β)` of positive weight, where `X` is
the real linear map given by `z`. -/
def formEquation (f : ∀ i, Form (ℝ^n) (d i)) (z : Fin s → 𝔼 n) :
    (Σ i, WeightIndex s (d i)) → ℂ :=
  fun l => coeffForm l.2.1 ((f l.1).comp (frameMap z))

theorem formEquation_eq (hd : ∀ i, Odd (d i)) (f : ∀ i, Form (ℝ^n) (d i)) (z : Fin s → 𝔼 n) :
    formEquation f z = weightEquiv s hd fun i => (f i).comp (frameMap z) := rfl

theorem formEquation_smul (f : ∀ i, Form (ℝ^n) (d i)) (c : Fin s → Circle) (z : Fin s → 𝔼 n)
    (l : Σ i, WeightIndex s (d i)) :
    formEquation f (c • z) l = (∏ j, (c j : ℂ) ^ weight l.2.1 j) * formEquation f z l := by
  rw [formEquation, frameMap_smul, ← Form.comp_comp, coeffForm_comp_rotation]
  rfl

theorem formEquation_eq_zero_iff (hd : ∀ i, Odd (d i)) {f : ∀ i, Form (ℝ^n) (d i)}
    {z : Fin s → 𝔼 n} : formEquation f z = 0 ↔ ∀ i, (f i).comp (frameMap z) = 0 := by
  rw [formEquation_eq hd, LinearEquiv.map_eq_zero_iff, funext_iff]
  rfl

theorem hasFDerivAt_formEquation (hd : ∀ i, Odd (d i)) (f : ∀ i, Form (ℝ^n) (d i))
    (z : Fin s → 𝔼 n) : HasFDerivAt (formEquation f) (LinearMap.toContinuousLinearMap
      ((weightEquiv s hd).toLinearMap ∘ₗ polarTuple f (frameMap z) ∘ₗ
        (frameEquiv s n).toLinearMap)) z := by
  have h1 : HasFDerivAt (frameMap : (Fin s → 𝔼 n) → _)
      (LinearMap.toContinuousLinearMap (frameEquiv s n).toLinearMap) z :=
    (LinearMap.toContinuousLinearMap (frameEquiv s n).toLinearMap).hasFDerivAt
  have h2 := (hasFDerivAt_comp_forms (weightEquiv s hd).toLinearMap f (frameMap z)).comp z h1
  exact (h2.congr_of_eventuallyEq (.of_forall fun z => rfl)).congr_fderiv
    (ContinuousLinearMap.ext fun v => rfl)

/-! ### Complexification -/

/-- The complex linear extension `ℂᵗ → ℂⁿ` of a real linear map `ℝᵗ → ℝⁿ`. -/
def complexify (Y : (ℝ^t) →L[ℝ] ℝ^n) : (𝔼 t) →ₗ[ℂ] 𝔼 n where
  toFun w := WithLp.toLp 2 fun k => ∑ l, w l * (Y (EuclideanSpace.single l 1) k : ℂ)
  map_add' v w := by
    ext k
    simp [add_mul, Finset.sum_add_distrib]
  map_smul' c w := by
    ext k
    simp [mul_assoc, Finset.mul_sum]

theorem complexify_apply (Y : (ℝ^t) →L[ℝ] ℝ^n) (w : 𝔼 t) (k : Fin n) :
    complexify Y w k = ∑ l, w l * (Y (EuclideanSpace.single l 1) k : ℂ) := rfl

theorem apply_eq_sum_single (Y : (ℝ^t) →L[ℝ] ℝ^n) (x : ℝ^t) (k : Fin n) :
    Y x k = ∑ l, x l * Y (EuclideanSpace.single l 1) k := by
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin t) ℝ).sum_repr x, map_sum]
  simp [Finset.sum_apply]

/-- The complexification of `Y` on all `z_j` is the composition with `Y`. -/
theorem frameMap_complexify (Y : (ℝ^t) →L[ℝ] ℝ^n) (h : Fin s → 𝔼 t) :
    frameMap (fun j => complexify Y (h j)) = Y ∘L frameMap h := by
  ext u k
  change _ = Y (frameMap h u) k
  rw [apply_eq_sum_single]
  simp only [frameMap_apply, complexify_apply, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm, Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← Complex.re_mul_ofReal, Finset.sum_mul]
  simp only [mul_assoc]

/-- The complexification of a linear map on all components. -/
def complexifyPi (s : ℕ) (Y : (ℝ^t) →L[ℝ] ℝ^n) : (Fin s → 𝔼 t) →ₗ[ℂ] (Fin s → 𝔼 n) :=
  LinearMap.pi fun j => complexify Y ∘ₗ LinearMap.proj j

@[simp] theorem complexifyPi_apply (Y : (ℝ^t) →L[ℝ] ℝ^n) (h : Fin s → 𝔼 t) (j : Fin s) :
    complexifyPi s Y h j = complexify Y (h j) := rfl

theorem frameMap_complexifyPi (Y : (ℝ^t) →L[ℝ] ℝ^n) (h : Fin s → 𝔼 t) :
    frameMap (complexifyPi s Y h) = Y ∘L frameMap h := frameMap_complexify Y h

/-- The decomposition `ℂⁿ = (V^⊥ ⊗ ℂ) ⊕ (V ⊗ ℂ)`, on all components. -/
theorem bijective_complexifyPi {p : ℕ} (hn : n = t + p) {Z : (ℝ^p) →ₗᵢ[ℝ] ℝ^n}
    {Y : (ℝ^t) →ₗᵢ[ℝ] ℝ^n} (h : IsAdaptedFrame (LinearMap.range Z.toLinearMap) Z Y) :
    Function.Bijective ((complexifyPi s Y.toContinuousLinearMap).coprod
      (complexifyPi s Z.toContinuousLinearMap)) := by
  have hi : Function.Injective ((complexifyPi s Y.toContinuousLinearMap).coprod
      (complexifyPi s Z.toContinuousLinearMap)) := by
    refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
    have h1 := congrArg (frameEquiv s n) hx
    rw [LinearMap.coprod_apply, map_add, map_zero, frameEquiv_apply, frameEquiv_apply,
      frameMap_complexifyPi, frameMap_complexifyPi] at h1
    have h2 (u : CSpace s) : Y (frameMap x.1 u) = 0 ∧ Z (frameMap x.2 u) = 0 := by
      have h3 : Y (frameMap x.1 u) + Z (frameMap x.2 u) = 0 := DFunLike.congr_fun h1 u
      have h4 : Y (frameMap x.1 u) ∈ (LinearMap.range Z.toLinearMap)ᗮ := h.2 ▸ ⟨_, rfl⟩
      have h5 : Y (frameMap x.1 u) ∈ LinearMap.range Z.toLinearMap := by
        rw [eq_neg_of_add_eq_zero_left h3]
        exact neg_mem ⟨_, rfl⟩
      have h6 := (Submodule.disjoint_def.1 (Submodule.orthogonal_disjoint _)) _ h5 h4
      exact ⟨h6, by rwa [h6, zero_add] at h3⟩
    refine Prod.ext ((frameEquiv s t).injective ?_) ((frameEquiv s p).injective ?_)
    · rw [Prod.fst_zero, map_zero]
      exact ContinuousLinearMap.ext fun u => Y.injective ((h2 u).1.trans (map_zero Y).symm)
    · rw [Prod.snd_zero, map_zero]
      exact ContinuousLinearMap.ext fun u => Z.injective ((h2 u).2.trans (map_zero Z).symm)
  refine ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).1 hi⟩
  simp [finrank_pi_fintype, hn, mul_add]

/-! ### The sign of a zero -/

/-- The sign that compares a fixed isomorphism `Φ` with the complex coordinates `(z_j)` on
`Hom(ℂˢ, ℝᵗ)` and `(c_{αβ})` on the tuples of forms. -/
def referenceSign (hd : ∀ i, Odd (d i))
    (Φ : (∀ i, Form (CSpace s) (d i)) ≃ₗ[ℝ] (CSpace s →L[ℝ] ℝ^t)) : ℤ :=
  orientSign ((weightEquiv s hd).toLinearMap ∘ₗ Φ.symm.toLinearMap ∘ₗ (frameEquiv s t).toLinearMap)

theorem referenceSign_eq_one_or_neg_one (hd : ∀ i, Odd (d i))
    (ht : Fintype.card (Σ i, WeightIndex s (d i)) = s * t)
    (Φ : (∀ i, Form (CSpace s) (d i)) ≃ₗ[ℝ] (CSpace s →L[ℝ] ℝ^t)) :
    referenceSign hd Φ = 1 ∨ referenceSign hd Φ = -1 :=
  orientSign_eq_one_or_neg_one (by simp [finrank_pi_fintype, ht])
    ((weightEquiv s hd).bijective.comp (Φ.symm.bijective.comp (frameEquiv s t).bijective))

/-- The sign of the derivative in the directions normal to `V`, in complex coordinates. -/
theorem orientSign_normal (hd : ∀ i, Odd (d i))
    (Φ : (∀ i, Form (CSpace s) (d i)) ≃ₗ[ℝ] (CSpace s →L[ℝ] ℝ^t)) (f : ∀ i, Form (ℝ^n) (d i))
    (X : CSpace s →L[ℝ] ℝ^n) (Y : (ℝ^t) →L[ℝ] ℝ^n) :
    orientSign ((weightEquiv s hd).toLinearMap ∘ₗ normalDeriv f X Y ∘ₗ
      (frameEquiv s t).toLinearMap) = referenceSign hd Φ * frameSign Φ f X Y := by
  let R := frameEquiv s t
  have h : (weightEquiv s hd).toLinearMap ∘ₗ normalDeriv f X Y ∘ₗ R.toLinearMap =
      ((weightEquiv s hd).toLinearMap ∘ₗ Φ.symm.toLinearMap ∘ₗ R.toLinearMap) ∘ₗ
        (R.symm.toLinearMap ∘ₗ (Φ.toLinearMap ∘ₗ normalDeriv f X Y) ∘ₗ
          R.symm.symm.toLinearMap) := by
    refine LinearMap.ext fun x => ?_
    simp
  rw [h, orientSign_comp rfl, orientSign_end, LinearMap.det_conj]
  rfl

variable {κ : Type*} [Fintype κ]

/-- The equations `fᵢ ∘ X = 0`, together with further equations `G = 0`. -/
def system (f : ∀ i, Form (ℝ^n) (d i)) (G : (Fin s → 𝔼 n) → κ → ℂ) (z : Fin s → 𝔼 n) :
    (Σ i, WeightIndex s (d i)) ⊕ κ → ℂ :=
  Sum.elim (formEquation f z) (G z)

/-- The map `u ↦ (A u, (⟨z_j, u_j⟩)_j)` in the directions of `(V ⊗ ℂ)ˢ`, where `V` is the image of
the isometry `Z`. -/
def tangentMap {p : ℕ} (A : (Fin s → 𝔼 n) →ₗ[ℝ] κ → ℂ) (z : Fin s → 𝔼 n) (Z : (ℝ^p) →ₗᵢ[ℝ] ℝ^n) :
    (Fin s → 𝔼 p) →ₗ[ℝ] (κ → ℂ) × (Fin s → ℂ) :=
  A.prod ((radialMap z).restrictScalars ℝ) ∘ₗ
    (complexifyPi s Z.toContinuousLinearMap).restrictScalars ℝ

/-- **The sign of a zero of the system.** -/
theorem zeroSign_system (hd : ∀ i, Odd (d i)) (hn : n = t + 2 * s)
    (ht : Fintype.card (Σ i, WeightIndex s (d i)) = s * t)
    (hκ : Fintype.card κ + s = s * (2 * s))
    (Φ : (∀ i, Form (CSpace s) (d i)) ≃ₗ[ℝ] (CSpace s →L[ℝ] ℝ^t)) {f : ∀ i, Form (ℝ^n) (d i)}
    {G : (Fin s → 𝔼 n) → κ → ℂ} {X : CSpace s →ₗᵢ[ℝ] ℝ^n}
    (hX : ∀ i, (f i).comp X.toContinuousLinearMap = 0)
    {A : (Fin s → 𝔼 n) →L[ℝ] κ → ℂ} (hG : HasFDerivAt G A (frameVec X))
    {Z : (ℝ^(2 * s)) →ₗᵢ[ℝ] ℝ^n} {Y : (ℝ^t) →ₗᵢ[ℝ] ℝ^n}
    (hZ : IsAdaptedFrame (LinearMap.range X.toLinearMap) Z Y) :
    zeroSign (system f G) (frameVec X) = referenceSign hd Φ *
      frameSign Φ f X.toContinuousLinearMap Y.toContinuousLinearMap *
        orientSign (tangentMap A.toLinearMap (frameVec X) Z) := by
  let z := frameVec X
  let A₁ : (Fin s → 𝔼 n) →ₗ[ℝ] ((Σ i, WeightIndex s (d i)) → ℂ) :=
    (weightEquiv s hd).toLinearMap ∘ₗ polarTuple f (frameMap z) ∘ₗ (frameEquiv s n).toLinearMap
  have h1 : HasFDerivAt (system f G) (LinearMap.toContinuousLinearMap
      ((LinearEquiv.sumArrowLequivProdArrow (Σ i, WeightIndex s (d i)) κ ℝ ℂ).symm.toLinearMap ∘ₗ
        A₁.prod A.toLinearMap)) z := by
    refine hasFDerivAt_pi'.2 fun l => ?_
    rcases l with l | l
    · exact (hasFDerivAt_pi'.1 (hasFDerivAt_formEquation hd f z) l)
    · exact (hasFDerivAt_pi'.1 hG l)
  let P : (((Σ i, WeightIndex s (d i)) ⊕ κ → ℂ) × (Fin s → ℂ)) ≃ₗ[ℂ]
      ((Σ i, WeightIndex s (d i)) → ℂ) × ((κ → ℂ) × (Fin s → ℂ)) :=
    ((LinearEquiv.sumArrowLequivProdArrow (Σ i, WeightIndex s (d i)) κ ℂ ℂ).prodCongr
      (LinearEquiv.refl ℂ (Fin s → ℂ))).trans (LinearEquiv.prodAssoc ℂ _ _ _)
  have hZ' : IsAdaptedFrame (LinearMap.range Z.toLinearMap) Z Y := ⟨rfl, hZ.1.symm ▸ hZ.2⟩
  let T : ((Fin s → 𝔼 t) × (Fin s → 𝔼 (2 * s))) ≃ₗ[ℂ] (Fin s → 𝔼 n) :=
    .ofBijective _ (bijective_complexifyPi hn hZ')
  have hT (h : Fin s → 𝔼 t) (u : Fin s → 𝔼 (2 * s)) : T (h, u) =
      complexifyPi s Y.toContinuousLinearMap h + complexifyPi s Z.toContinuousLinearMap u := rfl
  have hA₁ (u : Fin s → 𝔼 (2 * s)) : A₁ (complexifyPi s Z.toContinuousLinearMap u) = 0 := by
    change weightEquiv s hd (polarTuple f (frameMap z) (frameMap _)) = 0
    rw [frameMap_complexifyPi, LinearEquiv.map_eq_zero_iff, frameMap_frameVec]
    obtain ⟨c, hc⟩ := exists_isometryEquiv_of_range_eq hZ.1
    refine funext fun i => ?_
    have h2 : Z.toContinuousLinearMap ∘L frameMap u = X.toContinuousLinearMap ∘L
        (c.toLinearIsometry.toContinuousLinearMap ∘L frameMap u) := by rw [hc]; rfl
    rw [h2]
    exact Form.polar_comp_self (hX i) _
  have hA₁' (h : Fin s → 𝔼 t) : A₁ (complexifyPi s Y.toContinuousLinearMap h) =
      weightEquiv s hd (normalDeriv f X.toContinuousLinearMap Y.toContinuousLinearMap
        (frameMap h)) := by
    change weightEquiv s hd (polarTuple f (frameMap z) (frameMap _)) = _
    rw [frameMap_complexifyPi, frameMap_frameVec]
    rfl
  let C : (Fin s → 𝔼 t) →ₗ[ℝ] (κ → ℂ) × (Fin s → ℂ) := A.toLinearMap.prod
    ((radialMap z).restrictScalars ℝ) ∘ₗ
      (complexifyPi s Y.toContinuousLinearMap).restrictScalars ℝ
  have h2 : P.toLinearMap.restrictScalars ℝ ∘ₗ zeroMap (system f G) z ∘ₗ
      T.toLinearMap.restrictScalars ℝ = P.toLinearMap.restrictScalars ℝ ∘ₗ
        ((((LinearEquiv.sumArrowLequivProdArrow
          (Σ i, WeightIndex s (d i)) κ ℝ ℂ).symm.toLinearMap ∘ₗ
        A₁.prod A.toLinearMap)).prod ((radialMap z).restrictScalars ℝ)) ∘ₗ
          T.toLinearMap.restrictScalars ℝ := by
    rw [zeroMap_eq h1]
    rfl
  rw [zeroSign, ← orientSign_comp_right _ T, ← orientSign_comp_left P, h2,
    orientSign_of_triangular' (by simp [finrank_pi_fintype, ht])
      (by simp [finrank_pi_fintype, hκ]) ((weightEquiv s hd).toLinearMap ∘ₗ
        normalDeriv f X.toContinuousLinearMap Y.toContinuousLinearMap ∘ₗ
          (frameEquiv s t).toLinearMap) C (tangentMap A.toLinearMap z Z) ?_,
    orientSign_normal hd Φ]
  intro h u
  refine Prod.ext ?_ ?_
  · change A₁ (T (h, u)) = _
    rw [hT, map_add, hA₁, add_zero, hA₁']
    rfl
  · change (A (T (h, u)), radialMap z (T (h, u))) = _
    rw [hT, map_add, map_add]
    rfl

end SymRestr

module

public import Mathlib.Analysis.Complex.OperatorNorm
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.RingTheory.Norm.Transitivity
public import Mathlib.RingTheory.Complex

/-!
# Orientation signs of real linear maps between complex vector spaces

A complex vector space of finite dimension has a canonical orientation as a real vector space,
because complex linear automorphisms have positive real determinant. A real linear map `T : V → W`
between complex vector spaces of the same finite dimension therefore has a well-defined sign
`SymRestr.orientSign T ∈ {-1, 0, 1}`: the sign of the real determinant of `Φ ∘ T` for any complex
linear isomorphism `Φ : W → V`. It is `0` if and only if `T` is not bijective.

* `SymRestr.orientSign_eq`: independence of `Φ`;
* `SymRestr.orientSign_ne_zero_iff`, `SymRestr.orientSign_eq_one_or_neg_one`;
* `SymRestr.orientSign_end`: for `V = W` it is the sign of the real determinant;
* `SymRestr.orientSign_comp`: the sign is multiplicative;
* `SymRestr.orientSign_restrictScalars`, `SymRestr.orientSign_of_complex`: complex linear
  isomorphisms have sign `1`;
* `SymRestr.orientSign_of_conj`: conjugate linear isomorphisms have sign `(-1)^dim`;
* `SymRestr.orientSign_prodMap`, `SymRestr.orientSign_pi`: products;
* `SymRestr.orientSign_of_triangular`, `SymRestr.orientSign_of_triangular'`: block triangular maps;
* `SymRestr.orientSign_prod_add_comp`, `SymRestr.orientSign_prod_of_ker`: changes of the second
  component of a map `V → W₁ × W₂`;
* `SymRestr.orientSign_complex`: the map `z ↦ a z + b z̄` of `ℂ` has the sign of `|a|² - |b|²`.
-/

@[expose] public section

noncomputable section

open Module LinearMap
open scoped ComplexConjugate

namespace SymRestr

variable {V W X V₁ V₂ W₁ W₂ : Type*}
  [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
  [AddCommGroup W] [Module ℂ W] [Module ℝ W] [IsScalarTower ℝ ℂ W]
  [AddCommGroup X] [Module ℂ X] [Module ℝ X] [IsScalarTower ℝ ℂ X]
  [AddCommGroup V₁] [Module ℂ V₁] [Module ℝ V₁] [IsScalarTower ℝ ℂ V₁]
  [AddCommGroup V₂] [Module ℂ V₂] [Module ℝ V₂] [IsScalarTower ℝ ℂ V₂]
  [AddCommGroup W₁] [Module ℂ W₁] [Module ℝ W₁] [IsScalarTower ℝ ℂ W₁]
  [AddCommGroup W₂] [Module ℂ W₂] [Module ℝ W₂] [IsScalarTower ℝ ℂ W₂]

open Classical in
/-- The **orientation sign** of a real linear map `T : V → W` between complex vector spaces of the
same finite dimension: the sign of the real determinant of `Φ ∘ T` for a complex linear isomorphism
`Φ : W → V`, see `SymRestr.orientSign_eq`. It is `0` if `V` and `W` are not isomorphic. -/
def orientSign (T : V →ₗ[ℝ] W) : ℤ :=
  if h : Nonempty (W ≃ₗ[ℂ] V) then
    SignType.sign (((h.some : W →ₗ[ℂ] V).restrictScalars ℝ ∘ₗ T).det) else 0

/-- The real determinant of a complex linear endomorphism is `|det|²`. -/
theorem det_real_eq_normSq [FiniteDimensional ℂ V] (f : V →ₗ[ℂ] V) :
    (f.restrictScalars ℝ).det = Complex.normSq f.det := by
  rw [LinearMap.det_restrictScalars, Algebra.norm_complex_eq]
  rfl

theorem det_real_pos [FiniteDimensional ℂ V] (f : V ≃ₗ[ℂ] V) :
    0 < ((f : V →ₗ[ℂ] V).restrictScalars ℝ).det := by
  rw [det_real_eq_normSq, Complex.normSq_pos]
  exact (LinearEquiv.isUnit_det' f).ne_zero

/-- The orientation sign can be computed with every complex linear isomorphism `Φ : W → V`. -/
theorem orientSign_eq [FiniteDimensional ℂ V] (Φ : W ≃ₗ[ℂ] V) (T : V →ₗ[ℝ] W) :
    orientSign T = SignType.sign (((Φ : W →ₗ[ℂ] V).restrictScalars ℝ ∘ₗ T).det) := by
  have h : Nonempty (W ≃ₗ[ℂ] V) := ⟨Φ⟩
  rw [orientSign, dite_eq_left h]
  set Ψ := h.some
  have h1 : (Ψ : W →ₗ[ℂ] V).restrictScalars ℝ ∘ₗ T =
      ((Φ.symm.trans Ψ : V ≃ₗ[ℂ] V) : V →ₗ[ℂ] V).restrictScalars ℝ ∘ₗ
        ((Φ : W →ₗ[ℂ] V).restrictScalars ℝ ∘ₗ T) := by
    ext v; simp
  rw [h1, LinearMap.det_comp, sign_mul, sign_pos (det_real_pos _), one_mul]

theorem orientSign_eq_zero_of_finrank_ne [FiniteDimensional ℂ V] (h : finrank ℂ V ≠ finrank ℂ W)
    (T : V →ₗ[ℝ] W) : orientSign T = 0 :=
  dite_eq_right fun ⟨Φ⟩ ↦ h Φ.finrank_eq.symm

/-- For an endomorphism the sign is the sign of the real determinant. -/
theorem orientSign_end [FiniteDimensional ℂ V] (T : V →ₗ[ℝ] V) :
    orientSign T = SignType.sign T.det :=
  orientSign_eq (LinearEquiv.refl ℂ V) T

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] [FiniteDimensional ℂ X]
  [FiniteDimensional ℂ V₁] [FiniteDimensional ℂ V₂] [FiniteDimensional ℂ W₁]
  [FiniteDimensional ℂ W₂]

/-- The orientation sign is multiplicative. -/
theorem orientSign_comp (h : finrank ℂ V = finrank ℂ W) (S : W →ₗ[ℝ] X) (T : V →ₗ[ℝ] W) :
    orientSign (S ∘ₗ T) = orientSign S * orientSign T := by
  by_cases h' : finrank ℂ W = finrank ℂ X
  · let Φ : X ≃ₗ[ℂ] W := .ofFinrankEq _ _ h'.symm
    let Ψ : W ≃ₗ[ℂ] V := .ofFinrankEq _ _ h.symm
    rw [orientSign_eq (Φ.trans Ψ), orientSign_eq Φ, orientSign_eq Ψ,
      ← LinearMap.det_conj _ (Ψ.restrictScalars ℝ), ← SignType.coe_mul, ← sign_mul,
      ← LinearMap.det_comp]
    congr 3
    ext v; simp
  · rw [orientSign_eq_zero_of_finrank_ne h', orientSign_eq_zero_of_finrank_ne (h ▸ h'), zero_mul]

/-- The sign is not zero exactly for the bijective maps. -/
theorem orientSign_ne_zero_iff (h : finrank ℂ V = finrank ℂ W) {T : V →ₗ[ℝ] W} :
    orientSign T ≠ 0 ↔ Function.Bijective T := by
  let Φ : W ≃ₗ[ℂ] V := .ofFinrankEq _ _ h.symm
  have : FiniteDimensional ℝ V := Module.Finite.trans ℂ V
  have h0 (a : SignType) : (a : ℤ) = 0 ↔ a = 0 := by cases a <;> decide
  rw [orientSign_eq Φ, Ne, h0, sign_eq_zero_iff, ← Ne, ← isUnit_iff_ne_zero,
    ← LinearMap.isUnit_iff_isUnit_det, Module.End.isUnit_iff]
  exact Function.Bijective.of_comp_iff' Φ.bijective T

theorem orientSign_eq_one_or_neg_one (h : finrank ℂ V = finrank ℂ W) {T : V →ₗ[ℝ] W}
    (hT : Function.Bijective T) : orientSign T = 1 ∨ orientSign T = -1 := by
  have h0 := (orientSign_ne_zero_iff h).2 hT
  have key (s : SignType) (hs : (s : ℤ) ≠ 0) : (s : ℤ) = 1 ∨ (s : ℤ) = -1 := by cases s <;> simp_all
  rw [orientSign_eq (.ofFinrankEq _ _ h.symm)] at h0 ⊢
  exact key _ h0

theorem orientSign_mul_self (h : finrank ℂ V = finrank ℂ W) {T : V →ₗ[ℝ] W}
    (hT : Function.Bijective T) : orientSign T * orientSign T = 1 := by
  rcases orientSign_eq_one_or_neg_one h hT with h | h <;> rw [h] <;> norm_num

omit [FiniteDimensional ℂ W] in
/-- Complex linear isomorphisms have the sign `1`. -/
theorem orientSign_restrictScalars (T : V ≃ₗ[ℂ] W) :
    orientSign ((T : V →ₗ[ℂ] W).restrictScalars ℝ) = 1 := by
  rw [orientSign_eq T.symm]
  have h : (T.symm : W →ₗ[ℂ] V).restrictScalars ℝ ∘ₗ (T : V →ₗ[ℂ] W).restrictScalars ℝ =
      LinearMap.id := by ext v; simp
  rw [h, LinearMap.det_id, sign_one]
  rfl

omit [FiniteDimensional ℂ W] in
/-- A real linear map which commutes with `i` and is bijective has the sign `1`. -/
theorem orientSign_of_complex {T : V →ₗ[ℝ] W} (hT : Function.Bijective T)
    (h : ∀ (c : ℂ) v, T (c • v) = c • T v) : orientSign T = 1 :=
  orientSign_restrictScalars (LinearEquiv.ofBijective
    ({ toFun := T, map_add' := T.map_add, map_smul' := h } : V →ₗ[ℂ] W) hT)

theorem orientSign_id : orientSign (LinearMap.id : V →ₗ[ℝ] V) = 1 :=
  orientSign_restrictScalars (LinearEquiv.refl ℂ V)

/-- Composition with a complex linear isomorphism of the target. -/
theorem orientSign_comp_left (Φ : W ≃ₗ[ℂ] X) (T : V →ₗ[ℝ] W) :
    orientSign ((Φ : W →ₗ[ℂ] X).restrictScalars ℝ ∘ₗ T) = orientSign T := by
  by_cases h : finrank ℂ V = finrank ℂ W
  · rw [orientSign_comp h, orientSign_restrictScalars, one_mul]
  · rw [orientSign_eq_zero_of_finrank_ne h,
      orientSign_eq_zero_of_finrank_ne (Φ.finrank_eq ▸ h)]

/-- Composition with a complex linear isomorphism of the source. -/
theorem orientSign_comp_right (T : V →ₗ[ℝ] W) (Φ : X ≃ₗ[ℂ] V) :
    orientSign (T ∘ₗ (Φ : X →ₗ[ℂ] V).restrictScalars ℝ) = orientSign T := by
  rw [orientSign_comp Φ.finrank_eq, orientSign_restrictScalars, mul_one]

/-! ### Products -/

/-- The sign of a product of two maps. -/
theorem orientSign_prodMap (h₁ : finrank ℂ V₁ = finrank ℂ W₁) (h₂ : finrank ℂ V₂ = finrank ℂ W₂)
    (S : V₁ →ₗ[ℝ] W₁) (T : V₂ →ₗ[ℝ] W₂) :
    orientSign (S.prodMap T) = orientSign S * orientSign T := by
  let Φ : W₁ ≃ₗ[ℂ] V₁ := .ofFinrankEq _ _ h₁.symm
  let Ψ : W₂ ≃ₗ[ℂ] V₂ := .ofFinrankEq _ _ h₂.symm
  have : FiniteDimensional ℝ V₁ := Module.Finite.trans ℂ V₁
  have : FiniteDimensional ℝ V₂ := Module.Finite.trans ℂ V₂
  rw [orientSign_eq (Φ.prodCongr Ψ), orientSign_eq Φ, orientSign_eq Ψ, ← SignType.coe_mul,
    ← sign_mul, ← LinearMap.det_prodMap]
  rfl

/-- The sign of a product of maps `V → W`. -/
theorem orientSign_pi {κ : Type*} [Fintype κ] (h : finrank ℂ V = finrank ℂ W)
    (T : κ → V →ₗ[ℝ] W) :
    orientSign (LinearMap.pi fun i ↦ T i ∘ₗ LinearMap.proj i : (κ → V) →ₗ[ℝ] (κ → W)) =
      ∏ i, orientSign (T i) := by
  classical
  let Φ : W ≃ₗ[ℂ] V := .ofFinrankEq _ _ h.symm
  have : FiniteDimensional ℝ V := Module.Finite.trans ℂ V
  rw [orientSign_eq (LinearEquiv.piCongrRight fun _ : κ ↦ Φ), Finset.prod_congr rfl fun i _ ↦
    orientSign_eq Φ (T i)]
  have h1 : ((LinearEquiv.piCongrRight fun _ : κ ↦ Φ : (κ → W) ≃ₗ[ℂ] (κ → V)) :
      (κ → W) →ₗ[ℂ] (κ → V)).restrictScalars ℝ ∘ₗ
        (LinearMap.pi fun i ↦ T i ∘ₗ LinearMap.proj i : (κ → V) →ₗ[ℝ] (κ → W)) =
      LinearMap.pi fun i ↦ ((Φ : W →ₗ[ℂ] V).restrictScalars ℝ ∘ₗ T i) ∘ₗ LinearMap.proj i := by
    ext; simp
  rw [h1, LinearMap.det_pi]
  exact map_prod ((SignType.castHom (α := ℤ)).comp signHom) _ _

/-! ### Triangular maps -/

/-- The shear `(x, y) ↦ (x + B y, y)`. -/
def shearFst (B : V₂ →ₗ[ℝ] V₁) : V₁ × V₂ →ₗ[ℝ] V₁ × V₂ :=
  (LinearMap.fst ℝ V₁ V₂ + B ∘ₗ LinearMap.snd ℝ V₁ V₂).prod (LinearMap.snd ℝ V₁ V₂)

/-- The shear `(x, y) ↦ (x, y + B x)`. -/
def shearSnd (B : V₁ →ₗ[ℝ] V₂) : V₁ × V₂ →ₗ[ℝ] V₁ × V₂ :=
  (LinearMap.fst ℝ V₁ V₂).prod (LinearMap.snd ℝ V₁ V₂ + B ∘ₗ LinearMap.fst ℝ V₁ V₂)

omit [Module ℂ V₁] [IsScalarTower ℝ ℂ V₁] [Module ℂ V₂] [IsScalarTower ℝ ℂ V₂]
  [FiniteDimensional ℂ V₁] [FiniteDimensional ℂ V₂] in
@[simp] theorem shearFst_apply (B : V₂ →ₗ[ℝ] V₁) (x : V₁ × V₂) :
    shearFst B x = (x.1 + B x.2, x.2) := rfl

omit [Module ℂ V₁] [IsScalarTower ℝ ℂ V₁] [Module ℂ V₂] [IsScalarTower ℝ ℂ V₂]
  [FiniteDimensional ℂ V₁] [FiniteDimensional ℂ V₂] in
@[simp] theorem shearSnd_apply (B : V₁ →ₗ[ℝ] V₂) (x : V₁ × V₂) :
    shearSnd B x = (x.1, x.2 + B x.1) := rfl

theorem orientSign_shearFst (B : V₂ →ₗ[ℝ] V₁) : orientSign (shearFst B) = 1 := by
  have h : shearFst B = shearFst ((1 / 2 : ℝ) • B) ∘ₗ shearFst ((1 / 2 : ℝ) • B) := by
    refine LinearMap.ext fun x ↦ Prod.ext ?_ rfl
    simp only [shearFst_apply, LinearMap.comp_apply, LinearMap.smul_apply]
    module
  rw [h, orientSign_comp rfl, orientSign_mul_self rfl]
  refine Function.bijective_iff_has_inverse.2 ⟨shearFst (-(1 / 2 : ℝ) • B), fun x ↦ ?_, fun x ↦ ?_⟩
    <;> simp

theorem orientSign_shearSnd (B : V₁ →ₗ[ℝ] V₂) : orientSign (shearSnd B) = 1 := by
  have h : shearSnd B = shearSnd ((1 / 2 : ℝ) • B) ∘ₗ shearSnd ((1 / 2 : ℝ) • B) := by
    refine LinearMap.ext fun x ↦ Prod.ext rfl ?_
    simp only [shearSnd_apply, LinearMap.comp_apply, LinearMap.smul_apply]
    module
  rw [h, orientSign_comp rfl, orientSign_mul_self rfl]
  refine Function.bijective_iff_has_inverse.2 ⟨shearSnd (-(1 / 2 : ℝ) • B), fun x ↦ ?_, fun x ↦ ?_⟩
    <;> simp

/-- **Block triangular maps**, `T (x, y) = (A x + B y, D y)`. -/
theorem orientSign_of_triangular (h₁ : finrank ℂ V₁ = finrank ℂ W₁)
    (h₂ : finrank ℂ V₂ = finrank ℂ W₂) {T : V₁ × V₂ →ₗ[ℝ] W₁ × W₂} (A : V₁ →ₗ[ℝ] W₁)
    (B : V₂ →ₗ[ℝ] W₁) (D : V₂ →ₗ[ℝ] W₂) (hT : ∀ x y, T (x, y) = (A x + B y, D y)) :
    orientSign T = orientSign A * orientSign D := by
  have h : T = (LinearMap.id : W₁ →ₗ[ℝ] W₁).prodMap D ∘ₗ shearFst B ∘ₗ
      A.prodMap (LinearMap.id : V₂ →ₗ[ℝ] V₂) :=
    LinearMap.ext fun x ↦ (hT x.1 x.2).trans (by simp)
  rw [h, orientSign_comp (by simp [h₁]), orientSign_comp (by simp [h₁]), orientSign_shearFst,
    orientSign_prodMap rfl h₂, orientSign_prodMap h₁ rfl, orientSign_id, orientSign_id]
  ring

/-- **Block triangular maps**, `T (x, y) = (A x, C x + D y)`. -/
theorem orientSign_of_triangular' (h₁ : finrank ℂ V₁ = finrank ℂ W₁)
    (h₂ : finrank ℂ V₂ = finrank ℂ W₂) {T : V₁ × V₂ →ₗ[ℝ] W₁ × W₂} (A : V₁ →ₗ[ℝ] W₁)
    (C : V₁ →ₗ[ℝ] W₂) (D : V₂ →ₗ[ℝ] W₂) (hT : ∀ x y, T (x, y) = (A x, C x + D y)) :
    orientSign T = orientSign A * orientSign D := by
  have h : T = A.prodMap (LinearMap.id : W₂ →ₗ[ℝ] W₂) ∘ₗ shearSnd C ∘ₗ
      (LinearMap.id : V₁ →ₗ[ℝ] V₁).prodMap D :=
    LinearMap.ext fun x ↦ (hT x.1 x.2).trans (by simp [add_comm])
  rw [h, orientSign_comp (by simp [h₂]), orientSign_comp (by simp [h₂]), orientSign_shearSnd,
    orientSign_prodMap rfl h₂, orientSign_prodMap h₁ rfl, orientSign_id, orientSign_id]
  ring

/-- Adding a real linear function of the first component to the second one. -/
theorem orientSign_prod_add_comp (A : V →ₗ[ℝ] W₁) (b : V →ₗ[ℝ] W₂) (N : W₁ →ₗ[ℝ] W₂) :
    orientSign (A.prod (b + N ∘ₗ A)) = orientSign (A.prod b) := by
  have h : A.prod (b + N ∘ₗ A) = shearSnd N ∘ₗ A.prod b := rfl
  by_cases hd : finrank ℂ V = finrank ℂ (W₁ × W₂)
  · rw [h, orientSign_comp hd, orientSign_shearSnd, one_mul]
  · rw [orientSign_eq_zero_of_finrank_ne hd, orientSign_eq_zero_of_finrank_ne hd]

/-- Adding a real linear function of the second component to the first one. -/
theorem orientSign_add_comp_prod (A : V →ₗ[ℝ] W₁) (b : V →ₗ[ℝ] W₂) (N : W₂ →ₗ[ℝ] W₁) :
    orientSign ((A + N ∘ₗ b).prod b) = orientSign (A.prod b) := by
  have h : (A + N ∘ₗ b).prod b = shearFst N ∘ₗ A.prod b := rfl
  by_cases hd : finrank ℂ V = finrank ℂ (W₁ × W₂)
  · rw [h, orientSign_comp hd, orientSign_shearFst, one_mul]
  · rw [orientSign_eq_zero_of_finrank_ne hd, orientSign_eq_zero_of_finrank_ne hd]

/-! ### Conjugate linear maps -/

/-- Complex conjugation of `ℂ` has the sign `-1`. -/
theorem orientSign_conj : orientSign (Complex.conjAe.toLinearMap : ℂ →ₗ[ℝ] ℂ) = -1 := by
  rw [orientSign_eq (LinearEquiv.refl ℂ ℂ)]
  have h : ((LinearEquiv.refl ℂ ℂ : ℂ ≃ₗ[ℂ] ℂ) : ℂ →ₗ[ℂ] ℂ).restrictScalars ℝ ∘ₗ
      (Complex.conjAe.toLinearMap : ℂ →ₗ[ℝ] ℂ) = Complex.conjAe.toLinearEquiv.toLinearMap := rfl
  rw [h, Complex.det_conjAe]
  simp

/-- **Conjugate linear isomorphisms** have the sign `(-1)^dim`. -/
theorem orientSign_of_conj {T : V →ₗ[ℝ] W} (hT : Function.Bijective T)
    (h : ∀ (c : ℂ) v, T (c • v) = conj c • T v) : orientSign T = (-1) ^ finrank ℂ V := by
  let e : V ≃ₗ[ℂ] (Fin (finrank ℂ V) → ℂ) := (finBasis ℂ V).equivFun
  let C : (Fin (finrank ℂ V) → ℂ) →ₗ[ℝ] (Fin (finrank ℂ V) → ℂ) :=
    LinearMap.pi fun i ↦ (Complex.conjAe.toLinearMap : ℂ →ₗ[ℝ] ℂ) ∘ₗ LinearMap.proj i
  have hCC (x) : C (C x) = x := funext fun i ↦ Complex.conj_conj (x i)
  have hC (c : ℂ) (x) : C (c • x) = conj c • C x := funext fun i ↦ map_mul conj c (x i)
  have hCb : Function.Bijective C := Function.bijective_iff_has_inverse.2 ⟨C, hCC, hCC⟩
  let S : (Fin (finrank ℂ V) → ℂ) →ₗ[ℝ] W :=
    T ∘ₗ (e.symm : (Fin (finrank ℂ V) → ℂ) →ₗ[ℂ] V).restrictScalars ℝ ∘ₗ C
  have hS : orientSign S = 1 := orientSign_of_complex (hT.comp (e.symm.bijective.comp hCb))
    fun c x ↦ by
      change T (e.symm (C (c • x))) = c • T (e.symm (C x))
      rw [hC, map_smul, h, Complex.conj_conj]
  have hTS : T = S ∘ₗ C ∘ₗ (e : V →ₗ[ℂ] _).restrictScalars ℝ := LinearMap.ext fun v ↦ by
    change T v = T (e.symm (C (C (e v))))
    rw [hCC, e.symm_apply_apply]
  have hC1 : orientSign C = (-1) ^ finrank ℂ V := by
    rw [orientSign_pi rfl, Finset.prod_congr rfl fun _ _ ↦ orientSign_conj]
    simp
  rw [hTS, orientSign_comp (V := V) (W := Fin (finrank ℂ V) → ℂ) (by simp) S, hS, one_mul,
    orientSign_comp_right C e, hC1]

/-- The sign of the real linear map `z ↦ a z + b z̄` of `ℂ` is the sign of `|a|² - |b|²`. -/
theorem orientSign_complex {T : ℂ →ₗ[ℝ] ℂ} (a b : ℂ) (hT : ∀ z, T z = a * z + b * conj z) :
    orientSign T = SignType.sign (Complex.normSq a - Complex.normSq b) := by
  rw [orientSign_eq (LinearEquiv.refl ℂ ℂ)]
  congr 2
  have h : ((LinearEquiv.refl ℂ ℂ : ℂ ≃ₗ[ℂ] ℂ) : ℂ →ₗ[ℂ] ℂ).restrictScalars ℝ ∘ₗ T = T := rfl
  rw [h, ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, hT, Complex.normSq_apply]
  ring

/-! ### Changes on a complex subspace -/

/-- Let `A : V → W₁` be real linear, let `K ⊆ V` be a complex subspace on which `A` vanishes, and
let `b, b' : V → W₂` be complex linear and bijective on `K`. Then `(A, b)` and `(A, b')` have the
same sign. -/
theorem orientSign_prod_of_ker {A : V →ₗ[ℝ] W₁} {K : Submodule ℂ V} (hA : ∀ x ∈ K, A x = 0)
    {b b' : V →ₗ[ℂ] W₂} (hb : Function.Bijective (b.domRestrict K))
    (hb' : Function.Bijective (b'.domRestrict K)) :
    orientSign (A.prod (b'.restrictScalars ℝ)) = orientSign (A.prod (b.restrictScalars ℝ)) := by
  by_cases hd : finrank ℂ V = finrank ℂ (W₁ × W₂)
  swap
  · rw [orientSign_eq_zero_of_finrank_ne hd, orientSign_eq_zero_of_finrank_ne hd]
  let e : K ≃ₗ[ℂ] W₂ := .ofBijective _ hb
  let e' : K ≃ₗ[ℂ] W₂ := .ofBijective _ hb'
  by_cases hi : Function.Injective (A.prod (b.restrictScalars ℝ))
  · have hB : Function.Bijective (A.prod (b.restrictScalars ℝ)) := by
      have : FiniteDimensional ℝ V := Module.Finite.trans ℂ V
      have : FiniteDimensional ℝ (W₁ × W₂) := Module.Finite.trans ℂ _
      refine ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).1 hi⟩
      rw [← finrank_mul_finrank ℝ ℂ V, hd, finrank_mul_finrank]
    let T : V ≃ₗ[ℝ] W₁ × W₂ := .ofBijective _ hB
    have hker (x : V) (hx : A x = 0) : x ∈ K := by
      have h1 : b (e.symm (b x)) = b x := e.apply_symm_apply _
      have h2 : ((e.symm (b x) : K) : V) = x := hi (Prod.ext
        ((hA _ (e.symm (b x)).2).trans hx.symm) h1)
      exact h2 ▸ (e.symm (b x)).2
    let M : W₂ ≃ₗ[ℂ] W₂ := e.symm.trans e'
    have hM (x : V) (hx : x ∈ K) : M (b x) = b' x := by
      have : e.symm (b x) = ⟨x, hx⟩ := e.symm_apply_eq.2 rfl
      change e' (e.symm (b x)) = b' x
      rw [this]
      rfl
    let g : V →ₗ[ℝ] W₂ := (b' - (M : W₂ →ₗ[ℂ] W₂) ∘ₗ b).restrictScalars ℝ
    have hg (x : V) (hx : x ∈ K) : g x = 0 := sub_eq_zero.2 (hM x hx).symm
    let N : W₁ →ₗ[ℝ] W₂ := g ∘ₗ (T.symm : W₁ × W₂ →ₗ[ℝ] V) ∘ₗ LinearMap.inl ℝ W₁ W₂
    have hN (x : V) : N (A x) = g x := by
      have h1 : A (T.symm (A x, 0)) = A x := congrArg Prod.fst (T.apply_symm_apply (A x, 0))
      have h2 := hg _ (hker (T.symm (A x, 0) - x) (by rw [map_sub, h1, sub_self]))
      rwa [map_sub, sub_eq_zero] at h2
    have h1 : A.prod (b'.restrictScalars ℝ) =
        A.prod (((M : W₂ →ₗ[ℂ] W₂) ∘ₗ b).restrictScalars ℝ + N ∘ₗ A) :=
      LinearMap.ext fun x ↦ Prod.ext rfl <| by
        change b' x = M (b x) + N (A x)
        rw [hN]
        exact (add_sub_cancel _ _).symm
    rw [h1, orientSign_prod_add_comp]
    exact orientSign_comp_left ((LinearEquiv.refl ℂ W₁).prodCongr M) (A.prod (b.restrictScalars ℝ))
  · have key {c : V →ₗ[ℂ] W₂} (hc : Function.Bijective (c.domRestrict K))
        (hn : ¬Function.Injective (A.prod (c.restrictScalars ℝ))) :
        ∃ x, A x = 0 ∧ x ∉ K := by
      by_contra! h
      refine hn ((injective_iff_map_eq_zero _).2 fun x hx ↦ ?_)
      have hxK := h x (congrArg Prod.fst hx)
      exact congrArg Subtype.val (hc.1 (a₁ := ⟨x, hxK⟩) (a₂ := 0)
        ((congrArg Prod.snd hx).trans (map_zero _).symm))
    obtain ⟨x, hx, hxK⟩ := key hb hi
    have hz {c : V →ₗ[ℂ] W₂} (hc : Function.Bijective (c.domRestrict K)) :
        orientSign (A.prod (c.restrictScalars ℝ)) = 0 := by
      by_contra h0
      have hi' := ((orientSign_ne_zero_iff hd).1 h0).1
      obtain ⟨y, hy⟩ := hc.2 (c x)
      have : (y : V) = x := hi' (Prod.ext ((hA _ y.2).trans hx.symm) hy)
      exact hxK (this ▸ y.2)
    rw [hz hb, hz hb']

end SymRestr

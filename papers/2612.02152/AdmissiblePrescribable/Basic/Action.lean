module

public import AdmissiblePrescribable.Statement

@[expose] public section

/-!
# The action of `𝔖_r` on tuples (Blueprint §1.2)

All bookkeeping of `π` versus `π⁻¹` happens here.
-/

noncomputable section

open Finset

namespace AdmissiblePrescribable

variable {r : ℕ} {α β : Type*}

/-! ### `tupAct` -/

@[simp] theorem tupAct_apply (π : Equiv.Perm (Fin r)) (x : Fin r → α) (i : Fin r) :
    tupAct π x i = x (π.symm i) := rfl

@[simp] theorem tupAct_one (x : Fin r → α) : tupAct 1 x = x := rfl

theorem tupAct_mul (π σ : Equiv.Perm (Fin r)) (x : Fin r → α) :
    tupAct (π * σ) x = tupAct π (tupAct σ x) := by
  funext i
  simp [Equiv.Perm.mul_def]

@[simp] theorem tupAct_symm_tupAct (π : Equiv.Perm (Fin r)) (x : Fin r → α) :
    tupAct π.symm (tupAct π x) = x := by
  funext i
  simp

@[simp] theorem tupAct_tupAct_symm (π : Equiv.Perm (Fin r)) (x : Fin r → α) :
    tupAct π (tupAct π.symm x) = x := by
  funext i
  simp

@[simp] theorem tupAct_inv_tupAct (π : Equiv.Perm (Fin r)) (x : Fin r → α) :
    tupAct π⁻¹ (tupAct π x) = x :=
  tupAct_symm_tupAct π x

@[simp] theorem tupAct_tupAct_inv (π : Equiv.Perm (Fin r)) (x : Fin r → α) :
    tupAct π (tupAct π⁻¹ x) = x :=
  tupAct_tupAct_symm π x

theorem tupAct_injective (π : Equiv.Perm (Fin r)) :
    Function.Injective (tupAct π : (Fin r → α) → Fin r → α) :=
  fun x y h => by simpa using congrArg (tupAct π.symm) h

@[simp] theorem tupAct_inj (π : Equiv.Perm (Fin r)) {x y : Fin r → α} :
    tupAct π x = tupAct π y ↔ x = y :=
  (tupAct_injective π).eq_iff

/-- Applying a function entrywise commutes with the action. -/
@[simp] theorem tupAct_comp (π : Equiv.Perm (Fin r)) (g : α → β) (x : Fin r → α) :
    tupAct π (g ∘ x) = g ∘ tupAct π x := rfl

theorem tupAct_map (π : Equiv.Perm (Fin r)) (g : α → β) (x : Fin r → α) :
    tupAct π (fun i => g (x i)) = fun i => g (tupAct π x i) := rfl

@[simp] theorem tupAct_zero [Zero α] (π : Equiv.Perm (Fin r)) :
    tupAct π (0 : Fin r → α) = 0 := rfl

@[simp] theorem tupAct_const (π : Equiv.Perm (Fin r)) (a : α) :
    tupAct π (fun _ : Fin r => a) = fun _ => a := rfl

@[simp] theorem tupAct_add [Add α] (π : Equiv.Perm (Fin r)) (x y : Fin r → α) :
    tupAct π (x + y) = tupAct π x + tupAct π y := rfl

@[simp] theorem tupAct_sub [Sub α] (π : Equiv.Perm (Fin r)) (x y : Fin r → α) :
    tupAct π (x - y) = tupAct π x - tupAct π y := rfl

@[simp] theorem tupAct_neg [Neg α] (π : Equiv.Perm (Fin r)) (x : Fin r → α) :
    tupAct π (-x) = -tupAct π x := rfl

@[simp] theorem tupAct_smul {S : Type*} [SMul S α] (π : Equiv.Perm (Fin r)) (c : S)
    (x : Fin r → α) : tupAct π (c • x) = c • tupAct π x := rfl

/-- The action permutes the entries, so it preserves sums over the tuple. -/
@[simp] theorem sum_tupAct [AddCommMonoid α] (π : Equiv.Perm (Fin r)) (x : Fin r → α) :
    ∑ i, tupAct π x i = ∑ i, x i :=
  Equiv.sum_comp π.symm x

@[simp] theorem prod_tupAct [CommMonoid α] (π : Equiv.Perm (Fin r)) (x : Fin r → α) :
    ∏ i, tupAct π x i = ∏ i, x i :=
  Equiv.prod_comp π.symm x

theorem continuous_tupAct [TopologicalSpace α] (π : Equiv.Perm (Fin r)) :
    Continuous (tupAct π : (Fin r → α) → Fin r → α) :=
  continuous_pi fun i => continuous_apply (π.symm i)

/-- `tupAct π` as a continuous linear equivalence. -/
def tupActCLE {M : Type*} [AddCommGroup M] [Module ℝ M] [TopologicalSpace M]
    (π : Equiv.Perm (Fin r)) : (Fin r → M) ≃L[ℝ] (Fin r → M) where
  toFun := tupAct π
  invFun := tupAct π.symm
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv := tupAct_symm_tupAct π
  right_inv := tupAct_tupAct_symm π
  continuous_toFun := continuous_tupAct π
  continuous_invFun := continuous_tupAct π.symm

@[simp] theorem tupActCLE_apply {M : Type*} [AddCommGroup M] [Module ℝ M] [TopologicalSpace M]
    (π : Equiv.Perm (Fin r)) (x : Fin r → M) : tupActCLE π x = tupAct π x := rfl

/-- `tupAct` as a `MulAction`, for applying Mathlib lemmas. Not an instance: Mathlib's `Pi`
instances would clash. -/
abbrev tupMulAction : MulAction (Equiv.Perm (Fin r)) (Fin r → α) where
  smul := tupAct
  one_smul _ := rfl
  mul_smul π σ x := tupAct_mul π σ x

/-! ### The actions on `ℝ^Q` and on the ambient space of `Hocolim` -/

@[simp] theorem qAct_apply (π : Equiv.Perm (Fin r)) (y : (Fin r → Fin (r + 1)) → ℝ)
    (φ : Fin r → Fin (r + 1)) : qAct π y φ = y (tupAct π.symm φ) := rfl

@[simp] theorem qAct_one (y : (Fin r → Fin (r + 1)) → ℝ) : qAct 1 y = y := rfl

theorem qAct_mul (π σ : Equiv.Perm (Fin r)) (y : (Fin r → Fin (r + 1)) → ℝ) :
    qAct (π * σ) y = qAct π (qAct σ y) := by
  funext φ
  simp only [qAct_apply]
  congr 1

@[simp] theorem qAct_add (π : Equiv.Perm (Fin r)) (y y' : (Fin r → Fin (r + 1)) → ℝ) :
    qAct π (y + y') = qAct π y + qAct π y' := rfl

@[simp] theorem qAct_smul (π : Equiv.Perm (Fin r)) (c : ℝ) (y : (Fin r → Fin (r + 1)) → ℝ) :
    qAct π (c • y) = c • qAct π y := rfl

@[simp] theorem qAct_zero (π : Equiv.Perm (Fin r)) :
    qAct π (0 : (Fin r → Fin (r + 1)) → ℝ) = 0 := rfl

/-- `tupAct π` as a permutation of the index set `Fin r → Fin (r + 1)` of `ℝ^Q`. -/
def tupActEquiv (π : Equiv.Perm (Fin r)) : (Fin r → α) ≃ (Fin r → α) where
  toFun := tupAct π
  invFun := tupAct π.symm
  left_inv := tupAct_symm_tupAct π
  right_inv := tupAct_tupAct_symm π

@[simp] theorem tupActEquiv_apply (π : Equiv.Perm (Fin r)) (x : Fin r → α) :
    tupActEquiv π x = tupAct π x := rfl

@[simp] theorem sum_qAct (π : Equiv.Perm (Fin r)) (y : (Fin r → Fin (r + 1)) → ℝ) :
    ∑ φ, qAct π y φ = ∑ φ, y φ :=
  Equiv.sum_comp (tupActEquiv π.symm) y

theorem continuous_qAct (π : Equiv.Perm (Fin r)) :
    Continuous (qAct π : ((Fin r → Fin (r + 1)) → ℝ) → _) :=
  continuous_pi fun φ => continuous_apply (tupAct π.symm φ)

theorem continuous_hAct {N : ℕ} (π : Equiv.Perm (Fin r)) :
    Continuous (hAct π : (Fin r → Fin (N + 1) → ℝ) × ((Fin r → Fin (r + 1)) → ℝ) → _) :=
  ((continuous_tupAct π).comp continuous_fst).prodMk ((continuous_qAct π).comp continuous_snd)

/-! ### `𝔖_r`-maps -/

theorem IsSrMap.continuousOn {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    {actE : Equiv.Perm (Fin r) → E → E} {actF : Equiv.Perm (Fin r) → F → F} {X : Set E}
    {Y : Set F} {f : E → F} (h : IsSrMap actE actF X Y f) : ContinuousOn f X := h.1

theorem IsSrMap.mapsTo {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    {actE : Equiv.Perm (Fin r) → E → E} {actF : Equiv.Perm (Fin r) → F → F} {X : Set E}
    {Y : Set F} {f : E → F} (h : IsSrMap actE actF X Y f) : Set.MapsTo f X Y := h.2.1

theorem IsSrMap.equivariant {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    {actE : Equiv.Perm (Fin r) → E → E} {actF : Equiv.Perm (Fin r) → F → F} {X : Set E}
    {Y : Set F} {f : E → F} (h : IsSrMap actE actF X Y f) (π : Equiv.Perm (Fin r)) {x : E}
    (hx : x ∈ X) : f (actE π x) = actF π (f x) := h.2.2 π x hx

theorem IsSrMap.comp {E F G : Type*} [TopologicalSpace E] [TopologicalSpace F]
    [TopologicalSpace G] {actE : Equiv.Perm (Fin r) → E → E} {actF : Equiv.Perm (Fin r) → F → F}
    {actG : Equiv.Perm (Fin r) → G → G} {X : Set E} {Y : Set F} {Z : Set G} {f : E → F}
    {g : F → G} (hg : IsSrMap actF actG Y Z g) (hf : IsSrMap actE actF X Y f) :
    IsSrMap actE actG X Z (g ∘ f) :=
  ⟨hg.1.comp hf.1 hf.2.1, hg.2.1.comp hf.2.1, fun π x hx => by
    simp only [Function.comp_apply, hf.2.2 π x hx, hg.2.2 π _ (hf.2.1 hx)]⟩

theorem IsSrMap.mono {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    {actE : Equiv.Perm (Fin r) → E → E} {actF : Equiv.Perm (Fin r) → F → F} {X X' : Set E}
    {Y Y' : Set F} {f : E → F} (h : IsSrMap actE actF X Y f) (hX : X' ⊆ X) (hY : Y ⊆ Y') :
    IsSrMap actE actF X' Y' f :=
  ⟨h.1.mono hX, fun _ hx => hY (h.2.1 (hX hx)), fun π x hx => h.2.2 π x (hX hx)⟩

/-- A continuous map that is equivariant everywhere and maps `X` into `Y` is an `𝔖_r`-map. -/
theorem IsSrMap.of_continuous {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    {actE : Equiv.Perm (Fin r) → E → E} {actF : Equiv.Perm (Fin r) → F → F} {X : Set E}
    {Y : Set F} {f : E → F} (hc : Continuous f) (hm : Set.MapsTo f X Y)
    (he : ∀ π x, f (actE π x) = actF π (f x)) : IsSrMap actE actF X Y f :=
  ⟨hc.continuousOn, hm, fun π x _ => he π x⟩

/-! ### Supports -/

theorem mem_supp {U : Type*} [Fintype U] {x : U → ℝ} {v : U} : v ∈ supp x ↔ x v ≠ 0 := by
  simp [supp]

theorem notMem_supp {U : Type*} [Fintype U] {x : U → ℝ} {v : U} : v ∉ supp x ↔ x v = 0 := by
  simp [supp]

@[simp] theorem supp_smul {U : Type*} [Fintype U] {c : ℝ} (hc : c ≠ 0) (x : U → ℝ) :
    supp (c • x) = supp x := by
  ext v
  simp [mem_supp, hc]

@[simp] theorem supp_zero {U : Type*} [Fintype U] : supp (0 : U → ℝ) = ∅ := by
  ext v
  simp [mem_supp]

end AdmissiblePrescribable

end

module

public import TopComb.Cohomology.DoubleCover.NormCochains
public import TopComb.SerreSecondPageNatural.BaseModule
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Equivariant cochains for a free involution

Let `K` be a simplicial set with an involution `τ` and labels `ℓ` of the vertices in `𝔽₂` with
`ℓ(τ v) = ℓ(v) + 1`, and let `t` be a linear involution of an `𝔽₂`-vector space `M`. The cochains of
`K` with values in `M` carry the involution `T c = t ∘ c ∘ τ`, and the cochains with `T c = c` are
the equivariant cochains. This file contains the exact sequence of Gysin type for equivariant
cochains, for the product with the cocycle `f = δℓ`:

* `TopComb.WreathSquareSpectral.exists_step_of_cobd`: an equivariant cocycle `c = δ b` is
  cohomologous to `f ∪ (b + T b)`;
* `TopComb.WreathSquareSpectral.exists_norm_of_step`: if `f ∪ c` is the coboundary of an equivariant
  cochain, then `c = b + T b` for a cocycle `b`;
* `TopComb.WreathSquareSpectral.exists_equivariant_of_norm`: if `b + T b` is the coboundary of an
  equivariant cochain, then `b` is cohomologous to an equivariant cochain.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite Simplicial SSet

namespace TopComb.WreathSquareSpectral

open Steenrod (LabelledInvolution firstVertex)

local notation "𝔽" => ZMod 2

/-! ### Cochains with values in a vector space -/

section Values

variable {K L : SSet.{0}} {M N : Type} [AddCommGroup M] [Module 𝔽 M] [AddCommGroup N] [Module 𝔽 N]

theorem add_self_eq_zero' (m : M) : m + m = 0 := by
  rw [← two_smul 𝔽 m, show (2 : 𝔽) = 0 from rfl, zero_smul]

theorem eq_of_add_eq_zero' {m n : M} (h : m + n = 0) : m = n := by
  rw [← add_zero m, ← add_self_eq_zero' n, ← add_assoc, h, zero_add]

variable (K M) in
/-- The coboundary of the cochains with values in `M`. -/
def valueCobd (n : ℕ) : (K _⦋n⦌ → M) →ₗ[𝔽] (K _⦋n + 1⦌ → M) where
  toFun c σ := ∑ i : Fin (n + 2), c (K.δ i σ)
  map_add' _ _ := funext fun _ ↦ Finset.sum_add_distrib
  map_smul' a c := funext fun σ ↦ (Finset.smul_sum (r := a) (s := Finset.univ)
    (f := fun i : Fin (n + 2) ↦ c (K.δ i σ))).symm

theorem valueCobd_apply {n : ℕ} (c : K _⦋n⦌ → M) (σ : K _⦋n + 1⦌) :
    valueCobd K M n c σ = ∑ i : Fin (n + 2), c (K.δ i σ) := rfl

theorem neg_one_pow_smul (n : ℕ) (m : M) : (-1 : ℤ) ^ n • m = m := by
  rcases neg_one_pow_eq_or ℤ n with h | h
  · rw [h, one_smul]
  · rw [h, neg_one_smul]
    exact (eq_of_add_eq_zero' (neg_add_cancel m))

theorem valueCobd_eq_simplexCobd {n : ℕ} (c : K _⦋n⦌ → 𝔽) :
    valueCobd K 𝔽 n c = simplexCobd K n c :=
  funext fun σ ↦ Finset.sum_congr (s₁ := Finset.univ) (f := fun i : Fin (n + 2) ↦ c (K.δ i σ)) rfl
    fun i _ ↦ (neg_one_pow_smul (i : ℕ) (c (K.δ i σ))).symm

theorem valueCobd_comp_linear (f : M →ₗ[𝔽] N) {n : ℕ} (c : K _⦋n⦌ → M) :
    valueCobd K N n (f ∘ c) = f ∘ valueCobd K M n c :=
  funext fun σ ↦ (map_sum f (fun i : Fin (n + 2) ↦ c (K.δ i σ)) Finset.univ).symm

theorem valueCobd_comp_map (f : L ⟶ K) {n : ℕ} (c : K _⦋n⦌ → M) :
    valueCobd L M n (c ∘ f.app (op ⦋n⦌)) = valueCobd K M n c ∘ f.app (op ⦋n + 1⦌) :=
  funext fun σ ↦ Finset.sum_congr (s₁ := Finset.univ)
    (f := fun i : Fin (n + 2) ↦ c (f.app _ (L.δ i σ))) rfl
    fun i _ ↦ congrArg c (Steenrod.δ_app f σ i).symm

/-- Cochains with values in a vector space are equal if their compositions with all linear forms
are equal. -/
theorem cochain_ext_dual {S : Type} {c d : S → M} (h : ∀ f : M →ₗ[𝔽] 𝔽, f ∘ c = f ∘ d) : c = d :=
  funext fun σ ↦ (Module.forall_dual_apply_eq_zero_iff 𝔽 (c σ - d σ)).1 (fun f ↦ by
    rw [map_sub, sub_eq_zero]
    exact congrFun (h f) σ) |> sub_eq_zero.1

theorem valueCobd_valueCobd {n : ℕ} (c : K _⦋n⦌ → M) :
    valueCobd K M (n + 1) (valueCobd K M n c) = 0 := by
  refine cochain_ext_dual fun f ↦ ?_
  rw [← valueCobd_comp_linear, ← valueCobd_comp_linear, valueCobd_eq_simplexCobd,
    valueCobd_eq_simplexCobd, simplexCobd_simplexCobd]
  exact funext fun _ ↦ (map_zero f).symm

theorem valueCobd_const (n : ℕ) (a : K _⦋n⦌ → 𝔽) (m : M) :
    valueCobd K M n (fun σ ↦ a σ • m) = fun σ ↦ valueCobd K 𝔽 n a σ • m :=
  funext fun σ ↦ (Finset.sum_smul (s := Finset.univ) (f := fun i : Fin (n + 2) ↦ a (K.δ i σ))
    (x := m)).symm

end Values

/-! ### The operators -/

section Operators

variable {K : SSet.{0}} (I : LabelledInvolution K) {M : Type} [AddCommGroup M] [Module 𝔽 M]
  (t : M →ₗ[𝔽] M)

/-- The operator `T c = t ∘ c ∘ τ` on the cochains. -/
def twist (n : ℕ) : (K _⦋n⦌ → M) →ₗ[𝔽] (K _⦋n⦌ → M) where
  toFun c σ := t (c (I.map.app _ σ))
  map_add' _ _ := funext fun _ ↦ map_add t _ _
  map_smul' _ _ := funext fun _ ↦ map_smul t _ _

theorem twist_apply {n : ℕ} (c : K _⦋n⦌ → M) (σ : K _⦋n⦌) :
    twist I t n c σ = t (c (I.map.app _ σ)) := rfl

theorem twist_twist (ht : ∀ m, t (t m) = m) {n : ℕ} (c : K _⦋n⦌ → M) :
    twist I t n (twist I t n c) = c := funext fun σ ↦ by
  rw [twist_apply, twist_apply, ht, I.map_map_app]

theorem valueCobd_twist {n : ℕ} (c : K _⦋n⦌ → M) :
    valueCobd K M n (twist I t n c) = twist I t (n + 1) (valueCobd K M n c) := by
  change valueCobd K M n (t ∘ (c ∘ I.map.app _)) = t ∘ (valueCobd K M n c ∘ I.map.app _)
  rw [valueCobd_comp_linear, valueCobd_comp_map]

/-- The product with the label of the first vertex. -/
def labelMul (n : ℕ) : (K _⦋n⦌ → M) →ₗ[𝔽] (K _⦋n⦌ → M) where
  toFun c σ := I.label (firstVertex σ) • c σ
  map_add' _ _ := funext fun _ ↦ smul_add _ _ _
  map_smul' _ _ := funext fun _ ↦ smul_comm _ _ _

/-- The product `f ∪ c` with the cocycle `f = δℓ`. -/
def stepMul (n : ℕ) : (K _⦋n⦌ → M) →ₗ[𝔽] (K _⦋n + 1⦌ → M) where
  toFun c σ := I.step σ • c (K.δ 0 σ)
  map_add' _ _ := funext fun _ ↦ smul_add _ _ _
  map_smul' _ _ := funext fun _ ↦ smul_comm _ _ _

variable {t}

theorem twist_labelMul {n : ℕ} (c : K _⦋n⦌ → M) : twist I t n (labelMul I n c) =
    labelMul I n (twist I t n c) + twist I t n c := funext fun σ ↦ by
  change t (I.label (firstVertex (I.map.app _ σ)) • c _) = I.label (firstVertex σ) • t (c _) + t _
  rw [Steenrod.firstVertex_app, I.label_map, map_smul, add_smul, one_smul]

theorem twist_stepMul {n : ℕ} (c : K _⦋n⦌ → M) :
    twist I t (n + 1) (stepMul I n c) = stepMul I n (twist I t n c) := funext fun σ ↦ by
  change t (I.step (I.map.app _ σ) • c (K.δ 0 (I.map.app _ σ))) = I.step σ • t (c _)
  rw [I.step_map, Steenrod.δ_app, map_smul]

/-- `δ(ℓ b) = f ∪ b + ℓ δb`. -/
theorem valueCobd_labelMul {n : ℕ} (c : K _⦋n⦌ → M) : valueCobd K M n (labelMul I n c) =
    stepMul I n c + labelMul I (n + 1) (valueCobd K M n c) := funext fun σ ↦ by
  change ∑ i, I.label (firstVertex (K.δ i σ)) • c (K.δ i σ) =
    (I.label (firstVertex σ) + I.label (firstVertex (K.δ 0 σ))) • c (K.δ 0 σ) +
      I.label (firstVertex σ) • ∑ i, c (K.δ i σ)
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ (f := fun i ↦ c (K.δ i σ)), smul_add,
    Finset.smul_sum, add_smul]
  simp only [Steenrod.firstVertex_δ_succ]
  generalize ∑ i : Fin (n + 1), I.label (firstVertex σ) • c (K.δ i.succ σ) = z
  generalize I.label (firstVertex σ) • c (K.δ 0 σ) = x
  generalize I.label (firstVertex (K.δ 0 σ)) • c (K.δ 0 σ) = y
  calc y + z = y + z + (x + x) := by rw [add_self_eq_zero', add_zero]
    _ = _ := by abel

/-- `δ(f ∪ b) = f ∪ δb`. -/
theorem valueCobd_stepMul {n : ℕ} (c : K _⦋n⦌ → M) : valueCobd K M (n + 1) (stepMul I n c) =
    stepMul I (n + 1) (valueCobd K M n c) := by
  have h := congrArg (valueCobd K M (n + 1)) (valueCobd_labelMul I c)
  rw [valueCobd_valueCobd, map_add, valueCobd_labelMul, valueCobd_valueCobd, map_zero,
    add_zero] at h
  exact eq_of_add_eq_zero' h.symm

/-! ### The exact sequence -/

/-- An equivariant cocycle that is a coboundary `δ b` is cohomologous to `f ∪ (b + T b)`. -/
theorem exists_step_of_cobd (ht : ∀ m, t (t m) = m) {n : ℕ} {c : K _⦋n + 1⦌ → M}
    (hc : twist I t _ c = c) {b : K _⦋n⦌ → M} (hb : valueCobd K M n b = c) :
    ∃ b' : K _⦋n⦌ → M, twist I t _ b' = b' ∧ valueCobd K M n b' = 0 ∧
      ∃ w, twist I t _ w = w ∧ c = stepMul I n b' + valueCobd K M n w := by
  obtain ⟨b', e⟩ : ∃ b', b' = b + twist I t _ b := ⟨_, rfl⟩
  have h₁ : twist I t _ b' = b' := by
    rw [e, map_add, twist_twist I t ht, add_comm]
  have h₂ : valueCobd K M n b' = 0 := by
    rw [e, map_add, valueCobd_twist, hb, hc]
    exact funext fun _ ↦ add_self_eq_zero' _
  refine ⟨b', h₁, h₂, b + labelMul I n b', ?_, ?_⟩
  · rw [map_add, twist_labelMul, h₁]
    nth_rw 2 [e]
    calc twist I t _ b + (labelMul I n b' + (b + twist I t _ b)) =
          b + labelMul I n b' + (twist I t _ b + twist I t _ b) := by abel
      _ = _ := by rw [show twist I t _ b + twist I t _ b = 0 from
        funext fun _ ↦ add_self_eq_zero' _, add_zero]
  · rw [map_add, valueCobd_labelMul, h₂, map_zero, add_zero, hb, add_comm c, ← add_assoc,
      show stepMul I n b' + stepMul I n b' = 0 from funext fun _ ↦ add_self_eq_zero' _, zero_add]

/-- If `f ∪ c` is the coboundary of an equivariant cochain, then `c = b + T b` for a cocycle `b`. -/
theorem exists_norm_of_step {n : ℕ} {c : K _⦋n⦌ → M} (hc : twist I t _ c = c)
    (hd : valueCobd K M n c = 0) {u : K _⦋n⦌ → M} (hu : twist I t _ u = u)
    (h : stepMul I n c = valueCobd K M n u) :
    ∃ b, valueCobd K M n b = 0 ∧ c = b + twist I t _ b := by
  refine ⟨u + labelMul I n c, ?_, ?_⟩
  · rw [map_add, valueCobd_labelMul, hd, map_zero, add_zero, h]
    exact funext fun _ ↦ add_self_eq_zero' _
  · rw [map_add, twist_labelMul, hc, hu]
    calc c = c + ((u + labelMul I n c) + (u + labelMul I n c)) := by
          rw [show (u + labelMul I n c) + (u + labelMul I n c) = 0 from
            funext fun _ ↦ add_self_eq_zero' _, add_zero]
      _ = _ := by abel

/-- If `b + T b` is the coboundary of an equivariant cochain `u`, then `b + δ(ℓ u)` is
equivariant. -/
theorem exists_equivariant_of_norm {n : ℕ} {b : K _⦋n + 1⦌ → M} {u : K _⦋n⦌ → M}
    (hu : twist I t _ u = u) (h : b + twist I t _ b = valueCobd K M n u) :
    twist I t _ (b + valueCobd K M n (labelMul I n u)) = b + valueCobd K M n (labelMul I n u) := by
  rw [map_add, ← valueCobd_twist, twist_labelMul, hu, map_add, ← h]
  calc _ = b + valueCobd K M n (labelMul I n u) + (twist I t _ b + twist I t _ b) := by abel
    _ = _ := by rw [show twist I t _ b + twist I t _ b = 0 from
        funext fun _ ↦ add_self_eq_zero' _, add_zero]

end Operators

end TopComb.WreathSquareSpectral

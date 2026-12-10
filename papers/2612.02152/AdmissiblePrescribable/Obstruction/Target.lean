module

public import AdmissiblePrescribable.Obstruction.ChartMap

@[expose] public section

/-!
# The target `ℝ^{md}` and the action of `𝔖_{m+1}` on it

`tgtL : (ℝ^d)^{m+1} → ℝ^{md}`, `w ↦ (wᵢ - w_m)_{i < m}`, kills the diagonal, and `tgt f y` is
`tgtL (f y₀, …, f y_m)`. It has the section `secL z = (z₀, …, z_{m-1}, 0)`. The permutation
action descends to `actE π z = tgtL (π • secL z)`:
* `tgtL_tupAct`: `tgtL (π • w) = actE π (tgtL w)`;
* `actE_mul`, `actE_one`: it is an action;
* `det_actE`: `det (actE π) = (sign π)^d`. By induction on swaps; for a swap with the last index,
  `actE` is `1 - U V` with `V U = 2`, so its determinant is `det (1 - 2) = (-1)^d`.
-/

noncomputable section

open Finset Matrix

namespace AdmissiblePrescribable

namespace Obstruction

variable {N m d : ℕ}

/-- `T w = (wᵢ - w_m)_{i < m}`. -/
def tgtL (m d : ℕ) : (Fin (m + 1) → Fin d → ℝ) →ₗ[ℝ] (Fin (m * d) → ℝ) where
  toFun w p := w (rowOf p).1 (rowOf p).2 - w (Fin.last m) (rowOf p).2
  map_add' w w' := by
    funext p
    simp only [Pi.add_apply]
    ring
  map_smul' c w := by
    funext p
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

theorem tgtL_apply (w : Fin (m + 1) → Fin d → ℝ) (p : Fin (m * d)) :
    tgtL m d w p = w (rowOf p).1 (rowOf p).2 - w (Fin.last m) (rowOf p).2 := rfl

theorem tgt_eq_tgtL (f : (Fin (N + 1) → ℝ) → Fin d → ℝ) (y : Fin (m + 1) → Fin (N + 1) → ℝ) :
    tgt f y = tgtL m d (fun i => f (y i)) := rfl

theorem tgtL_finProd (w : Fin (m + 1) → Fin d → ℝ) (i : Fin m) (k : Fin d) :
    tgtL m d w (finProdFinEquiv (i, k)) = w i.castSucc k - w (Fin.last m) k := by
  simp [tgtL_apply, rowOf]

theorem tgtL_add_const (w : Fin (m + 1) → Fin d → ℝ) (v : Fin d → ℝ) :
    tgtL m d (w + fun _ => v) = tgtL m d w := by
  funext p
  simp only [tgtL_apply, Pi.add_apply]
  ring

theorem tgtL_eq_zero_iff (w : Fin (m + 1) → Fin d → ℝ) :
    tgtL m d w = 0 ↔ ∀ i, w i = w (Fin.last m) := by
  constructor
  · intro h i
    induction i using Fin.lastCases with
    | last => rfl
    | cast i =>
      funext k
      have := congrFun h (finProdFinEquiv (i, k))
      rw [tgtL_finProd, Pi.zero_apply] at this
      linarith
  · intro h
    funext p
    simp [tgtL_apply, h (rowOf p).1]

/-- The section `z ↦ (z₀, …, z_{m-1}, 0)`. -/
def secL (m d : ℕ) : (Fin (m * d) → ℝ) →ₗ[ℝ] (Fin (m + 1) → Fin d → ℝ) where
  toFun z i k := if h : (i : ℕ) < m then z (finProdFinEquiv (⟨i, h⟩, k)) else 0
  map_add' z z' := by
    funext i k
    simp only [Pi.add_apply]
    split_ifs <;> simp
  map_smul' c z := by
    funext i k
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> simp

theorem secL_castSucc (z : Fin (m * d) → ℝ) (i : Fin m) (k : Fin d) :
    secL m d z i.castSucc k = z (finProdFinEquiv (i, k)) := by
  simp [secL]

theorem secL_last (z : Fin (m * d) → ℝ) (k : Fin d) : secL m d z (Fin.last m) k = 0 := by
  simp [secL]

theorem tgtL_secL (z : Fin (m * d) → ℝ) : tgtL m d (secL m d z) = z := by
  funext p
  obtain ⟨⟨i, k⟩, rfl⟩ := finProdFinEquiv.surjective p
  rw [tgtL_finProd, secL_castSucc, secL_last, sub_zero]

theorem secL_tgtL (w : Fin (m + 1) → Fin d → ℝ) :
    secL m d (tgtL m d w) = w + fun _ => -w (Fin.last m) := by
  funext i k
  induction i using Fin.lastCases with
  | last => simp [secL_last]
  | cast i =>
    rw [secL_castSucc, tgtL_finProd]
    simp [sub_eq_add_neg]

/-! ### The action -/

/-- The action of `π` on `ℝ^{md}`: `actE π z = tgtL (π • secL z)`. -/
def actE (π : Equiv.Perm (Fin (m + 1))) : (Fin (m * d) → ℝ) →ₗ[ℝ] (Fin (m * d) → ℝ) :=
  (tgtL m d).comp ((LinearMap.funLeft ℝ (Fin d → ℝ) π.symm).comp (secL m d))

theorem actE_apply (π : Equiv.Perm (Fin (m + 1))) (z : Fin (m * d) → ℝ) :
    actE π z = tgtL m d (tupAct π (secL m d z)) := rfl

theorem tgtL_tupAct (π : Equiv.Perm (Fin (m + 1))) (w : Fin (m + 1) → Fin d → ℝ) :
    tgtL m d (tupAct π w) = actE π (tgtL m d w) := by
  rw [actE_apply, secL_tgtL]
  have : tupAct π (w + fun _ => -w (Fin.last m)) = tupAct π w + fun _ => -w (Fin.last m) := by
    funext i
    simp [tupAct]
  rw [this, tgtL_add_const]

theorem tupAct_tupAct {α : Type*} (π ρ : Equiv.Perm (Fin (m + 1))) (x : Fin (m + 1) → α) :
    tupAct π (tupAct ρ x) = tupAct (π * ρ) x := by
  funext i
  simp [tupAct, Equiv.Perm.mul_def]

theorem actE_mul (π ρ : Equiv.Perm (Fin (m + 1))) :
    actE (d := d) (π * ρ) = (actE π).comp (actE ρ) := by
  refine LinearMap.ext fun z => ?_
  rw [LinearMap.comp_apply, actE_apply ρ, ← tgtL_tupAct, tupAct_tupAct, actE_apply]

theorem actE_one : actE (m := m) (d := d) 1 = LinearMap.id := by
  refine LinearMap.ext fun z => ?_
  rw [actE_apply, LinearMap.id_apply]
  have : tupAct (1 : Equiv.Perm (Fin (m + 1))) (secL m d z) = secL m d z := by
    funext i
    rfl
  rw [this, tgtL_secL]

theorem tgt_tupAct (f : (Fin (N + 1) → ℝ) → Fin d → ℝ) (π : Equiv.Perm (Fin (m + 1)))
    (y : Fin (m + 1) → Fin (N + 1) → ℝ) : tgt f (tupAct π y) = actE π (tgt f y) := by
  rw [tgt_eq_tgtL, tgt_eq_tgtL, ← tgtL_tupAct]
  rfl

/-! ### The determinant -/

/-- `V z = (z_{(x,k)})_k`. -/
def swV (x : Fin m) : (Fin (m * d) → ℝ) →ₗ[ℝ] (Fin d → ℝ) where
  toFun z k := z (finProdFinEquiv (x, k))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- `U v = (c_j v_k)_{(j,k)}` with `c_x = 2` and `c_j = 1` otherwise. -/
def swU (x : Fin m) : (Fin d → ℝ) →ₗ[ℝ] (Fin (m * d) → ℝ) where
  toFun v p := (if (finProdFinEquiv.symm p).1 = x then 2 else 1) * v (finProdFinEquiv.symm p).2
  map_add' v v' := by
    funext p
    simp only [Pi.add_apply]
    ring
  map_smul' c v := by
    funext p
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

theorem actE_swap_last (x : Fin m) :
    actE (d := d) (Equiv.swap x.castSucc (Fin.last m)) = LinearMap.id - (swU x).comp (swV x) := by
  refine LinearMap.ext fun z => ?_
  funext p
  obtain ⟨⟨j, k⟩, rfl⟩ := finProdFinEquiv.surjective p
  have hx : x.castSucc ≠ Fin.last m := Fin.castSucc_ne_last x
  rw [actE_apply, tgtL_finProd]
  simp only [tupAct, Equiv.symm_swap, Equiv.swap_apply_right, LinearMap.sub_apply,
    LinearMap.id_apply, LinearMap.comp_apply, Pi.sub_apply]
  simp only [swU, swV, LinearMap.coe_mk, AddHom.coe_mk, Equiv.symm_apply_apply, secL_castSucc]
  by_cases hj : j = x
  · subst hj
    rw [Equiv.swap_apply_left, secL_last]
    simp only [ite_true]
    ring
  · have hj' : j.castSucc ≠ x.castSucc := fun h => hj (Fin.castSucc_injective _ h)
    rw [Equiv.swap_apply_of_ne_of_ne hj' (Fin.castSucc_ne_last j), secL_castSucc]
    simp [hj]

theorem swV_comp_swU (x : Fin m) : (swV (d := d) x).comp (swU x) = (2 : ℝ) • LinearMap.id := by
  refine LinearMap.ext fun v => ?_
  funext k
  simp only [swU, swV, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk,
    Equiv.symm_apply_apply, ite_true, LinearMap.smul_apply, LinearMap.id_apply, Pi.smul_apply,
    smul_eq_mul]

theorem det_actE_swap_last (x : Fin m) :
    LinearMap.det (actE (d := d) (Equiv.swap x.castSucc (Fin.last m))) = (-1) ^ d := by
  rw [actE_swap_last, ← LinearMap.det_toMatrix', map_sub, LinearMap.toMatrix'_id,
    LinearMap.toMatrix'_comp, Matrix.det_one_sub_mul_comm, ← LinearMap.toMatrix'_comp,
    swV_comp_swU, ← LinearMap.toMatrix'_id, ← map_sub, LinearMap.det_toMatrix']
  have : (LinearMap.id - (2 : ℝ) • LinearMap.id : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)) =
      (-1 : ℝ) • LinearMap.id := by
    refine LinearMap.ext fun v => ?_
    simp only [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smul_apply]
    module
  rw [this, LinearMap.det_smul, LinearMap.det_id, mul_one, Module.finrank_fin_fun]

theorem det_actE_swap {a b : Fin (m + 1)} (hab : a ≠ b) :
    LinearMap.det (actE (d := d) (Equiv.swap a b)) = (-1) ^ d := by
  have hl : ∀ {a : Fin (m + 1)}, a ≠ Fin.last m →
      LinearMap.det (actE (d := d) (Equiv.swap a (Fin.last m))) = (-1) ^ d := by
    intro a ha
    obtain ⟨x, rfl⟩ := Fin.exists_castSucc_eq.2 ha
    exact det_actE_swap_last x
  by_cases hb : b = Fin.last m
  · subst hb
    exact hl hab
  by_cases ha : a = Fin.last m
  · subst ha
    rw [Equiv.swap_comm]
    exact hl hb
  have e : Equiv.swap a b = Equiv.swap a (Fin.last m) * Equiv.swap b (Fin.last m) *
      Equiv.swap a (Fin.last m) := by
    have h := Equiv.swap_apply_apply (Equiv.swap a (Fin.last m)) b (Fin.last m)
    rw [Equiv.swap_apply_of_ne_of_ne (Ne.symm hab) hb, Equiv.swap_apply_right, Equiv.swap_inv] at h
    rw [Equiv.swap_comm, h]
  rw [e, actE_mul, actE_mul, LinearMap.det_comp, LinearMap.det_comp, hl ha, hl hb,
    ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]

/-- **`det (actE π) = (sign π)^d`.** -/
theorem det_actE (π : Equiv.Perm (Fin (m + 1))) :
    LinearMap.det (actE (d := d) π) = (((Equiv.Perm.sign π : ℤˣ) : ℤ) : ℝ) ^ d := by
  induction π using Equiv.Perm.swap_induction_on with
  | one => simp [actE_one]
  | swap_mul f a b hab ih =>
    rw [actE_mul, LinearMap.det_comp, ih, det_actE_swap hab, Equiv.Perm.sign_mul,
      Equiv.Perm.sign_swap hab]
    push_cast
    ring

end Obstruction

end AdmissiblePrescribable

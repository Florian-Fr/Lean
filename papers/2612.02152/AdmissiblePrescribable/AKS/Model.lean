module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Fintype.Powerset

@[expose] public section

/-!
# The model `V = W_r ⊕ W_r`

`V ⊆ ℝ^{r × 2}` is the subspace of matrices with zero column sums, with the Euclidean inner
product. `𝔖_r` acts by permuting rows (`actV`), and `J (u, v) = (-v, u)` (`JV`) is a complex
structure commuting with the action.

For a finite set `S` of steps with sizes `kk s ∈ [1, r-1]` and angles `θ s ∈ (0, π)`, the point
`pt ⟨s, A⟩` (for `#A = kk s`) is the normalization of the matrix whose row `i` is
`c_i (cos θ, sin θ)`, with `c_i = r - k` on `A` and `-k` off `A`.

* `actV`, `JV`, `inner_JV_self`, `norm_JV`, `JV_actV`;
* `pt`, `norm_pt`, `pt_injective`, `pt_perm`.
-/

noncomputable section

open Finset Real

namespace AdmissiblePrescribable.AKS

variable {r : ℕ}

/-- `ℝ^{r × 2}` with the Euclidean norm. -/
abbrev EE (r : ℕ) := EuclideanSpace ℝ (Fin r × Fin 2)

/-- `V`: zero column sums. -/
def Vsub (r : ℕ) : Submodule ℝ (EE r) where
  carrier := {x | ∀ k, ∑ i, x (i, k) = 0}
  add_mem' {x y} hx hy k := by simp [Finset.sum_add_distrib, hx k, hy k]
  zero_mem' k := by simp
  smul_mem' c x hx k := by simp [← Finset.mul_sum, hx k]

/-- `V = W_r ⊕ W_r`. -/
abbrev VV (r : ℕ) := ↥(Vsub r)

theorem inner_EE (x y : EE r) : @inner ℝ _ _ x y = ∑ ik, x ik * y ik := by
  simp [PiLp.inner_apply, mul_comm]

theorem inner_VV (x y : VV r) : @inner ℝ _ _ x y = ∑ ik, (x : EE r) ik * (y : EE r) ik := by
  rw [Submodule.coe_inner, inner_EE]

theorem norm_sq_VV (x : VV r) : ‖x‖ ^ 2 = ∑ ik, (x : EE r) ik ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_VV]
  simp [sq]

theorem VV_ext {x y : VV r} (h : ∀ ik, (x : EE r) ik = (y : EE r) ik) : x = y :=
  Subtype.ext (PiLp.ext h)

/-! ## The action -/

/-- Row permutation on `ℝ^{r × 2}`. -/
def actE (σ : Equiv.Perm (Fin r)) (x : EE r) : EE r :=
  WithLp.toLp 2 fun ik => x (σ⁻¹ ik.1, ik.2)

@[simp] theorem actE_apply (σ : Equiv.Perm (Fin r)) (x : EE r) (ik : Fin r × Fin 2) :
    actE σ x ik = x (σ⁻¹ ik.1, ik.2) := rfl

theorem actE_mem (σ : Equiv.Perm (Fin r)) {x : EE r} (hx : x ∈ Vsub r) : actE σ x ∈ Vsub r := by
  intro k
  simp only [actE_apply]
  rw [← hx k]
  exact Equiv.sum_comp σ⁻¹ (fun i => x (i, k))

/-- The action on `V` as a linear map. -/
def actVlin (σ : Equiv.Perm (Fin r)) : VV r →ₗ[ℝ] VV r where
  toFun x := ⟨actE σ x, actE_mem σ x.2⟩
  map_add' x y := VV_ext fun ik => by simp
  map_smul' c x := VV_ext fun ik => by simp

@[simp] theorem actVlin_apply (σ : Equiv.Perm (Fin r)) (x : VV r) (ik : Fin r × Fin 2) :
    ((actVlin σ x : VV r) : EE r) ik = (x : EE r) (σ⁻¹ ik.1, ik.2) := rfl

theorem actVlin_mul (σ τ : Equiv.Perm (Fin r)) (x : VV r) :
    actVlin (σ * τ) x = actVlin σ (actVlin τ x) :=
  VV_ext fun _ => rfl

theorem actVlin_one (x : VV r) : actVlin 1 x = x := VV_ext fun _ => rfl

theorem norm_actVlin (σ : Equiv.Perm (Fin r)) (x : VV r) : ‖actVlin σ x‖ = ‖x‖ := by
  have h : ‖actVlin σ x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [norm_sq_VV, norm_sq_VV]
    simp only [actVlin_apply]
    exact Fintype.sum_equiv ((Equiv.prodCongr σ⁻¹ (Equiv.refl _))) _ _ fun ik => rfl
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h

/-- The action on `V` as a linear isometry equivalence. -/
def actV (σ : Equiv.Perm (Fin r)) : VV r ≃ₗᵢ[ℝ] VV r where
  toLinearEquiv := LinearEquiv.ofLinearMap (actVlin σ) (actVlin σ⁻¹)
    (LinearMap.ext fun x => by simp [← actVlin_mul, actVlin_one])
    (LinearMap.ext fun x => by simp [← actVlin_mul, actVlin_one])
  norm_map' := norm_actVlin σ

@[simp] theorem actV_apply (σ : Equiv.Perm (Fin r)) (x : VV r) (ik : Fin r × Fin 2) :
    ((actV σ x : VV r) : EE r) ik = (x : EE r) (σ⁻¹ ik.1, ik.2) := rfl

theorem actV_mul (σ τ : Equiv.Perm (Fin r)) (x : VV r) : actV (σ * τ) x = actV σ (actV τ x) :=
  actVlin_mul σ τ x

theorem actV_one (x : VV r) : actV 1 x = x := actVlin_one x

/-! ## The complex structure `J` -/

/-- `J (u, v) = (-v, u)` on `ℝ^{r × 2}`. -/
def JE (x : EE r) : EE r :=
  WithLp.toLp 2 fun ik => if ik.2 = 0 then -x (ik.1, 1) else x (ik.1, 0)

theorem JE_mem {x : EE r} (hx : x ∈ Vsub r) : JE x ∈ Vsub r := by
  intro k
  simp only [JE]
  fin_cases k
  · simp [Finset.sum_neg_distrib, hx 1]
  · simp [hx 0]

/-- `J` on `V`. -/
def JVlin : VV r →ₗ[ℝ] VV r where
  toFun x := ⟨JE x, JE_mem x.2⟩
  map_add' x y := VV_ext fun ik => by
    simp only [JE, Submodule.coe_add, PiLp.add_apply]
    split_ifs <;> ring
  map_smul' c x := VV_ext fun ik => by
    simp only [JE, Submodule.coe_smul, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring

/-- `J` as a continuous linear map. -/
def JV (r : ℕ) : VV r →L[ℝ] VV r := LinearMap.toContinuousLinearMap JVlin

theorem JV_apply (x : VV r) (ik : Fin r × Fin 2) :
    ((JV r x : VV r) : EE r) ik = if ik.2 = 0 then -(x : EE r) (ik.1, 1) else (x : EE r) (ik.1, 0) :=
  rfl

theorem inner_JV_self (y : VV r) : @inner ℝ _ _ (JV r y) y = 0 := by
  rw [inner_VV, Fintype.sum_prod_type]
  simp [JV_apply, Fin.sum_univ_two]
  exact Finset.sum_eq_zero fun i _ => by ring

theorem norm_JV (y : VV r) : ‖JV r y‖ = ‖y‖ := by
  have h : ‖JV r y‖ ^ 2 = ‖y‖ ^ 2 := by
    rw [norm_sq_VV, norm_sq_VV, Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp [JV_apply, Fin.sum_univ_two]
    exact Finset.sum_congr rfl fun i _ => by ring
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h

theorem JV_actV (σ : Equiv.Perm (Fin r)) (x : VV r) : JV r (actV σ x) = actV σ (JV r x) :=
  VV_ext fun ik => by simp [JV_apply]


/-! ## The points -/

section Points

variable {S : Type*} (kk : S → ℕ) (θ : S → ℝ)

/-- The index set: a step `s` and a `kk s`-subset `A`. -/
abbrev Idx (r : ℕ) := Σ s : S, {A : Finset (Fin r) // A.card = kk s}

open Classical in
/-- `c_i = r - k` on `A`, `-k` off `A`. -/
def coef (k : ℕ) (A : Finset (Fin r)) (i : Fin r) : ℝ := if i ∈ A then (r : ℝ) - k else -(k : ℝ)

/-- The unnormalized point. -/
def zpt (k : ℕ) (t : ℝ) (A : Finset (Fin r)) : EE r :=
  WithLp.toLp 2 fun ik => coef k A ik.1 * (if ik.2 = 0 then cos t else sin t)

theorem sum_coef {k : ℕ} {A : Finset (Fin r)} (hA : A.card = k) : ∑ i, coef k A i = 0 := by
  classical
  simp only [coef]
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, Finset.filter_mem_eq_inter,
    Finset.univ_inter, hA, Finset.filter_not, Finset.filter_mem_eq_inter, Finset.univ_inter,
    Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hA]
  simp only [nsmul_eq_mul]
  rcases le_or_gt k r with h | h
  · rw [Nat.cast_sub h]; ring
  · have : A.card ≤ r := by simpa using Finset.card_le_univ A
    omega

theorem zpt_mem {k : ℕ} {t : ℝ} {A : Finset (Fin r)} (hA : A.card = k) : zpt k t A ∈ Vsub r := by
  intro j
  simp only [zpt, PiLp.toLp_apply]
  have h := sum_coef (r := r) hA
  calc _ = (∑ i, coef k A i) * (if j = 0 then cos t else sin t) := by rw [Finset.sum_mul]
    _ = 0 := by rw [h, zero_mul]

theorem sum_coef_sq {k : ℕ} {A : Finset (Fin r)} (hA : A.card = k) (hk : k ≤ r) :
    ∑ i, coef k A i ^ 2 = k * (r - k) * r := by
  classical
  simp only [coef, ite_pow]
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, Finset.filter_mem_eq_inter,
    Finset.univ_inter, hA, Finset.filter_not, Finset.filter_mem_eq_inter, Finset.univ_inter,
    Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hA]
  simp only [nsmul_eq_mul]
  rw [Nat.cast_sub hk]; ring

theorem norm_sq_zpt {k : ℕ} {t : ℝ} {A : Finset (Fin r)} (hA : A.card = k) (hk : k ≤ r) :
    ‖zpt k t A‖ ^ 2 = k * (r - k) * r := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  simp only [zpt, PiLp.toLp_apply, Real.norm_eq_abs, sq_abs, Fin.sum_univ_two, Fin.isValue,
    ite_true, one_ne_zero, ite_false, mul_pow, ← mul_add, cos_sq_add_sin_sq, mul_one]
  exact sum_coef_sq hA hk

/-- The normalization constant `‖z‖ = √(k (r - k) r)`. -/
def nrm (r k : ℕ) : ℝ := Real.sqrt (k * (r - k) * r)

theorem norm_zpt {k : ℕ} {t : ℝ} {A : Finset (Fin r)} (hA : A.card = k) (hk : k ≤ r) :
    ‖zpt k t A‖ = nrm r k := by
  rw [nrm, ← norm_sq_zpt (t := t) hA hk, Real.sqrt_sq (norm_nonneg _)]

theorem nrm_pos {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k < r) : 0 < nrm r k := by
  unfold nrm
  apply Real.sqrt_pos.2
  have h1 : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have h2 : (k : ℝ) < r := by exact_mod_cast hk2
  have : (0 : ℝ) < r - k := by linarith
  exact mul_pos (mul_pos (by linarith) this) (by linarith)

variable {kk θ}

/-- The point `y_{s,A}`, a unit vector of `V`. -/
def pt (p : Idx kk r) : VV r :=
  (nrm r (kk p.1))⁻¹ • ⟨zpt (kk p.1) (θ p.1) p.2.1, zpt_mem p.2.2⟩

theorem pt_apply (p : Idx kk r) (ik : Fin r × Fin 2) :
    ((pt (θ := θ) p : VV r) : EE r) ik =
      (nrm r (kk p.1))⁻¹ * (coef (kk p.1) p.2.1 ik.1 * (if ik.2 = 0 then cos (θ p.1)
        else sin (θ p.1))) := rfl

theorem norm_pt (hk : ∀ s, 1 ≤ kk s ∧ kk s < r) (p : Idx kk r) : ‖pt (θ := θ) p‖ = 1 := by
  have h := norm_zpt (t := θ p.1) p.2.2 (hk p.1).2.le
  have hpos := nrm_pos (hk p.1).1 (hk p.1).2
  rw [pt, norm_smul, norm_inv, Real.norm_of_nonneg hpos.le]
  change _ * ‖zpt (kk p.1) (θ p.1) p.2.1‖ = 1
  rw [h, inv_mul_cancel₀ hpos.ne']

theorem coef_pos_iff {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k < r) {A : Finset (Fin r)} {i : Fin r} :
    0 < coef k A i ↔ i ∈ A := by
  have h1 : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have h2 : (k : ℝ) < r := by exact_mod_cast hk2
  unfold coef
  split_ifs with h
  · simp only [h, iff_true]; linarith
  · simp only [h, iff_false, not_lt]; linarith

theorem pt_injective (hk : ∀ s, 1 ≤ kk s ∧ kk s < r) (hθ : ∀ s, 0 < θ s ∧ θ s < π)
    (hinj : Function.Injective θ) : Function.Injective (pt (kk := kk) (θ := θ) (r := r)) := by
  rintro ⟨s, A, hA⟩ ⟨s', A', hA'⟩ h
  have hc : ∀ ik, ((pt (θ := θ) ⟨s, A, hA⟩ : VV r) : EE r) ik =
      ((pt (θ := θ) ⟨s', A', hA'⟩ : VV r) : EE r) ik := fun ik => by rw [h]
  simp only [pt_apply] at hc
  have hn : ∀ s, 0 < nrm r (kk s) := fun s => nrm_pos (hk s).1 (hk s).2
  have hsin : ∀ s, 0 < sin (θ s) := fun s => sin_pos_of_pos_of_lt_pi (hθ s).1 (hθ s).2
  -- the sign of the second coordinate recovers `A`
  have hAA : A = A' := by
    ext i
    have e := hc (i, 1)
    simp only [Fin.isValue, one_ne_zero, ite_false] at e
    have key : ∀ (t : S) (B : Finset (Fin r)),
        0 < (nrm r (kk t))⁻¹ * (coef (kk t) B i * sin (θ t)) ↔ i ∈ B := fun t B => by
      rw [← coef_pos_iff (hk t).1 (hk t).2]
      constructor
      · intro hpos
        by_contra hneg
        push Not at hneg
        have : (nrm r (kk t))⁻¹ * (coef (kk t) B i * sin (θ t)) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 (hn t).le)
            (mul_nonpos_of_nonpos_of_nonneg hneg (hsin t).le)
        linarith
      · intro hpos
        exact mul_pos (inv_pos.2 (hn t)) (mul_pos hpos (hsin t))
    rw [← key s A, ← key s' A', e]
  subst hAA
  have hkk : kk s = kk s' := hA.symm.trans hA'
  obtain ⟨i, hi⟩ : A.Nonempty := by
    rw [← Finset.card_pos, hA]; exact (hk s).1
  have e := hc (i, 0)
  simp only [Fin.isValue, ite_true, coef, hi] at e
  rw [hkk] at e
  have hne : (nrm r (kk s'))⁻¹ * ((r : ℝ) - kk s') ≠ 0 := by
    have h2 : (kk s' : ℝ) < r := by exact_mod_cast (hk s').2
    exact mul_ne_zero (inv_ne_zero (hn s').ne') (by linarith)
  have hcos : cos (θ s) = cos (θ s') := by
    have : (nrm r (kk s'))⁻¹ * ((r : ℝ) - kk s') * cos (θ s) =
        (nrm r (kk s'))⁻¹ * ((r : ℝ) - kk s') * cos (θ s') := by
      simpa [mul_assoc] using e
    exact mul_left_cancel₀ hne this
  have hθs : θ s = θ s' := Real.injOn_cos ⟨(hθ s).1.le, (hθ s).2.le⟩
    ⟨(hθ s').1.le, (hθ s').2.le⟩ hcos
  have hss := hinj hθs
  subst hss
  rfl

/-- The action of `𝔖_r` on the index set. -/
def permIdx (σ : Equiv.Perm (Fin r)) : Equiv.Perm (Idx kk r) where
  toFun p := ⟨p.1, ⟨p.2.1.map σ.toEmbedding, by rw [Finset.card_map]; exact p.2.2⟩⟩
  invFun p := ⟨p.1, ⟨p.2.1.map σ.symm.toEmbedding, by rw [Finset.card_map]; exact p.2.2⟩⟩
  left_inv p := by
    rcases p with ⟨s, A, hA⟩
    simp only [Finset.map_map]
    congr
    ext i; simp
  right_inv p := by
    rcases p with ⟨s, A, hA⟩
    simp only [Finset.map_map]
    congr
    ext i; simp

theorem pt_perm (σ : Equiv.Perm (Fin r)) (p : Idx kk r) :
    pt (θ := θ) (permIdx σ p) = actV σ (pt (θ := θ) p) := by
  refine VV_ext fun ik => ?_
  rw [actV_apply, pt_apply, pt_apply]
  rcases p with ⟨s, A, hA⟩
  simp only [permIdx, Equiv.coe_fn_mk, coef, Finset.mem_map_equiv]
  rfl

end Points

/-- Finitely many distinct points are `2δ`-separated for some `0 < δ < 1`. -/
theorem exists_sep {ι M : Type*} [Fintype ι] [MetricSpace M] (f : ι → M)
    (hf : Function.Injective f) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ i j, i ≠ j → 2 * δ ≤ dist (f i) (f j) := by
  classical
  by_cases hne : (Finset.univ.offDiag : Finset (ι × ι)).Nonempty
  · obtain ⟨ij, hij, hmin⟩ := Finset.exists_min_image _ (fun ij : ι × ι => dist (f ij.1) (f ij.2))
      hne
    have hij' := Finset.mem_offDiag.1 hij
    have hpos : 0 < dist (f ij.1) (f ij.2) := dist_pos.2 (hf.ne hij'.2.2)
    refine ⟨min (1 / 2) (dist (f ij.1) (f ij.2) / 2), lt_min (by norm_num) (by linarith),
      lt_of_le_of_lt (min_le_left _ _) (by norm_num), fun i j hij2 => ?_⟩
    have := hmin (i, j) (Finset.mem_offDiag.2 ⟨Finset.mem_univ _, Finset.mem_univ _, hij2⟩)
    have h2 := min_le_right (1 / 2 : ℝ) (dist (f ij.1) (f ij.2) / 2)
    linarith
  · refine ⟨1 / 2, by norm_num, by norm_num, fun i j hij => ?_⟩
    exact absurd ⟨(i, j), Finset.mem_offDiag.2 ⟨Finset.mem_univ _, Finset.mem_univ _, hij⟩⟩ hne

end AdmissiblePrescribable.AKS

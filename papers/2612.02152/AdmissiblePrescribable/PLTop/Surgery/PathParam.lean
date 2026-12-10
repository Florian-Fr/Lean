module

public import AdmissiblePrescribable.PLTop.Whitney.BoxPL
public import AdmissiblePrescribable.PLTop.Whitney.Path

@[expose] public section

/-!
# A PL parameter for the two-segment path (C1♭)

The chart `Ξ(b, z) = G(b) + ε₁ · Disp(π(b), z)` of C1♭ needs the path parameter as a function
`π` of the base point `b` near the path `γ = apexPath a c b`: PL, Lipschitz, and `π (γ s) = s` on
`[0, 1]`. With `τ(w) = (b - a) ⬝ (w - a)`, `m = τ(c)`, `T = τ(b)`, and `0 < m < T` (true for `c`
near the midpoint), take

`π(w) = min(τ w, m) / (2m) + (max(τ w, m) - m) / (2 (T - m))`.
-/

noncomputable section

open Set Matrix

namespace AdmissiblePrescribable

variable {q : ℕ}

/-- The dot product with `v`, as a continuous linear functional. -/
def dotL (v : Fin q → ℝ) : (Fin q → ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => v ⬝ᵥ w
      map_add' := dotProduct_add v
      map_smul' := fun c w => dotProduct_smul c v w }

theorem dotL_apply (v w : Fin q → ℝ) : dotL v w = v ⬝ᵥ w := rfl

theorem abs_dotProduct_le (v w : Fin q → ℝ) : |v ⬝ᵥ w| ≤ (∑ i, |v i|) * ‖w‖ := by
  rw [dotProduct, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left ((Real.norm_eq_abs (w i)).symm ▸ norm_le_pi_norm w i)
    (abs_nonneg _)

/-- The path parameter of `apexPath a c b`. -/
def pathParam (a c b : Fin q → ℝ) (w : Fin q → ℝ) : ℝ :=
  min ((b - a) ⬝ᵥ (w - a)) ((b - a) ⬝ᵥ (c - a)) / (2 * ((b - a) ⬝ᵥ (c - a))) +
    (max ((b - a) ⬝ᵥ (w - a)) ((b - a) ⬝ᵥ (c - a)) - (b - a) ⬝ᵥ (c - a)) /
      (2 * ((b - a) ⬝ᵥ (b - a) - (b - a) ⬝ᵥ (c - a)))

theorem pathParam_apexPath {a c b : Fin q → ℝ} (hm : 0 < (b - a) ⬝ᵥ (c - a))
    (hT : (b - a) ⬝ᵥ (c - a) < (b - a) ⬝ᵥ (b - a)) (s : ℝ) :
    pathParam a c b (apexPath a c b s) = s := by
  set m := (b - a) ⬝ᵥ (c - a) with hmdef
  set T := (b - a) ⬝ᵥ (b - a) with hTdef
  have hTm : 0 < T - m := by linarith
  unfold pathParam
  rw [← hmdef, ← hTdef]
  by_cases hs2 : s ≤ 1 / 2
  · have hτ : (b - a) ⬝ᵥ (apexPath a c b s - a) = 2 * s * m := by
      simp only [apexPath, hs2, ↓reduceIte]
      rw [AffineMap.lineMap_apply_module', hmdef]
      rw [show (2 * s) • (c - a) + a - a = (2 * s) • (c - a) by module, dotProduct_smul,
        smul_eq_mul]
    rw [hτ, min_eq_left (by nlinarith), max_eq_right (by nlinarith)]
    field_simp
    ring
  · have hτ : (b - a) ⬝ᵥ (apexPath a c b s - a) = m + (2 * s - 1) * (T - m) := by
      simp only [apexPath, hs2, ↓reduceIte]
      rw [AffineMap.lineMap_apply_module', hmdef, hTdef]
      rw [show (2 * s - 1) • (b - c) + c - a =
          (c - a) + (2 * s - 1) • ((b - a) - (c - a)) by module, dotProduct_add,
        dotProduct_smul, smul_eq_mul, dotProduct_sub (b - a) (b - a) (c - a)]
    have h0 : 0 ≤ (2 * s - 1) * (T - m) := mul_nonneg (by linarith) hTm.le
    rw [hτ, min_eq_right (by linarith), max_eq_left (by linarith)]
    field_simp
    ring

theorem isPL_pathParam (a c b : Fin q → ℝ) :
    TauCeti.IsPiecewiseAffineOn (pathParam a c b) univ := by
  have hτ : TauCeti.IsPiecewiseAffineOn (fun w => (b - a) ⬝ᵥ (w - a)) univ :=
    ((TauCeti.isPiecewiseAffineOn_continuousAffineMap (dotL (b - a)).toContinuousAffineMap
      univ).vadd (TauCeti.isPiecewiseAffineOn_const (-((b - a) ⬝ᵥ a)) _)).congr fun w _ => by
        simp [dotL_apply, sub_eq_add_neg]
  set m := (b - a) ⬝ᵥ (c - a)
  set T := (b - a) ⬝ᵥ (b - a)
  have h1 := Box.pl_const_mul (hτ.min (TauCeti.isPiecewiseAffineOn_const m _)) (2 * m)⁻¹
  have h2 := Box.pl_const_mul ((hτ.max (TauCeti.isPiecewiseAffineOn_const m _)).vadd
    (TauCeti.isPiecewiseAffineOn_const (-m) _)) (2 * (T - m))⁻¹
  refine (h1.vadd h2).congr fun w _ => ?_
  simp only [pathParam]
  rw [div_eq_inv_mul, div_eq_inv_mul, sub_eq_add_neg]
  rfl

/-- `π` is Lipschitz. -/
theorem abs_pathParam_sub_le (a c b : Fin q → ℝ) (w w' : Fin q → ℝ) :
    |pathParam a c b w - pathParam a c b w'| ≤
      (|(2 * ((b - a) ⬝ᵥ (c - a)))⁻¹| +
        |(2 * ((b - a) ⬝ᵥ (b - a) - (b - a) ⬝ᵥ (c - a)))⁻¹|) * (∑ i, |(b - a) i|) * ‖w - w'‖ := by
  set m := (b - a) ⬝ᵥ (c - a)
  set T := (b - a) ⬝ᵥ (b - a)
  set τ := fun w => (b - a) ⬝ᵥ (w - a)
  have hτ : |τ w - τ w'| ≤ (∑ i, |(b - a) i|) * ‖w - w'‖ := by
    simp only [τ, ← dotProduct_sub, sub_sub_sub_cancel_right]
    exact abs_dotProduct_le _ _
  have hmin : |min (τ w) m - min (τ w') m| ≤ |τ w - τ w'| :=
    (abs_min_sub_min_le_max _ _ _ _).trans (max_le le_rfl (by simp))
  have hmax : |max (τ w) m - max (τ w') m| ≤ |τ w - τ w'| :=
    (abs_max_sub_max_le_max _ _ _ _).trans (max_le le_rfl (by simp))
  have e : pathParam a c b w - pathParam a c b w' =
      (2 * m)⁻¹ * (min (τ w) m - min (τ w') m) +
        (2 * (T - m))⁻¹ * (max (τ w) m - max (τ w') m) := by
    simp only [pathParam, τ, m, T]
    ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  have hK := abs_nonneg (2 * m)⁻¹
  have hK' := abs_nonneg (2 * (T - m))⁻¹
  calc |(2 * m)⁻¹| * |min (τ w) m - min (τ w') m| +
        |(2 * (T - m))⁻¹| * |max (τ w) m - max (τ w') m|
      ≤ |(2 * m)⁻¹| * ((∑ i, |(b - a) i|) * ‖w - w'‖) +
        |(2 * (T - m))⁻¹| * ((∑ i, |(b - a) i|) * ‖w - w'‖) := by
        gcongr
        · exact hmin.trans hτ
        · exact hmax.trans hτ
    _ = _ := by ring

theorem continuous_pathParam (a c b : Fin q → ℝ) : Continuous (pathParam a c b) :=
  continuousOn_univ.1 (isPL_pathParam a c b).continuousOn

theorem sq_norm_le_dotProduct_self (v : Fin q → ℝ) : ‖v‖ ^ 2 ≤ v ⬝ᵥ v := by
  have hi : ∀ i, |v i| ≤ Real.sqrt (v ⬝ᵥ v) := by
    intro i
    refine Real.le_sqrt_of_sq_le ?_
    rw [sq_abs, dotProduct, sq]
    exact Finset.single_le_sum (f := fun j => v j * v j) (fun j _ => mul_self_nonneg _)
      (Finset.mem_univ i)
  have h : ‖v‖ ≤ Real.sqrt (v ⬝ᵥ v) :=
    (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => by
      rw [Real.norm_eq_abs]; exact hi i
  have h0 : 0 ≤ v ⬝ᵥ v := by
    rw [dotProduct]; exact Finset.sum_nonneg fun j _ => mul_self_nonneg _
  calc ‖v‖ ^ 2 ≤ Real.sqrt (v ⬝ᵥ v) ^ 2 := by gcongr
    _ = v ⬝ᵥ v := Real.sq_sqrt h0

theorem sum_abs_le_card_mul_norm (v : Fin q → ℝ) : ∑ i, |v i| ≤ q * ‖v‖ := by
  calc ∑ i, |v i| ≤ ∑ _i : Fin q, ‖v‖ := Finset.sum_le_sum fun i _ => by
        rw [← Real.norm_eq_abs]; exact norm_le_pi_norm v i
    _ = q * ‖v‖ := by simp

/-- For an apex near the midpoint, `0 < m < T`. -/
theorem pathParam_ok {a c b : Fin q → ℝ} (hab : a ≠ b)
    (hc : ‖c - midpoint ℝ a b‖ < ‖b - a‖ / (2 * q + 2)) :
    0 < (b - a) ⬝ᵥ (c - a) ∧ (b - a) ⬝ᵥ (c - a) < (b - a) ⬝ᵥ (b - a) := by
  set v := b - a
  have hv : 0 < ‖v‖ := norm_pos_iff.2 (sub_ne_zero.2 hab.symm)
  have hT := sq_norm_le_dotProduct_self v
  have hmid : c - a = (1 / 2 : ℝ) • v + (c - midpoint ℝ a b) := by
    rw [midpoint_eq_smul_add, invOf_eq_inv]; simp only [v]; module
  have he : |v ⬝ᵥ (c - midpoint ℝ a b)| < ‖v‖ ^ 2 / 2 := by
    refine (abs_dotProduct_le _ _).trans_lt ?_
    have h1 := sum_abs_le_card_mul_norm v
    have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    calc (∑ i, |v i|) * ‖c - midpoint ℝ a b‖ ≤ (q * ‖v‖) * ‖c - midpoint ℝ a b‖ :=
          mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      _ ≤ (q * ‖v‖) * (‖v‖ / (2 * q + 2)) :=
          mul_le_mul_of_nonneg_left hc.le (by positivity)
      _ < ‖v‖ ^ 2 / 2 := by
          rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) two_pos]
          nlinarith [mul_pos hv hv]
  rw [hmid, dotProduct_add, dotProduct_smul, smul_eq_mul]
  rw [abs_lt] at he
  constructor <;> nlinarith

end AdmissiblePrescribable

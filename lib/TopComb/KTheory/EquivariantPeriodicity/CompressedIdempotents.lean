module

public import TopComb.KTheory.EquivariantPairs.NearIdempotents

/-!
# Compressions of idempotents to the range of an almost commuting projection

Let `M` be an idempotent and `P = W W'`, `W' W = 1`, a projection in the bounded operators of a
Banach space, and suppose that the commutator `P M - M P` is small. Then the compression `P M P` is
nearly idempotent, and the near idempotent defines an idempotent operator `p` on the source of `W`
(`TopComb.compressedIdem`). The estimates of this file compare `p` with the compression:

* `TopComb.norm_nearIdem_sub_le`: `‖nearIdem t - t‖ ≤ 8 (‖t‖ + ‖1 - t‖) ‖t² - t‖`.
* `TopComb.compressedIdem_comp_self`: `p` is an idempotent.
* `TopComb.eq_zero_of_compression`: the compression of `M` is injective on the range of `p`.
* `TopComb.norm_inverse_compression_sub_le`: if `b` is the inverse of the compression of `M` on the
  range of `p`, then `M W b W' M - M P M` is small.
-/

@[expose] public section

noncomputable section

open Complex Metric Set
open scoped Real

namespace TopComb

open KTheory

/-! ### The distance to the near idempotent -/

section Estimate

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

theorem circleIntegral_partialFractions (t : A) :
    (∮ z in C(0, 1 / 2), (z⁻¹ • t + (z + 1)⁻¹ • (1 - t))) = (2 * π * I : ℂ) • t := by
  have h1 : ∀ z ∈ sphere (0 : ℂ) (1 / 2), z ≠ 0 := fun z hz h ↦ by
    subst h
    norm_num at hz
  have h2 : ∀ z ∈ sphere (0 : ℂ) (1 / 2), z + 1 ≠ 0 := fun z hz h ↦ by
    rw [eq_neg_of_add_eq_zero_left h] at hz
    norm_num at hz
  have i0 : (∮ z in C(0, 1 / 2), z⁻¹) = 2 * π * I := by
    simpa using circleIntegral.integral_sub_center_inv (0 : ℂ) (R := 1 / 2) (by norm_num)
  have i1 : (∮ z in C(0, 1 / 2), (z + 1)⁻¹) = 0 := by
    have h := circleIntegral_sub_inv_swap_of_lt (μ := -1) (r := 1 / 2) (by norm_num) (by norm_num)
    have h' : (∮ z in C(0, 1 / 2), (z + 1)⁻¹) = -∮ z in C(0, 1 / 2), (-1 - z)⁻¹ := by
      rw [← neg_one_smul ℂ (∮ z in C(0, 1 / 2), (-1 - z)⁻¹), ← circleIntegral.integral_smul]
      refine circleIntegral.integral_congr (by norm_num) fun z _ ↦ ?_
      change _ = (-1 : ℂ) • _
      rw [neg_one_smul, ← inv_neg, neg_sub, sub_neg_eq_add]
    rw [h', h, neg_zero]
  have c0 : CircleIntegrable (fun z : ℂ ↦ z⁻¹ • t) 0 (1 / 2) :=
    ((continuousOn_id.inv₀ h1).smul continuousOn_const).circleIntegrable (by norm_num)
  have c1 : CircleIntegrable (fun z : ℂ ↦ (z + 1)⁻¹ • (1 - t)) 0 (1 / 2) :=
    (((continuousOn_id.add continuousOn_const).inv₀ h2).smul
      continuousOn_const).circleIntegrable (by norm_num)
  rw [circleIntegral.integral_add c0 c1, circleIntegral.integral_smul_const,
    circleIntegral.integral_smul_const, i0, i1, zero_smul, add_zero]

/-- The distance of `t` and the near idempotent is bounded by a multiple of `‖t² - t‖`. -/
theorem norm_nearIdem_sub_le {t : A} (ht : ‖t * t - t‖ ≤ 1 / 8) :
    ‖nearIdem t - t‖ ≤ 8 * (‖t‖ + ‖1 - t‖) * ‖t * t - t‖ := by
  set d := t * t - t with hd
  have hu := pencilUnitOn_near (t := t) (ht.trans_lt (by norm_num))
  let S : ℂ → A := fun z ↦ z⁻¹ • t + (z + 1)⁻¹ • (1 - t)
  have hS (z : ℂ) (hz : ‖z‖ = 1 / 2) : ‖S z‖ ≤ 2 * (‖t‖ + ‖1 - t‖) ∧
      ‖(z + 1)⁻¹ - z⁻¹‖ ≤ 4 ∧ z ≠ 0 ∧ z + 1 ≠ 0 := by
    have h0 : z ≠ 0 := norm_ne_zero_iff.1 (by rw [hz]; norm_num)
    have h1 : 1 / 2 ≤ ‖z + 1‖ := by
      have := norm_sub_norm_le (1 : ℂ) (-z)
      rw [norm_one, norm_neg, sub_neg_eq_add, add_comm (1 : ℂ), hz] at this
      linarith
    have h2 : z + 1 ≠ 0 := norm_ne_zero_iff.1 (by linarith)
    have h3 : ‖z⁻¹‖ = 2 := by rw [norm_inv, hz]; norm_num
    have h4 : ‖(z + 1)⁻¹‖ ≤ 2 := by
      rw [norm_inv]
      exact (inv_anti₀ (by norm_num) h1).trans (by norm_num)
    refine ⟨?_, ?_, h0, h2⟩
    · calc ‖S z‖ ≤ ‖z⁻¹‖ * ‖t‖ + ‖(z + 1)⁻¹‖ * ‖1 - t‖ :=
            (norm_add_le _ _).trans (add_le_add (norm_smul_le _ _) (norm_smul_le _ _))
        _ ≤ 2 * ‖t‖ + 2 * ‖1 - t‖ := by rw [h3]; gcongr
        _ = _ := by ring
    · have h5 : (z + 1)⁻¹ - z⁻¹ = -((z + 1)⁻¹ * z⁻¹) := by
        field_simp
        ring
      rw [h5, norm_neg, norm_mul, h3]
      linarith
  -- the inverse of the pencil differs little from its value for an idempotent
  have key (z : ℂ) (hz : ‖z‖ = 1 / 2) :
      ‖pencilInv 1 (1 - t) z * 1 - S z‖ ≤ 16 * (‖t‖ + ‖1 - t‖) * ‖d‖ := by
    obtain ⟨h1, h2, h0, h3⟩ := hS z hz
    set c := (z + 1)⁻¹ - z⁻¹ with hc
    have hz' := hu z (by rw [hz]; norm_num) hz.le
    have h4 : (z • (1 : A) + (1 - t)) * S z = 1 + c • d := by
      have e1 : (z • (1 : A) + (1 - t)) * t = z • t - d := by
        rw [add_mul, sub_mul, smul_mul_assoc, one_mul, hd]
        abel
      have e2 : (z • (1 : A) + (1 - t)) * (1 - t) = (z + 1) • (1 - t) + d := by
        rw [mul_sub, mul_one, e1, add_smul, one_smul, smul_sub]
        abel
      simp only [S]
      rw [mul_add, mul_smul_comm, mul_smul_comm, e1, e2, smul_sub, smul_add, smul_smul, smul_smul,
        inv_mul_cancel₀ h0, inv_mul_cancel₀ h3, one_smul, one_smul, hc, sub_smul]
      abel
    have h5 : S z = pencilInv 1 (1 - t) z + c • (pencilInv 1 (1 - t) z * d) := by
      calc S z = pencilInv 1 (1 - t) z * ((z • (1 : A) + (1 - t)) * S z) := by
            rw [← mul_assoc, pencilInv_mul hz', one_mul]
        _ = _ := by rw [h4, mul_add, mul_one, mul_smul_comm]
    have h6 : ‖c • (pencilInv 1 (1 - t) z * d)‖ ≤ 4 * (‖pencilInv 1 (1 - t) z‖ * ‖d‖) :=
      (norm_smul_le _ _).trans (by gcongr; exact norm_mul_le _ _)
    have h7 : ‖pencilInv 1 (1 - t) z‖ ≤ 2 * ‖S z‖ := by
      have h8 : pencilInv 1 (1 - t) z = S z - c • (pencilInv 1 (1 - t) z * d) :=
        eq_sub_of_add_eq h5.symm
      have h9 : ‖pencilInv 1 (1 - t) z‖ ≤ ‖S z‖ + 4 * (‖pencilInv 1 (1 - t) z‖ * ‖d‖) := by
        conv_lhs => rw [h8]
        exact (norm_sub_le _ _).trans (add_le_add le_rfl h6)
      nlinarith [norm_nonneg (pencilInv 1 (1 - t) z)]
    rw [mul_one, h5, sub_add_cancel_left, norm_neg]
    refine h6.trans ?_
    have h10 : ‖pencilInv 1 (1 - t) z‖ ≤ 4 * (‖t‖ + ‖1 - t‖) := h7.trans (by linarith)
    calc 4 * (‖pencilInv 1 (1 - t) z‖ * ‖d‖) ≤ 4 * (4 * (‖t‖ + ‖1 - t‖) * ‖d‖) := by gcongr
      _ = _ := by ring
  have i1 := circleIntegrable_pencilInv_mul hu (r := 1 / 2) (by norm_num) (by norm_num) le_rfl 1
  have i2 : CircleIntegrable S 0 (1 / 2) := by
    refine ContinuousOn.circleIntegrable (by norm_num) ?_
    have h (z : ℂ) (hz : z ∈ sphere (0 : ℂ) (1 / 2)) := hS z (mem_sphere_zero_iff_norm.1 hz)
    exact ((continuousOn_id.inv₀ fun z hz ↦ (h z hz).2.2.1).smul continuousOn_const).add
      (((continuousOn_id.add continuousOn_const).inv₀ fun z hz ↦ (h z hz).2.2.2).smul
        continuousOn_const)
  have h1 : nearIdem t - t =
      (2 * π * I : ℂ)⁻¹ • ∮ z in C(0, 1 / 2), (pencilInv 1 (1 - t) z * 1 - S z) := by
    rw [circleIntegral.integral_sub i1 i2, circleIntegral_partialFractions, smul_sub, smul_smul,
      inv_mul_cancel₀ KTheory.two_pi_I_ne_zero, one_smul]
    rfl
  rw [h1]
  refine (circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const (by norm_num)
    fun z hz ↦ key z (mem_sphere_zero_iff_norm.1 hz)).trans (le_of_eq ?_)
  ring

end Estimate

/-! ### Compressions -/

section Compression

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- The idempotent on `H` which is given by the near idempotent of the compression `P M P`,
`P = W W'`. -/
def compressedIdem (W : H →L[ℂ] E) (W' : E →L[ℂ] H) (M : E →L[ℂ] E) : H →L[ℂ] H :=
  W' ∘L nearIdem ((W ∘L W') * M * (W ∘L W')) ∘L W

variable {W : H →L[ℂ] E} {W' : E →L[ℂ] H} {M : E →L[ℂ] E} (hW : W' ∘L W = .id ℂ H)
  (hM : M * M = M) {C δ : ℝ} (hC : 1 ≤ C) (hP : ‖W ∘L W'‖ ≤ 2) (hMC : ‖M‖ ≤ C)
  (hδ : ‖(W ∘L W') * M - M * (W ∘L W')‖ ≤ δ)

omit [CompleteSpace E] in
include hW in
theorem compression_mul_self : (W ∘L W') * (W ∘L W') = W ∘L W' := by
  ext x
  exact congrArg W (DFunLike.congr_fun hW (W' x))

section
include hW hM hC hP hMC hδ

omit [CompleteSpace E] in
theorem norm_compression_defect_le :
    ‖(W ∘L W') * M * (W ∘L W') * ((W ∘L W') * M * (W ∘L W')) - (W ∘L W') * M * (W ∘L W')‖ ≤
      4 * C * δ := by
  set P := W ∘L W'
  have hPP : P * P = P := compression_mul_self hW
  have h : P * M * P * (P * M * P) - P * M * P = P * M * (P * M - M * P) * P := by
    have h1 : P * M * P * (P * M * P) = P * M * (P * P) * M * P := by simp only [mul_assoc]
    have h2 : P * M * (M * P) * P = P * (M * M) * (P * P) := by simp only [mul_assoc]
    rw [h1, hPP, mul_sub, sub_mul, h2, hM, hPP]
    simp only [mul_assoc]
  rw [h]
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans hδ
  calc ‖P * M * (P * M - M * P) * P‖ ≤ ‖P‖ * ‖M‖ * ‖P * M - M * P‖ * ‖P‖ := norm_mul₃_le.trans
        (by gcongr; exact norm_mul_le _ _)
    _ ≤ 2 * C * δ * 2 := by gcongr
    _ = _ := by ring

variable (hs : 32 * C * δ ≤ 1)
include hs

theorem norm_nearIdem_compression_sub_le :
    ‖nearIdem ((W ∘L W') * M * (W ∘L W')) - (W ∘L W') * M * (W ∘L W')‖ ≤ 288 * C ^ 2 * δ := by
  have h1 := norm_compression_defect_le hW hM hC hP hMC hδ
  set P := W ∘L W'
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans hδ
  have h2 : ‖P * M * P‖ ≤ 4 * C := calc
    ‖P * M * P‖ ≤ ‖P‖ * ‖M‖ * ‖P‖ := norm_mul₃_le
    _ ≤ 2 * C * 2 := by gcongr
    _ = _ := by ring
  have h3 : ‖(1 : E →L[ℂ] E)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have h4 : ‖1 - P * M * P‖ ≤ 1 + 4 * C := (norm_sub_le _ _).trans (add_le_add h3 h2)
  refine (norm_nearIdem_sub_le (h1.trans (by linarith))).trans ?_
  calc _ ≤ 8 * (4 * C + (1 + 4 * C)) * (4 * C * δ) := by gcongr
    _ ≤ 8 * (9 * C) * (4 * C * δ) := by
        have : 0 ≤ C := by linarith
        gcongr
        linarith
    _ = _ := by ring

/-- The operator `compressedIdem W W' M` is an idempotent. -/
theorem compressedIdem_comp_self :
    compressedIdem W W' M ∘L compressedIdem W W' M = compressedIdem W W' M := by
  have h1 := norm_compression_defect_le hW hM hC hP hMC hδ
  set P := W ∘L W' with hPdef
  have hPP : P * P = P := compression_mul_self hW
  have h2 : ‖P * M * P * (P * M * P) - P * M * P‖ < 1 / 6 := h1.trans_lt (by linarith)
  have h3 := nearIdem_mul_self h2
  -- `2 P - 1` is an involution which commutes with the compression
  let u : E →L[ℂ] E := (2 : ℂ) • P - 1
  have hu : u * u = 1 := by
    simp only [u, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, hPP, one_mul, mul_one]
    module
  have hl : P * (P * M * P) = P * M * P := by rw [← mul_assoc, ← mul_assoc, hPP]
  have hr : P * M * P * P = P * M * P := by rw [mul_assoc, hPP]
  have hu' : u * (P * M * P * u) = P * M * P := by
    have e1 : P * M * P * u = P * M * P := by
      simp only [u, mul_sub, mul_smul_comm, hr, mul_one]
      module
    rw [e1]
    simp only [u, sub_mul, smul_mul_assoc, hl, one_mul]
    module
  have h4 := nearIdem_conj hu hu h2
  rw [hu'] at h4
  have h5 : P * nearIdem (P * M * P) = nearIdem (P * M * P) * P := by
    have h6 : u * nearIdem (P * M * P) = nearIdem (P * M * P) * u := by
      conv_lhs => rw [h4]
      rw [← mul_assoc, ← mul_assoc, hu, one_mul]
    simp only [u, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
      sub_left_inj] at h6
    exact smul_right_injective _ (two_ne_zero (α := ℂ)) h6
  ext x
  have h7 (y : E) : W' (P y) = W' y := DFunLike.congr_fun hW (W' y)
  let q := nearIdem (P * M * P)
  change W' (q (P (q (W x)))) = W' (q (W x))
  have h8 := DFunLike.congr_fun h5 (nearIdem (P * M * P) (W x))
  have h9 := DFunLike.congr_fun h3 (W x)
  change P (q (q (W x))) = q (P (q (W x))) at h8
  change q (q (W x)) = q (W x) at h9
  rw [← h8, h7, h9]

/-- The idempotent `W p W'` is close to the compression `P M P`. -/
theorem norm_conj_compressedIdem_sub_le :
    ‖W ∘L compressedIdem W W' M ∘L W' - (W ∘L W') * M * (W ∘L W')‖ ≤ 1152 * C ^ 2 * δ := by
  have h1 := norm_nearIdem_compression_sub_le hW hM hC hP hMC hδ hs
  set P := W ∘L W' with hPdef
  have hPP : P * P = P := compression_mul_self hW
  have h : W ∘L compressedIdem W W' M ∘L W' - P * M * P =
      P * (nearIdem (P * M * P) - P * M * P) * P := by
    have e1 : P * (P * M * P) * P = P * M * P := by
      rw [← mul_assoc, ← mul_assoc, hPP, mul_assoc, hPP]
    rw [mul_sub, sub_mul, e1]
    rfl
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans hδ
  rw [h]
  calc _ ≤ ‖P‖ * ‖nearIdem (P * M * P) - P * M * P‖ * ‖P‖ := norm_mul₃_le
    _ ≤ 2 * (288 * C ^ 2 * δ) * 2 := by gcongr
    _ = _ := by ring

end

section Inverse

variable (hs : 57600 * C ^ 4 * δ ≤ 1)
include hW hM hC hP hMC hδ hs

theorem compression_bounds : 32 * C * δ ≤ 1 ∧ 0 ≤ δ ∧
    ‖W ∘L compressedIdem W W' M ∘L W'‖ ≤ 5 * C ∧
      (5 * C) * (1152 * C ^ 2 * δ) * (5 * C) ≤ 1 / 2 := by
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans hδ
  have h1 : C ≤ C ^ 4 := le_self_pow₀ hC (by norm_num)
  have h2 : C ^ 2 ≤ C ^ 4 := pow_le_pow_right₀ hC (by norm_num)
  have h3 : C * δ ≤ C ^ 4 * δ := by gcongr
  have h4 : C ^ 2 * δ ≤ C ^ 4 * δ := by gcongr
  have h5 : 32 * C * δ ≤ 1 := by nlinarith [mul_nonneg (by linarith : 0 ≤ C) hδ0]
  refine ⟨h5, hδ0, ?_, by nlinarith⟩
  have h6 := norm_conj_compressedIdem_sub_le hW hM hC hP hMC hδ h5
  have h7 : ‖(W ∘L W') * M * (W ∘L W')‖ ≤ 4 * C := calc
    _ ≤ ‖W ∘L W'‖ * ‖M‖ * ‖W ∘L W'‖ := norm_mul₃_le
    _ ≤ 2 * C * 2 := by gcongr
    _ = _ := by ring
  have h8 := norm_le_norm_add_norm_sub' (W ∘L compressedIdem W W' M ∘L W')
    ((W ∘L W') * M * (W ∘L W'))
  nlinarith [mul_nonneg (sq_nonneg C) hδ0]

/-- The compression of `M` is injective on the range of `p = compressedIdem W W' M`. -/
theorem eq_zero_of_compression {h : H} (hh : compressedIdem W W' M h = h)
    (h0 : compressedIdem W W' M (W' (M (W h))) = 0) : h = 0 := by
  obtain ⟨hs', hδ0, h1, h2⟩ := compression_bounds hW hM hC hP hMC hδ hs
  have h3 := norm_conj_compressedIdem_sub_le hW hM hC hP hMC hδ hs'
  set p := compressedIdem W W' M with hp
  set P := W ∘L W' with hPdef
  have h4 (y : H) : W' (W y) = y := DFunLike.congr_fun hW y
  have h5 : (W ∘L p ∘L W') ((W ∘L p ∘L W' - P * M * P) (W h)) = W h := by
    have e1 : (W ∘L p ∘L W' - P * M * P) (W h) = W h - W (W' (M (W h))) := by
      change W (p (W' (W h))) - W (W' (M (W (W' (W h))))) = _
      rw [h4, hh]
    rw [e1]
    change W (p (W' (W h - W (W' (M (W h)))))) = _
    rw [map_sub, h4, h4, map_sub, hh, h0, sub_zero]
  have h6 : ‖W h‖ ≤ 5 * C * (1152 * C ^ 2 * δ) * ‖W h‖ := calc
    ‖W h‖ = ‖(W ∘L p ∘L W') ((W ∘L p ∘L W' - P * M * P) (W h))‖ := by rw [h5]
    _ ≤ ‖W ∘L p ∘L W'‖ * (‖W ∘L p ∘L W' - P * M * P‖ * ‖W h‖) :=
        (ContinuousLinearMap.le_opNorm _ _).trans
          (by gcongr; exact ContinuousLinearMap.le_opNorm _ _)
    _ ≤ 5 * C * ((1152 * C ^ 2 * δ) * ‖W h‖) := by gcongr
    _ = _ := by ring
  have h7 : 5 * C * (1152 * C ^ 2 * δ) ≤ 1 / 2 := by
    have : 0 ≤ 5 * C * (1152 * C ^ 2 * δ) := by positivity
    nlinarith
  have h8 : ‖W h‖ ≤ 0 := by nlinarith [norm_nonneg (W h)]
  rw [← h4 h, norm_le_zero_iff.1 h8, map_zero]

/-- Let `b` be the inverse of the compression of `M` on the range of `p = compressedIdem W W' M`.
Then the operator `M W b W' M` is close to `M P M`. -/
theorem norm_inverse_compression_sub_le {b : H →L[ℂ] H} (hb : b ∘L compressedIdem W W' M = b)
    (hb' : b ∘L compressedIdem W W' M ∘L (W' ∘L M ∘L W) ∘L compressedIdem W W' M =
      compressedIdem W W' M) :
    ‖M * (W ∘L b ∘L W') * M - M * (W ∘L W') * M‖ ≤ 60000 * C ^ 6 * δ := by
  obtain ⟨hs', hδ0, h1, h2⟩ := compression_bounds hW hM hC hP hMC hδ hs
  have h3 := norm_conj_compressedIdem_sub_le hW hM hC hP hMC hδ hs'
  set p := compressedIdem W W' M with hp
  set P := W ∘L W' with hPdef
  have h4 (y : H) : W' (W y) = y := DFunLike.congr_fun hW y
  set Q := W ∘L p ∘L W' with hQ
  set B := W ∘L b ∘L W' with hB
  have hPP : P * P = P := compression_mul_self hW
  have hBQ : B * Q = B := by
    ext x
    change W (b (W' (W (p (W' x))))) = W (b (W' x))
    rw [h4]
    exact congrArg W (DFunLike.congr_fun hb (W' x))
  have hBT : B * (P * M * P) * Q = Q := by
    ext x
    change W (b (W' (W (W' (M (W (W' (W (p (W' x)))))))))) = W (p (W' x))
    rw [h4, h4]
    have h5 := DFunLike.congr_fun hb' (W' x)
    have h6 := DFunLike.congr_fun hb (W' (M (W (p (W' x)))))
    change b (p (W' (M (W (p (W' x)))))) = p (W' x) at h5
    change b (p (W' (M (W (p (W' x)))))) = b (W' (M (W (p (W' x))))) at h6
    rw [← h6, h5]
  have e1 : B - Q = B * (Q - P * M * P) * Q := by
    have hQQ : B * Q * Q = B := by rw [hBQ, hBQ]
    rw [mul_sub, sub_mul, hQQ, hBT]
  set η := 1152 * C ^ 2 * δ with hη
  have hC0 : 0 ≤ C := by linarith
  have hη0 : 0 ≤ η := by positivity
  have e2 : ‖B - Q‖ ≤ ‖B‖ * η * (5 * C) := by
    rw [e1]
    exact norm_mul₃_le.trans (by gcongr)
  have e3 : ‖B‖ ≤ 10 * C := by
    have h5 := norm_le_norm_add_norm_sub' B Q
    have h6 : η * (5 * C) ≤ 1 / 2 := by
      have : 0 ≤ η * (5 * C) := by positivity
      nlinarith
    nlinarith [norm_nonneg B]
  have e4 : M * (P * M * P) * M - M * P * M = M * P * (M * P - P * M) * M := by
    have h5 : M * P * (P * M) * M = M * (P * P) * (M * M) := by simp only [mul_assoc]
    rw [mul_sub, sub_mul, h5, hPP, hM]
    simp only [mul_assoc]
  have e5 : ‖M * P * (M * P - P * M) * M‖ ≤ C * 2 * δ * C :=
    norm_mul₃_le.trans (by
      rw [norm_sub_rev (M * P)]
      gcongr
      exact (norm_mul_le _ _).trans (by gcongr))
  have e6 : M * B * M - M * P * M = M * (B - Q) * M + M * (Q - P * M * P) * M +
      (M * (P * M * P) * M - M * P * M) := by
    simp only [mul_sub, sub_mul]
    abel
  rw [e6, e4]
  have h6 : C ^ 2 ≤ C ^ 6 := pow_le_pow_right₀ hC (by norm_num)
  have h7 : C ^ 4 ≤ C ^ 6 := pow_le_pow_right₀ hC (by norm_num)
  calc _ ≤ ‖M‖ * ‖B - Q‖ * ‖M‖ + ‖M‖ * ‖Q - P * M * P‖ * ‖M‖ + C * 2 * δ * C :=
        (norm_add₃_le).trans (add_le_add (add_le_add norm_mul₃_le norm_mul₃_le) e5)
    _ ≤ C * (10 * C * η * (5 * C)) * C + C * η * C + C * 2 * δ * C := by
        gcongr
        exact e2.trans (by gcongr)
    _ = 57600 * (C ^ 6 * δ) + 1152 * (C ^ 4 * δ) + 2 * (C ^ 2 * δ) := by rw [hη]; ring
    _ ≤ 57600 * (C ^ 6 * δ) + 1152 * (C ^ 6 * δ) + 2 * (C ^ 6 * δ) := by gcongr
    _ ≤ _ := by nlinarith [mul_nonneg (pow_nonneg hC0 6) hδ0]

end Inverse

end Compression

end TopComb

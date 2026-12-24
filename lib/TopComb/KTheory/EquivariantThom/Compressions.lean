module

public import TopComb.KTheory.EquivariantPeriodicity.CompressedInverse

/-!
# Compressions of idempotents by projections with an arbitrary bound

Let `P = W W'` be a projection of a Banach space onto a finite-dimensional space `H`, and let `M` be
an idempotent operator, with `‖P‖ ≤ C` and `‖M‖ ≤ C`, which almost commutes with `P`. The estimates
for the idempotent `TopComb.compressedIdem W W' M` and the operator `TopComb.compressedInv W W' M`
on `H` in `TopComb.KTheory.EquivariantPeriodicity.CompressedIdempotents` and
`TopComb.KTheory.EquivariantPeriodicity.CompressedInverse` are stated there for `‖P‖ ≤ 2`. This file
contains the versions for an arbitrary bound `C`.
-/

@[expose] public section

noncomputable section

namespace TopComb.BoundedCompression

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup H] [NormedSpace ℂ H]
  {W : H →L[ℂ] E} {W' : E →L[ℂ] H} {M : E →L[ℂ] E} (hW : W' ∘L W = .id ℂ H)
  (hM : M * M = M) {C δ : ℝ} (hC : 1 ≤ C) (hP : ‖W ∘L W'‖ ≤ C) (hMC : ‖M‖ ≤ C)
  (hδ : ‖(W ∘L W') * M - M * (W ∘L W')‖ ≤ δ)

section
include hW hM hC hP hMC hδ

omit [CompleteSpace E] in
theorem norm_compression_defect_le :
    ‖(W ∘L W') * M * (W ∘L W') * ((W ∘L W') * M * (W ∘L W')) - (W ∘L W') * M * (W ∘L W')‖ ≤
      C ^ 3 * δ := by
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
    _ ≤ C * C * δ * C := by gcongr
    _ = _ := by ring

variable (hs : 8 * C ^ 3 * δ ≤ 1)
include hs

theorem norm_nearIdem_compression_sub_le :
    ‖nearIdem ((W ∘L W') * M * (W ∘L W')) - (W ∘L W') * M * (W ∘L W')‖ ≤ 24 * C ^ 6 * δ := by
  have h1 := norm_compression_defect_le hW hM hC hP hMC hδ
  set P := W ∘L W'
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans hδ
  have hC3 : 1 ≤ C ^ 3 := one_le_pow₀ hC
  have h2 : ‖P * M * P‖ ≤ C ^ 3 := calc
    ‖P * M * P‖ ≤ ‖P‖ * ‖M‖ * ‖P‖ := norm_mul₃_le
    _ ≤ C * C * C := by gcongr
    _ = _ := by ring
  have h3 : ‖(1 : E →L[ℂ] E)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have h4 : ‖1 - P * M * P‖ ≤ 1 + C ^ 3 := (norm_sub_le _ _).trans (add_le_add h3 h2)
  refine (norm_nearIdem_sub_le (h1.trans (by linarith))).trans ?_
  calc _ ≤ 8 * (C ^ 3 + (1 + C ^ 3)) * (C ^ 3 * δ) := by gcongr
    _ ≤ 8 * (3 * C ^ 3) * (C ^ 3 * δ) := by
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
    ‖W ∘L compressedIdem W W' M ∘L W' - (W ∘L W') * M * (W ∘L W')‖ ≤ 24 * C ^ 8 * δ := by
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
    _ ≤ C * (24 * C ^ 6 * δ) * C := by gcongr
    _ = _ := by ring

end

section Inverse

variable (hs : 100 * C ^ 11 * δ ≤ 1)
include hW hM hC hP hMC hδ hs

theorem compression_bounds : 8 * C ^ 3 * δ ≤ 1 ∧ 0 ≤ δ ∧
    ‖W ∘L compressedIdem W W' M ∘L W'‖ ≤ 2 * C ^ 3 ∧
      (2 * C ^ 3) * (24 * C ^ 8 * δ) ≤ 1 / 2 := by
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans hδ
  have h1 : C ^ 3 * δ ≤ C ^ 11 * δ := by
    gcongr
    norm_num
  have h2 : C ^ 8 * δ ≤ C ^ 11 * δ := by
    gcongr
    norm_num
  have h3 : 0 ≤ C ^ 11 * δ := by positivity
  have h5 : 8 * C ^ 3 * δ ≤ 1 := by nlinarith
  have hC3 : 1 ≤ C ^ 3 := one_le_pow₀ hC
  refine ⟨h5, hδ0, ?_, ?_⟩
  · have h6 := norm_conj_compressedIdem_sub_le hW hM hC hP hMC hδ h5
    have h7 : ‖(W ∘L W') * M * (W ∘L W')‖ ≤ C ^ 3 := calc
      _ ≤ ‖W ∘L W'‖ * ‖M‖ * ‖W ∘L W'‖ := norm_mul₃_le
      _ ≤ C * C * C := by gcongr
      _ = _ := by ring
    have h8 := norm_le_norm_add_norm_sub' (W ∘L compressedIdem W W' M ∘L W')
      ((W ∘L W') * M * (W ∘L W'))
    nlinarith
  · calc (2 * C ^ 3) * (24 * C ^ 8 * δ) = 48 * (C ^ 11 * δ) := by ring
      _ ≤ 1 / 2 := by nlinarith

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
  have h6 : ‖W h‖ ≤ 2 * C ^ 3 * (24 * C ^ 8 * δ) * ‖W h‖ := calc
    ‖W h‖ = ‖(W ∘L p ∘L W') ((W ∘L p ∘L W' - P * M * P) (W h))‖ := by rw [h5]
    _ ≤ ‖W ∘L p ∘L W'‖ * (‖W ∘L p ∘L W' - P * M * P‖ * ‖W h‖) :=
        (ContinuousLinearMap.le_opNorm _ _).trans
          (by gcongr; exact ContinuousLinearMap.le_opNorm _ _)
    _ ≤ 2 * C ^ 3 * ((24 * C ^ 8 * δ) * ‖W h‖) := by gcongr
    _ = _ := by ring
  have h7 : 2 * C ^ 3 * (24 * C ^ 8 * δ) ≤ 1 / 2 := h2
  have h8 : ‖W h‖ ≤ 0 := by nlinarith [norm_nonneg (W h)]
  rw [← h4 h, norm_le_zero_iff.1 h8, map_zero]

/-- Let `b` be the inverse of the compression of `M` on the range of `p = compressedIdem W W' M`.
Then the operator `M W b W' M` is close to `M P M`. -/
theorem norm_inverse_compression_sub_le {b : H →L[ℂ] H} (hb : b ∘L compressedIdem W W' M = b)
    (hb' : b ∘L compressedIdem W W' M ∘L (W' ∘L M ∘L W) ∘L compressedIdem W W' M =
      compressedIdem W W' M) :
    ‖M * (W ∘L b ∘L W') * M - M * (W ∘L W') * M‖ ≤ 300 * C ^ 16 * δ := by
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
  set η := 24 * C ^ 8 * δ with hη
  have hC0 : 0 ≤ C := by linarith
  have hη0 : 0 ≤ η := by positivity
  have e2 : ‖B - Q‖ ≤ ‖B‖ * η * (2 * C ^ 3) := by
    rw [e1]
    exact norm_mul₃_le.trans (by gcongr)
  have e3 : ‖B‖ ≤ 4 * C ^ 3 := by
    have h5 := norm_le_norm_add_norm_sub' B Q
    have h6 : ‖B‖ * η * (2 * C ^ 3) ≤ ‖B‖ * (1 / 2) := by
      rw [mul_assoc, mul_comm η]
      gcongr
    linarith
  have e4 : M * (P * M * P) * M - M * P * M = M * P * (M * P - P * M) * M := by
    have h5 : M * P * (P * M) * M = M * (P * P) * (M * M) := by simp only [mul_assoc]
    rw [mul_sub, sub_mul, h5, hPP, hM]
    simp only [mul_assoc]
  have e5 : ‖M * P * (M * P - P * M) * M‖ ≤ C * C * δ * C :=
    norm_mul₃_le.trans (by
      rw [norm_sub_rev (M * P)]
      gcongr
      exact (norm_mul_le _ _).trans (by gcongr))
  have e6 : M * B * M - M * P * M = M * (B - Q) * M + M * (Q - P * M * P) * M +
      (M * (P * M * P) * M - M * P * M) := by
    simp only [mul_sub, sub_mul]
    abel
  rw [e6, e4]
  have h7 : C ^ 10 * δ ≤ C ^ 16 * δ := by
    gcongr
    norm_num
  have h8 : 0 ≤ C ^ 16 * δ := by positivity
  calc _ ≤ ‖M‖ * ‖B - Q‖ * ‖M‖ + ‖M‖ * ‖Q - P * M * P‖ * ‖M‖ + C * C * δ * C :=
        (norm_add₃_le).trans (add_le_add (add_le_add norm_mul₃_le norm_mul₃_le) e5)
    _ ≤ C * (4 * C ^ 3 * η * (2 * C ^ 3)) * C + C * η * C + C * C * δ * C := by
        gcongr
        exact e2.trans (by gcongr)
    _ = 192 * (C ^ 16 * δ) + 24 * (C ^ 10 * δ) + C ^ 3 * δ := by rw [hη]; ring
    _ ≤ 192 * (C ^ 16 * δ) + 24 * (C ^ 16 * δ) + C ^ 16 * δ := by
        gcongr
        norm_num
    _ ≤ _ := by nlinarith

/-! ### The inverse of the compression -/

variable [FiniteDimensional ℂ H]

theorem isUnit_compressedUnit : IsUnit (compressedUnit W W' M) := by
  have hp := compressedIdem_comp_self hW hM hC hP hMC hδ
    (compression_bounds hW hM hC hP hMC hδ hs).1
  set p := compressedIdem W W' M with hpdef
  have hpp (y : H) : p (p y) = p y := DFunLike.congr_fun hp y
  have hinj : Function.Injective (compressedUnit W W' M) := by
    refine (injective_iff_map_eq_zero _).2 fun h h0 ↦ ?_
    have h1 : p (W' (M (W (p h)))) + (h - p h) = 0 := h0
    have h2 : p (W' (M (W (p h)))) = 0 := by
      have h3 := congrArg p h1
      rwa [map_add, map_sub, hpp, hpp, sub_self, add_zero, map_zero] at h3
    have h4 := eq_zero_of_compression hW hM hC hP hMC hδ hs (h := p h) (hpp h) h2
    rwa [h2, h4, zero_add, sub_zero] at h1
  refine ContinuousLinearMap.isUnit_iff_bijective.2 ⟨hinj, ?_⟩
  exact LinearMap.surjective_of_injective (f := (compressedUnit W W' M).toLinearMap) hinj

omit [FiniteDimensional ℂ H] in
theorem compressedInv_mul_idem : compressedInv W W' M * compressedIdem W W' M =
    compressedInv W W' M := by
  rw [compressedInv, mul_assoc]
  exact congrArg (_ * ·) (compressedIdem_comp_self hW hM hC hP hMC hδ
    (compression_bounds hW hM hC hP hMC hδ hs).1)

theorem idem_mul_compressedInv : compressedIdem W W' M * compressedInv W W' M =
    compressedInv W W' M := by
  have hp : compressedIdem W W' M * compressedIdem W W' M = compressedIdem W W' M :=
    compressedIdem_comp_self hW hM hC hP hMC hδ (compression_bounds hW hM hC hP hMC hδ hs).1
  have hu := isUnit_compressedUnit hW hM hC hP hMC hδ hs
  have h : compressedIdem W W' M * compressedUnit W W' M =
      compressedUnit W W' M * compressedIdem W W' M := by
    simp only [compressedUnit, mul_add, add_mul, mul_sub, sub_mul, mul_one, one_mul, hp, sub_self]
    simp only [mul_assoc, hp]
    rw [← mul_assoc (compressedIdem W W' M) (compressedIdem W W' M), hp]
  have h1 : compressedIdem W W' M * Ring.inverse (compressedUnit W W' M) =
      Ring.inverse (compressedUnit W W' M) * compressedIdem W W' M := by
    calc _ = Ring.inverse (compressedUnit W W' M) * (compressedUnit W W' M *
          compressedIdem W W' M) * Ring.inverse (compressedUnit W W' M) := by
          rw [← mul_assoc, Ring.inverse_mul_cancel _ hu, one_mul]
      _ = _ := by rw [← h, mul_assoc, mul_assoc, Ring.mul_inverse_cancel _ hu, mul_one]
  rw [compressedInv, ← mul_assoc, h1, mul_assoc, hp]

theorem compressedInv_mul_compression : compressedInv W W' M * (compressedIdem W W' M *
    ((W' ∘L M ∘L W) * compressedIdem W W' M)) = compressedIdem W W' M := by
  have hp : compressedIdem W W' M * compressedIdem W W' M = compressedIdem W W' M :=
    compressedIdem_comp_self hW hM hC hP hMC hδ (compression_bounds hW hM hC hP hMC hδ hs).1
  have hu := isUnit_compressedUnit hW hM hC hP hMC hδ hs
  have h : compressedUnit W W' M * compressedIdem W W' M =
      compressedIdem W W' M * ((W' ∘L M ∘L W) * compressedIdem W W' M) := by
    simp only [compressedUnit, add_mul, sub_mul, one_mul, hp, sub_self, add_zero]
    rw [mul_assoc _ _ (compressedIdem W W' M), hp, mul_assoc]
  rw [compressedInv, mul_assoc, ← mul_assoc (compressedIdem W W' M), hp, ← h, ← mul_assoc,
    Ring.inverse_mul_cancel _ hu, one_mul]

/-- The operator `M W b W' M` for `b = compressedInv W W' M` is close to `M P M`. -/
theorem norm_compressedInv_sub_le :
    ‖M * (W ∘L compressedInv W W' M ∘L W') * M - M * (W ∘L W') * M‖ ≤ 300 * C ^ 16 * δ :=
  norm_inverse_compression_sub_le hW hM hC hP hMC hδ hs
    (compressedInv_mul_idem hW hM hC hP hMC hδ hs)
    (compressedInv_mul_compression hW hM hC hP hMC hδ hs)

end Inverse

end TopComb.BoundedCompression

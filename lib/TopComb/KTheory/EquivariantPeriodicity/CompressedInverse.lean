module

public import TopComb.KTheory.EquivariantPeriodicity.CompressedIdempotents
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# The inverse of the compression of an idempotent

Let `M` be an idempotent operator which almost commutes with a projection `P = W W'` onto a
finite-dimensional space `H`, and let `p` be the idempotent `TopComb.compressedIdem W W' M` of `H`.
The compression `W' M W` is invertible on the range of `p`; `TopComb.compressedInv W W' M` is the
inverse, extended by zero on the kernel of `p`. It is continuous in `M` and compatible with
automorphisms. The operator `M W b W' M` with `b = compressedInv W W' M` is close to `M P M`.
-/

@[expose] public section

noncomputable section

open Filter

namespace TopComb

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- The compression of `M` to the range of the idempotent `p = compressedIdem W W' M`, extended by
the identity on the kernel of `p`. -/
def compressedUnit (W : H →L[ℂ] E) (W' : E →L[ℂ] H) (M : E →L[ℂ] E) : H →L[ℂ] H :=
  compressedIdem W W' M * (W' ∘L M ∘L W) * compressedIdem W W' M + (1 - compressedIdem W W' M)

/-- The inverse of the compression of `M` on the range of the idempotent `compressedIdem W W' M`,
extended by zero. -/
def compressedInv (W : H →L[ℂ] E) (W' : E →L[ℂ] H) (M : E →L[ℂ] E) : H →L[ℂ] H :=
  Ring.inverse (compressedUnit W W' M) * compressedIdem W W' M

section Inverse

variable [FiniteDimensional ℂ H]
  {W : H →L[ℂ] E} {W' : E →L[ℂ] H} {M : E →L[ℂ] E} (hW : W' ∘L W = .id ℂ H)
  (hM : M * M = M) {C δ : ℝ} (hC : 1 ≤ C) (hP : ‖W ∘L W'‖ ≤ 2) (hMC : ‖M‖ ≤ C)
  (hδ : ‖(W ∘L W') * M - M * (W ∘L W')‖ ≤ δ) (hs : 57600 * C ^ 4 * δ ≤ 1)

include hW hM hC hP hMC hδ hs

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
    ‖M * (W ∘L compressedInv W W' M ∘L W') * M - M * (W ∘L W') * M‖ ≤ 60000 * C ^ 6 * δ :=
  norm_inverse_compression_sub_le hW hM hC hP hMC hδ hs
    (compressedInv_mul_idem hW hM hC hP hMC hδ hs)
    (compressedInv_mul_compression hW hM hC hP hMC hδ hs)

end Inverse

/-! ### Automorphisms -/

section Automorphisms

variable {W : H →L[ℂ] E} {W' : E →L[ℂ] H} {M M₂ : E →L[ℂ] E}
  {a a' : E →L[ℂ] E} {r r' : H →L[ℂ] H}

/-- The idempotents `compressedIdem W W' M` are natural for automorphisms. -/
theorem compressedIdem_natural (haa' : a * a' = 1) (ha'a : a' * a = 1)
    (h1 : a ∘L W = W ∘L r) (h2 : r ∘L W' = W' ∘L a) (h3 : M₂ * a = a * M)
    (ht : ‖(W ∘L W') * M * (W ∘L W') * ((W ∘L W') * M * (W ∘L W')) -
      (W ∘L W') * M * (W ∘L W')‖ < 1 / 6) :
    compressedIdem W W' M₂ * r = r * compressedIdem W W' M := by
  set P := W ∘L W' with hP
  have h4 : P * a = a * P := by
    change W ∘L (W' ∘L a) = (a ∘L W) ∘L W'
    rw [← h2, h1]
    rfl
  have h5 : a * (P * M * P * a') = P * M₂ * P := by
    calc a * (P * M * P * a') = (a * P) * M * P * a' := by simp only [mul_assoc]
      _ = P * (a * M) * P * a' := by rw [← h4]; simp only [mul_assoc]
      _ = P * M₂ * (a * P) * a' := by rw [← h3]; simp only [mul_assoc]
      _ = P * M₂ * P * (a * a') := by rw [← h4]; simp only [mul_assoc]
      _ = _ := by rw [haa', mul_one]
  have h6 := nearIdem_conj haa' ha'a ht
  rw [h5] at h6
  have h7 : nearIdem (P * M₂ * P) * a = a * nearIdem (P * M * P) := by
    rw [h6, mul_assoc, mul_assoc, ha'a, mul_one]
  change W' ∘L nearIdem (P * M₂ * P) ∘L (W ∘L r) = (r ∘L W') ∘L nearIdem (P * M * P) ∘L W
  rw [← h1, h2]
  change W' ∘L (nearIdem (P * M₂ * P) * a) ∘L W = W' ∘L (a * nearIdem (P * M * P)) ∘L W
  rw [h7]

omit [CompleteSpace E] in
/-- The operators `compressedInv W W' M` are natural for automorphisms. -/
theorem compressedInv_natural (hrr' : r * r' = 1) (hr'r : r' * r = 1)
    (h1 : a ∘L W = W ∘L r) (h2 : r ∘L W' = W' ∘L a) (h3 : M₂ * a = a * M)
    (hp : compressedIdem W W' M₂ * r = r * compressedIdem W W' M) :
    compressedInv W W' M₂ * r = r * compressedInv W W' M := by
  have h4 : (W' ∘L M₂ ∘L W) * r = r * (W' ∘L M ∘L W) := by
    change W' ∘L M₂ ∘L (W ∘L r) = (r ∘L W') ∘L M ∘L W
    rw [← h1, h2]
    change W' ∘L (M₂ * a) ∘L W = W' ∘L (a * M) ∘L W
    rw [h3]
  have h5 : compressedUnit W W' M₂ * r = r * compressedUnit W W' M := by
    simp only [compressedUnit, add_mul, mul_add, sub_mul, mul_sub, one_mul, mul_one, hp]
    congr 1
    rw [mul_assoc, hp, mul_assoc, ← mul_assoc _ r, h4, ← mul_assoc, ← mul_assoc, hp]
    simp only [mul_assoc]
  have h6 : Ring.inverse (compressedUnit W W' M₂) * r =
      r * Ring.inverse (compressedUnit W W' M) := by
    let u : (H →L[ℂ] H)ˣ := ⟨r, r', hrr', hr'r⟩
    have h7 : compressedUnit W W' M₂ = u * compressedUnit W W' M * ↑u⁻¹ := by
      rw [Units.eq_mul_inv_iff_mul_eq]
      exact h5
    have h8 : Ring.inverse (compressedUnit W W' M₂) =
        u * Ring.inverse (compressedUnit W W' M) * ↑u⁻¹ := by
      by_cases hu : IsUnit (compressedUnit W W' M)
      · obtain ⟨v, hv⟩ := hu
        rw [h7, ← hv, ← Units.val_mul, ← Units.val_mul, Ring.inverse_unit, Ring.inverse_unit,
          mul_inv_rev, mul_inv_rev, inv_inv, Units.val_mul, Units.val_mul, mul_assoc]
      · have hu' : ¬IsUnit (compressedUnit W W' M₂) := fun h ↦ hu (by
          have h9 : compressedUnit W W' M = ↑u⁻¹ * compressedUnit W W' M₂ * u := by
            rw [h7, ← mul_assoc, ← mul_assoc, Units.inv_mul, one_mul, mul_assoc, Units.inv_mul,
              mul_one]
          rw [h9]
          exact (u⁻¹.isUnit.mul h).mul u.isUnit)
        rw [Ring.inverse_non_unit _ hu, Ring.inverse_non_unit _ hu', mul_zero, zero_mul]
    rw [h8, mul_assoc]
    exact congrArg (_ * ·) hr'r |>.trans (mul_one _)
  rw [compressedInv, compressedInv, mul_assoc, hp, ← mul_assoc, h6, mul_assoc]

end Automorphisms

/-! ### Continuity -/

section Continuity

variable {X : Type*} [TopologicalSpace X] {W : H →L[ℂ] E} {W' : E →L[ℂ] H} {M : X → E →L[ℂ] E}

theorem continuous_compressedIdem (hM : Continuous M)
    (ht : ∀ x, ‖(W ∘L W') * M x * (W ∘L W') * ((W ∘L W') * M x * (W ∘L W')) -
      (W ∘L W') * M x * (W ∘L W')‖ < 1 / 6) :
    Continuous fun x ↦ compressedIdem W W' (M x) := by
  have h := continuousOn_nearIdem.comp_continuous
    (f := fun x ↦ (W ∘L W') * M x * (W ∘L W')) (by fun_prop) ht
  exact continuous_const.clm_comp (h.clm_comp continuous_const)

omit [CompleteSpace E] in
theorem continuous_compressedInv [CompleteSpace H] (hM : Continuous M)
    (hp : Continuous fun x ↦ compressedIdem W W' (M x))
    (hu : ∀ x, IsUnit (compressedUnit W W' (M x))) :
    Continuous fun x ↦ compressedInv W W' (M x) := by
  have h1 : Continuous fun x ↦ compressedUnit W W' (M x) := by
    have h2 : Continuous fun x ↦ W' ∘L M x ∘L W :=
      continuous_const.clm_comp (hM.clm_comp continuous_const)
    exact ((hp.mul h2).mul hp).add (continuous_const.sub hp)
  refine Continuous.mul (continuous_iff_continuousAt.2 fun x ↦ ?_) hp
  obtain ⟨v, hv⟩ := hu x
  exact ContinuousAt.comp_of_eq (NormedRing.inverse_continuousAt v) h1.continuousAt hv.symm

end Continuity

end TopComb

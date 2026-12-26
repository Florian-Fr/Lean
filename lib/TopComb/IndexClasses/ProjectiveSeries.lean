module

public import TopComb.IndexClasses.ProjectiveEvaluation

@[expose] public section

/-!
# The index of complex projective spaces and the class of a line bundle

Let `t` be the Euler class of the tautological line bundle of `ℂPᵐ`. The stable class of this bundle
is a power series `f` in `t`, and the same series serves for all `m ≤ M`
(`TopComb.IndexClasses.exists_series`). Since the index of `ℂPᵐ` is `±1` for even `m` and `0` for
odd `m`, the coefficient of `xᵐ` in `f^{-(m+1)}` is `1` for even `m` and `0` for odd `m`
(`TopComb.IndexClasses.coeff_inv_pow_eq`).
-/

noncomputable section

open Set Function Topology Module Filter PowerSeries
open TopComb.FramedManifolds TopComb.BaseBordism TopComb.Geometry
open scoped ContDiff InnerProductSpace LinearAlgebra.Projectivization

namespace TopComb.IndexClasses

variable {m : ℕ}

theorem cupPow_ne_zero_of_le {K : Type} [TopologicalSpace K] {x : AbsH ℝ K 2} {k n : ℕ}
    (hk : k ≤ n) (h : cupPow x n ≠ 0) : cupPow x k ≠ 0 := fun h' ↦ h (by
  rw [← cohomologyCup_cupPow x k (n - k) n (by omega) (by omega), h', map_zero,
    LinearMap.zero_apply])

/-- The index of a form on the multiples of a power. -/
theorem cupIndex_eq_sign_cupPow {K : Type} [TopologicalSpace K] {x : AbsH ℝ K 2} {j n : ℕ}
    (hn : n = j * 2) (h : n + n = (j + j) * 2)
    (hX : ∀ y : AbsH ℝ K (j * 2), ∃! t : ℝ, y = t • cupPow x j)
    (ν : AbsH ℝ K ((j + j) * 2) →ₗ[ℝ] ℝ) :
    cupIndex h ν = SignType.sign (ν (cupPow x (j + j))) := by
  subst hn
  rw [cupIndex_eq_sign h hX, cohomologyCup_cupPow x j j (j + j) rfl]

theorem exists_isUnitClass_op {O : Set (Op (m + 1))} {r : Op (m + 1) → Op (m + 1)}
    {g : C(O, ComplexLines (m + 1))} (H : IsSmoothRetraction O r (lineProj (m + 1)) g) :
    ∃ u : PairH ℝ (Op (m + 1)) {0}ᶜ (m * 2 + (normalR H).rk), IsUnitClass u := by
  have h : m * 2 + (normalR H).rk = 2 * ((m + 1) * (m + 1)) := by
    change m * 2 + 2 * (m * m + m + 1) = _
    ring
  refine exists_isUnitClass (V := Op (m + 1)) (k := m * m + 2 * m) ?_ ?_
  · rw [h]
    ring
  · rw [h, finrank_real_of_complex, ← (LinearMap.toContinuousLinearMap (𝕜 := ℂ)
      (E := ComplexEuclidean (m + 1)) (F' := ComplexEuclidean (m + 1))).finrank_eq,
      finrank_linearMap, finrank_euclideanSpace_fin]

theorem cupPow_tautClass_ne_zero {k : ℕ} (hk : k ≤ m) : cupPow (tautClass m) k ≠ 0 := by
  by_cases hm : m = 0
  · subst hm
    obtain rfl : k = 0 := by omega
    intro h
    obtain ⟨t, -, ht⟩ := existsUnique_smul_one (0 : AbsH ℝ (ComplexLines (0 + 1)) 0)
    have h' : (cohomologyOne : AbsH ℝ (ComplexLines (0 + 1)) 0) = 0 := h
    exact zero_ne_one ((ht 0 (zero_smul ℝ _).symm).trans
      (ht 1 ((congrArg ((1 : ℝ) • ·) h').trans (smul_zero _)).symm).symm)
  · obtain ⟨O, r, g, H⟩ := exists_isSmoothRetraction_lines (m + 1)
    obtain ⟨c, -, h⟩ := exists_isCarrier_lines H hm
    obtain ⟨u, hu⟩ := exists_isUnitClass_op H
    refine cupPow_ne_zero_of_le hk fun h₀ ↦ ?_
    rcases h rfl hu with h₁ | h₁ <;> rw [h₀, map_zero] at h₁ <;> norm_num at h₁

/-- The group `H^{2k}(ℂPᵐ; ℝ)` consists of the multiples of `tᵏ`. -/
theorem existsUnique_smul_cupPow {k : ℕ} (hk : k ≤ m) (x : AbsH ℝ (ComplexLines (m + 1)) (k * 2)) :
    ∃! c : ℝ, x = c • cupPow (tautClass m) k := by
  have hne := cupPow_tautClass_ne_zero hk
  obtain ⟨e⟩ := exists_equiv_absH_lines hk
  have hd : finrank ℝ (AbsH ℝ (ComplexLines (m + 1)) (k * 2)) = 1 := by
    rw [mul_comm k 2, e.finrank_eq, finrank_self]
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' _ hne).1 hd x
  refine ⟨c, hc.symm, fun c' h' ↦ ?_⟩
  exact smul_left_injective ℝ hne (h'.symm.trans hc.symm)

/-- **The coefficients given by the index of the complex projective spaces.** -/
theorem coeff_inv_pow_eq (hm : m ≠ 0) {f : PowerSeries ℝ} (hf : constantCoeff f = 1)
    (hs : HasSeries (ccls (lineProj (m + 1)) isIdempotentElem_lineProj) (tautClass m) f) :
    coeff m (f ^ (m + 1))⁻¹ = if Even m then 1 else 0 := by
  have h₁ := hasSeries_famNormal hf hs m
  have hne := cupPow_tautClass_ne_zero (le_refl m)
  split_ifs with he
  · obtain ⟨O, r, g, H⟩ := exists_isSmoothRetraction_lines (m + 1)
    obtain ⟨c, hc, h⟩ := exists_isCarrier_lines H hm
    obtain ⟨u, hu⟩ := exists_isUnitClass_op H
    have h₂ := hc.cupIndex_lam hu rfl (by
      change m * 2 + 2 ≤ 2 * (m * m + m + 1)
      nlinarith) (m := m) (by ring) he
    rw [cls_normalR, h₁, map_smul, smul_eq_mul] at h₂
    obtain ⟨j, rfl⟩ := he
    rw [cupIndex_eq_sign_cupPow (mul_two j).symm _ (existsUnique_smul_cupPow (by omega))] at h₂
    rcases h rfl hu with h₃ | h₃ <;> rw [h₃] at h₂
    · simpa using h₂.symm
    · simpa using h₂.symm
  · have h₂ := ccls_eq_zero (isIdempotentElem_famNormal (m := m + 1)) (d := m * 2) fun h ↦
      he (even_iff_two_dvd.2 (by omega))
    rw [h₂] at h₁
    exact (smul_eq_zero.1 h₁.symm).resolve_right hne

/-- The series of the tautological bundle. -/
theorem exists_series (M : ℕ) : ∃ f : PowerSeries ℝ, constantCoeff f = 1 ∧
    (∀ k, Odd k → coeff k f = 0) ∧
    HasSeries (ccls (lineProj (M + 1)) isIdempotentElem_lineProj) (tautClass M) f := by
  have h (k : ℕ) : ∃ c : ℝ, (k = 0 → c = 1) ∧ (Odd k → c = 0) ∧
      ccls (lineProj (M + 1)) isIdempotentElem_lineProj (k * 2) = c • cupPow (tautClass M) k := by
    by_cases h₀ : k = 0
    · subst h₀
      refine ⟨1, fun _ ↦ rfl, fun h ↦ absurd h (by simp), ?_⟩
      rw [one_smul]
      exact ccls_zero _
    by_cases ho : Odd k
    · refine ⟨0, fun h ↦ absurd h h₀, fun _ ↦ rfl, ?_⟩
      rw [zero_smul, ccls_eq_zero]
      obtain ⟨j, rfl⟩ := ho
      omega
    by_cases hk : k ≤ M
    · obtain ⟨c, hc, -⟩ := existsUnique_smul_cupPow hk
        (ccls (lineProj (M + 1)) isIdempotentElem_lineProj (k * 2))
      exact ⟨c, fun h ↦ absurd h h₀, fun h ↦ absurd h ho, hc⟩
    · have := subsingleton_absH_lines (m := M) (q := k * 2) (by omega)
      exact ⟨0, fun h ↦ absurd h h₀, fun _ ↦ rfl, Subsingleton.elim _ _⟩
  choose c h₀ h₁ h₂ using h
  exact ⟨.mk c, (coeff_zero_eq_constantCoeff_apply _).symm.trans ((coeff_mk _ _).trans (h₀ 0 rfl)),
    fun k hk ↦ (coeff_mk _ _).trans (h₁ k hk), fun k ↦ by rw [coeff_mk]; exact h₂ k⟩

end TopComb.IndexClasses

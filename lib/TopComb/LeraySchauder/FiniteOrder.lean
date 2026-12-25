module

public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Orthogonal operators near an operator of finite order

Let `V` be a linear isometry of a finite-dimensional Euclidean space and let `p ≥ 1`. There is a
linear isometry `V₀` with `V₀ ^ p = 1` and `‖V - V₀‖ ≤ ‖V ^ p - 1‖`
(`TopComb.LeraySchauder.exists_pow_eq_one_norm_sub_le`). This is a form of Lemma 4.5 of
A. Kushkuley and Z. Balanov, *Geometric Methods in Degree Theory for Equivariant Maps* (1996).

On an eigenspace of the symmetric operator `V + V⁻¹` the isometry `V` acts as multiplication by a
complex number `z` of absolute value one, for a suitable complex structure. There one replaces `z`
by a root of unity `w` with `w ^ p = 1` and `‖z - w‖ ≤ ‖z ^ p - 1‖`.
-/

@[expose] public section

noncomputable section

open Module Complex
open scoped RealInnerProductSpace

namespace TopComb.LeraySchauder

/-- A complex number `z` of absolute value one has a root of unity `w` of order dividing `p` at
distance at most `‖z ^ p - 1‖`. -/
theorem exists_pow_eq_one_norm_sub_le_complex {z : ℂ} (hz : ‖z‖ = 1) {p : ℕ} (hp : p ≠ 0) :
    ∃ w : ℂ, w ^ p = 1 ∧ ‖w‖ = 1 ∧ ‖z - w‖ ≤ ‖z ^ p - 1‖ := by
  set α := arg (z ^ p) with hα
  have hp' : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hp
  have h1 : exp (I * (α : ℝ)) = z ^ p := by
    have := norm_mul_exp_arg_mul_I (z ^ p)
    rwa [norm_pow, hz, one_pow, ofReal_one, one_mul, mul_comm] at this
  have h2 : exp (I * ((α / p : ℝ) : ℂ)) ^ p = z ^ p := by
    rw [← h1, ← exp_nat_mul]
    congr 1
    push_cast
    field_simp
  have h3 : ‖exp (I * ((α / p : ℝ) : ℂ))‖ = 1 := by rw [mul_comm]; exact norm_exp_ofReal_mul_I _
  have h4 : exp (I * ((α / p : ℝ) : ℂ)) ≠ 0 := exp_ne_zero _
  have h5 : z ^ p ≠ 0 := pow_ne_zero _ (norm_pos_iff.1 (hz ▸ one_pos))
  refine ⟨z / exp (I * ((α / p : ℝ) : ℂ)), ?_, ?_, ?_⟩
  · rw [div_pow, h2, div_self h5]
  · rw [norm_div, hz, h3, div_one]
  · have h6 : z - z / exp (I * ((α / p : ℝ) : ℂ)) =
        z / exp (I * ((α / p : ℝ) : ℂ)) * (exp (I * ((α / p : ℝ) : ℂ)) - 1) := by
      rw [mul_sub, div_mul_cancel₀ _ h4, mul_one]
    rw [h6, norm_mul, norm_div, hz, h3, div_one, one_mul, ← h1, norm_exp_I_mul_ofReal_sub_one,
      norm_exp_I_mul_ofReal_sub_one]
    have h7 : |α| ≤ Real.pi := abs_arg_le_pi _
    have h8 : |α / p / 2| ≤ |α / 2| := by
      rw [div_right_comm, abs_div (α / 2), Nat.abs_cast]
      exact div_le_self (abs_nonneg _) (by exact_mod_cast Nat.one_le_iff_ne_zero.2 hp)
    have h9 : |α / 2| ≤ Real.pi / 2 := by
      rw [abs_div, abs_two]; linarith
    have key (y : ℝ) (hy : |y| ≤ Real.pi / 2) : ‖2 * Real.sin y‖ = 2 * Real.sin |y| := by
      rw [norm_mul, Real.norm_two, Real.norm_eq_abs,
        Real.abs_sin_eq_sin_abs_of_abs_le_pi (by linarith [Real.pi_pos])]
    rw [key _ (h8.trans h9), key _ h9]
    exact mul_le_mul_of_nonneg_left (Real.sin_le_sin_of_le_of_le_pi_div_two
      (by linarith [abs_nonneg (α / p / 2), Real.pi_pos]) h9 h8) two_pos.le

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]

section Eigenspace

variable (V : K ≃ₗᵢ[ℝ] K)

/-- The symmetric operator `V + V⁻¹`. -/
private def symPart : K →ₗ[ℝ] K := (V : K →ₗ[ℝ] K) + (V.symm : K →ₗ[ℝ] K)

private theorem symPart_apply (x : K) : symPart V x = V x + V.symm x := rfl

private theorem symPart_isSymmetric : (symPart V).IsSymmetric := fun x y => by
  rw [symPart_apply, symPart_apply, inner_add_left, inner_add_right, V.inner_map_eq_flip,
    V.symm.inner_map_eq_flip, V.symm_symm, add_comm]

/-- On the eigenspace of `V + V⁻¹` for the eigenvalue `2 c` the isometry `V` is close to an
isometry of finite order. -/
private theorem exists_on_eigenspace {c : ℝ} {W : Submodule ℝ K}
    (hW : ∀ x, x ∈ W ↔ V x + V.symm x = (2 * c) • x) (hne : W ≠ ⊥) {p : ℕ} (hp : p ≠ 0) {η : ℝ}
    (hη : η < 2) (hV : ∀ x, ‖V^[p] x - x‖ ≤ η * ‖x‖) :
    ∃ R : K →ₗ[ℝ] K, ∀ x ∈ W, R x ∈ W ∧ ‖R x‖ = ‖x‖ ∧ R^[p] x = x ∧ ‖V x - R x‖ ≤ η * ‖x‖ := by
  have hVW (x : K) (hx : x ∈ W) : V x ∈ W := by
    rw [hW] at hx ⊢
    rw [V.symm_apply_apply, ← map_smul, ← hx, map_add, V.apply_symm_apply]
  have hV2 (x : K) (hx : x ∈ W) : V (V x) = (2 * c) • V x - x := by
    have h := (hW _).1 (hVW x hx)
    rw [V.symm_apply_apply] at h
    exact eq_sub_of_add_eq h
  have hin (x : K) (hx : x ∈ W) : ⟪V x, x⟫ = c * ‖x‖ ^ 2 := by
    have h : ⟪V x + V.symm x, x⟫ = 2 * c * ‖x‖ ^ 2 := by
      rw [(hW x).1 hx, real_inner_smul_left, real_inner_self_eq_norm_sq]
    rw [inner_add_left, V.symm.inner_map_eq_flip, V.symm_symm, real_inner_comm (V x) x] at h
    linarith
  obtain ⟨x₀, hx₀, hx₀0⟩ := W.ne_bot_iff.1 hne
  have hx₀n : 0 < ‖x₀‖ := norm_pos_iff.2 hx₀0
  have hc : c ^ 2 ≤ 1 := by
    have h := abs_real_inner_le_norm (V x₀) x₀
    rw [hin x₀ hx₀, V.norm_map, abs_mul, abs_of_nonneg (sq_nonneg ‖x₀‖), ← sq] at h
    have h1 : |c| ≤ 1 := le_of_mul_le_mul_right (by rwa [one_mul]) (by positivity : 0 < ‖x₀‖ ^ 2)
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg c) h1
  set s := Real.sqrt (1 - c ^ 2) with hs
  have hs2 : s ^ 2 = 1 - c ^ 2 := Real.sq_sqrt (by linarith)
  have hsub (x : K) (hx : x ∈ W) : ‖V x - c • x‖ ^ 2 = s ^ 2 * ‖x‖ ^ 2 := by
    rw [norm_sub_sq_real, V.norm_map, real_inner_smul_right, hin x hx, norm_smul, mul_pow,
      Real.norm_eq_abs, sq_abs, hs2]
    ring
  let z : ℂ := ⟨c, s⟩
  have hz : ‖z‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← normSq_eq_norm_sq, normSq_apply]
    change c * c + s * s = 1 ^ 2
    nlinarith
  by_cases hs0 : s = 0
  · -- `V` is `± 1` on the eigenspace.
    have hVx (x : K) (hx : x ∈ W) : V x = c • x := by
      have h := hsub x hx
      rw [hs0, zero_pow two_ne_zero, zero_mul, sq_eq_zero_iff, norm_eq_zero] at h
      exact sub_eq_zero.1 h
    have hit (n : ℕ) (x : K) (hx : x ∈ W) : V^[n] x = c ^ n • x := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Function.iterate_succ_apply', ih, map_smul, hVx x hx, smul_smul, pow_succ]
    have hc1 : c ^ p = 1 := by
      have h1 : c = 1 ∨ c = -1 := by
        have h2 : (c - 1) * (c + 1) = 0 := by rw [hs0] at hs2; linarith
        exact (mul_eq_zero.1 h2).imp sub_eq_zero.1 eq_neg_of_add_eq_zero_left
      rcases h1 with h1 | h1
      · rw [h1, one_pow]
      · rcases neg_one_pow_eq_or ℝ p with h2 | h2
        · rw [h1, h2]
        · exfalso
          have h3 := hV x₀
          rw [hit p x₀ hx₀, h1, h2, neg_one_smul, ← neg_add', norm_neg, ← two_smul ℝ x₀,
            norm_smul, Real.norm_two] at h3
          exact absurd (le_of_mul_le_mul_right h3 hx₀n) (not_le.2 hη)
    refine ⟨V, fun x hx => ⟨hVW x hx, V.norm_map x, ?_, ?_⟩⟩
    · exact (hit p x hx).trans (by rw [hc1, one_smul])
    · have h := (norm_nonneg _).trans (hV x)
      simpa using h
  · -- The complex structure `J = s⁻¹ (V - c)` on the eigenspace.
    let J : K →ₗ[ℝ] K := s⁻¹ • ((V : K →ₗ[ℝ] K) - c • LinearMap.id)
    have hJa (x : K) : J x = s⁻¹ • (V x - c • x) := rfl
    have hJW (x : K) (hx : x ∈ W) : J x ∈ W :=
      W.smul_mem _ (W.sub_mem (hVW x hx) (W.smul_mem _ hx))
    have hVJ (x : K) : V x = c • x + s • J x := by
      rw [hJa, smul_smul, mul_inv_cancel₀ hs0, one_smul]; abel
    have hJJ (x : K) (hx : x ∈ W) : J (J x) = -x := by
      have h1 : s • J (J x) = s • -x := by
        have h2 : s • J (J x) = V (J x) - c • J x := by rw [hVJ (J x)]; abel
        have h3 : s • (V (J x) - c • J x) = s • (s • -x) := by
          rw [smul_sub, ← map_smul, smul_comm s c, hJa, smul_smul, mul_inv_cancel₀ hs0, one_smul,
            map_sub, map_smul, hV2 x hx, smul_smul, ← sq, hs2]
          module
        rw [h2]
        exact smul_right_injective K hs0 h3
      exact smul_right_injective K hs0 h1
    let M : ℂ → K →ₗ[ℝ] K := fun u => u.re • LinearMap.id + u.im • J
    have hMa (u : ℂ) (x : K) : M u x = u.re • x + u.im • J x := rfl
    have hMW (u : ℂ) (x : K) (hx : x ∈ W) : M u x ∈ W :=
      W.add_mem (W.smul_mem _ hx) (W.smul_mem _ (hJW x hx))
    have hMM (u v : ℂ) (x : K) (hx : x ∈ W) : M u (M v x) = M (u * v) x := by
      simp only [hMa, map_add, map_smul, hJJ x hx, mul_re, mul_im]
      module
    have hMn (u : ℂ) (x : K) (hx : x ∈ W) : ‖M u x‖ = ‖u‖ * ‖x‖ := by
      have h1 : ⟪x, J x⟫ = 0 := by
        rw [hJa, real_inner_smul_right, inner_sub_right, real_inner_comm, hin x hx,
          real_inner_smul_right, real_inner_self_eq_norm_sq, sub_self, mul_zero]
      have h2 : ‖J x‖ ^ 2 = ‖x‖ ^ 2 := by
        rw [hJa, norm_smul, mul_pow, hsub x hx, norm_inv, Real.norm_eq_abs, inv_pow, sq_abs,
          ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hs0), one_mul]
      rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), mul_pow, ← normSq_eq_norm_sq, hMa,
        norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, h1, norm_smul, norm_smul,
        mul_pow, mul_pow, h2, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, normSq_apply]
      ring
    have hMit (u : ℂ) (n : ℕ) (x : K) (hx : x ∈ W) : (M u)^[n] x = M (u ^ n) x := by
      induction n with
      | zero => simp [hMa]
      | succ n ih => rw [Function.iterate_succ_apply', ih, hMM u _ x hx, pow_succ']
    have hVM (x : K) : V x = M z x := hVJ x
    have hVit (n : ℕ) (x : K) (hx : x ∈ W) : V^[n] x = M (z ^ n) x := by
      induction n with
      | zero => simp [hMa]
      | succ n ih => rw [Function.iterate_succ_apply', ih, hVM, hMM z _ x hx, pow_succ']
    have hMs (u v : ℂ) (x : K) : M u x - M v x = M (u - v) x := by
      simp only [hMa, sub_re, sub_im]
      module
    have hM1 (x : K) : M 1 x = x := by simp [hMa]
    have hzp : ‖z ^ p - 1‖ ≤ η := by
      have h := hV x₀
      have h1 : V^[p] x₀ - x₀ = M (z ^ p - 1) x₀ := by rw [hVit p x₀ hx₀, ← hMs, hM1]
      rw [h1, hMn _ x₀ hx₀] at h
      exact le_of_mul_le_mul_right h hx₀n
    obtain ⟨w, hw, hwn, hzw⟩ := exists_pow_eq_one_norm_sub_le_complex hz hp
    refine ⟨M w, fun x hx => ⟨hMW w x hx, ?_, ?_, ?_⟩⟩
    · rw [hMn w x hx, hwn, one_mul]
    · rw [hMit w p x hx, hw, hM1]
    · rw [hVM, hMs, hMn _ x hx]
      exact mul_le_mul_of_nonneg_right (hzw.trans hzp) (norm_nonneg x)

end Eigenspace

private theorem exists_iterate_eq_aux {p : ℕ} (hp : p ≠ 0) {η : ℝ} (hη : η < 2) (n : ℕ) :
    ∀ (K : Type*) [NormedAddCommGroup K] [InnerProductSpace ℝ K] [FiniteDimensional ℝ K]
      (_ : finrank ℝ K = n) (V : K ≃ₗᵢ[ℝ] K) (_ : ∀ x, ‖V^[p] x - x‖ ≤ η * ‖x‖),
      ∃ V₀ : K →ₗᵢ[ℝ] K, (∀ x, V₀^[p] x = x) ∧ ∀ x, ‖V x - V₀ x‖ ≤ η * ‖x‖ := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro K _ _ _ hn V hV
    rcases subsingleton_or_nontrivial K with hK | hK
    · exact ⟨LinearIsometry.id, fun x => Subsingleton.elim _ _, fun x => by
        rw [Subsingleton.elim (V x - _) 0, Subsingleton.elim x 0]; simp⟩
    -- An eigenspace of `V + V⁻¹`.
    have hpos : 0 < finrank ℝ K := finrank_pos
    let i : Fin (finrank ℝ K) := ⟨0, hpos⟩
    let l : ℝ := (symPart_isSymmetric V).eigenvalues rfl i
    let W : Submodule ℝ K := End.eigenspace (symPart V) l
    have hW (x : K) : x ∈ W ↔ V x + V.symm x = (2 * (l / 2)) • x := by
      rw [mul_div_cancel₀ l two_ne_zero, End.mem_eigenspace_iff, symPart_apply]
    have hne : W ≠ ⊥ := fun h => by
      have h1 : (symPart_isSymmetric V).eigenvectorBasis rfl i ∈ W :=
        End.mem_eigenspace_iff.2 ((symPart_isSymmetric V).apply_eigenvectorBasis rfl i)
      rw [h, Submodule.mem_bot] at h1
      exact ((symPart_isSymmetric V).eigenvectorBasis rfl).orthonormal.ne_zero i h1
    obtain ⟨R, hR⟩ := exists_on_eigenspace V hW hne hp hη hV
    -- The orthogonal complement.
    have hVs (x : K) (hx : x ∈ W) : V.symm x ∈ W := by
      rw [hW] at hx ⊢
      rw [V.apply_symm_apply, ← map_smul, ← hx, map_add, V.symm_apply_apply]
    have hVo (x : K) (hx : x ∈ Wᗮ) : V x ∈ Wᗮ := fun w hw => by
      rw [real_inner_comm, V.inner_map_eq_flip]
      exact Submodule.inner_left_of_mem_orthogonal (hVs w hw) hx
    let V'₀ : Wᗮ →ₗᵢ[ℝ] Wᗮ :=
      { toLinearMap := (V : K →ₗ[ℝ] K).restrict hVo
        norm_map' := fun x => V.norm_map x }
    let V' : Wᗮ ≃ₗᵢ[ℝ] Wᗮ := V'₀.toLinearIsometryEquiv rfl
    have hV'a (x : Wᗮ) : (V' x : K) = V x := rfl
    have hV'it (k : ℕ) (x : Wᗮ) : ((V'^[k] x : Wᗮ) : K) = V^[k] x := by
      induction k with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ_apply', hV'a, ih, Function.iterate_succ_apply']
    have hlt : finrank ℝ Wᗮ < n := by
      have h1 := Submodule.finrank_add_finrank_orthogonal W
      have h2 : 0 < finrank ℝ W := by
        have : Nontrivial W := Submodule.nontrivial_iff_ne_bot.2 hne
        exact finrank_pos
      omega
    obtain ⟨T, hT, hTd⟩ := ih _ hlt Wᗮ rfl V' fun x => by
      have := hV x
      rw [← hV'it] at this
      exact this
    -- Assemble the two parts.
    let P : K →ₗ[ℝ] W := W.orthogonalProjectionOnto.toLinearMap
    let P' : K →ₗ[ℝ] Wᗮ := Wᗮ.orthogonalProjectionOnto.toLinearMap
    have hdec (x : K) : (P x : K) + P' x = x :=
      W.starProjection_add_starProjection_orthogonal x
    have hnorm (a : W) (b : Wᗮ) : ‖(a : K) + b‖ ^ 2 = ‖(a : K)‖ ^ 2 + ‖(b : K)‖ ^ 2 := by
      rw [norm_add_sq_real, Submodule.inner_right_of_mem_orthogonal a.2 b.2]; ring
    have huniq (x : K) (a : W) (b : Wᗮ) (h : (a : K) + b = x) : P x = a ∧ P' x = b := by
      have h1 : (P x : K) - a = b - P' x := by
        rw [sub_eq_sub_iff_add_eq_add, hdec, ← h, add_comm]
      have h2 : (P x : K) - a = 0 := by
        have h3 : (P x : K) - a ∈ W := (P x - a).2
        have h4 : (P x : K) - a ∈ Wᗮ := h1 ▸ (b - P' x).2
        exact inner_self_eq_zero.1 (Submodule.inner_right_of_mem_orthogonal h3 h4)
      exact ⟨Subtype.ext (sub_eq_zero.1 h2), (Subtype.ext (sub_eq_zero.1 (h1 ▸ h2))).symm⟩
    let V₀ : K →ₗ[ℝ] K := R ∘ₗ W.subtype ∘ₗ P + Wᗮ.subtype ∘ₗ T.toLinearMap ∘ₗ P'
    have hV₀ (x : K) : V₀ x = R (P x) + T (P' x) := rfl
    have hstep (x : K) : (P (V₀ x) : K) = R (P x) ∧ P' (V₀ x) = T (P' x) := by
      have h := huniq (V₀ x) ⟨R (P x), (hR _ (P x).2).1⟩ (T (P' x)) rfl
      exact ⟨congrArg Subtype.val h.1, h.2⟩
    have hit (k : ℕ) (x : K) : (P (V₀^[k] x) : K) = R^[k] (P x) ∧
        P' (V₀^[k] x) = T^[k] (P' x) := by
      induction k with
      | zero => exact ⟨rfl, rfl⟩
      | succ k ihk =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
          Function.iterate_succ_apply', ← ihk.1, ← ihk.2]
        exact hstep _
    refine ⟨⟨V₀, fun x => ?_⟩, fun x => ?_, fun x => ?_⟩
    · rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
      change ‖R (P x) + T (P' x)‖ ^ 2 = _
      conv_rhs => rw [← hdec x]
      rw [hnorm ⟨R (P x), (hR _ (P x).2).1⟩, hnorm]
      change ‖R (P x)‖ ^ 2 + ‖T (P' x)‖ ^ 2 = _
      rw [(hR _ (P x).2).2.1, T.norm_map]
      rfl
    · change V₀^[p] x = x
      rw [← hdec (V₀^[p] x), (hit p x).1, (hit p x).2, (hR _ (P x).2).2.2.1, hT, hdec]
    · change ‖V x - V₀ x‖ ≤ η * ‖x‖
      have h1 : V x - V₀ x = (V (P x) - R (P x)) + (V' (P' x) - T (P' x) : Wᗮ) := by
        rw [hV₀, Submodule.coe_sub, hV'a]
        conv_lhs => rw [← hdec x, map_add]
        rw [hdec x]
        abel
      have hVP : V (P x) ∈ W := by
        have h2 := (hW _).1 (P x).2
        have h3 : V (P x) = (2 * (l / 2)) • (P x : K) - V.symm (P x) := by
          rw [← h2]; abel
        rw [h3]
        exact W.sub_mem (W.smul_mem _ (P x).2) (hVs _ (P x).2)
      have hη0 : 0 ≤ η := by
        obtain ⟨y, hy⟩ := exists_ne (0 : K)
        exact nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hV y)) (norm_pos_iff.2 hy)
      rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), h1,
        hnorm ⟨V (P x) - R (P x), W.sub_mem hVP (hR _ (P x).2).1⟩, mul_pow]
      conv_rhs => rw [← hdec x, hnorm, mul_add, ← mul_pow, ← mul_pow]
      exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) (hR _ (P x).2).2.2.2 2)
        (pow_le_pow_left₀ (norm_nonneg _) (hTd (P' x)) 2)

/-- **Isometries near an isometry of finite order.** Let `V` be a linear isometry of a
finite-dimensional Euclidean space, `p ≥ 1`, and `‖V ^ p x - x‖ ≤ η ‖x‖` for all `x`. There is a
linear isometry `V₀` with `V₀ ^ p = 1` and `‖V x - V₀ x‖ ≤ η ‖x‖` for all `x`. -/
theorem exists_pow_eq_one_norm_sub_le [FiniteDimensional ℝ K] (V : K ≃ₗᵢ[ℝ] K) {p : ℕ}
    (hp : p ≠ 0) {η : ℝ} (hV : ∀ x, ‖(V ^ p) x - x‖ ≤ η * ‖x‖) :
    ∃ V₀ : K ≃ₗᵢ[ℝ] K, V₀ ^ p = 1 ∧ ∀ x, ‖V x - V₀ x‖ ≤ η * ‖x‖ := by
  have hpow (T : K ≃ₗᵢ[ℝ] K) (n : ℕ) (x : K) : (T ^ n) x = T^[n] x := by
    induction n generalizing x with
    | zero => rfl
    | succ n ih => rw [pow_succ, Function.iterate_succ_apply, ← ih]; rfl
  rcases le_or_gt 2 η with hη | hη
  · refine ⟨1, one_pow p, fun x => ?_⟩
    calc ‖V x - (1 : K ≃ₗᵢ[ℝ] K) x‖ ≤ ‖V x‖ + ‖x‖ := norm_sub_le _ _
      _ = 2 * ‖x‖ := by rw [V.norm_map]; ring
      _ ≤ η * ‖x‖ := mul_le_mul_of_nonneg_right hη (norm_nonneg x)
  · obtain ⟨T, hT, hd⟩ := exists_iterate_eq_aux hp hη _ K rfl V fun x => hpow V p x ▸ hV x
    refine ⟨T.toLinearIsometryEquiv rfl, LinearIsometryEquiv.ext fun x => ?_, hd⟩
    rw [hpow]
    exact hT x

end TopComb.LeraySchauder

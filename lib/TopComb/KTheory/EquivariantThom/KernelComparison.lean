module

public import TopComb.KTheory.EquivariantThom.FibreIntegral
public import TopComb.KTheory.EquivariantThom.SphereQuantization

/-!
# Comparison of the kernels of different degrees

For the kernels `Kₙ(s, t) = C(n + d - 1, d - 1) ⟪s, t⟫ⁿ` on the unit sphere of a hermitian space and
a fixed number `i` the difference of `Kₙ₋ᵢ(s, t)` and `Kₙ(s, t) ⟪t, s⟫ⁱ` converges to zero in the
`L¹`-norm (`TopComb.EquivariantThom.kernelNull_line`).
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter
open scoped ComplexConjugate InnerProductSpace

namespace TopComb.EquivariantThom

open Quantization UnitSphere

variable {X : Type*} {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  [FiniteDimensional ℂ W] [Nontrivial W]

variable (W) in
omit [FiniteDimensional ℂ W] [Nontrivial W] in
theorem polyDim_add_le (m i : ℕ) : (polyDim W (m + i) : ℝ) ≤
    (1 + projDim W / (m + 1)) ^ i * polyDim W m := by
  induction i with
  | zero => simp
  | succ i ih =>
    have h1 : (m + i + 1) * (m + i + 1 + projDim W).choose (projDim W) =
        (m + i + 1 + projDim W) * (m + i + projDim W).choose (projDim W) := by
      have h2 := Nat.add_one_mul_choose_eq (m + i + projDim W) (m + i)
      rw [Nat.choose_symm_add, show m + i + projDim W + 1 = m + i + 1 + projDim W by omega,
        Nat.choose_symm_add] at h2
      linarith
    have h3 : ((m + i + 1 : ℕ) : ℝ) * polyDim W (m + (i + 1)) =
        (m + i + 1 + projDim W : ℕ) * polyDim W (m + i) := by exact_mod_cast h1
    have h4 : (polyDim W (m + (i + 1)) : ℝ) =
        (1 + projDim W / ((m + i + 1 : ℕ) : ℝ)) * polyDim W (m + i) := by
      have h5 : ((m + i + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero _)
      refine mul_left_cancel₀ h5 (h3.trans ?_)
      rw [← mul_assoc, mul_add, mul_one, mul_div_cancel₀ _ h5]
      push_cast
      ring
    rw [h4, pow_succ', mul_assoc]
    gcongr
    push_cast
    linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]

variable (W) in
omit [FiniteDimensional ℂ W] [Nontrivial W] in
theorem eventually_polyDim_sub_le (i : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, (polyDim W (m + i) : ℝ) - polyDim W m ≤ ε * polyDim W m := by
  have h1 : Tendsto (fun m : ℕ ↦ (1 + (projDim W : ℝ) / (m + 1)) ^ i) atTop (nhds 1) := by
    have h2 := (tendsto_const_div_atTop_nhds_zero_nat (projDim W : ℝ)).comp
      (tendsto_add_atTop_nat 1)
    have h3 := (h2.const_add 1).pow i
    rw [add_zero, one_pow] at h3
    refine h3.congr fun m ↦ ?_
    simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
  filter_upwards [h1.eventually_le_const (show 1 < 1 + ε by linarith)] with m hm
  have h2 := (polyDim_add_le W m i).trans (mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg _))
  linarith

variable (X) in
/-- The difference of the kernels `Kₙ₋ᵢ(s, t)` and `Kₙ(s, t) ⟪t, s⟫ⁱ` converges to zero. -/
theorem kernelNull_line (i : ℕ) : KernelNull fun (n : ℕ) (_ : X) (s t : UnitSphere W) ↦
    kernel (n - i) s t - kernel n s t * ⟪(t : W), (s : W)⟫_ℂ ^ i := by
  have hc : Continuous fun p : UnitSphere W × UnitSphere W ↦ ⟪(p.2 : W), (p.1 : W)⟫_ℂ :=
    (continuous_coe.comp continuous_snd).inner (continuous_coe.comp continuous_fst)
  have hd (n : ℕ) : Continuous fun p : UnitSphere W × UnitSphere W ↦
      kernel (n - i) p.1 p.2 - kernel n p.1 p.2 * ⟪(p.2 : W), (p.1 : W)⟫_ℂ ^ i :=
    (continuous_kernel _).sub ((continuous_kernel n).mul (hc.pow i))
  refine ⟨fun n x s l ↦ ?_, fun l ε hε ↦ ?_⟩
  · have h := (hd n).comp (Continuous.prodMk_right s)
    exact l.continuous_of_finiteDimensional.comp h
  let B : ℝ := 2 ^ projDim W
  have hB : 0 < B := by positivity
  let C := ‖l 1‖ + 1
  have hC : 0 < C := by positivity
  have hF : Continuous fun p : Unit × UnitSphere W × UnitSphere W ↦
      1 - ‖⟪(p.2.1 : W), (p.2.2 : W)⟫_ℂ‖ ^ (2 * i) :=
    continuous_const.sub (((continuous_coe.comp (continuous_fst.comp continuous_snd)).inner
      (continuous_coe.comp (continuous_snd.comp continuous_snd))).norm.pow _)
  have h1 := eventually_integral_kernel_mul_le
    (F := fun (_ : Unit) (s t : UnitSphere W) ↦ 1 - ‖⟪(s : W), (t : W)⟫_ℂ‖ ^ (2 * i)) hF
    (fun _ s t ↦ sub_nonneg.2 (pow_le_one₀ (norm_nonneg _) (norm_inner_le s t)))
    (fun _ s t h ↦ by
      rw [lineProjection_eq_iff_inner.1 (ProjSpace.mk_eq_iff.1 h), one_pow, sub_self])
    (show 0 < ε / (2 * C) by positivity)
  have h2 := eventually_polyDim_sub_le W i (show 0 < ε / (2 * C * B) by positivity)
  filter_upwards [(tendsto_sub_atTop_nat i).eventually (h1.and h2), eventually_ge_atTop i]
    with n ⟨h3, h4⟩ hn _ s
  set m := n - i with hm
  have hn' : n = m + i := by omega
  have h5 (t : UnitSphere W) :
      kernel m s t - kernel n s t * ⟪(t : W), (s : W)⟫_ℂ ^ i =
        kernel m s t * ((1 - ‖⟪(s : W), (t : W)⟫_ℂ‖ ^ (2 * i) : ℝ) : ℂ) -
          ((polyDim W (m + i) - polyDim W m : ℝ) : ℂ) *
            (⟪(s : W), (t : W)⟫_ℂ ^ m * (‖⟪(s : W), (t : W)⟫_ℂ‖ ^ (2 * i) : ℝ)) := by
    have h6 : ((‖⟪(s : W), (t : W)⟫_ℂ‖ ^ (2 * i) : ℝ) : ℂ) =
        ⟪(s : W), (t : W)⟫_ℂ ^ i * ⟪(t : W), (s : W)⟫_ℂ ^ i := by
      rw [← mul_pow, ← inner_conj_symm (t : W) (s : W), Complex.mul_conj,
        Complex.normSq_eq_norm_sq, ← Complex.ofReal_pow, pow_mul]
    rw [Complex.ofReal_sub, h6, kernel_eq, kernel_eq, hn', pow_add]
    push_cast
    ring
  have h7 (t : UnitSphere W) :
      ‖l (kernel m s t - kernel n s t * ⟪(t : W), (s : W)⟫_ℂ ^ i)‖ ≤
        (‖kernel m s t‖ * (1 - ‖⟪(s : W), (t : W)⟫_ℂ‖ ^ (2 * i)) +
          ε / (2 * C * B) * ‖kernel m s t‖) * C := by
    have h8 (z : ℂ) : ‖l z‖ = ‖z‖ * ‖l 1‖ := by
      rw [← norm_mul, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
    have h9 := pow_le_one₀ (n := 2 * i) (norm_nonneg _) (norm_inner_le s t)
    rw [h8, h5]
    refine mul_le_mul ((norm_sub_le _ _).trans (add_le_add ?_ ?_)) (by simp [C])
      (norm_nonneg _) ?_
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.2 h9)]
    · have h10 : 0 ≤ (polyDim W (m + i) : ℝ) - polyDim W m := by
        refine sub_nonneg.2 (Nat.cast_le.2 (Nat.choose_le_choose _ (by omega)))
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg h10,
        Real.norm_of_nonneg (by positivity), kernel_eq, norm_mul, Complex.norm_natCast, ← mul_assoc,
        ← mul_assoc]
      exact (mul_le_of_le_one_right (by positivity) h9).trans
        (mul_le_mul_of_nonneg_right h4 (norm_nonneg _))
    · have := sub_nonneg.2 h9
      positivity
  have hk : Continuous fun t ↦ ‖kernel m s t‖ := (continuous_kernel_right m s).norm
  have hg : Continuous fun t : UnitSphere W ↦ 1 - ‖⟪(s : W), (t : W)⟫_ℂ‖ ^ (2 * i) :=
    continuous_const.sub ((continuous_inner_right s).norm.pow _)
  have i1 : Integrable fun t : UnitSphere W ↦
      ‖kernel m s t‖ * (1 - ‖⟪(s : W), (t : W)⟫_ℂ‖ ^ (2 * i)) :=
    integrable_of_continuous (hk.mul hg)
  have i2 := (integrable_of_continuous hk).const_mul (ε / (2 * C * B))
  calc _ ≤ ∫ t, (‖kernel m s t‖ * (1 - ‖⟪(s : W), (t : W)⟫_ℂ‖ ^ (2 * i)) +
          ε / (2 * C * B) * ‖kernel m s t‖) * C :=
        integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _) ((i1.add i2).mul_const C)
          (.of_forall h7)
    _ = ((∫ t, ‖kernel m s t‖ * (1 - ‖⟪(s : W), (t : W)⟫_ℂ‖ ^ (2 * i))) +
          ε / (2 * C * B) * ∫ t, ‖kernel m s t‖) * C := by
        rw [integral_mul_const, integral_add i1 i2, integral_const_mul]
    _ ≤ (ε / (2 * C) + ε / (2 * C * B) * B) * C := by
        gcongr
        · exact h3 () s
        · exact Quantization.integral_norm_kernel_le m s
    _ = ε := by
        field_simp
        ring

end TopComb.EquivariantThom

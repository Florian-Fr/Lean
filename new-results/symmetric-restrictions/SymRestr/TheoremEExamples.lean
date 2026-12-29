module

public import SymRestr.TheoremDExamples
public import SymRestr.TheoremEAsymptotics
public import Mathlib.Analysis.SpecialFunctions.Choose

/-!
# The coefficient of Theorem E for one form

* `SymRestr.log_complexCountCoeff_one_form`: `log N_ℂ(d; k) ~ d^{k-1}/(k-1)! · log d` for one form
  of degree `d → ∞`, where `k ≥ 2` divides `M_d = C(d+k-1, k-1)`. By
  `SymRestr.dvd_monomialCount_of_coprime` this includes all `d` prime to `k`;
* `SymRestr.complexCountCoeff_lines`: `N_ℂ(d; 2) ~ √(27/π) d^{d-1/2}` for odd `d → ∞`;
* `SymRestr.log_complexCountCoeff_four`: `log N_ℂ(d; 4) ~ 2 log N_ℝ(d)` for odd `d → ∞`.
-/

@[expose] public section

noncomputable section

open Finset Filter Topology Real Asymptotics

namespace SymRestr

/-- If `d` is prime to `k`, then `k` divides `M_d`. -/
theorem dvd_monomialCount_of_coprime {k d : ℕ} (hk : 1 ≤ k) (h : Nat.Coprime k d) :
    k ∣ monomialCount k d := by
  have h1 := Nat.choose_succ_right_eq (d + k - 1) (k - 1)
  rw [Nat.sub_add_cancel hk, show d + k - 1 - (k - 1) = d by omega] at h1
  exact h.dvd_of_dvd_mul_right (h1 ▸ dvd_mul_left _ _)

/-- `M_d = d + 1` for `k = 2`. -/
theorem monomialCount_two (d : ℕ) : monomialCount 2 d = d + 1 := by simp [monomialCount]

/-- For `k = 4` and odd `d`, `M_d = C(d+3, 3)` is divisible by `4`. -/
theorem four_dvd_monomialCount {d : ℕ} (hd : Odd d) : 4 ∣ monomialCount 4 d := by
  obtain ⟨r, rfl⟩ := hd
  exact ⟨_, choose_three_odd r⟩

/-- `M_d ~ d^{k-1}/(k-1)!`. -/
theorem tendsto_monomialCount_div (k : ℕ) (hk : 1 ≤ k) :
    Tendsto (fun d : ℕ => (monomialCount k d : ℝ) /
      ((d : ℝ) ^ (k - 1) / (k - 1).factorial)) atTop (𝓝 1) := by
  have h1 : Tendsto (fun d : ℕ => d + k - 1) atTop atTop := by
    refine tendsto_atTop_mono (fun d => ?_) tendsto_id
    simp only [id]
    omega
  have hne : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (k - 1) / (k - 1).factorial ≠ 0 := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    have : (0 : ℝ) < n := by exact_mod_cast hn
    positivity
  have h2 := ((isEquivalent_iff_tendsto_one hne).1 (isEquivalent_choose (k - 1))).comp h1
  have h3 : Tendsto (fun d : ℕ => (((d + k - 1 : ℕ) : ℝ) / d) ^ (k - 1)) atTop (𝓝 1) := by
    have h4 : Tendsto (fun d : ℕ => 1 + ((k - 1 : ℕ) : ℝ) / d) atTop (𝓝 1) := by
      simpa using (tendsto_const_div_atTop_nhds_zero_nat ((k - 1 : ℕ) : ℝ)).const_add 1
    have h5 := h4.pow (k - 1)
    rw [one_pow] at h5
    refine h5.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with d hd
    have : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
    rw [Nat.add_sub_assoc hk, Nat.cast_add]
    field_simp
  have h6 := h2.mul h3
  rw [mul_one] at h6
  refine h6.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with d hd
  have h7 : (0 : ℝ) < d := by exact_mod_cast hd
  have h8 : (0 : ℝ) < (d + k - 1 : ℕ) := by exact_mod_cast (by omega : 0 < d + k - 1)
  simp only [Function.comp_apply, Pi.div_apply, monomialCount, div_pow]
  field_simp

/-- `a_d / M_d → 1/(k+1)`. -/
theorem tendsto_varA_div (k : ℕ) (hk : 1 ≤ k) :
    Tendsto (fun d : ℕ => varA k d / monomialCount k d) atTop (𝓝 (1 / (k + 1))) := by
  have h1 : Tendsto (fun d : ℕ => (1 - 1 / (d : ℝ)) / (k + 1)) atTop (𝓝 ((1 - 0) / (k + 1))) :=
    ((tendsto_const_div_atTop_nhds_zero_nat 1).const_sub 1).div_const _
  rw [sub_zero] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with d hd
  have h2 : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have h3 : (monomialCount k d : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega)).ne'
  rw [varA]
  field_simp

theorem tendsto_monomialCount_atTop {k : ℕ} (hk : 2 ≤ k) :
    Tendsto (fun d : ℕ => (monomialCount k d : ℝ)) atTop atTop := by
  refine tendsto_atTop_mono (fun d => ?_) tendsto_natCast_atTop_atTop
  have h : d + 1 ≤ monomialCount k d := by
    rw [monomialCount, show d + k - 1 = d + (k - 1) by omega, ← Nat.choose_symm_add]
    calc d + 1 = (d + 1).choose d := by simp
      _ ≤ (d + (k - 1)).choose d := Nat.choose_le_choose d (by omega)
  exact_mod_cast (by omega : d ≤ monomialCount k d)

/-- `a_d → ∞` for `k ≥ 2`. -/
theorem tendsto_varA_atTop {k : ℕ} (hk : 2 ≤ k) : Tendsto (varA k) atTop atTop := by
  have h1 := (tendsto_varA_div k (by omega)).pos_mul_atTop (by positivity)
    (tendsto_monomialCount_atTop hk)
  refine h1.congr fun d => div_mul_cancel₀ _ ?_
  exact_mod_cast (Nat.choose_pos (by omega)).ne'

/-- The degrees `d → ∞` such that `k` divides `M_d`. -/
def dvdToInfty (k : ℕ) : Filter ℕ := atTop ⊓ 𝓟 {d | k ∣ monomialCount k d}

/-- There are arbitrarily large degrees `d` such that `k` divides `M_d`. -/
theorem dvdToInfty_neBot {k : ℕ} (hk : 1 ≤ k) : (dvdToInfty k).NeBot := by
  refine frequently_mem_iff_neBot.1 (frequently_atTop.2 fun N => ⟨N * k + 1, ?_, ?_⟩)
  · nlinarith
  · exact dvd_monomialCount_of_coprime hk (by simp)

/-- **Theorem E for one form.** -/
theorem theorem_E_one_form {k : ℕ} (hk : 2 ≤ k) :
    Tendsto (fun d : ℕ => (complexCountCoeff k (fun _ : Fin 1 => d) : ℝ) /
      complexCountMain k (fun _ : Fin 1 => d)) (dvdToInfty k) (𝓝 1) := by
  have h1 : Tendsto (fun d : ℕ => (⟨1, fun _ => d⟩ : Σ m : ℕ, Fin m → ℕ)) (dvdToInfty k)
      (varAToInfty k) := by
    refine tendsto_inf.2 ⟨tendsto_comap_iff.2 ?_, tendsto_principal.2 ?_⟩
    · refine ((tendsto_varA_atTop hk).mono_left inf_le_left).congr fun d => ?_
      simp [varASum]
    · have h2 : ∀ᶠ d in dvdToInfty k, k ∣ monomialCount k d :=
        (eventually_principal.2 fun _ h => h : ∀ᶠ d in 𝓟 {d | k ∣ monomialCount k d},
          k ∣ monomialCount k d).filter_mono inf_le_right
      filter_upwards [h2, (eventually_ge_atTop 1).filter_mono inf_le_left] with d hd hd1
      exact ⟨fun _ => hd1, by simpa using hd⟩
  refine ((theorem_E_tendsto (by omega)).comp h1).congr fun d => ?_
  rw [Function.comp_apply]

theorem complexCountMain_one_form (k d : ℕ) : complexCountMain k (fun _ : Fin 1 => d) =
    √k * (∏ j ∈ Icc 1 (k - 1), (j.factorial : ℝ)) / (2 * π) ^ (((k : ℝ) - 1) / 2) *
      varA k d ^ (-(((k : ℝ) ^ 2 - 1) / 2)) * (d : ℝ) ^ monomialCount k d := by
  simp [complexCountMain, varASum]

/-- **One form, `d → ∞`.** Let `k ≥ 2`. Then `log N_ℂ(d; k) ~ d^{k-1}/(k-1)! · log d` as `d → ∞`,
for the degrees `d` such that `k` divides `M_d`. -/
theorem log_complexCountCoeff_one_form {k : ℕ} (hk : 2 ≤ k) :
    Tendsto (fun d : ℕ => log (complexCountCoeff k (fun _ : Fin 1 => d) : ℝ) /
      ((d : ℝ) ^ (k - 1) / (k - 1).factorial * log d)) (dvdToInfty k) (𝓝 1) := by
  let y (d : ℕ) : ℝ := (d : ℝ) ^ (k - 1) / (k - 1).factorial
  have hcast : Tendsto (fun d : ℕ => (d : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog : Tendsto (fun d : ℕ => log (d : ℝ)) atTop atTop := tendsto_log_atTop.comp hcast
  have hy : Tendsto y atTop atTop :=
    ((tendsto_pow_atTop (by omega)).comp hcast).atTop_div_const (by positivity)
  have hh : Tendsto (fun d => y d * log d) atTop atTop := hy.atTop_mul_atTop₀ hlog
  have ha := tendsto_varA_atTop hk
  set K : ℝ := √k * (∏ j ∈ Icc 1 (k - 1), (j.factorial : ℝ)) / (2 * π) ^ (((k : ℝ) - 1) / 2) with hK
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hK0 : 0 < K := by positivity
  -- `log a_d` is negligible
  have h1 : Tendsto (fun d => log (varA k d) / (y d * log d)) atTop (𝓝 0) := by
    have h2 : Tendsto (fun d => log (varA k d) / varA k d) atTop (𝓝 0) :=
      isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp ha
    have h3 := ((h2.mul (tendsto_varA_div k (by omega))).mul
      (tendsto_monomialCount_div k (by omega))).mul hlog.inv_tendsto_atTop
    simp only [zero_mul, mul_zero] at h3
    refine h3.congr' ?_
    filter_upwards [ha.eventually_gt_atTop 0] with d hd
    have h4 : (monomialCount k d : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos (by omega)).ne'
    simp only [Pi.inv_apply, y]
    rw [div_eq_mul_inv _ (_ * log (d : ℝ)), mul_inv, div_eq_mul_inv _ (varA k d),
      div_eq_mul_inv (varA k d), div_eq_mul_inv (monomialCount k d : ℝ)]
    have h5 := mul_inv_cancel₀ hd.ne'
    have h6 := mul_inv_cancel₀ h4
    linear_combination (log (varA k d) * ((d : ℝ) ^ (k - 1) / (k - 1).factorial)⁻¹ *
      (log (d : ℝ))⁻¹) * (h5 * (monomialCount k d * (monomialCount k d : ℝ)⁻¹) + h6)
  have h2 : Tendsto (fun d => log K / (y d * log d)) atTop (𝓝 0) := hh.const_div_atTop _
  have h3 := ((h2.sub (h1.const_mul (((k : ℝ) ^ 2 - 1) / 2))).add
    (tendsto_monomialCount_div k (by omega)))
  rw [mul_zero, sub_zero, zero_add] at h3
  have hmain : Tendsto (fun d : ℕ => log (complexCountMain k (fun _ : Fin 1 => d)) /
      (y d * log d)) atTop (𝓝 1) := by
    refine h3.congr' ?_
    filter_upwards [ha.eventually_gt_atTop 0, hlog.eventually_gt_atTop 0, eventually_gt_atTop 0]
      with d hd hl hd0
    have hd0 : (0 : ℝ) < d := by exact_mod_cast hd0
    have hy0 : 0 < y d := by positivity
    rw [complexCountMain_one_form, ← hK, log_mul (by positivity) (by positivity),
      log_mul hK0.ne' (by positivity), log_rpow hd, log_pow]
    change _ + (monomialCount k d : ℝ) / y d = _
    field_simp
    ring
  refine tendsto_log_div_of_quotient (theorem_E_one_form hk) ?_ (hh.mono_left inf_le_left)
    (hmain.mono_left inf_le_left)
  filter_upwards [(ha.eventually_gt_atTop 0).filter_mono inf_le_left,
    (eventually_gt_atTop 0).filter_mono inf_le_left] with d hd hd0
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd0
  rw [complexCountMain_one_form, ← hK]
  positivity

theorem oddToInfty_le {k : ℕ} (h : ∀ d, Odd d → k ∣ monomialCount k d) :
    oddToInfty ≤ dvdToInfty k :=
  inf_le_inf_left _ (principal_mono.2 fun d hd => h d hd)

/-- **Lines.** `N_ℂ(d; 2) ~ √(27/π) d^{d-1/2}` for one form of odd degree `d → ∞`. -/
theorem complexCountCoeff_lines :
    Tendsto (fun d : ℕ => (complexCountCoeff 2 (fun _ : Fin 1 => d) : ℝ) /
      (√(27 / π) * (d : ℝ) ^ ((d : ℝ) - 1 / 2))) oddToInfty (𝓝 1) := by
  have h1 := (theorem_E_one_form (k := 2) le_rfl).mono_left (oddToInfty_le fun d hd => by
    rw [monomialCount_two]
    exact (hd.add_one).two_dvd)
  -- `a_d / d → 1/3`
  have h2 : Tendsto (fun d : ℕ => varA 2 d / d) atTop (𝓝 (1 / 3)) := by
    have h3 : Tendsto (fun d : ℕ => (1 - (1 / (d : ℝ)) ^ 2) / 3) atTop (𝓝 ((1 - 0 ^ 2) / 3)) :=
      (((tendsto_const_div_atTop_nhds_zero_nat 1).pow 2).const_sub 1).div_const _
    rw [show ((1 : ℝ) - 0 ^ 2) / 3 = 1 / 3 by norm_num] at h3
    refine h3.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with d hd
    have h4 : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
    rw [varA, monomialCount_two]
    push_cast
    field_simp
    ring
  have h3 : Tendsto (fun d : ℕ => (varA 2 d / d) ^ (-(3 / 2) : ℝ) / √27) atTop (𝓝 1) := by
    have h4 := (h2.rpow_const (p := (-(3 / 2) : ℝ)) (.inl (by norm_num))).div_const √27
    have h5 : ((1 / 3 : ℝ)) ^ (-(3 / 2) : ℝ) / √27 = 1 := by
      rw [one_div, inv_rpow (by norm_num), rpow_neg (by norm_num), inv_inv, sqrt_eq_rpow,
        show (27 : ℝ) = 3 ^ (3 : ℝ) by norm_num, ← rpow_mul (by norm_num),
        show (3 : ℝ) * (1 / 2) = 3 / 2 by norm_num, div_self (by positivity)]
    rwa [h5] at h4
  have h4 := h1.mul (h3.mono_left inf_le_left)
  rw [mul_one] at h4
  refine h4.congr' ?_
  filter_upwards [((tendsto_varA_atTop (k := 2) le_rfl).eventually_gt_atTop 0).filter_mono
    inf_le_left, (eventually_gt_atTop 0).filter_mono inf_le_left] with d ha hd
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have h5 : complexCountMain 2 (fun _ : Fin 1 => d) =
      (√π)⁻¹ * varA 2 d ^ (-(3 / 2) : ℝ) * (d : ℝ) ^ (d + 1) := by
    rw [complexCountMain_one_form, monomialCount_two]
    have h6 : ((2 : ℕ) : ℝ) = 2 := by norm_num
    rw [h6, show ((2 : ℝ) - 1) / 2 = 1 / 2 by norm_num, ← sqrt_eq_rpow, sqrt_mul (by norm_num),
      show -(((2 : ℝ) ^ 2 - 1) / 2) = -(3 / 2) by norm_num]
    have h7 : √(2 : ℝ) ≠ 0 := by positivity
    have h8 : √π ≠ 0 := by positivity
    simp only [Nat.add_one_sub_one, Icc_self, prod_singleton, Nat.factorial]
    field_simp
    simp
  have h6 : (d : ℝ) ^ (d + 1) = (d : ℝ) ^ ((d : ℝ) - 1 / 2) * (d : ℝ) ^ (3 / 2 : ℝ) := by
    rw [← rpow_add hd0, ← rpow_natCast]
    congr 1
    push_cast
    ring
  have h7 : √(27 / π) = √27 * (√π)⁻¹ := by rw [sqrt_div (by norm_num), div_eq_mul_inv]
  rw [h5, h6, h7, div_rpow ha.le hd0.le, rpow_neg hd0.le]
  have h8 : varA 2 d ^ (-(3 / 2) : ℝ) ≠ 0 := by positivity
  have h9 : (d : ℝ) ^ (3 / 2 : ℝ) ≠ 0 := by positivity
  have h10 : (d : ℝ) ^ ((d : ℝ) - 1 / 2) ≠ 0 := by positivity
  have h11 : √π ≠ 0 := by positivity
  have h12 : √(27 : ℝ) ≠ 0 := by positivity
  field_simp

/-- **Comparison of the two coefficients.** `log N_ℂ(d; 4) ~ 2 log N_ℝ(d)` for one form of odd
degree `d → ∞`. For odd `d` the number `C(d+3, 3)` is divisible by `4`. -/
theorem log_complexCountCoeff_four :
    Tendsto (fun d : ℕ => log (complexCountCoeff 4 (fun _ : Fin 1 => d) : ℝ) /
      (2 * log (realCountCoeff (fun _ : Fin 1 => d) : ℝ))) oddToInfty (𝓝 1) := by
  have h1 := (log_complexCountCoeff_one_form (k := 4) (by norm_num)).mono_left
    (oddToInfty_le fun d hd => four_dvd_monomialCount hd)
  have h2 := h1.div log_realCountCoeff_one_form one_ne_zero
  rw [div_one] at h2
  refine h2.congr' ?_
  filter_upwards [tendsto_cast_oddToInfty.eventually_gt_atTop 1] with d hd
  have h3 : 0 < log (d : ℝ) := log_pos hd
  have h4 : (0 : ℝ) < d := by linarith
  have h5 : ((4 - 1).factorial : ℝ) = 6 := by norm_num [Nat.factorial]
  simp only [Pi.div_apply, h5, Nat.reduceSub]
  field_simp
  ring

end SymRestr

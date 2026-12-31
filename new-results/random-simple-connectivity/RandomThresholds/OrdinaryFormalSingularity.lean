import RandomThresholds.OrdinarySubcriticalValue
namespace RandomThresholds.OrdinaryFormalSingularity
open Finset PowerSeries
open scoped BigOperators Classical
noncomputable section
open PlanarEnumeration IrredFormalSingularity OrdinarySubcriticalValue

theorem A_derivative : PowerSeries.derivative (R:=ℚ) A=V^6 := by
  let D := PowerSeries.derivative (R:=ℚ)
  have hU := congrArg D brownU_equation
  have hV := congrArg D brownUV
  have hA := congrArg D A_eq
  dsimp only [D] at hU hV hA
  simp only [Derivation.leibniz,derivative_pow,map_sub,derivative_one,zero_sub,
    derivative_X,smul_eq_mul] at hU hV
  have h2 : D (2:PS)=0 := by norm_num [D] 
  simp only [map_add,Derivation.leibniz,derivative_pow,smul_eq_mul] at hA
  change PowerSeries.derivative (R:=ℚ) (2:PS)=0 at h2
  rw [h2,mul_zero,add_zero] at hA
  have hU' : (1-U)^2*(1-4*U)*(D U)=1 := by linear_combination hU
  have hV' : (1-U)*D V=V*D U := by linear_combination hV
  have hA' : (1-U)*D A=(1-4*U)*(D U)*V^3 := by
    linear_combination (1-U)*hA + (3-6*U)*V^2*hV'
  have hA'' : (1-U)^3*D A=V^3 := by
    linear_combination (1-U)^2*hA' + V^3*hU'
  have hcancel : (1-U)^3*V^3=1 := by rw [← mul_pow,brownUV,one_pow]
  calc
    D A = D A*((1-U)^3*V^3) := by rw [hcancel,mul_one]
    _ = ((1-U)^3*D A)*V^3 := by ring
    _ = _ := by rw [hA'']; ring

theorem V_power_nonneg (k n : ℕ) : 0≤(V^k).coeff n := by
  induction k generalizing n with
  | zero => rw [pow_zero,coeff_one]; split_ifs <;> norm_num
  | succ k ih =>
    rw [pow_succ]
    exact coeff_mul_nonneg ih (fun i => (UV_nonneg i).2) n

theorem V_coeff_le_power (k : ℕ) (hk : 0<k) (n : ℕ) :
    V.coeff n≤(V^k).coeff n := by
  have h0 : V.coeff 0=1 := by rw [coeff_zero_eq_constantCoeff_apply,V_const]
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h : k=0
    · subst k
      simp
    · rw [pow_succ]
      exact (ih (by omega)).trans (coeff_mul_right_bound (V_power_nonneg k) (fun i => (UV_nonneg i).2) h0 n)

theorem U_coeff_le_V (n : ℕ) : U.coeff n≤V.coeff n := by
  conv_rhs => rw [V_expand]
  rw [map_add]
  have hh := coeff_mul_right_bound (fun i => (UV_nonneg i).1) (fun i => (UV_nonneg i).2)
    (by rw [coeff_zero_eq_constantCoeff_apply,V_const]) n
  have h1 : 0≤(1:PS).coeff n := by rw [coeff_one]; split_ifs <;> norm_num
  linarith

theorem U_not_summable {z : ℝ} (hz : 27/256<z) : ¬Summable (term U z) := by
  intro hu
  have hz0 : 0<z := by linarith
  have hVcoeff (n : ℕ) : V.coeff n≤U.coeff (n+1) := by
    rw [U_expand,coeff_succ_X_mul]
    exact V_coeff_le_power 3 (by decide) n
  have hv := shifted_summability (fun i => (UV_nonneg i).2) hVcoeff hz0 hu
  have hUV := eval_mul hz0.le (fun n => (UV_nonneg n).1) (fun n => (UV_nonneg n).2) hu hv
  have hVV := eval_mul hz0.le (fun n => (UV_nonneg n).2) (fun n => (UV_nonneg n).2) hv hv
  have hVVV := eval_mul hz0.le (coeff_mul_nonneg (fun n => (UV_nonneg n).2) (fun n => (UV_nonneg n).2))
    (fun n => (UV_nonneg n).2) hVV.1 hv
  have hVVVnonneg := coeff_mul_nonneg
    (coeff_mul_nonneg (fun n => (UV_nonneg n).2) (fun n => (UV_nonneg n).2)) (fun n => (UV_nonneg n).2)
  have hXVVV := eval_mul hz0.le (fun n => by rw [coeff_X]; split_ifs <;> norm_num)
    hVVVnonneg (eval_X z).1 hVVV.1
  have hVexp := congrArg (fun A => value A z) V_expand
  rw [(eval_add (eval_one z).1 hUV.1).2,(eval_one z).2,hUV.2] at hVexp
  have hUexp : value U z = z*(value V z)^3 := by
    rw [U_expand,show V^3=V*V*V by ring,hXVVV.2,(eval_X z).2,hVVV.2,hVV.2]
    ring
  have hnU : 0≤value U z := tsum_nonneg (term_nonneg (fun n => (UV_nonneg n).1) hz0.le)
  have hnV : 1≤value V z := by
    have h := hv.le_tsum 0 (fun n _ => term_nonneg (fun n => (UV_nonneg n).2) hz0.le n)
    simpa [term,value,coeff_zero_eq_constantCoeff_apply,V_const] using h
  have hh : (1-value U z)*value V z=1 := by linarith
  have hu1 : value U z<1 := by nlinarith
  have hz_eq : z = value U z*(1-value U z)^3 := by
    calc
      z = z*((1-value U z)*value V z)^3 := by rw [hh]; ring
      _ = (z*(value V z)^3)*(1-value U z)^3 := by ring
      _ = _ := by rw [← hUexp]
  have hmax : value U z*(1-value U z)^3≤27/256 := by
    have h := mul_nonneg (sq_nonneg (value U z-1/4))
      (show 0≤(1-value U z)^2+(1-value U z)/2+3/16 by nlinarith [sq_nonneg (1-value U z)])
    nlinarith
  linarith

def ordinaryCoeff (n : ℕ) : ℝ := A.coeff n

theorem ordinary_coeff_nonneg (n : ℕ) : 0≤ordinaryCoeff n := by unfold ordinaryCoeff; exact_mod_cast A_nonneg n

theorem ordinary_not_summable {z : ℝ} (hz : 27/256<z) : ¬Summable (term A z) := by
  intro ha
  let b := (z+27/256)/2
  have hb : 27/256<b := by dsimp [b]; linarith
  have hb0 : 0<b := by linarith
  have hbz : b<z := by dsimp [b]; linarith
  have hz0 : 0<z := by linarith
  let a' := fun n : ℕ => ordinaryCoeff (n+1)
  have ha' : Summable (fun n => a' n*z^(n+1)) := by
    exact (summable_nat_add_iff 1).2 ha
  have hd := (Pruning.rootSeries_derivative a' (fun n => ordinary_coeff_nonneg _) hb0 hbz ha').1
  have hD : Summable (term (PowerSeries.derivative (R:=ℚ) A) b) := by
    apply hd.congr
    intro n
    unfold Pruning.rootDerivTerm a' ordinaryCoeff term
    rw [coeff_derivative]
    push_cast
    ring
  rw [A_derivative] at hD
  have hu : Summable (term U b) :=
    Summable.of_nonneg_of_le (term_nonneg (fun n => (UV_nonneg n).1) hb0.le)
      (term_coeff_mono (fun n => (U_coeff_le_V n).trans (V_coeff_le_power 6 (by decide) n)) hb0.le) hD
  exact U_not_summable hb hu

theorem ordinary_finite_mass_gt_one {z : ℝ} (hz : 27/256<z) :
    ∃ N : ℕ,1<∑ n ∈ range N,ordinaryCoeff n*z^(n+1) := by
  by_contra h
  push Not at h
  have hz0 : 0<z := by linarith
  have hs := summable_of_sum_range_le (fun n => mul_nonneg (ordinary_coeff_nonneg n) (pow_nonneg hz0.le (n+1))) h
  have h' := hs.mul_left z⁻¹
  apply ordinary_not_summable hz
  apply h'.congr
  intro n
  unfold ordinaryCoeff term
  rw [pow_succ]
  field_simp

end
end RandomThresholds.OrdinaryFormalSingularity

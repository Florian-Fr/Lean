import RandomThresholds.IrredSubcriticalValue
import RandomThresholds.PlanarEnumerationBrownActual

open Finset PowerSeries
open scoped BigOperators Classical
noncomputable section

namespace RandomThresholds.OrdinarySubcriticalValue
open PlanarEnumeration IrredFormalSingularity IrredSubcriticalValue

abbrev U := brownU
abbrev V := brownV
abbrev A := brownSeries 1

theorem V_expand : V=1+U*V := by linear_combination brownUV

theorem V_const : V.constantCoeff=1 := by
  have h := congrArg (constantCoeff (R:=ℚ)) brownUV
  simpa [brownU_constant] using h

theorem U_expand : U=X*V^3 := by
  calc
    U = U*((1-U)*V)^3 := by rw [brownUV]; ring
    _ = (U*(1-U)^3)*V^3 := by ring
    _ = _ := by rw [brownU_equation]

theorem UV_nonneg (n : ℕ) : 0≤U.coeff n ∧ 0≤V.coeff n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hU : 0≤U.coeff n := by
      cases n with
      | zero => rw [coeff_zero_eq_constantCoeff_apply,brownU_constant]
      | succ m =>
        rw [U_expand,coeff_succ_X_mul,show V^3=V*V*V by ring,coeff_mul]
        apply Finset.sum_nonneg
        intro p hp
        have hp' := Finset.mem_antidiagonal.mp hp
        apply mul_nonneg _ (ih p.2 (by omega)).2
        rw [coeff_mul]
        apply Finset.sum_nonneg
        intro q hq
        have hq' := Finset.mem_antidiagonal.mp hq
        exact mul_nonneg (ih q.1 (by omega)).2 (ih q.2 (by omega)).2
    refine ⟨hU,?_⟩
    by_cases hn : n=0
    · subst n
      rw [coeff_zero_eq_constantCoeff_apply,V_const]
      norm_num
    · conv_rhs => rw [V_expand]
      rw [map_add,coeff_one]
      simp only [hn,ite_false,zero_add,coeff_mul]
      apply Finset.sum_nonneg
      intro p hp
      have hp' := Finset.mem_antidiagonal.mp hp
      by_cases hzero : p.1=0
      · rw [hzero,coeff_zero_eq_constantCoeff_apply,brownU_constant,zero_mul]
      · exact mul_nonneg (if h : p.1=n then h ▸ hU else (ih p.1 (by omega)).1)
          (ih p.2 (by omega)).2

theorem UV_partial_bound {t : ℝ} (ht : 0<t) (ht' : t≤1/4) (N : ℕ) :
    partialValue U (t*(1-t)^3) N≤t ∧ partialValue V (t*(1-t)^3) N≤(1-t)⁻¹ := by
  let z := t*(1-t)^3
  have ht1 : 0<1-t := by linarith
  have hz : 0≤z := mul_nonneg ht.le (pow_nonneg ht1.le _)
  have hInv : 0≤(1-t)⁻¹ := inv_nonneg.mpr ht1.le
  have hU0 : U.coeff 0=0 := by rw [coeff_zero_eq_constantCoeff_apply,brownU_constant]
  induction N with
  | zero => simp [partialValue,ht.le,hInv]
  | succ N ih =>
    change partialValue U z (N+1)≤t ∧ partialValue V z (N+1)≤(1-t)⁻¹
    have hU : partialValue U z (N+1)≤t := by
      conv_lhs => rw [U_expand,partial_X_mul,show V^3=V*V*V by ring]
      have hVV := partial_mul_same (fun n => (UV_nonneg n).2) (fun n => (UV_nonneg n).2) hz N
      have hVVV := partial_mul_same (coeff_mul_nonneg (fun n => (UV_nonneg n).2) (fun n => (UV_nonneg n).2))
        (fun n => (UV_nonneg n).2) hz N
      have hProd := mul_le_mul ih.2 ih.2 (partial_nonneg (fun n => (UV_nonneg n).2) hz N) hInv
      have hProd' := mul_le_mul (hVV.trans hProd) ih.2 (partial_nonneg (fun n => (UV_nonneg n).2) hz N)
        (mul_nonneg hInv hInv)
      calc
        _ ≤ z*(partialValue (V*V) z N*partialValue V z N) := mul_le_mul_of_nonneg_left hVVV hz
        _ ≤ z*((1-t)⁻¹*(1-t)⁻¹*((1-t)⁻¹)) := mul_le_mul_of_nonneg_left hProd' hz
        _ = t := by dsimp [z]; field_simp
    refine ⟨hU,?_⟩
    conv_lhs => rw [V_expand,partial_add_one]
    have hUV := partial_mul_zero (fun n => (UV_nonneg n).1) (fun n => (UV_nonneg n).2) hU0 hz N
    have hProd := mul_le_mul hU ih.2 (partial_nonneg (fun n => (UV_nonneg n).2) hz N) ht.le
    calc
      _ ≤ 1+partialValue U z (N+1)*partialValue V z N := by linarith only [hUV]
      _ ≤ 1+t*(1-t)⁻¹ := by linarith only [hProd]
      _ = (1-t)⁻¹ := by field_simp; ring

theorem UV_value {t : ℝ} (ht : 0<t) (ht' : t≤1/4) :
    let z := t*(1-t)^3
    Summable (term U z) ∧ Summable (term V z) ∧ value U z=t ∧ value V z=(1-t)⁻¹ := by
  let z := t*(1-t)^3
  have ht1 : 0<1-t := by linarith
  have hz0 : 0<z := mul_pos ht (pow_pos ht1 _)
  have hU := summable_of_sum_range_le (term_nonneg (fun n => (UV_nonneg n).1) hz0.le)
    (fun n => (UV_partial_bound ht ht' n).1)
  have hV := summable_of_sum_range_le (term_nonneg (fun n => (UV_nonneg n).2) hz0.le)
    (fun n => (UV_partial_bound ht ht' n).2)
  have hUt : value U z≤t := Real.tsum_le_of_sum_range_le (term_nonneg (fun n => (UV_nonneg n).1) hz0.le)
    (fun n => (UV_partial_bound ht ht' n).1)
  have hUV := eval_mul hz0.le (fun n => (UV_nonneg n).1) (fun n => (UV_nonneg n).2) hU hV
  have hVV := eval_mul hz0.le (fun n => (UV_nonneg n).2) (fun n => (UV_nonneg n).2) hV hV
  have hVVV := eval_mul hz0.le (coeff_mul_nonneg (fun n => (UV_nonneg n).2) (fun n => (UV_nonneg n).2))
    (fun n => (UV_nonneg n).2) hVV.1 hV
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
    have h := hV.le_tsum 0 (fun n _ => term_nonneg (fun n => (UV_nonneg n).2) hz0.le n)
    simpa [term,value,coeff_zero_eq_constantCoeff_apply,V_const] using h
  have hh : (1-value U z)*value V z=1 := by linarith
  have hz_eq : z = value U z*(1-value U z)^3 := by
    calc
      z = z*((1-value U z)*value V z)^3 := by rw [hh]; ring
      _ = (z*(value V z)^3)*(1-value U z)^3 := by ring
      _ = _ := by rw [← hUexp]
  have hUt' : value U z=t := by
    by_contra hn
    have hlt : value U z<t := lt_of_le_of_ne hUt hn
    let s := value U z
    have hs : 0 ≤ s := hnU
    have hFact : t*(1-t)^3-s*(1-s)^3 =
        (t-s)*((1-t)^2*(1-4*t)+(t-s)*(3-9*t+6*t^2)+(t-s)^2*(3-4*t)+(t-s)^3) := by ring
    have h1 : 0≤(1-t)^2*(1-4*t) := mul_nonneg (sq_nonneg _) (by linarith)
    have h2 : 0<(t-s)*(3-9*t+6*t^2) := mul_pos (sub_pos.mpr hlt) (by nlinarith)
    have h3 : 0≤(t-s)^2*(3-4*t) := mul_nonneg (sq_nonneg _) (by linarith)
    have h4 : 0≤(t-s)^3 := pow_nonneg (by linarith) _
    have hpos := mul_pos (sub_pos.mpr hlt) (show 0<(1-t)^2*(1-4*t)+(t-s)*(3-9*t+6*t^2)+(t-s)^2*(3-4*t)+(t-s)^3 by linarith)
    change t*(1-t)^3=s*(1-s)^3 at hz_eq
    linarith
  refine ⟨hU,hV,hUt',?_⟩
  rw [hUt'] at hh
  exact (eq_div_iff (show 1-t≠0 by linarith)).2 (by simpa [mul_comm] using hh) |>.trans (by simp [one_div])

theorem A_nonneg (n : ℕ) : 0≤A.coeff n := by
  have h := rootedDisk_count_brown (V:=Fin (n+5)) 0 n (by simp)
  change (rootedDiskCount (Fin (n+5)) 0 n:ℚ)=A.coeff n at h
  rw [← h]
  positivity

theorem A_eq : A+2*U*V^3=V^3 := by
  unfold A brownSeries brown cat
  rw [show catalan 1=1 by simp,show catalan (1+1)=2 by rw [catalan_succ]; simp [Fin.sum_univ_two]]
  norm_num
  ring

theorem A_coefficient_bound (n : ℕ) : A.coeff n≤(V^3).coeff n := by
  have h := congrArg (coeff (R:=ℚ) n) A_eq
  rw [map_add] at h
  have h2 : 0≤(2*U*V^3).coeff n := by
    rw [show (2:PS)*U*V^3=U*(V*V*V)*2 by ring,coeff_mul_ofNat]
    have hp := coeff_mul_nonneg (fun n => (UV_nonneg n).1)
      (coeff_mul_nonneg (coeff_mul_nonneg (fun n => (UV_nonneg n).2) (fun n => (UV_nonneg n).2))
        (fun n => (UV_nonneg n).2)) n
    positivity
  linarith

theorem ordinary_series_value {t : ℝ} (ht : 0<t) (ht' : t≤1/4) :
    let z := t*(1-t)^3
    Summable (term A z) ∧ value A z=(1-2*t)*(1-t)⁻¹^3 := by
  let z := t*(1-t)^3
  have hz : 0≤z := mul_nonneg ht.le (pow_nonneg (by linarith) _)
  obtain ⟨hu,hv,hvu,hvv⟩ := UV_value ht ht'
  have hVV := eval_mul hz (fun n => (UV_nonneg n).2) (fun n => (UV_nonneg n).2) hv hv
  have hVVV := eval_mul hz (coeff_mul_nonneg (fun n => (UV_nonneg n).2) (fun n => (UV_nonneg n).2))
    (fun n => (UV_nonneg n).2) hVV.1 hv
  have hVVV' : Summable (term (V^3) z) ∧ value (V^3) z=(1-t)⁻¹^3 := by
    rw [show V^3=V*V*V by ring]
    exact ⟨hVVV.1,by rw [hVVV.2,hVV.2,hvv]; ring⟩
  have hA := Summable.of_nonneg_of_le (term_nonneg A_nonneg hz) (term_coeff_mono A_coefficient_bound hz) hVVV'.1
  refine ⟨hA,?_⟩
  have hV3 : ∀ n,0≤(V^3).coeff n := by
    rw [show V^3=V*V*V by ring]
    exact coeff_mul_nonneg (coeff_mul_nonneg (fun n => (UV_nonneg n).2) (fun n => (UV_nonneg n).2))
      (fun n => (UV_nonneg n).2)
  have hUV := eval_mul hz (fun n => (UV_nonneg n).1) hV3 hu hVVV'.1
  have h2 : A+(U*V^3+U*V^3)=V^3 := by linear_combination A_eq
  have hh := congrArg (fun B => value B z) h2
  rw [(eval_add hA (eval_add hUV.1 hUV.1).1).2,(eval_add hUV.1 hUV.1).2,
    hUV.2,hVVV'.2,hvu] at hh
  linarith


theorem ordinary_critical_value :
    Summable (term A (27/256)) ∧ value A (27/256)=32/27 := by
  have h := ordinary_series_value (t:=1/4) (by norm_num) (by norm_num)
  norm_num at h
  exact h

theorem ordinary_coeff_bound (n : ℕ) :
    (brownCoeff 0 n:ℝ) ≤ (32/27)*(256/27)^n := by
  have h := ordinary_critical_value.1.le_tsum n (fun i _ => term_nonneg A_nonneg (by norm_num) i)
  change term A (27/256) n≤value A (27/256) at h
  rw [ordinary_critical_value.2] at h
  unfold term at h
  have h' := mul_le_mul_of_nonneg_right h (show 0≤(256/27:ℝ)^n by positivity)
  calc
    _ = (A.coeff n:ℝ)*((27/256:ℝ)^n*(256/27:ℝ)^n) := by
      rw [← mul_pow,show (27/256:ℝ)*(256/27)=1 by norm_num,one_pow,mul_one]
      rfl
    _ ≤ _ := by simpa only [mul_assoc] using h'

/-- Uniform actual bound for every finite ambient alphabet of sufficient
size, with no appeal to an external asymptotic enumeration theorem. -/
theorem actual_ordinary_count_bound {W : Type} [LinearOrder W] [Finite W] (n : ℕ)
    (hW : n+5≤Nat.card W) : (rootedDiskCount W 0 n:ℝ)≤(32/27)*(256/27)^n := by
  have h := rootedDisk_count_brown (V:=W) 0 n (by omega)
  have h' : (rootedDiskCount W 0 n:ℝ)=(brownCoeff 0 n:ℝ) := by exact_mod_cast h
  rw [h']
  exact ordinary_coeff_bound n

end RandomThresholds.OrdinarySubcriticalValue

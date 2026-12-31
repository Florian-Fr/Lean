import RandomThresholds.ActualCanonicalRoles
import RandomThresholds.PlanarEnumerationBrownSeries
import Mathlib.RingTheory.PowerSeries.Derivative

open Finset PowerSeries
open scoped BigOperators Classical
noncomputable section

namespace RandomThresholds.IrredFormalSingularity
open PlanarEnumeration ActualCanonicalRoles

abbrev PS := PowerSeries ℚ

def actualI : PS := PowerSeries.mk fun k => if k=0 then 0 else (Nat.card (FullIrredClass (k-1)):ℚ)

def qChange : PS := X*(1-X)^2

theorem qChange_const : qChange.constantCoeff=0 := by simp [qChange]
theorem qChange_unit : IsUnit (qChange.coeff 1) := by
  unfold qChange
  rw [coeff_succ_X_mul 0,coeff_zero_eq_constantCoeff_apply]
  simp

def Q : PS := qChange.substInvOfIsUnit qChange_unit

theorem Q_const : Q.constantCoeff=0 := by simp [Q]

theorem Q_subst : HasSubst Q := HasSubst.substInvOfIsUnit _ _

theorem Q_equation : Q*(1-Q)^2=X := by
  have h := subst_substInvOfIsUnit_right qChange qChange_const qChange_unit
  change qChange.subst Q=X at h
  rw [qChange,subst_mul Q_subst,subst_pow Q_subst,subst_sub Q_subst,subst_X Q_subst] at h
  have h1 : (1:PS).subst Q=1 := by rw [← coe_substAlgHom (R:=ℚ) Q_subst]; exact map_one _
  rwa [h1] at h

def B : PS := (1+X)⁻¹
theorem B_inverse : (1+X)*B=1 := by
  unfold B
  apply PowerSeries.mul_inv_cancel
  simp

def U0 : PS := X*B
theorem U0_const : U0.constantCoeff=0 := by simp [U0]
theorem U0_subst : HasSubst U0 := HasSubst.of_constantCoeff_zero U0_const

def H : PS := brownChange.subst U0
theorem H_const : H.constantCoeff=0 := by
  rw [H,constantCoeff_eq,constantCoeff_subst_of_constantCoeff_zero U0_const,brownChange_constant,map_zero]
theorem H_subst : HasSubst H := HasSubst.of_constantCoeff_zero H_const

theorem brownU_H : brownU.subst H=U0 := by
  have h := subst_substInvOfIsUnit_left brownChange brownChange_constant brownChange_unit
  change brownU.subst brownChange=X at h
  rw [H,← subst_comp_subst_apply (HasSubst.of_constantCoeff_zero brownChange_constant) U0_subst brownU, h,subst_X U0_subst]

theorem one_sub_U0 : (1-U0)*(1+X)=1 := by
  unfold U0
  linear_combination (-(X:PS))*B_inverse

theorem brownV_H : brownV.subst H = 1+X := by
  let g : PS →ₐ[ℚ] PS := substAlgHom H_subst
  have h := congrArg g brownUV
  simp only [map_mul,map_sub,map_one] at h
  simp only [g,coe_substAlgHom] at h
  rw [brownU_H] at h
  linear_combination (1+X)*h - (brownV.subst H)*one_sub_U0

theorem brownA_H : (brownSeries 1).subst H=(1-X)*(1+X)^2 := by
  let g : PS →ₐ[ℚ] PS := substAlgHom H_subst
  rw [← coe_substAlgHom (R:=ℚ) H_subst]
  change g (brown brownU brownV 1)=_
  have hu : g brownU=U0 := by simpa only [g,coe_substAlgHom] using brownU_H
  have hv : g brownV=1+X := by simpa only [g,coe_substAlgHom] using brownV_H
  unfold brown cat
  rw [show catalan 1=1 by simp, show catalan (1+1)=2 by rw [catalan_succ]; simp [Fin.sum_univ_two]]
  simp only [Nat.cast_one,Nat.cast_ofNat,map_mul,map_sub,map_pow,map_one,map_ofNat,hu,hv]
  change (1-U0*2)*(1+X)^3 = _
  unfold U0
  linear_combination (-2*(X:PS)*(1+X)^2)*B_inverse

theorem H_eq : H = U0*(1-U0)^3 := by
  let g : PS →ₐ[ℚ] PS := substAlgHom U0_subst
  unfold H
  rw [← coe_substAlgHom (R:=ℚ) U0_subst]
  change g brownChange=_
  simp only [brownChange,map_mul,map_pow,map_sub,map_one]
  rw [show g X=U0 from substAlgHom_X U0_subst]

theorem H_parameter :
    H*((brownSeries 1).subst H)^2=qChange := by
  rw [brownA_H,H_eq,qChange]
  have h := one_sub_U0
  have hU : U0*(1+X)=X := by unfold U0; linear_combination (X:PS)*B_inverse
  calc
    _ = (U0*(1+X))*((1-U0)*(1+X))^3*(1-X)^2 := by ring
    _ = _ := by rw [hU,h]; ring

theorem actualI_parameter
    (hcomp : brownSeries 1=1+brownSeries 1*actualI.subst (X*(brownSeries 1)^2)) :
    (1-X)*(1+X)^2*(1-actualI.subst qChange)=1 := by
  let g : PS →ₐ[ℚ] PS := substAlgHom H_subst
  have hs := congrArg g hcomp
  simp only [map_add,map_mul,map_one,g,coe_substAlgHom] at hs
  have hsrc : HasSubst ((X:PS)*(brownSeries 1)^2) :=
    HasSubst.of_constantCoeff_zero (by change constantCoeff (X*(brownSeries 1)^2)=0; rw [map_mul,constantCoeff_X,zero_mul])
  rw [subst_comp_subst_apply hsrc H_subst actualI] at hs
  have hparam : ((X:PS)*(brownSeries 1)^2).subst H = qChange := by
    rw [subst_mul H_subst,subst_pow H_subst,subst_X H_subst,H_parameter]
  rw [hparam,brownA_H] at hs
  linear_combination hs


theorem actualI_derivative_parameter
    (hcomp : brownSeries 1 = 1+brownSeries 1*actualI.subst (X*(brownSeries 1)^2)) :
    (1-X^2)^3 * (PowerSeries.derivative (R:=ℚ) actualI).subst qChange=1 := by
  have h := actualI_parameter hcomp
  have hd := congrArg (PowerSeries.derivative (R:=ℚ)) h
  have hq : PowerSeries.derivative (R:=ℚ) qChange=(1-X)*(1-3*X) := by
    unfold qChange
    simp only [map_sub,Derivation.leibniz,derivative_pow,derivative_X,derivative_one,zero_sub]
    ring
  have hA : PowerSeries.derivative (R:=ℚ) ((1-X)*(1+X)^2)=(1+X)*(1-3*X) := by
    simp only [Derivation.leibniz,derivative_pow,map_sub,map_add,derivative_X,derivative_one,
      zero_sub,zero_add]
    ring
  rw [Derivation.leibniz,hA,map_sub,derivative_one,zero_sub,
    derivative_subst (HasSubst.of_constantCoeff_zero qChange_const),hq] at hd
  simp only [smul_eq_mul] at hd
  have hfac : ((1+X)*(1-3*X):PS)≠0 := by
    intro H
    have := congrArg (constantCoeff (R:=ℚ)) H
    simp at this
  apply mul_left_cancel₀ hfac
  linear_combination -((1-X)*(1+X)^2)*hd + ((1+X)*(1-3*X))*h

theorem actualI_derivative_Q
    (hcomp : brownSeries 1 = 1+brownSeries 1*actualI.subst (X*(brownSeries 1)^2)) :
    (1-Q^2)^3 * PowerSeries.derivative (R:=ℚ) actualI=1 := by
  have h := congrArg (substAlgHom (R:=ℚ) Q_subst) (actualI_derivative_parameter hcomp)
  simp only [map_mul,map_pow,map_sub,map_one,coe_substAlgHom] at h
  rw [subst_X Q_subst,subst_comp_subst_apply (HasSubst.of_constantCoeff_zero qChange_const) Q_subst,
    show qChange.subst Q=X from subst_substInvOfIsUnit_right qChange qChange_const qChange_unit,X_subst] at h
  exact h


def R : PS := (1-Q)⁻¹

theorem R_inv : (1-Q)*R=1 := by
  unfold R
  apply PowerSeries.mul_inv_cancel
  simp [Q_const]

theorem R_expand : R=1+Q*R := by linear_combination R_inv

theorem R_const : R.constantCoeff=1 := by
  have h := congrArg (constantCoeff (R:=ℚ)) R_inv
  simpa [Q_const] using h

theorem Q_expand : Q=X*R^2 := by
  calc
    Q = Q*((1-Q)*R)^2 := by rw [R_inv]; ring
    _ = (Q*(1-Q)^2)*R^2 := by ring
    _ = _ := by rw [Q_equation]

theorem Q_R_nonneg (n : ℕ) : 0≤Q.coeff n ∧ 0≤R.coeff n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hQ : 0≤Q.coeff n := by
      cases n with
      | zero => rw [coeff_zero_eq_constantCoeff_apply,Q_const]
      | succ m =>
        rw [Q_expand,coeff_succ_X_mul,pow_two,coeff_mul]
        apply Finset.sum_nonneg
        intro p hp
        have hp' := Finset.mem_antidiagonal.mp hp
        exact mul_nonneg (ih p.1 (by omega)).2 (ih p.2 (by omega)).2
    refine ⟨hQ,?_⟩
    by_cases hn : n=0
    · subst n
      rw [coeff_zero_eq_constantCoeff_apply,R_const]
      norm_num
    · conv_rhs => rw [R_expand]
      rw [map_add,coeff_one]
      simp only [hn,ite_false,zero_add,coeff_mul]
      apply Finset.sum_nonneg
      intro p hp
      have hp' := Finset.mem_antidiagonal.mp hp
      by_cases hzero : p.1=0
      · rw [hzero,coeff_zero_eq_constantCoeff_apply,Q_const,zero_mul]
      · exact mul_nonneg (if h : p.1=n then h ▸ hQ else (ih p.1 (by omega)).1)
          (ih p.2 (by omega)).2

theorem Q_coeff_one : Q.coeff 1=1 := by
  rw [Q_expand,coeff_succ_X_mul,coeff_zero_eq_constantCoeff_apply,map_pow,R_const]
  norm_num

def S : PS := (1-Q^2)⁻¹

theorem S_inv : (1-Q^2)*S=1 := by
  unfold S
  apply PowerSeries.mul_inv_cancel
  simp [Q_const]

theorem S_expand : S=1+Q^2*S := by linear_combination S_inv

theorem S_const : S.constantCoeff=1 := by
  have h := congrArg (constantCoeff (R:=ℚ)) S_inv
  simpa [Q_const] using h

theorem coeff_mul_nonneg {A B : PS} (hA : ∀ n,0≤A.coeff n) (hB : ∀ n,0≤B.coeff n)
    (n : ℕ) : 0≤(A*B).coeff n := by
  rw [coeff_mul]
  exact Finset.sum_nonneg fun p _ => mul_nonneg (hA _) (hB _)

theorem Q_sq_nonneg (n : ℕ) : 0≤(Q^2).coeff n := by
  rw [pow_two]
  exact coeff_mul_nonneg (fun n => (Q_R_nonneg n).1) (fun n => (Q_R_nonneg n).1) n

theorem S_nonneg (n : ℕ) : 0≤S.coeff n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n=0
    · subst n
      rw [coeff_zero_eq_constantCoeff_apply,S_const]
      norm_num
    · conv_rhs => rw [S_expand]
      rw [map_add,coeff_one]
      simp only [hn,ite_false,zero_add,coeff_mul]
      apply Finset.sum_nonneg
      intro p hp
      have hp' := Finset.mem_antidiagonal.mp hp
      by_cases hz : p.1=0
      · rw [hz,coeff_zero_eq_constantCoeff_apply,map_pow,Q_const,zero_pow (by decide : 2≠0),zero_mul]
      · exact mul_nonneg (Q_sq_nonneg _) (ih _ (by omega))

theorem I_derivative_eq (hcomp : brownSeries 1=1+brownSeries 1*actualI.subst (X*(brownSeries 1)^2)) :
    PowerSeries.derivative (R:=ℚ) actualI = S^3 := by
  have h := actualI_derivative_Q hcomp
  have hs : (1-Q^2)^3*S^3=1 := by rw [← mul_pow,S_inv,one_pow]
  calc
    _ = (PowerSeries.derivative (R:=ℚ) actualI)*((1-Q^2)^3*S^3) := by rw [hs,mul_one]
    _ = ((1-Q^2)^3*(PowerSeries.derivative (R:=ℚ) actualI))*S^3 := by ring
    _ = _ := by rw [h,one_mul]

theorem coeff_mul_right_bound {A B : PS} (hA : ∀ n,0≤A.coeff n) (hB : ∀ n,0≤B.coeff n)
    (hB0 : B.coeff 0=1) (n : ℕ) : A.coeff n≤(A*B).coeff n := by
  rw [coeff_mul]
  have h := Finset.single_le_sum (fun p (_ : p∈Finset.antidiagonal n) => mul_nonneg (hA p.1) (hB p.2))
    (show (n,0)∈Finset.antidiagonal n from Finset.mem_antidiagonal.mpr (by simp))
  simpa [hB0] using h

theorem coeff_Q_sq_le_S (n : ℕ) : (Q^2).coeff n ≤ S.coeff n := by
  conv_rhs => rw [S_expand]
  rw [map_add]
  have hh := coeff_mul_right_bound Q_sq_nonneg S_nonneg
    (by rw [coeff_zero_eq_constantCoeff_apply,S_const]) n
  have hc : 0≤(1:PS).coeff n := by rw [coeff_one]; split_ifs <;> norm_num
  linarith

theorem coeff_S_le_S_cube (n : ℕ) : S.coeff n ≤ (S^3).coeff n := by
  have h0 : S.coeff 0=1 := by rw [coeff_zero_eq_constantCoeff_apply,S_const]
  have h1 := coeff_mul_right_bound S_nonneg S_nonneg h0 n
  have h2 := coeff_mul_right_bound (coeff_mul_nonneg S_nonneg S_nonneg) S_nonneg h0 n
  calc
    _ ≤ (S*S).coeff n := h1
    _ ≤ (S*S*S).coeff n := h2
    _ = _ := by rw [show S*S*S=S^3 by ring]

theorem coeff_Q_shift_bound (n : ℕ) : Q.coeff n ≤ (Q^2).coeff (n+1) := by
  rw [pow_two,coeff_mul]
  have h := Finset.single_le_sum (fun p (_ : p∈Finset.antidiagonal (n+1)) =>
    mul_nonneg (Q_R_nonneg p.1).1 (Q_R_nonneg p.2).1)
    (show (n,1)∈Finset.antidiagonal (n+1) from Finset.mem_antidiagonal.mpr rfl)
  simpa [Q_coeff_one] using h

theorem coeff_R_shift_bound (n : ℕ) : R.coeff n ≤ Q.coeff (n+1) := by
  rw [Q_expand,coeff_succ_X_mul,pow_two]
  exact coeff_mul_right_bound (fun n => (Q_R_nonneg n).2) (fun n => (Q_R_nonneg n).2)
    (by rw [coeff_zero_eq_constantCoeff_apply,R_const]) n


def term (A : PS) (z : ℝ) (n : ℕ) : ℝ := (A.coeff n:ℝ)*z^n

def value (A : PS) (z : ℝ) : ℝ := ∑' n, term A z n

theorem term_mul (A B : PS) (z : ℝ) (n : ℕ) :
    term (A*B) z n = ∑ p ∈ Finset.antidiagonal n,term A z p.1*term B z p.2 := by
  unfold term
  rw [coeff_mul]
  push_cast
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro p hp
  have h := Finset.mem_antidiagonal.mp hp
  rw [← h,pow_add]
  ring

theorem term_nonneg {A : PS} (hA : ∀ n,0≤A.coeff n) {z : ℝ} (hz : 0≤z) (n : ℕ) :
    0≤term A z n := mul_nonneg (by exact_mod_cast hA n) (pow_nonneg hz _)

theorem eval_mul {A B : PS} {z : ℝ} (hz : 0≤z)
    (hA : ∀ n,0≤A.coeff n) (hB : ∀ n,0≤B.coeff n)
    (ha : Summable (term A z)) (hb : Summable (term B z)) :
    Summable (term (A*B) z) ∧ value (A*B) z=value A z*value B z := by
  have hna : Summable (fun n => ‖term A z n‖) := by
    simpa only [Real.norm_of_nonneg (term_nonneg hA hz _)] using ha
  have hnb : Summable (fun n => ‖term B z n‖) := by
    simpa only [Real.norm_of_nonneg (term_nonneg hB hz _)] using hb
  refine ⟨?_,?_⟩
  · rw [show term (A*B) z = (fun n => ∑ p ∈ Finset.antidiagonal n,term A z p.1*term B z p.2) from
      funext (term_mul A B z)]
    exact summable_sum_mul_antidiagonal_of_summable_mul (summable_mul_of_summable_norm hna hnb)
  · unfold value
    simp_rw [term_mul]
    exact (tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hna hnb).symm

theorem term_one (z : ℝ) (n : ℕ) : term 1 z n=if n=0 then 1 else 0 := by
  unfold term
  rw [coeff_one]
  split_ifs with h
  · subst n; simp
  · simp

theorem term_X (z : ℝ) (n : ℕ) : term X z n=if n=1 then z else 0 := by
  unfold term
  rw [coeff_X]
  split_ifs with h
  · subst n; simp
  · simp

theorem eval_one (z : ℝ) : Summable (term 1 z) ∧ value 1 z=1 := by
  have he : term 1 z=fun n => if n=0 then 1 else 0 := funext (term_one z)
  unfold value
  rw [he]
  exact ⟨(hasSum_ite_eq 0 (1:ℝ)).summable,tsum_ite_eq _ _⟩

theorem eval_X (z : ℝ) : Summable (term X z) ∧ value X z=z := by
  have he : term X z=fun n => if n=1 then z else 0 := funext (term_X z)
  unfold value
  rw [he]
  exact ⟨(hasSum_ite_eq 1 z).summable,tsum_ite_eq _ _⟩

theorem eval_add {A B : PS} {z : ℝ} (ha : Summable (term A z)) (hb : Summable (term B z)) :
    Summable (term (A+B) z) ∧ value (A+B) z=value A z+value B z := by
  have h : term (A+B) z=term A z+term B z := by funext n; unfold term; simp [add_mul]
  unfold value
  rw [h]
  exact ⟨ha.add hb,ha.tsum_add hb⟩

theorem term_coeff_mono {A B : PS} (h : ∀ n,A.coeff n≤B.coeff n) {z : ℝ} (hz : 0≤z) (n : ℕ) :
    term A z n≤term B z n :=
  mul_le_mul_of_nonneg_right (by exact_mod_cast h n) (pow_nonneg hz _)

theorem shifted_summability {A B : PS} (hA : ∀ n,0≤A.coeff n)
    (h : ∀ n,A.coeff n≤B.coeff (n+1)) {z : ℝ} (hz : 0<z) (hb : Summable (term B z)) :
    Summable (term A z) := by
  have hshift : Summable (fun n => term B z (n+1)) := (summable_nat_add_iff 1).2 hb
  have hshift' := hshift.mul_left z⁻¹
  apply Summable.of_nonneg_of_le (term_nonneg hA hz.le) _ hshift'
  intro n
  have hh : (A.coeff n:ℝ)≤(B.coeff (n+1):ℝ) := by exact_mod_cast h n
  have hh' := mul_le_mul_of_nonneg_right hh (pow_nonneg hz.le n)
  unfold term
  have he : z⁻¹*((B.coeff (n+1):ℝ)*z^(n+1)) = (B.coeff (n+1):ℝ)*z^n := by
    rw [pow_succ]
    field_simp
  rwa [he]

theorem inverse_series_not_summable {z : ℝ} (hz : 4/27<z) :
    ¬ Summable (term Q z) := by
  intro hQ
  have hz0 : 0<z := by linarith
  have hR := shifted_summability (fun n => (Q_R_nonneg n).2) coeff_R_shift_bound hz0 hQ
  have hQR := eval_mul hz0.le (fun n => (Q_R_nonneg n).1) (fun n => (Q_R_nonneg n).2) hQ hR
  have hRR := eval_mul hz0.le (fun n => (Q_R_nonneg n).2) (fun n => (Q_R_nonneg n).2) hR hR
  have hXRR := eval_mul hz0.le (fun n => by rw [coeff_X]; split_ifs <;> norm_num)
    (coeff_mul_nonneg (fun n => (Q_R_nonneg n).2) (fun n => (Q_R_nonneg n).2)) (eval_X z).1 hRR.1
  have hRexp := congrArg (fun A => value A z) R_expand
  rw [(eval_add (eval_one z).1 hQR.1).2,(eval_one z).2,hQR.2] at hRexp
  have hQexp : value Q z = z*(value R z)^2 := by
    rw [Q_expand,pow_two,hXRR.2,(eval_X z).2,hRR.2]
    ring
  have hnQ : 0≤value Q z := tsum_nonneg (term_nonneg (fun n => (Q_R_nonneg n).1) hz0.le) 
  have hnR : 1≤value R z := by
    have h := hR.le_tsum 0 (fun n _ => term_nonneg (fun n => (Q_R_nonneg n).2) hz0.le n)
    simpa [term,value,coeff_zero_eq_constantCoeff_apply,R_const] using h
  have hh : (1-value Q z)*value R z=1 := by linarith
  have hq1 : value Q z<1 := by nlinarith
  have hz_eq : z = value Q z*(1-value Q z)^2 := by
    calc
      z = z*((1-value Q z)*value R z)^2 := by rw [hh]; ring
      _ = (z*(value R z)^2)*(1-value Q z)^2 := by ring
      _ = _ := by rw [← hQexp]
  have hmax : value Q z*(1-value Q z)^2≤4/27 := by
    nlinarith [mul_nonneg (sq_nonneg (value Q z-1/3)) (show 0≤4/3-value Q z by linarith)]
  linarith


open Pruning WitnessCounting

def classCoeff (n : ℕ) : ℝ := Nat.card (FullIrredClass n)

theorem derivative_term_classCoeff (z : ℝ) (n : ℕ) :
    term (PowerSeries.derivative (R:=ℚ) actualI) z n =
      rootDerivTerm classCoeff z n := by
  unfold term rootDerivTerm actualI classCoeff
  rw [coeff_derivative,coeff_mk]
  simp [mul_comm]

theorem actual_coeff_not_summable
    (hcomp : brownSeries 1=1+brownSeries 1*actualI.subst (X*(brownSeries 1)^2))
    {z : ℝ} (hz : 4/27<z) :
    ¬ Summable (fun n => classCoeff n*z^(n+1)) := by
  intro hsum
  let b := (z+4/27)/2
  have hb : 4/27<b := by dsimp [b]; linarith
  have hb0 : 0<b := by linarith
  have hbz : b<z := by dsimp [b]; linarith
  have hderiv := (rootSeries_derivative classCoeff (fun n => by unfold classCoeff; positivity)
    hb0 hbz hsum).1
  have hderiv' : Summable (term (PowerSeries.derivative (R:=ℚ) actualI) b) := by
    rw [show term (PowerSeries.derivative (R:=ℚ) actualI) b = rootDerivTerm classCoeff b from
      funext (derivative_term_classCoeff b)]
    exact hderiv
  have hS : Summable (term (S^3) b) := by rwa [I_derivative_eq hcomp] at hderiv'
  have hsq : Summable (term (Q^2) b) :=
    Summable.of_nonneg_of_le (term_nonneg Q_sq_nonneg hb0.le)
      (term_coeff_mono (fun n => (coeff_Q_sq_le_S n).trans (coeff_S_le_S_cube n)) hb0.le) hS
  exact inverse_series_not_summable hb
    (shifted_summability (fun n => (Q_R_nonneg n).1) coeff_Q_shift_bound hb0 hsq)

theorem finite_actual_mass_gt_one
    (hcomp : brownSeries 1=1+brownSeries 1*actualI.subst (X*(brownSeries 1)^2))
    {z : ℝ} (hz : 4/27<z) :
    ∃ N : ℕ,1<∑ n ∈ range N,classCoeff (n+1)*z^(n+2) := by
  by_contra h
  push Not at h
  have hz0 : 0<z := by linarith
  have hs : Summable (fun n => classCoeff (n+1)*z^(n+2)) :=
    summable_of_sum_range_le (fun n => mul_nonneg (by unfold classCoeff; positivity) (pow_nonneg hz0.le _)) h
  exact actual_coeff_not_summable hcomp hz ((summable_nat_add_iff 1).1 hs)

/-- The only assumption is the exact formal coefficient composition
identity of the actual rooted triangulations. No analytic evaluation or
asymptotic enumerative estimate is assumed. -/
theorem catalogue_of_formal_composition
    (hcomp : brownSeries 1=1+brownSeries 1*actualI.subst (X*(brownSeries 1)^2)) :
    FlagSupercriticalCatalogue := by
  let : ∀ n,Fintype (FullIrredClass n) := fun _ => Fintype.ofFinite _
  intro c hc hc1
  have hr : 4/27<c^3 := by
    rw [← flagCritical_cube]
    exact pow_lt_pow_left₀ hc flagCritical_pos.le (by decide)
  obtain ⟨N,hN⟩ := finite_actual_mass_gt_one hcomp hr
  refine ⟨PrefixClasses N,inferInstance,prefixType,prefixBalanced,prefixCanonical N,?_,?_⟩
  · intro q m G R X f hne hf hs hl hr ht
    exact prefixSound q G R X f hne hf hs hl hr ht
  · unfold lambda
    rw [Fintype.sum_sigma' (fun (i : Fin N) (f : FullIrredClass (i.val+1)) => (c^3)^(1+(prefixType ⟨i,f⟩).interior))]
    simp only [prefixType,actualType_interior,sum_const,Finset.card_univ,nsmul_eq_mul]
    rw [← Fin.sum_univ_eq_sum_range] at hN
    unfold classCoeff at hN
    simp only [Nat.card_eq_fintype_card] at hN
    convert hN using 2
    congr 2
    omega

end RandomThresholds.IrredFormalSingularity

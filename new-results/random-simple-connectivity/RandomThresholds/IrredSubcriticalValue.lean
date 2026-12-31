import RandomThresholds.IrredFormalSingularity

open Finset PowerSeries
open scoped BigOperators Classical
noncomputable section

namespace RandomThresholds.IrredSubcriticalValue
open IrredFormalSingularity

def partialValue (A : PS) (z : ℝ) (N : ℕ) : ℝ := ∑ n ∈ range N,term A z n

theorem partial_nonneg {A : PS} (ha : ∀ n,0≤A.coeff n) {z : ℝ} (hz : 0≤z) (N : ℕ) :
    0≤partialValue A z N := Finset.sum_nonneg fun n _ => term_nonneg ha hz n

theorem partial_mul_bound {A B : PS} (ha : ∀ n,0≤A.coeff n) (hb : ∀ n,0≤B.coeff n)
    {z : ℝ} (hz : 0≤z) (N M L : ℕ)
    (h : ∀ i j,i+j<N → term A z i*term B z j≠0 → i<M ∧ j<L) :
    partialValue (A*B) z N ≤ partialValue A z M*partialValue B z L := by
  unfold partialValue
  simp_rw [term_mul]
  have hd : (↑(range N) : Set ℕ).PairwiseDisjoint Finset.antidiagonal := by
    intro i hi j hj hij
    apply Finset.disjoint_left.mpr
    intro p hpi hpj
    exact hij ((Finset.mem_antidiagonal.mp hpi).symm.trans (Finset.mem_antidiagonal.mp hpj))
  rw [← Finset.sum_biUnion hd,← Finset.sum_filter_ne_zero,Finset.sum_mul_sum,← Finset.sum_product (range M) (range L) (fun p : ℕ×ℕ => term A z p.1*term B z p.2)]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro p hp
    obtain ⟨hp1,hp2⟩ := Finset.mem_filter.mp hp
    obtain ⟨k,hk,he⟩ := Finset.mem_biUnion.mp hp1
    have hsum := Finset.mem_antidiagonal.mp he
    have hp' := h p.1 p.2 (by rw [hsum]; exact Finset.mem_range.mp hk) hp2
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr hp'.1,Finset.mem_range.mpr hp'.2⟩
  · intro p _ _
    exact mul_nonneg (term_nonneg ha hz _) (term_nonneg hb hz _)

theorem partial_mul_same {A B : PS} (ha : ∀ n,0≤A.coeff n) (hb : ∀ n,0≤B.coeff n)
    {z : ℝ} (hz : 0≤z) (N : ℕ) :
    partialValue (A*B) z N ≤ partialValue A z N*partialValue B z N :=
  partial_mul_bound ha hb hz N N N (fun i j h _ => ⟨by omega,by omega⟩)

theorem partial_mul_zero {A B : PS} (ha : ∀ n,0≤A.coeff n) (hb : ∀ n,0≤B.coeff n)
    (ha0 : A.coeff 0=0) {z : ℝ} (hz : 0≤z) (N : ℕ) :
    partialValue (A*B) z (N+1) ≤ partialValue A z (N+1)*partialValue B z N := by
  apply partial_mul_bound ha hb hz
  intro i j hij hn
  have hi : i≠0 := by
    intro he
    subst i
    exact hn (by simp [term,ha0])
  exact ⟨by omega,by omega⟩

theorem partial_X_mul (A : PS) (z : ℝ) (N : ℕ) :
    partialValue (X*A) z (N+1)=z*partialValue A z N := by
  unfold partialValue
  rw [Finset.sum_range_succ',Finset.mul_sum]
  have h0 : term (X*A) z 0=0 := by
    unfold term
    rw [coeff_zero_eq_constantCoeff_apply,map_mul,constantCoeff_X,zero_mul]
    simp
  rw [h0,add_zero]
  apply Finset.sum_congr rfl
  intro i _
  unfold term
  rw [coeff_succ_X_mul,pow_succ]
  ring

theorem partial_add_one (A : PS) (z : ℝ) (N : ℕ) :
    partialValue (1+A) z (N+1)=1+partialValue A z (N+1) := by
  unfold partialValue
  have h : ∀ n,term (1+A) z n=term 1 z n+term A z n := by intro n; unfold term; simp [add_mul]
  simp_rw [h,Finset.sum_add_distrib,term_one]
  simp

theorem QR_partial_bound {t : ℝ} (ht : 0<t) (ht' : t≤1/3) (N : ℕ) :
    partialValue Q (t*(1-t)^2) N≤t ∧
      partialValue R (t*(1-t)^2) N≤(1-t)⁻¹ := by
  let z := t*(1-t)^2
  have hz : 0≤z := mul_nonneg ht.le (sq_nonneg _)
  have ht1 : 0<1-t := by linarith
  have hInv : 0≤(1-t)⁻¹ := inv_nonneg.mpr ht1.le
  have hQ0 : Q.coeff 0=0 := by rw [coeff_zero_eq_constantCoeff_apply,Q_const]
  induction N with
  | zero => simp [partialValue,ht.le,hInv]
  | succ N ih =>
    change partialValue Q z (N+1)≤t ∧ partialValue R z (N+1)≤(1-t)⁻¹
    have hQ : partialValue Q z (N+1)≤t := by
      conv_lhs => rw [Q_expand,partial_X_mul,pow_two]
      have hRR := partial_mul_same (fun n => (Q_R_nonneg n).2) (fun n => (Q_R_nonneg n).2) hz N
      have hProd := mul_le_mul ih.2 ih.2 (partial_nonneg (fun n => (Q_R_nonneg n).2) hz N) hInv
      calc
        _ ≤ z*(partialValue R z N*partialValue R z N) := mul_le_mul_of_nonneg_left hRR hz
        _ ≤ z*((1-t)⁻¹*(1-t)⁻¹) := mul_le_mul_of_nonneg_left hProd hz
        _ = t := by dsimp [z]; field_simp
    refine ⟨hQ,?_⟩
    conv_lhs => rw [R_expand,partial_add_one]
    have hQR := partial_mul_zero (fun n => (Q_R_nonneg n).1) (fun n => (Q_R_nonneg n).2) hQ0 hz N
    have hProd := mul_le_mul hQ ih.2 (partial_nonneg (fun n => (Q_R_nonneg n).2) hz N) ht.le
    calc
      _ ≤ 1+partialValue Q z (N+1)*partialValue R z N := by linarith only [hQR]
      _ ≤ 1+t*(1-t)⁻¹ := by linarith only [hProd]
      _ = (1-t)⁻¹ := by field_simp; ring


theorem QR_value {t : ℝ} (ht : 0<t) (ht' : t≤1/3) :
    let z := t*(1-t)^2
    Summable (term Q z) ∧ Summable (term R z) ∧ value Q z=t ∧ value R z=(1-t)⁻¹ := by
  let z := t*(1-t)^2
  have hz0 : 0<z := mul_pos ht (sq_pos_of_ne_zero (by linarith))
  have hQ := summable_of_sum_range_le (term_nonneg (fun n => (Q_R_nonneg n).1) hz0.le)
    (fun n => (QR_partial_bound ht ht' n).1)
  have hR := summable_of_sum_range_le (term_nonneg (fun n => (Q_R_nonneg n).2) hz0.le)
    (fun n => (QR_partial_bound ht ht' n).2)
  have hQt : value Q z≤t := Real.tsum_le_of_sum_range_le (term_nonneg (fun n => (Q_R_nonneg n).1) hz0.le)
    (fun n => (QR_partial_bound ht ht' n).1)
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
  have hz_eq : z = value Q z*(1-value Q z)^2 := by
    calc
      z = z*((1-value Q z)*value R z)^2 := by rw [hh]; ring
      _ = (z*(value R z)^2)*(1-value Q z)^2 := by ring
      _ = _ := by rw [← hQexp]
  have hQt' : value Q z=t := by
    by_contra hn
    have hlt : value Q z<t := lt_of_le_of_ne hQt hn
    have hp : 0<1-2*(t+value Q z)+t^2+t*value Q z+(value Q z)^2 := by
      have h1 := mul_nonneg (show 0≤1-t by linarith) (show 0≤1-3*t by linarith)
      have h2 := mul_pos (show 0<2-3*t by linarith) (sub_pos.mpr hlt)
      nlinarith [sq_nonneg (t-value Q z)]
    have hh' := mul_pos (sub_pos.mpr hlt) hp
    dsimp [z] at hz_eq
    nlinarith
  refine ⟨hQ,hR,hQt',?_⟩
  rw [hQt'] at hh
  exact (eq_div_iff (show 1-t≠0 by linarith)).2 (by simpa [mul_comm] using hh) |>.trans (by simp [one_div])

theorem S_partial_bound {t : ℝ} (ht : 0<t) (ht' : t≤1/3) (N : ℕ) :
    partialValue S (t*(1-t)^2) N≤(1-t^2)⁻¹ := by
  let z := t*(1-t)^2
  have hz : 0≤z := mul_nonneg ht.le (sq_nonneg _)
  have ht1 : 0<1-t^2 := by nlinarith
  have hInv : 0≤(1-t^2)⁻¹ := inv_nonneg.mpr ht1.le
  obtain ⟨hq,_,hvq,_⟩ := QR_value ht ht'
  have hQQ := eval_mul hz (fun n => (Q_R_nonneg n).1) (fun n => (Q_R_nonneg n).1) hq hq
  have hQQ' : Summable (term (Q^2) z) ∧ value (Q^2) z=t^2 := by
    rw [pow_two]
    exact ⟨hQQ.1,by rw [hQQ.2,hvq,pow_two]⟩
  have hb : ∀ n,partialValue (Q^2) z n≤t^2 := by
    intro n
    rw [← hQQ'.2]
    exact hQQ'.1.sum_le_tsum _ (fun i _ => term_nonneg Q_sq_nonneg hz i)
  have hQ0 : (Q^2).coeff 0=0 := by rw [coeff_zero_eq_constantCoeff_apply,map_pow,Q_const,zero_pow (by decide : 2≠0)]
  induction N with
  | zero => simp [partialValue,hInv]
  | succ N ih =>
    change partialValue S z (N+1)≤(1-t^2)⁻¹
    conv_lhs => rw [S_expand,partial_add_one]
    have hMul := partial_mul_zero Q_sq_nonneg S_nonneg hQ0 hz N
    have hProd := mul_le_mul (hb (N+1)) ih (partial_nonneg S_nonneg hz N) (sq_nonneg t)
    calc
      _ ≤ 1+partialValue (Q^2) z (N+1)*partialValue S z N := by linarith only [hMul]
      _ ≤ 1+t^2*(1-t^2)⁻¹ := by linarith only [hProd]
      _ = (1-t^2)⁻¹ := by field_simp; ring

theorem S_value {t : ℝ} (ht : 0<t) (ht' : t≤1/3) :
    let z := t*(1-t)^2
    Summable (term S z) ∧ value S z=(1-t^2)⁻¹ := by
  let z := t*(1-t)^2
  have hz : 0≤z := mul_nonneg ht.le (sq_nonneg _)
  have hS := summable_of_sum_range_le (term_nonneg S_nonneg hz) (S_partial_bound ht ht')
  obtain ⟨hq,_,hvq,_⟩ := QR_value ht ht'
  have hQQ := eval_mul hz (fun n => (Q_R_nonneg n).1) (fun n => (Q_R_nonneg n).1) hq hq
  have hQQ' : Summable (term (Q^2) z) ∧ value (Q^2) z=t^2 := by
    rw [pow_two]; exact ⟨hQQ.1,by rw [hQQ.2,hvq,pow_two]⟩
  have hProd := eval_mul hz Q_sq_nonneg S_nonneg hQQ'.1 hS
  have hh := congrArg (fun A => value A z) S_expand
  rw [(eval_add (eval_one z).1 hProd.1).2,(eval_one z).2,hProd.2,hQQ'.2] at hh
  refine ⟨hS,?_⟩
  have hh' : value S z*(1-t^2)=1 := by linarith
  exact (eq_div_iff (show 1-t^2≠0 by nlinarith)).2 hh' |>.trans (by simp [one_div])


theorem actualI_nonneg (n : ℕ) : 0≤actualI.coeff n := by
  unfold actualI
  rw [coeff_mk]
  split_ifs <;> positivity

theorem derivative_value
    (hcomp : PlanarEnumeration.brownSeries 1=1+PlanarEnumeration.brownSeries 1*
      actualI.subst (X*(PlanarEnumeration.brownSeries 1)^2))
    {t : ℝ} (ht : 0<t) (ht' : t≤1/3) :
    let z := t*(1-t)^2
    Summable (term (PowerSeries.derivative (R:=ℚ) actualI) z) ∧
      value (PowerSeries.derivative (R:=ℚ) actualI) z=(1-t^2)⁻¹^3 := by
  let z := t*(1-t)^2
  have hz : 0≤z := mul_nonneg ht.le (sq_nonneg _)
  obtain ⟨hs,hv⟩ := S_value ht ht'
  have hSS := eval_mul hz S_nonneg S_nonneg hs hs
  have hSSS := eval_mul hz (coeff_mul_nonneg S_nonneg S_nonneg) S_nonneg hSS.1 hs
  rw [I_derivative_eq hcomp,show S^3=S*S*S by ring]
  refine ⟨hSSS.1,?_⟩
  rw [hSSS.2,hSS.2,hv]
  ring

theorem actualI_summable
    (hcomp : PlanarEnumeration.brownSeries 1=1+PlanarEnumeration.brownSeries 1*
      actualI.subst (X*(PlanarEnumeration.brownSeries 1)^2))
    {t : ℝ} (ht : 0<t) (ht' : t≤1/3) :
    Summable (term actualI (t*(1-t)^2)) := by
  let z := t*(1-t)^2
  have hz : 0≤z := mul_nonneg ht.le (sq_nonneg _)
  have hd := (derivative_value hcomp ht ht').1
  apply (summable_nat_add_iff 1).1
  apply Summable.of_nonneg_of_le (fun n => term_nonneg actualI_nonneg hz (n+1)) _
    (hd.mul_left z)
  intro n
  unfold term
  rw [coeff_derivative,pow_succ]
  push_cast
  change (actualI.coeff (n+1):ℝ)*(z^n*z)≤z*((actualI.coeff (n+1):ℝ)*((n:ℝ)+1)*z^n)
  have hA : 0≤(actualI.coeff (n+1):ℝ) := by exact_mod_cast actualI_nonneg (n+1)
  have h1 := mul_nonneg (show 0≤(n:ℝ) by positivity)
    (mul_nonneg hA (mul_nonneg (pow_nonneg hz n) hz))
  nlinarith

theorem actualI_positive_relation
    (hcomp : PlanarEnumeration.brownSeries 1=1+PlanarEnumeration.brownSeries 1*
      actualI.subst (X*(PlanarEnumeration.brownSeries 1)^2)) :
    (1+Q)^2=R+(1+Q)^2*actualI := by
  have h := congrArg (substAlgHom (R:=ℚ) Q_subst) (actualI_parameter hcomp)
  simp only [map_mul,map_pow,map_sub,map_one,map_add,coe_substAlgHom] at h
  rw [subst_X Q_subst,subst_comp_subst_apply (HasSubst.of_constantCoeff_zero qChange_const) Q_subst,
    show qChange.subst Q=X from subst_substInvOfIsUnit_right qChange qChange_const qChange_unit,X_subst] at h
  linear_combination R*h-(1+Q)^2*(1-actualI)*R_inv

theorem actualI_value
    (hcomp : PlanarEnumeration.brownSeries 1=1+PlanarEnumeration.brownSeries 1*
      actualI.subst (X*(PlanarEnumeration.brownSeries 1)^2))
    {t : ℝ} (ht : 0<t) (ht' : t≤1/3) :
    let z := t*(1-t)^2
    value actualI z=1-((1-t)*(1+t)^2)⁻¹ := by
  let z := t*(1-t)^2
  have hz : 0≤z := mul_nonneg ht.le (sq_nonneg _)
  obtain ⟨hq,hr,hvq,hvr⟩ := QR_value ht ht'
  have hi := actualI_summable hcomp ht ht'
  have hpos : ∀ n,0≤(1+Q:PS).coeff n := by
    intro n
    rw [map_add,coeff_one]
    exact add_nonneg (by split_ifs <;> norm_num) (Q_R_nonneg _).1
  have hsum := eval_add (eval_one z).1 hq
  have hap := eval_mul hz hpos hpos hsum.1 hsum.1
  have hA : Summable (term ((1+Q)^2) z) ∧ value ((1+Q)^2) z=(1+t)^2 := by
    rw [pow_two]
    exact ⟨hap.1,by rw [hap.2,hsum.2,(eval_one z).2,hvq,pow_two]⟩
  have hmul := eval_mul hz (by rw [pow_two]; exact coeff_mul_nonneg hpos hpos) actualI_nonneg hA.1 hi
  have hh := congrArg (fun A => value A z) (actualI_positive_relation hcomp)
  rw [(eval_add hr hmul.1).2,hmul.2,hvr,hA.2] at hh
  have h1 : (1-t)≠0 := by linarith
  have h2 : (1+t)≠0 := by linarith
  field_simp at hh ⊢
  nlinarith only [hh]

open Pruning

theorem value_actualI_rootSeries (z : ℝ) (hs : Summable (term actualI z)) :
    value actualI z=Pruning.rootSeries classCoeff z := by
  unfold value Pruning.rootSeries
  rw [hs.tsum_eq_zero_add]
  have h0 : term actualI z 0=0 := by simp [term,actualI]
  rw [h0,zero_add]
  apply tsum_congr
  intro n
  unfold term actualI classCoeff
  rw [coeff_mk]
  simp

/-- Exact actual irreducible count series and marked derivative values,
including the critical endpoint, derived solely from the formal
root-piece composition. -/
theorem exact_irred_values
    (hcomp : PlanarEnumeration.brownSeries 1=1+PlanarEnumeration.brownSeries 1*
      actualI.subst (X*(PlanarEnumeration.brownSeries 1)^2))
    {t : ℝ} (ht : 0<t) (ht' : t≤1/2) :
    Summable (fun n => classCoeff n*(fuseZ t)^(n+1)) ∧
    Pruning.rootSeries classCoeff (fuseZ t)=fuseC t ∧
    Summable (rootDerivTerm classCoeff (fuseZ t)) ∧
    (∑' n, rootDerivTerm classCoeff (fuseZ t) n)=FusySupercritical.parameterSlope t := by
  let q := t/(1+t)
  have hq : 0<q := by dsimp [q]; positivity
  have hq' : q≤1/3 := by dsimp [q]; apply (div_le_iff₀ (by linarith)).2; linarith
  have hparam : q*(1-q)^2=fuseZ t := by
    unfold fuseZ q
    field_simp
    ring
  have hi := actualI_summable hcomp hq hq'
  have hv := actualI_value hcomp hq hq'
  have hd := derivative_value hcomp hq hq'
  rw [hparam] at hi hv
  change Summable (term (PowerSeries.derivative (R:=ℚ) actualI) (q*(1-q)^2)) ∧
    value (PowerSeries.derivative (R:=ℚ) actualI) (q*(1-q)^2)=(1-q^2)⁻¹^3 at hd
  rw [hparam] at hd
  refine ⟨?_,?_,?_,?_⟩
  · have hh := (summable_nat_add_iff 1).2 hi
    apply hh.congr
    intro n
    unfold term actualI classCoeff
    rw [coeff_mk]
    simp
  · rw [← value_actualI_rootSeries _ hi,hv]
    have h1 : 1+t≠0 := by linarith
    have h2 : 1+2*t≠0 := by linarith
    have he : (1-q)*(1+q)^2=(1+2*t)^2/(1+t)^3 := by
      unfold q
      field_simp
      ring
    rw [he]
    unfold fuseC fuseZ
    have he2 : 1+t/(1+t)^3*(1+t-t^2)=(1+2*t)^2/(1+t)^3 := by field_simp; ring
    rw [he2]
    field_simp
    ring
  · exact hd.1.congr (derivative_term_classCoeff _)
  · calc
      _ = value (PowerSeries.derivative (R:=ℚ) actualI) (fuseZ t) := by
        unfold value
        apply tsum_congr
        intro n
        exact (derivative_term_classCoeff _ n).symm
      _ = _ := by
        rw [hd.2]
        unfold FusySupercritical.parameterSlope q
        have h1 : 1+t≠0 := by linarith
        have h2 : 1+2*t≠0 := by linarith
        have he : 1-(t/(1+t))^2=(1+2*t)/(1+t)^2 := by field_simp; ring
        rw [he]
        field_simp

end RandomThresholds.IrredSubcriticalValue

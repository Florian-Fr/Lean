import RandomThresholds.TwoPoleLaw
import RandomThresholds.RootActiveUniform

set_option autoImplicit false
noncomputable section
open Finset MeasureTheory ProbabilityTheory SimpleGraph Filter Topology
open scoped BigOperators Classical
namespace RandomThresholds
open RootActiveUniform

def poleScale (a b : Bool) : ℕ := if a && b then 1 else if a || b then 2 else 3

theorem poleRate_mul_scale (p : unitInterval) (a b : Bool) :
    poleRate p a b*(p:ℝ)^poleScale a b = (p:ℝ)^3*(1-(p:ℝ))^(poleScale a b-1) := by
  cases a <;> cases b <;> simp [poleRate,poleScale] <;> ring

theorem poleRate_upper (p : unitInterval) (a b : Bool) :
    poleRate p a b ≤ (p:ℝ)^(3-poleScale a b) := by
  cases a <;> cases b <;> simp [poleRate,poleScale] <;>
    nlinarith [p.2.1,p.2.2,mul_nonneg p.2.1 (sub_nonneg.mpr p.2.2)]

def poolTolerance (n : ℕ) : ℝ := (n:ℝ)^(-(1/100:ℝ))

theorem poolTolerance_tendsto : Tendsto poolTolerance atTop (𝓝 0) :=
  powUpper_tends_zero (powExact_rpow (-(1/100:ℝ))).1 (by norm_num)

theorem poleMean_scaled_bias {c : ℝ} (hc : 0<c) (hc1 : c≤1) :
    ∀ᶠ n : ℕ in atTop, ∀ a b : Bool,
      |((n-2:ℕ):ℝ)*poleRate (scaledParam 3 c n) a b *
        (scaledParam 3 c n:ℝ)^poleScale a b - c^3| +
        2*(scaledParam 3 c n:ℝ) ≤ poolTolerance n/2 := by
  have hp := powExact_scaledParam (by norm_num : 0<3) hc hc1
  have hN := powExact_rpow (-1:ℝ)
  have hsum := powUpper_add (powUpper_constMul hp.1 (c := 8) (by norm_num))
    (powUpper_constMul hN.1 (c := 4) (by norm_num))
  have hdom := powUpper_eventually_le hsum (powExact_rpow (-(1/100:ℝ))).2 (by norm_num)
  filter_upwards [hdom,eventually_ge_atTop (2:ℕ)] with n hdom hn a b
  let p := scaledParam 3 c n
  have hn' : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hp3 : (p:ℝ)^3 = c^3/(n:ℝ) := scaledParam_pow (by norm_num : 0<3) (by omega) hc.le hc1
  have hc3 : 0 ≤ c^3 ∧ c^3 ≤ 1 := ⟨by positivity,pow_le_one₀ hc.le hc1⟩
  have hlow : 1-2*(p:ℝ) ≤ (1-(p:ℝ))^(poleScale a b-1) := by
    cases a <;> cases b <;> simp [poleScale] <;> nlinarith [p.2.1,p.2.2]
  have hupp : (1-(p:ℝ))^(poleScale a b-1) ≤ 1 :=
    pow_le_one₀ (sub_nonneg.mpr p.2.2) (by linarith [p.2.1])
  have hEq : ((n-2:ℕ):ℝ)*(p:ℝ)^3 = (1-2/(n:ℝ))*c^3 := by
    rw [hp3,Nat.cast_sub hn]
    field_simp [hn'.ne']
    ring
  have hf : 0 ≤ (1-2/(n:ℝ))*c^3 := by rw [← hEq]; exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg p.2.1 _)
  have hC : (1-2/(n:ℝ))*c^3 ≤ 1 := by
    have h0 := div_nonneg (by norm_num : (0:ℝ)≤2) hn'.le
    nlinarith [mul_nonneg h0 hc3.1]
  have hbase : ((n-2:ℕ):ℝ)*poleRate p a b*(p:ℝ)^poleScale a b =
      (1-2/(n:ℝ))*c^3*(1-(p:ℝ))^(poleScale a b-1) := by
    rw [mul_assoc,poleRate_mul_scale,← mul_assoc,hEq]
  change 8*(p:ℝ)+4*(n:ℝ)^(-1:ℝ) ≤ poolTolerance n at hdom
  rw [Real.rpow_neg_one] at hdom
  change |((n-2:ℕ):ℝ)*poleRate p a b*(p:ℝ)^poleScale a b-c^3|+2*(p:ℝ) ≤ _
  rw [hbase,abs_of_nonpos]
  · have h := mul_le_mul_of_nonneg_left hlow hf
    have h2 := mul_le_mul_of_nonneg_left hC (mul_nonneg (by norm_num : (0:ℝ)≤2) p.2.1)
    have h3 : c^3*(2/(n:ℝ)) ≤ 2/(n:ℝ) := by
      simpa using (mul_le_mul_of_nonneg_right hc3.2 (by positivity : 0≤2/(n:ℝ)))
    simp only [div_eq_mul_inv] at *
    nlinarith
  · have h := mul_le_mul_of_nonneg_left hupp hf
    nlinarith [mul_nonneg hc3.1 (show 0≤2/(n:ℝ) by positivity)]

/-- Uniform quantitative scaled deviations for one exposed pool, valid
for both state counts and state counts minus the two fixed roots. -/
theorem poleScaled_failure_bound {c : ℝ} (hc : 0<c) (hc1 : c≤1) :
    ∀ᶠ n : ℕ in atTop, ∀ (r x : Fin n), r≠x → ∀ a b : Bool,
      ∀ j : ℕ, j≤2 →
      (flagGraphLaw n (scaledParam 3 c n)).real {G |
        poolTolerance n <
          |(((poleClass r x (observedEdges (twoPoleTests r x) G) a b).card-j:ℕ):ℝ)*
           (scaledParam 3 c n:ℝ)^poleScale a b-c^3|} ≤
        4*((n:ℝ)*(scaledParam 3 c n:ℝ)^(3+poleScale a b))/(poolTolerance n)^2 := by
  filter_upwards [poleMean_scaled_bias hc hc1,eventually_ge_atTop (2:ℕ)] with n hbias hn r x hne a b j hj
  let p := scaledParam 3 c n
  let k := poleScale a b
  let e := poolTolerance n
  have hn' : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hp : (0:ℝ)<p := by rw [scaledParam_coe (by omega) hc.le hc1]; positivity
  have hek : 0<e := Real.rpow_pos_of_pos hn' _
  have hpk : 0<(p:ℝ)^k := pow_pos hp _
  have hε : 0<e/(2*(p:ℝ)^k) := by positivity
  have hC := poleClass_concentration p r x a b hne (e/(2*(p:ℝ)^k)) hε
  let N (G : SimpleGraph (Fin n)) := (poleClass r x (observedEdges (twoPoleTests r x) G) a b).card
  let M := ((n-2:ℕ):ℝ)*poleRate p a b
  have hsub : {G : SimpleGraph (Fin n) | e < |((N G-j:ℕ):ℝ)*(p:ℝ)^k-c^3|} ⊆
      {G | e/(2*(p:ℝ)^k) ≤ |(N G:ℝ)-M|} := by
    intro G hG
    change e < |((N G-j:ℕ):ℝ)*(p:ℝ)^k-c^3| at hG
    change e/(2*(p:ℝ)^k) ≤ |(N G:ℝ)-M|
    have hdiff : (N G:ℝ)-((N G-j:ℕ):ℝ) ≤ 2 := by
      by_cases h : j≤N G
      · rw [Nat.cast_sub h]; have H : (j:ℝ) ≤ 2 := by exact_mod_cast hj
        linarith
      · have hh : (N G-j:ℕ)=0 := Nat.sub_eq_zero_of_le (by omega)
        rw [hh,Nat.cast_zero,sub_zero]; exact_mod_cast (show N G≤2 by omega)
    have hdiff0 : 0≤(N G:ℝ)-((N G-j:ℕ):ℝ) := sub_nonneg.mpr (by exact_mod_cast Nat.sub_le _ _)
    have hpkp : (p:ℝ)^k ≤ p := by
      cases a <;> cases b <;> simp [k,poleScale] <;> nlinarith [p.2.1,p.2.2,mul_nonneg p.2.1 (sub_nonneg.mpr p.2.2)]
    have hdelta : |((N G-j:ℕ):ℝ)*(p:ℝ)^k-(N G:ℝ)*(p:ℝ)^k| ≤ 2*(p:ℝ) := by
      rw [← sub_mul,abs_mul,abs_of_nonpos (by linarith : ((N G-j:ℕ):ℝ)-(N G:ℝ)≤0),abs_of_pos hpk]
      nlinarith [mul_le_mul hdiff hpkp (by positivity : 0≤(p:ℝ)^k) (by norm_num : (0:ℝ)≤2)]
    have hh := abs_add_le
      (((N G-j:ℕ):ℝ)*(p:ℝ)^k-(N G:ℝ)*(p:ℝ)^k)
      ((N G:ℝ)*(p:ℝ)^k-c^3)
    have hh2 := abs_add_le (((N G:ℝ)-M)*(p:ℝ)^k) (M*(p:ℝ)^k-c^3)
    rw [abs_mul,abs_of_pos hpk] at hh2
    have h1 : |((N G-j:ℕ):ℝ)*(p:ℝ)^k-c^3| ≤
      |((N G-j:ℕ):ℝ)*(p:ℝ)^k-(N G:ℝ)*(p:ℝ)^k| + |(N G:ℝ)*(p:ℝ)^k-c^3| := by
      convert hh using 2; ring
    have h2 : |(N G:ℝ)*(p:ℝ)^k-c^3| ≤ |(N G:ℝ)-M| * (p:ℝ)^k + |M*(p:ℝ)^k-c^3| := by
      convert hh2 using 2; ring
    have hb := hbias a b
    change |M*(p:ℝ)^k-c^3|+2*(p:ℝ) ≤ e/2 at hb
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  have hbound : ((n-2:ℕ):ℝ)*poleRate p a b / (e/(2*(p:ℝ)^k))^2 ≤
      4*((n:ℝ)*(p:ℝ)^(3+k))/e^2 := by
    have hM1 : ((n-2:ℕ):ℝ) ≤ n := by exact_mod_cast Nat.sub_le n 2
    have hrate := poleRate_upper p a b
    have hk3 : 3-k+2*k=3+k := by cases a <;> cases b <;> simp [k,poleScale]
    have hM2 : ((n-2:ℕ):ℝ)*poleRate p a b ≤ (n:ℝ)*(p:ℝ)^(3-k) :=
      mul_le_mul hM1 hrate (by have hp0 := p.2.1; have hp1 := sub_nonneg.mpr p.2.2; cases a <;> cases b <;> simp [poleRate] <;> positivity) (Nat.cast_nonneg _)
    calc
      _ ≤ ((n:ℝ)*(p:ℝ)^(3-k))/(e/(2*(p:ℝ)^k))^2 := div_le_div_of_nonneg_right hM2 (sq_nonneg _)
      _ = _ := by
        rw [← hk3,pow_add,pow_mul]
        field_simp [hek.ne',hpk.ne']
        ring
  exact (measureReal_mono hsub (measure_ne_top _ _)).trans (hC.trans hbound)


def goodPoleSizes {n : ℕ} (p : unitInterval) (e y : ℝ) (r x : Fin n)
    (O : Finset (Sym2 (Fin n))) : Prop :=
  2 ≤ (poleClass r x O true true).card ∧
    sizesGood p e y ((poleClass r x O true true).card-2)
      (poleClass r x O true false).card (poleClass r x O false true).card
      (poleClass r x O false false).card

def poolFailureUpper (c : ℝ) (n : ℕ) : ℝ :=
  16*((n:ℝ)*(scaledParam 3 c n:ℝ)^4)/(poolTolerance n)^2

theorem poolFailureUpper_tendsto {c : ℝ} (hc : 0<c) (hc1 : c≤1) :
    Tendsto (poolFailureUpper c) atTop (𝓝 0) := by
  have hp := powExact_scaledParam (by norm_num : 0<3) hc hc1
  have hP := powUpper_natPower hp.1 4
  have hN : PowUpper (fun n : ℕ => (n:ℝ)) 1 := by simpa using (powExact_rpow 1).1
  have hQ := (powExact_rpow (1/50:ℝ)).1
  have hprod := powUpper_constMul (powUpper_mul (powUpper_mul hN hP) hQ) (c := 16) (by norm_num)
  have h := powUpper_tends_zero hprod (by norm_num)
  apply h.congr'
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  unfold poolFailureUpper poolTolerance
  have hn' : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  rw [show ((n:ℝ)^(-(1/100:ℝ)))^2 = (n:ℝ)^(-(1/50:ℝ)) by
    rw [← Real.rpow_natCast,← Real.rpow_mul hn'.le]; norm_num]
  rw [Real.rpow_neg hn'.le]
  simp only [div_eq_mul_inv,inv_inv]
  ring

theorem goodPoleSizes_failure_eventually {c : ℝ} (hc : 0<c) (hc1 : c≤1) :
    ∀ᶠ n : ℕ in atTop, ∀ r x : Fin n, r≠x →
      (flagGraphLaw n (scaledParam 3 c n)).real {G |
        ¬ goodPoleSizes (scaledParam 3 c n) (poolTolerance n) (c^3) r x
          (observedEdges (twoPoleTests r x) G)} ≤ poolFailureUpper c n := by
  have ht := poolTolerance_tendsto.eventually_lt_const (show 0<c^3 by positivity)
  filter_upwards [poleScaled_failure_bound hc hc1,ht] with n h hTol r x hne
  let p := scaledParam 3 c n
  let F := fun a b j => {G : SimpleGraph (Fin n) | poolTolerance n <
      |(((poleClass r x (observedEdges (twoPoleTests r x) G) a b).card-j:ℕ):ℝ)*
       (p:ℝ)^poleScale a b-c^3|}
  have hbound (a b : Bool) (j : ℕ) (hj : j≤2) :
      (flagGraphLaw n p).real (F a b j) ≤ 4*((n:ℝ)*(p:ℝ)^4)/(poolTolerance n)^2 := by
    refine (h r x hne a b j hj).trans ?_
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    apply pow_le_pow_of_le_one p.2.1 p.2.2
    cases a <;> cases b <;> simp [poleScale]
  have hsub : {G : SimpleGraph (Fin n) | ¬ goodPoleSizes p (poolTolerance n) (c^3) r x
        (observedEdges (twoPoleTests r x) G)} ⊆
      (F true true 2 ∪ F true false 0) ∪ (F false true 0 ∪ F false false 0) := by
    intro G hG
    by_contra H
    simp only [Set.mem_union,not_or,F,Set.mem_ofPred_eq,poleScale,Bool.true_and,Bool.false_and,Bool.true_or,Bool.false_or,ite_true,Nat.sub_zero,pow_one] at H
    have hS : 2 ≤ (poleClass r x (observedEdges (twoPoleTests r x) G) true true).card := by
      by_contra hS
      have hz : (poleClass r x (observedEdges (twoPoleTests r x) G) true true).card-2=0 := by omega
      have hh := H.1.1
      change ¬ poolTolerance n < |(((poleClass r x (observedEdges (twoPoleTests r x) G) true true).card-2:ℕ):ℝ)*(p:ℝ)-c^3| at hh
      rw [hz,Nat.cast_zero,zero_mul,zero_sub,abs_neg,abs_of_pos (by positivity : 0<c^3)] at hh
      exact hh hTol
    apply hG
    refine ⟨hS,?_⟩
    exact ⟨not_lt.mp H.1.1,not_lt.mp H.1.2,not_lt.mp H.2.1,not_lt.mp H.2.2⟩
  calc
    _ ≤ (flagGraphLaw n p).real ((F true true 2 ∪ F true false 0) ∪ (F false true 0 ∪ F false false 0)) :=
      measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ((flagGraphLaw n p).real (F true true 2)+(flagGraphLaw n p).real (F true false 0))+
        ((flagGraphLaw n p).real (F false true 0)+(flagGraphLaw n p).real (F false false 0)) :=
      (measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _) (measureReal_union_le _ _))
    _ ≤ _ := by
      change _ ≤ 16*((n:ℝ)*(p:ℝ)^4)/(poolTolerance n)^2
      rw [show 16*((n:ℝ)*(p:ℝ)^4)/(poolTolerance n)^2 = 4*(4*((n:ℝ)*(p:ℝ)^4)/(poolTolerance n)^2) by ring]
      linarith [hbound true true 2 (by norm_num),hbound true false 0 (by norm_num),
        hbound false true 0 (by norm_num),hbound false false 0 (by norm_num)]

end RandomThresholds

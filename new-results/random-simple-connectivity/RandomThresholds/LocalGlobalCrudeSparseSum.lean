import RandomThresholds.LocalGlobalPolylogBudgets
import RandomThresholds.LocalGlobalSmallBoundaryProbability

/-! Crude sparsity event for all bounded charts. A larger harmless
polylogarithmic test-choice factor is allowed: choosing t q distinct
tests from at most V^k actual tests costs ≤V^(k t q). For flag
(a,t,k)=(3,4,2), for LM (2,3,3). In both, t>a gives a fixed negative
power of n per quotient label. -/
set_option autoImplicit false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
noncomputable section
open Filter Topology Finset MeasureTheory ProbabilityTheory
open scoped BigOperators
namespace RandomThresholds
open LocalGlobal

def crudeRoleCap (C0 : ℝ) (n : ℕ) : ℕ :=
  localChartCutoff n * ⌈C0*Real.log (n:ℝ)⌉₊

def crudeSparseBase (a t k : ℕ) (c C0 : ℝ) (n : ℕ) : ℝ :=
  2*c^t*(crudeRoleCap C0 n:ℝ)^(k*t)*(n:ℝ)^(1-(t:ℝ)/a)

def crudeSparseSum (a t k : ℕ) (c C0 : ℝ) (n Q : ℕ) : ℝ :=
  ∑ q ∈ range Q, (crudeSparseBase a t k c C0 n)^(q+1)

theorem crudeRoleCap_le_log_pow (C0 : ℝ) (hC0 : 0≤C0) :
    ∀ᶠ n : ℕ in atTop, (crudeRoleCap C0 n:ℝ)≤(Real.log (n:ℝ))^33 := by
  have hlog : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hlog.eventually_ge_atTop (2*(C0+2))] with n hn
  let L := Real.log (n:ℝ)
  have hL : 1≤L := by dsimp [L]; linarith
  have hL0 : 0<L := by linarith
  have h30 : (1:ℝ)≤L^30 := one_le_pow₀ hL
  have hM : (⌈L^30⌉₊:ℝ)≤2*L^30 :=
    (Nat.ceil_lt_add_one (pow_nonneg hL0.le _)).le.trans (by linarith)
  have hv : (⌈C0*L⌉₊:ℝ)≤(C0+1)*L :=
    (Nat.ceil_lt_add_one (mul_nonneg hC0 hL0.le)).le.trans (by nlinarith)
  have hL2 : 2*(C0+1)≤L^2 := by
    have hll : 2*(C0+2)≤L := hn
    nlinarith [mul_nonneg hL0.le (sub_nonneg.mpr hL)]
  change ((⌈L^30⌉₊*⌈C0*L⌉₊:ℕ):ℝ) ≤ L^33
  push_cast
  calc
    _ ≤ (2*L^30)*((C0+1)*L) := mul_le_mul hM hv (by positivity) (by positivity)
    _ = (2*(C0+1))*L^31 := by ring
    _ ≤ L^2*L^31 := mul_le_mul_of_nonneg_right hL2 (by positivity)
    _ = _ := by ring

theorem crudeSparseBase_tends_zero (a t k : ℕ) (ha : 0<a) (ht : a<t)
    (c C0 : ℝ) (hc : 0≤c) (hC0 : 0≤C0) :
    Tendsto (crudeSparseBase a t k c C0) atTop (𝓝 0) := by
  let δ := (t:ℝ)/a-1
  have hδ : 0<δ := by
    dsimp [δ]
    exact sub_pos.mpr ((lt_div_iff₀ (by exact_mod_cast ha : (0:ℝ)<a)).mpr
      (by simpa using (show (a:ℝ)<t by exact_mod_cast ht)))
  have h := (isLittleO_log_rpow_rpow_atTop (33*(k*t):ℝ) hδ).tendsto_div_nhds_zero
  have h' : Tendsto (fun x : ℝ => (Real.log x)^(33*(k*t))*x^(-δ)) atTop (𝓝 0) := by
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
    rw [show (33*(k*t):ℝ) = ((33*(k*t):ℕ):ℝ) by push_cast; ring,
      Real.rpow_natCast,Real.rpow_neg (by linarith : 0≤x),div_eq_mul_inv]
  have hnlim := (h'.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul (2*c^t)
  rw [mul_zero] at hnlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hnlim
    (Eventually.of_forall fun _ => by unfold crudeSparseBase; positivity) ?_
  filter_upwards [crudeRoleCap_le_log_pow C0 hC0,eventually_ge_atTop 1] with n hn hn1
  unfold crudeSparseBase
  have hpow := pow_le_pow_left₀ (by positivity : 0≤(crudeRoleCap C0 n:ℝ)) hn (k*t)
  rw [← pow_mul] at hpow
  have hexp : (1-(t:ℝ)/a) = -δ := by dsimp [δ]; ring
  rw [hexp]
  change 2*c^t*(crudeRoleCap C0 n:ℝ)^(k*t)*(n:ℝ)^(-δ) ≤
    (2*c^t)*((Real.log (n:ℝ))^(33*(k*t))*(n:ℝ)^(-δ))
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by positivity))
    (by positivity)

theorem crudeSparseSum_tends_zero (a t k : ℕ) (ha : 0<a) (ht : a<t)
    (c C0 : ℝ) (hc : 0≤c) (hC0 : 0≤C0) (Q : ℕ→ℕ) :
    Tendsto (fun n : ℕ => crudeSparseSum a t k c C0 n (Q n)) atTop (𝓝 0) := by
  have hbase := crudeSparseBase_tends_zero a t k ha ht c C0 hc hC0
  have hlim := hbase.const_mul (2:ℝ)
  rw [mul_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun n => Finset.sum_nonneg fun _ _ => by unfold crudeSparseBase; positivity) ?_
  filter_upwards [hbase.eventually_le_const (by norm_num : (0:ℝ)<1/2)] with n hn
  let b := crudeSparseBase a t k c C0 n
  have hb : 0≤b := by dsimp [b,crudeSparseBase]; positivity
  have hb1 : b<1 := by dsimp [b]; linarith
  have hgeo : ∑ i ∈ range (Q n), b^i ≤ 2 := (geom_sum_range_le_inv hb hb1 _).trans
    ((div_le_iff₀ (sub_pos.mpr hb1)).mpr (by dsimp [b]; linarith))
  unfold crudeSparseSum
  simp only [pow_succ,← Finset.sum_mul]
  exact (mul_le_mul_of_nonneg_right hgeo hb)

/-- Exact crude budget factor from selecting t q distinct tests
among V^k candidates. The factor two accounts for the summed
internal-class first-role weight (eventually at most two). -/
theorem crudeSparseBase_eq_actual {a t k n : ℕ} {c C0 : ℝ}
    (_ha : 0<a) (hn : 1≤n) (hc : 0≤c) (hc1 : c≤1) :
    (2*(n:ℝ))*(crudeRoleCap C0 n:ℝ)^(k*t)*(scaledParam a c n:ℝ)^t =
      crudeSparseBase a t k c C0 n := by
  have hn0 : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  rw [scaledParam_coe hn hc hc1, mul_pow,← Real.rpow_natCast ((n:ℝ)^(-(1/(a:ℝ)))) t,
    ← Real.rpow_mul hn0.le]
  have he : -(1/(a:ℝ))*(t:ℝ) = -(t:ℝ)/a := by ring
  rw [he]
  unfold crudeSparseBase
  calc
    _ = 2*c^t*(crudeRoleCap C0 n:ℝ)^(k*t)*((n:ℝ)*(n:ℝ)^(-(t:ℝ)/a)) := by ring
    _ = _ := by
      have he' : (n:ℝ)*(n:ℝ)^(-(t:ℝ)/a) = (n:ℝ)^(1-(t:ℝ)/a) := by
        calc
          _ = (n:ℝ)^(1:ℝ)*(n:ℝ)^(-(t:ℝ)/a) := by rw [Real.rpow_one]
          _ = _ := by rw [← Real.rpow_add hn0]; congr 1; ring
      rw [he']

/-- Count choices of a distinct finite test system, using only a
harmless upper bound V^k on the genuine available test universe. -/
theorem crude_test_system_card {ι : Type*} (D : Finset ι) (V k m : ℕ)
    (hD : D.card≤V^k) : (D.powersetCard m).card ≤ V^(k*m) := by
  rw [Finset.card_powersetCard,pow_mul]
  exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left hD _)

/-- Direct actual probability event for arbitrary sample spaces, with
weighted certificates of varying internal counts. Index q=0 denotes
one quotient label (hence there is no empty witness in this sum). -/
theorem crudeSparse_weighted_events_vanish {Ω κ : ℕ→Type*}
    [∀ n, MeasurableSpace (Ω n)] (μ : ∀ n, Measure (Ω n))
    (a t k : ℕ) (ha : 0<a) (ht : a<t) (c C0 : ℝ) (hc : 0≤c) (hC0 : 0≤C0)
    (Q : ℕ→ℕ) (F : ∀ n, ℕ→Finset (κ n)) (A : ∀ n, κ n→Set (Ω n))
    (hweight : ∀ᶠ n in atTop, ∀ q<Q n,
      (∑ x ∈ F n q, (μ n).real (A n x)) ≤ (crudeSparseBase a t k c C0 n)^(q+1)) :
    Tendsto (fun n : ℕ => (μ n).real (⋃ q∈range (Q n), ⋃ x∈F n q, A n x)) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (crudeSparseSum_tends_zero a t k ha ht c C0 hc hC0 Q)
    (Eventually.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [hweight] with n hn
  unfold crudeSparseSum
  calc
    _ ≤ ∑ q ∈ range (Q n), (μ n).real (⋃ x∈F n q,A n x) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ q ∈ range (Q n), ∑ x∈F n q,(μ n).real (A n x) :=
      Finset.sum_le_sum fun _ _ => measureReal_biUnion_finset_le _ _
    _ ≤ _ := Finset.sum_le_sum fun q hq => hn q (mem_range.mp hq)

#print axioms crudeRoleCap_le_log_pow
#print axioms crudeSparseBase_eq_actual
#print axioms crude_test_system_card
#print axioms crudeSparse_weighted_events_vanish
end RandomThresholds

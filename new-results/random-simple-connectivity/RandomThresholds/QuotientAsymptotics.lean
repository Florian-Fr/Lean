import RandomThresholds.PowerGrowth

/-! # Polynomial parameter specialization of the actual finite graph quotient bound -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open Finset MeasureTheory ProbabilityTheory SimpleGraph Filter Topology
open scoped BigOperators Classical
namespace RandomThresholds

def rowPopulationSize (n : ℕ) : ℕ := min n ⌊(n:ℝ)^(3/4:ℝ)⌋₊

structure RectParts (n : ℕ) where
  R : Finset (Fin n)
  B : Finset (Fin n)
  C : Fin 3 → Finset (Fin n)
  rows_card : R.card = rowPopulationSize n
  cols_card : B.card = n-rowPopulationSize n
  disjoint : Disjoint R B
  cover : R ∪ B = univ
  C_subset : ∀ j, C j ⊆ B
  C_card : ∀ j, (C j).card = (n-rowPopulationSize n)/3
  C_disjoint : ∀ i j, i ≠ j → Disjoint (C i) (C j)

def rectParts (n : ℕ) : RectParts n := Classical.choice (by
  obtain ⟨R,B,C,hR,hB,hd,hcover,hC,hCc,hCd⟩ := exists_rect_parts n (rowPopulationSize n)
    (min_le_left _ _)
  exact ⟨⟨R,B,C,hR,hB,hd,hcover,hC,hCc,hCd⟩⟩)

def floorPower (a : ℝ) (n : ℕ) : ℕ := ⌊(n:ℝ)^a⌋₊
def ceilPower (a : ℝ) (n : ℕ) : ℕ := ⌈(n:ℝ)^a⌉₊
def slack : ℝ := 1/1000

def quotientAlphabet (n : ℕ) : ℕ := ceilPower (1/24) n + 1
def quotientAlphabetZero (n : ℕ) : Fin (quotientAlphabet n) := ⟨0,by simp [quotientAlphabet]⟩

def rectLr := floorPower (1/3-slack)
def rectLb := floorPower (5/12-slack)
def rectLc := floorPower (3/4-slack)
def rectUr := ceilPower (1/3+slack)
def rectKc := ceilPower (5/12+slack)
def rectD := ceilPower (1/12+slack)
def rectUf := ceilPower (1/3+slack)
def rectDf := ceilPower (2/3+slack)
def rectM := ceilPower (17/12+2*slack)
def rectK := floorPower (11/6)
def rectJ := ceilPower (13/10)
def rectE := ceilPower (33/20)
def rectm (c : ℝ) (n : ℕ) : ℕ :=
  ⌊(scaledParam 3 c n : ℝ)^2*((rectParts n).C 0).card/8⌋₊

/-- Casts of floor/ceiling power parameters have their precise exponents. -/
theorem floorPower_growth {a : ℝ} (ha : 0 < a) : PowExact (fun n => (floorPower a n:ℝ)) a :=
  powExact_floor ha
theorem ceilPower_growth {a : ℝ} (ha : 0 < a) : PowExact (fun n => (ceilPower a n:ℝ)) a :=
  powExact_ceil ha

theorem rectR_growth : PowExact (fun n => ((rectParts n).R.card : ℝ)) (3/4) := by
  have hf := floorPower_growth (by norm_num : (0:ℝ)<3/4)
  have hn : PowExact (fun n : ℕ => (n:ℝ)) 1 := by
    simpa only [Real.rpow_one] using powExact_rpow 1
  have hb := powUpper_eventually_le hf.1 hn.2 (by norm_num)
  have he : (fun n => (floorPower (3/4) n:ℝ)) =ᶠ[atTop]
      (fun n => ((rectParts n).R.card : ℝ)) := by
    filter_upwards [hb] with n hb
    have hbn : floorPower (3/4) n ≤ n := by exact_mod_cast hb
    rw [(rectParts n).rows_card]
    change (floorPower (3/4) n:ℝ) = (min n (floorPower (3/4) n):ℕ)
    rw [min_eq_right hbn]
  exact ⟨powUpper_congr hf.1 he,powLower_congr hf.2 he⟩

theorem rectB_bounds : ∀ᶠ n : ℕ in atTop, (n:ℝ)/2 ≤ ((rectParts n).B.card : ℝ) ∧
    ((rectParts n).B.card : ℝ) ≤ n := by
  have hn : PowExact (fun n : ℕ => (n:ℝ)) 1 := by
    simpa only [Real.rpow_one] using powExact_rpow 1
  have hh := powUpper_eventually_le rectR_growth.1
    (powLower_constMul hn.2 (c := 1/2) (by norm_num)) (by norm_num)
  filter_upwards [hh] with n h
  have hr : rowPopulationSize n ≤ n := min_le_left _ _
  rw [(rectParts n).rows_card] at h
  rw [(rectParts n).cols_card,Nat.cast_sub hr]
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (rowPopulationSize n)]

theorem rectB_growth : PowExact (fun n => ((rectParts n).B.card : ℝ)) 1 := by
  exact ⟨⟨1,zero_le_one,rectB_bounds.mono (fun n h => ⟨Nat.cast_nonneg _,by simpa using h.2⟩)⟩,
    ⟨1/2,by norm_num,rectB_bounds.mono (fun n h => by simpa [div_eq_mul_inv,mul_comm] using h.1)⟩⟩

theorem rectC_bounds (j : Fin 3) : ∀ᶠ n : ℕ in atTop, (n:ℝ)/12 ≤ ((rectParts n).C j).card ∧
    (((rectParts n).C j).card : ℝ) ≤ n := by
  filter_upwards [rectB_bounds,eventually_ge_atTop (12:ℕ)] with n hB hn
  have hc : ((rectParts n).C j).card = (rectParts n).B.card/3 := by
    rw [(rectParts n).C_card,(rectParts n).cols_card]
  have h1 : (rectParts n).B.card ≤ 3*((rectParts n).C j).card+2 := by rw [hc]; omega
  have h2 : ((rectParts n).C j).card ≤ n := by
    exact (card_le_card ((rectParts n).C_subset j)).trans (by simpa using card_le_univ (rectParts n).B)
  have h1' : ((rectParts n).B.card:ℝ) ≤ 3*((rectParts n).C j).card+2 := by exact_mod_cast h1
  have h2' : (12:ℝ) ≤ n := by exact_mod_cast hn
  exact ⟨by linarith [hB.1],by exact_mod_cast h2⟩

theorem rectC_growth (j : Fin 3) : PowExact (fun n => (((rectParts n).C j).card : ℝ)) 1 := by
  exact ⟨⟨1,zero_le_one,(rectC_bounds j).mono (fun n h => ⟨Nat.cast_nonneg _,by simpa using h.2⟩)⟩,
    ⟨1/12,by norm_num,(rectC_bounds j).mono (fun n h => by simpa [div_eq_mul_inv,mul_comm] using h.1)⟩⟩

theorem rectm_growth {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) :
    PowExact (fun n => (rectm c n:ℝ)) (1/3) := by
  have hp := powExact_scaledParam (by decide : 0 < 3) hc hc1
  unfold rectm
  apply powExact_floor_of_growth _ (by norm_num)
  have h := powExact_constMul (powExact_mul (powExact_natPower hp 2) (rectC_growth 0)) (c := 1/8) (by norm_num)
  convert h using 1
  · ext n; ring
  · norm_num

/-- The row cone success probability is bounded away from zero at the
fixed flag scale; adaptive three-group tests have m~n^(1/3). -/
theorem coneSuccess_growth {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) :
    PowExact (fun n => (1-(1-(scaledParam 3 c n : ℝ))^rectm c n)^3) 0 := by
  have hp := powExact_scaledParam (by decide : 0 < 3) hc hc1
  have hm := rectm_growth hc hc1
  have h := powLower_mul hp.2 hm.2
  have h' : PowLower (fun n => (scaledParam 3 c n:ℝ)*(rectm c n:ℝ)) 0 := by
    convert h using 1; norm_num
  obtain ⟨A,hA,h⟩ := h'
  refine ⟨⟨1,zero_le_one,Eventually.of_forall fun n => ?_⟩,⟨(1-Real.exp (-A))^3,?_ ,?_⟩⟩
  · let p := scaledParam 3 c n
    have hl : 0 ≤ (1-(p:ℝ))^rectm c n := pow_nonneg (sub_nonneg.mpr p.2.2) _
    have hu : (1-(p:ℝ))^rectm c n ≤ 1 := pow_le_one₀ (sub_nonneg.mpr p.2.2) (by linarith [p.2.1])
    simp only [Real.rpow_zero,one_mul]
    exact ⟨pow_nonneg (sub_nonneg.mpr hu) _,pow_le_one₀ (sub_nonneg.mpr hu) (by linarith)⟩
  · have h := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hA)
    positivity
  · filter_upwards [h] with n hn
    simp only [Real.rpow_zero,mul_one] at hn ⊢
    let p := scaledParam 3 c n
    have hb : (1-(p:ℝ))^rectm c n ≤ Real.exp (-A) := by
      have hpow := pow_le_pow_left₀ (sub_nonneg.mpr p.2.2)
        (by convert Real.add_one_le_exp (-(p:ℝ)) using 1; ring) (rectm c n)
      rw [← Real.exp_nat_mul] at hpow
      exact hpow.trans (Real.exp_le_exp.mpr (by nlinarith))
    exact pow_le_pow_left₀ (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hA.le))) (by linarith) 3

theorem rectRminus3_growth : PowExact (fun n => (((rectParts n).R.card-3:ℕ):ℝ)) (3/4) := by
  have h := powUpper_eventually_le (powExact_const (c := 6) (by norm_num)).1 rectR_growth.2 (by norm_num)
  refine ⟨powUpper_of_le rectR_growth.1 (Eventually.of_forall fun n =>
    ⟨Nat.cast_nonneg _,by exact_mod_cast Nat.sub_le (rectParts n).R.card 3⟩),
    powLower_of_le (powLower_constMul rectR_growth.2 (c := 1/2) (by norm_num)) ?_⟩
  filter_upwards [h] with n hn
  have hcard : 3 ≤ (rectParts n).R.card := by exact_mod_cast (show (3:ℝ) ≤ (rectParts n).R.card by linarith)
  rw [Nat.cast_sub hcard]
  linarith

theorem quotientAlphabet_growth : PowExact (fun n => (quotientAlphabet n:ℝ)) (1/24) := by
  have h := ceilPower_growth (by norm_num : (0:ℝ)<1/24)
  refine ⟨?_,powLower_of_le h.2 (Eventually.of_forall fun n => by simp [quotientAlphabet])⟩
  have hup := powUpper_add h.1 (powExact_const (c := 1) zero_lt_one).1
  convert hup using 1
  · ext n; simp [quotientAlphabet]
  · norm_num

/-- Exact exponent ledger for every rounded polynomial parameter. -/
theorem rect_parameter_growth :
    PowExact (fun n => (rectLr n:ℝ)) (1/3-slack) ∧
    PowExact (fun n => (rectLb n:ℝ)) (5/12-slack) ∧
    PowExact (fun n => (rectLc n:ℝ)) (3/4-slack) ∧
    PowExact (fun n => (rectUr n:ℝ)) (1/3+slack) ∧
    PowExact (fun n => (rectKc n:ℝ)) (5/12+slack) ∧
    PowExact (fun n => (rectD n:ℝ)) (1/12+slack) ∧
    PowExact (fun n => (rectUf n:ℝ)) (1/3+slack) ∧
    PowExact (fun n => (rectDf n:ℝ)) (2/3+slack) ∧
    PowExact (fun n => (rectM n:ℝ)) (17/12+2*slack) ∧
    PowExact (fun n => (rectK n:ℝ)) (11/6) ∧
    PowExact (fun n => (rectJ n:ℝ)) (13/10) ∧
    PowExact (fun n => (rectE n:ℝ)) (33/20) := by
  exact ⟨floorPower_growth (by norm_num [slack]),floorPower_growth (by norm_num [slack]),
    floorPower_growth (by norm_num [slack]),ceilPower_growth (by norm_num [slack]),
    ceilPower_growth (by norm_num [slack]),ceilPower_growth (by norm_num [slack]),
    ceilPower_growth (by norm_num [slack]),ceilPower_growth (by norm_num [slack]),
    ceilPower_growth (by norm_num [slack]),floorPower_growth (by norm_num),
    ceilPower_growth (by norm_num),ceilPower_growth (by norm_num)⟩

/-- All finite numerical inequalities of the actual repair theorem hold
eventually for the displayed concrete polynomial parameter choices. -/
theorem rect_eventual_conditions {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) :
    ∀ᶠ n : ℕ in atTop,
      (rectLr n:ℝ) ≤ (scaledParam 3 c n:ℝ)^2*(rectParts n).B.card/4 ∧
      (rectLb n:ℝ) ≤ (scaledParam 3 c n:ℝ)*(rectParts n).R.card/4 ∧
      ⌈8*(n:ℝ)*(scaledParam 3 c n:ℝ)^2⌉₊ ≤ rectUf n ∧
      ⌈8*(n:ℝ)*(scaledParam 3 c n:ℝ)⌉₊ ≤ rectDf n ∧
      (rectParts n).B.card*rectKc n ≤ rectM n ∧
      (∀ j, (rectm c n:ℝ) ≤ (scaledParam 3 c n:ℝ)^2*((rectParts n).C j).card/4) ∧
      (rectLc n:ℝ) ≤ (1-(1-(scaledParam 3 c n:ℝ))^rectm c n)^3*((rectParts n).R.card-3:ℕ)/4 ∧
      0 < rectLb n*rectLr n*rectLc n ∧
      (rectLc n+9*rectKc n*rectUr n)*(2*(rectD n)^2*rectK n) ≤ rectLb n*rectLr n*rectLc n*rectJ n ∧
      2*rectUf n*rectJ n+2*(rectParts n).R.card*rectDf n ≤ rectE n := by
  obtain ⟨hLr,hLb,hLc,hUr,hKc,hD,hUf,hDf,hM,hK,hJ,hE⟩ := rect_parameter_growth
  have hp := powExact_scaledParam (by decide : 0<3) hc hc1
  have hB := rectB_growth
  have hR := rectR_growth
  have hN : PowExact (fun n : ℕ => (n:ℝ)) 1 := by simpa using powExact_rpow 1
  have hrhs1 := powLower_constMul (powLower_mul (powLower_natPower hp.2 2) hB.2) (c := 1/4) (by norm_num)
  have h1 := powUpper_eventually_le hLr.1 hrhs1 (by norm_num [slack])
  have hrhs2 := powLower_constMul (powLower_mul hp.2 hR.2) (c := 1/4) (by norm_num)
  have h2 := powUpper_eventually_le hLb.1 hrhs2 (by norm_num [slack])
  have hlhs3 := powUpper_constMul (powUpper_mul hN.1 (powUpper_natPower hp.1 2)) (c := 8) (by norm_num)
  have h3 := powUpper_eventually_le hlhs3 hUf.2 (by norm_num [slack])
  have hlhs4 := powUpper_constMul (powUpper_mul hN.1 hp.1) (c := 8) (by norm_num)
  have h4 := powUpper_eventually_le hlhs4 hDf.2 (by norm_num [slack])
  have h5 := powUpper_eventually_le (powUpper_mul hB.1 hKc.1) hM.2 (by norm_num [slack])
  have hrhs7 := powLower_constMul (powLower_mul (coneSuccess_growth hc hc1).2 rectRminus3_growth.2)
    (c := 1/4) (by norm_num)
  have h7 := powUpper_eventually_le hLc.1 hrhs7 (by norm_num [slack])
  have hprod := powLower_mul (powLower_mul hLb.2 hLr.2) hLc.2
  have h8 := powUpper_eventually_le (powExact_const (c := 1) zero_lt_one).1 hprod (by norm_num [slack])
  have hlhs9 := powUpper_mul
    (powUpper_add hLc.1 (powUpper_constMul (powUpper_mul hKc.1 hUr.1) (c := 9) (by norm_num)))
    (powUpper_constMul (powUpper_mul (powUpper_natPower hD.1 2) hK.1) (c := 2) (by norm_num))
  have hrhs9 := powLower_mul hprod hJ.2
  have h9 := powUpper_eventually_le hlhs9 hrhs9 (by norm_num [slack])
  have hlhs10 := powUpper_add
    (powUpper_constMul (powUpper_mul hUf.1 hJ.1) (c := 2) (by norm_num))
    (powUpper_constMul (powUpper_mul hR.1 hDf.1) (c := 2) (by norm_num))
  have h10 := powUpper_eventually_le hlhs10 hE.2 (by norm_num [slack])
  filter_upwards [h1,h2,h3,h4,h5,h7,h8,h9,h10] with n h1 h2 h3 h4 h5 h7 h8 h9 h10
  refine ⟨by linarith [h1],by linarith [h2],?_,?_,?_,?_,by linarith [h7],?_,?_,?_⟩
  · apply Nat.ceil_le.mpr
    nlinarith [h3]
  · apply Nat.ceil_le.mpr
    nlinarith [h4]
  · exact_mod_cast h5
  · intro j
    have hcj : ((rectParts n).C j).card = ((rectParts n).C 0).card := by
      rw [(rectParts n).C_card,(rectParts n).C_card]
    rw [hcj]
    have h := Nat.floor_le (by positivity : 0 ≤ (scaledParam 3 c n:ℝ)^2*((rectParts n).C 0).card/8)
    change (rectm c n:ℝ) ≤ _ at h
    nlinarith [mul_nonneg (pow_nonneg (scaledParam 3 c n).2.1 2) (Nat.cast_nonneg (α := ℝ) ((rectParts n).C 0).card)]
  · have hh : (1:ℝ) ≤ (rectLb n*rectLr n*rectLc n : ℕ) := by exact_mod_cast h8
    exact_mod_cast (show (0:ℝ) < (rectLb n*rectLr n*rectLc n : ℕ) by linarith)
  · exact_mod_cast (show ((rectLc n:ℝ)+9*rectKc n*rectUr n)*(2*(rectD n:ℝ)^2*rectK n) ≤
      (rectLb n:ℝ)*rectLr n*rectLc n*rectJ n from by simpa [mul_assoc,mul_left_comm,mul_comm] using h9)
  · exact_mod_cast (show 2*(rectUf n:ℝ)*rectJ n+2*((rectParts n).R.card:ℝ)*rectDf n ≤ rectE n from by
      simpa [mul_assoc,mul_left_comm,mul_comm] using h10)

/-- All binomial candidate counts of subsets of vertices have polynomial
upper exponent equal to the subset size. -/
theorem finite_subset_count_growth (F : ∀ n, Finset (Fin n)) (d : ℕ) :
    PowUpper (fun n => ((F n).card.choose d : ℝ)) d := by
  have hN : PowUpper (fun n : ℕ => (n:ℝ)) 1 := by simpa using (powExact_rpow 1).1
  have hp := powUpper_natPower hN d
  have hp' : PowUpper (fun n => (n:ℝ)^d) d := by simpa using hp
  refine powUpper_of_le hp' (Eventually.of_forall fun n => ?_)
  have hF : (F n).card ≤ n := by simpa using card_le_univ (F n)
  exact ⟨Nat.cast_nonneg _,by exact_mod_cast
    (Nat.choose_le_pow (F n).card d).trans (Nat.pow_le_pow_left hF d)⟩

/-- The nine explicit rectangle probability terms all vanish at the actual
p=c n^(-1/3) scale with the concrete rounded parameters. -/
theorem rectangle_bounds_tendsto_zero {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (j : Fin 9) :
    Tendsto (fun n => rectangleGeometryBounds (scaledParam 3 c n) (rectParts n).R (rectParts n).B
      (rectParts n).C (rectm c n) (rectUr n) (rectKc n) (rectD n) j) atTop (𝓝 0) := by
  obtain ⟨hLr,hLb,hLc,hUr,hKc,hD,hUf,hDf,hM,hK,hJ,hE⟩ := rect_parameter_growth
  have hp := powExact_scaledParam (by decide : 0<3) hc hc1
  have hB := rectB_growth
  have hR := rectR_growth
  have hN : PowExact (fun n : ℕ => (n:ℝ)) 1 := by simpa using powExact_rpow 1
  let p := fun n : ℕ => (scaledParam 3 c n:ℝ)
  let R := fun n => (rectParts n).R
  let B := fun n => (rectParts n).B
  have hBR1 := powLower_constMul (powLower_mul hp.2 hB.2) (c := 1/4) (by norm_num)
  have hBR2 := powLower_constMul (powLower_mul (powLower_natPower hp.2 2) hB.2) (c := 1/4) (by norm_num)
  have hBU := powUpper_constMul (powUpper_mul hB.1 (powUpper_natPower hp.1 2)) (c := 2) (by norm_num)
  have hRR1 := powLower_constMul (powLower_mul hp.2 hR.2) (c := 1/4) (by norm_num)
  have hRU1 := powUpper_constMul (powUpper_mul hR.1 hp.1) (c := 2) (by norm_num)
  have hRU2 := powUpper_constMul (powUpper_mul hR.1 (powUpper_natPower hp.1 2)) (c := 2) (by norm_num)
  have hRR2 := powLower_mul (powLower_natPower hp.2 2) hR.2
  have hRC := powLower_constMul (powLower_mul (coneSuccess_growth hc hc1).2 rectRminus3_growth.2) (c := 1/4) (by norm_num)
  have hNN := powLower_mul hN.2 (powLower_natPower hp.2 2)
  fin_cases j
  · have h := powUpper_exp_neg_tends_zero (finite_subset_count_growth R 1) hBR1 (by norm_num)
    convert h using 1
    ext n
    dsimp [R,rectangleGeometryBounds]; congr 2; ring
  · have h := powUpper_exp_neg_tends_zero (finite_subset_count_growth R 2) hBR2 (by norm_num)
    convert h using 1
    ext n
    dsimp [R,rectangleGeometryBounds]; congr 2; ring
  · have h := powUpper_exp_div_pow_tends_zero (finite_subset_count_growth R 2) hBU hUr.2
      (by norm_num [slack]) (by norm_num [slack])
    convert h using 1
    ext n
    dsimp [R,B,rectangleGeometryBounds]
    congr 3
    ring
  · have h := powUpper_exp_neg_tends_zero (finite_subset_count_growth B 1) hRR1 (by norm_num)
    convert h using 1
    ext n
    dsimp [B,rectangleGeometryBounds]; congr 2; ring
  · have h := powUpper_exp_div_pow_tends_zero (finite_subset_count_growth B 1) hRU1 hKc.2
      (by norm_num [slack]) (by norm_num [slack])
    convert h using 1
    ext n
    dsimp [R,B,rectangleGeometryBounds]
    congr 3
    ring
  · have h := powUpper_exp_div_pow_tends_zero (finite_subset_count_growth B 2) hRU2 hD.2
      (by norm_num [slack]) (by norm_num [slack])
    convert h using 1
    ext n
    dsimp [R,B,rectangleGeometryBounds]
    congr 3
    ring
  · have h := powUpper_exp_neg_tends_zero (finite_subset_count_growth B 2) hRR2 (by norm_num)
    convert h using 1
    ext n
    dsimp [B,rectangleGeometryBounds]
    congr 2
    ring
  · have hsum : Tendsto (fun n => ∑ j : Fin 3, ((R n).card.choose 2:ℝ) *
          Real.exp (-(p n)^2*((rectParts n).C j).card/4)) atTop (𝓝 0) := by
      have h : ∀ j : Fin 3, Tendsto (fun n => ((R n).card.choose 2:ℝ) *
          Real.exp (-(p n)^2*((rectParts n).C j).card/4)) atTop (𝓝 0) := by
        intro j
        have hpC := powLower_constMul (powLower_mul (powLower_natPower hp.2 2) (rectC_growth j).2)
          (c := 1/4) (by norm_num)
        have h := powUpper_exp_neg_tends_zero (finite_subset_count_growth R 2) hpC (by norm_num)
        convert h using 1
        ext n
        congr 2
        dsimp [p]; ring
      simpa [Fin.sum_univ_three] using ((h 0).add (h 1)).add (h 2)
    have h := powUpper_exp_neg_tends_zero (powUpper_natPower hR.1 3) hRC (by norm_num)
    have hh := hsum.add h
    convert hh using 1
    · ext n
      dsimp [R,p,rectangleGeometryBounds]; congr 2; ring
    · ring
  · have h := powUpper_exp_neg_tends_zero (powUpper_add hN.1 (powUpper_natPower hN.1 2)) hNN (by norm_num)
    convert h using 1
    ext n
    dsimp [rectangleGeometryBounds]
    congr 2
    ring

/-- The union over all finite relative tables of size q=ceil(n^(1/24))+1
and all observed labels has vanishing exceptional probability. No CFSG
or asymptotic group enumeration is invoked. -/
theorem finite_table_bound_tendsto_zero {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) :
    Tendsto (fun n => (quotientAlphabet n:ℝ)^(quotientAlphabet n*quotientAlphabet n+rectM n) *
      Real.exp (-(scaledParam 3 c n:ℝ)*rectK n)) atTop (𝓝 0) := by
  obtain ⟨hLr,hLb,hLc,hUr,hKc,hD,hUf,hDf,hM,hK,hJ,hE⟩ := rect_parameter_growth
  have hp := powExact_scaledParam (by decide : 0<3) hc hc1
  have hq := quotientAlphabet_growth
  have hf := powUpper_mul (powUpper_add (powUpper_mul hq.1 hq.1) hM.1) hq.1
  have hg := powLower_mul hp.2 hK.2
  have hlim := powUpper_exp_difference_tends_zero hf hg (by norm_num [slack]) (by norm_num)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun n => by positivity) (Eventually.of_forall fun n => ?_)
  let q := quotientAlphabet n
  let k := q*q+rectM n
  have hpow : (q:ℝ)^k ≤ Real.exp ((q:ℝ)*k) := by
    have hh := pow_le_pow_left₀ (Nat.cast_nonneg q)
      (by linarith [Real.add_one_le_exp (q:ℝ)] : (q:ℝ) ≤ Real.exp q) k
    rw [← Real.exp_nat_mul,mul_comm] at hh
    exact hh
  change (q:ℝ)^k*Real.exp (-(scaledParam 3 c n:ℝ)*rectK n) ≤
    Real.exp (((q:ℝ)*q+rectM n)*q-(scaledParam 3 c n:ℝ)*rectK n)
  refine (mul_le_mul_of_nonneg_right hpow (Real.exp_nonneg _)).trans_eq ?_
  rw [← Real.exp_add]
  congr 1
  dsimp [k]
  push_cast
  ring

/-- Finite sums of vanishing nonnegative or signed real terms vanish. -/
theorem tendsto_finiteSum_zero {ι : Type*} (A : Finset ι)
    (f : ι → ℕ → ℝ) (h : ∀ i ∈ A, Tendsto (f i) atTop (𝓝 0)) :
    Tendsto (fun n => ∑ i ∈ A, f i n) atTop (𝓝 0) := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert i A hi ih =>
    have h1 := h i (mem_insert_self _ _)
    have h2 := ih (fun j hj => h j (mem_insert_of_mem hj))
    simpa [sum_insert hi] using h1.add h2

/-- The graph good event used to repair all small finite alphabet cocycles.
This event is independent of every choice of group and labels. -/
def rectGlobalGood (_c : ℝ) (n : ℕ) (G : SimpleGraph (Fin n)) : Prop :=
  RectangleGood G (rectParts n).R (rectParts n).B
    (rectLr n) (rectLc n) (rectLb n) (rectUr n) (rectKc n) (rectD n) (rectUf n) (rectDf n) (rectM n) ∧
  G ∉ badTableEvent (rectParts n).R (rectParts n).B (quotientAlphabetZero n) (rectM n) (rectK n)

/-- Actual graph event has probability tending to one, with no hypotheses
on concentration, conditional independence, geometric counts, or table
enumeration. All have been proved in the preceding modules. -/
theorem rectGlobalGood_whp {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) :
    Tendsto (fun n => (flagGraphLaw n (scaledParam 3 c n)).real {G | ¬ rectGlobalGood c n G})
      atTop (𝓝 0) := by
  have hsum := tendsto_finiteSum_zero (univ : Finset (Fin 9))
    (fun j n => rectangleGeometryBounds (scaledParam 3 c n) (rectParts n).R (rectParts n).B
      (rectParts n).C (rectm c n) (rectUr n) (rectKc n) (rectD n) j)
    (fun j _ => rectangle_bounds_tendsto_zero hc hc1 j)
  have htable := finite_table_bound_tendsto_zero hc hc1
  have hlim : Tendsto (fun n =>
    (∑ j : Fin 9, rectangleGeometryBounds (scaledParam 3 c n) (rectParts n).R (rectParts n).B
      (rectParts n).C (rectm c n) (rectUr n) (rectKc n) (rectD n) j) +
      (quotientAlphabet n:ℝ)^(quotientAlphabet n*quotientAlphabet n+rectM n) *
        Real.exp (-(scaledParam 3 c n:ℝ)*rectK n)) atTop (𝓝 0) := by simpa using hsum.add htable
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [rect_eventual_conditions hc hc1,eventually_ge_atTop (4:ℕ)] with n h hn
  rcases h with ⟨hLr,hLb,hUf,hDf,hM,hm,hLc,hprod,hJ,hE⟩
  have h := global_repair_failure_bound (scaledParam 3 c n) hn (rectParts n).R (rectParts n).B
    (rectParts n).disjoint (rectParts n).C (rectParts n).C_subset (rectParts n).C_disjoint
    (quotientAlphabetZero n) (rectm c n) (rectLr n) (rectLc n) (rectLb n) (rectUr n)
      (rectKc n) (rectD n) (rectUf n) (rectDf n) (rectM n) (rectK n)
    hLr hLb hUf hDf hM hm hLc
  simpa only [rectGlobalGood,not_and_or,not_not] using h

/-- On the actual high-probability graph event, at all sufficiently large
n, every flat transition function in any group whose alphabet embeds
into Fin q_n admits a gauge with at most ceil(n^(33/20)) bad directed edges.
The deterministic good event is common to all groups simultaneously. -/
theorem rectGlobalGood_repair_eventually {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1)
    {Γ : Type*} [Group Γ] :
    ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n), rectGlobalGood c n G →
      ∀ (a : Fin n → Fin n → Γ) (_enc : Γ ↪ Fin (quotientAlphabet n)),
        (∀ x y z, G.Adj x y → G.Adj y z → G.Adj x z → a x y*a y z = a x z) →
        ∃ g : Fin n → Γ, (badColumnEdges G univ (gaugeCross a g g)).card ≤ rectE n := by
  have hR := powUpper_eventually_le (powExact_const (c := 1) zero_lt_one).1 rectR_growth.2 (by norm_num)
  filter_upwards [rect_eventual_conditions hc hc1,hR] with n h hR G hG a enc hflat
  rcases h with ⟨hLr,hLb,hUf,hDf,hM,hm,hLc,hprod,hJ,hE⟩
  let dec : Fin (quotientAlphabet n) → Γ := fun x =>
    if h : ∃ g, enc g = x then Classical.choose h else 1
  have hdec (g : Γ) : dec (enc g) = g := by
    have he : ∃ g', enc g' = enc g := ⟨g,rfl⟩
    simp only [dec,he,dite_eq_left]
    exact enc.injective (Classical.choose_spec he)
  have hR' : (rectParts n).R.Nonempty := card_pos.mp (by exact_mod_cast (show (0:ℝ) < (rectParts n).R.card by linarith))
  exact finite_rectangle_global_repair G (rectParts n).R (rectParts n).B (rectParts n).disjoint
    (rectParts n).cover hR' a enc dec hdec (quotientAlphabetZero n)
    (rectLr n) (rectLc n) (rectLb n) (rectUr n) (rectKc n) (rectD n) (rectUf n) (rectDf n)
    (rectM n) (rectK n) (rectJ n) (rectE n) hG.1 hG.2 hflat hprod hJ hE

/-- The bad edge bound is negligible relative to the actual graph scale
n²p. -/
theorem rectE_density_vanish {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) :
    Tendsto (fun n : ℕ => (rectE n:ℝ)/((n:ℝ)^2*(scaledParam 3 c n:ℝ))) atTop (𝓝 0) := by
  have hE := (ceilPower_growth (by norm_num : (0:ℝ)<33/20)).1
  have hp := powExact_scaledParam (by decide : 0<3) hc hc1
  have hden := powLower_mul (by simpa [Real.rpow_natCast] using (powExact_rpow 2).2 :
    PowLower (fun n : ℕ => (n:ℝ)^2) 2) hp.2
  have hpow : Tendsto (fun n : ℕ => (n:ℝ)^(-(1/120:ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/120)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hg := powUpper_eventually_le hE (powLower_mul hden (powExact_rpow (-(1/120))).2) (by norm_num)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hpow
    (Eventually.of_forall fun n => div_nonneg (Nat.cast_nonneg _) (by
      exact mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (scaledParam 3 c n).2.1)) ?_
  filter_upwards [hg,eventually_ge_atTop (1:ℕ)] with n hg hn
  have hp' : 0 < (scaledParam 3 c n:ℝ) := by
    rw [scaledParam_coe hn hc.le hc1]; positivity
  exact (div_le_iff₀ (by positivity : 0 < (n:ℝ)^2*(scaledParam 3 c n:ℝ))).mpr (by
    convert hg using 1 <;> simp [rectE,mul_comm,mul_left_comm])

end RandomThresholds

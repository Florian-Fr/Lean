import RandomThresholds.CandidateSystems

/-!
# Chordless square concentration

A concrete second-moment estimate for induced four-cycles in the binomial graph
at the scale p=c n^(-1/3). We use the existing TopComb induced-copy framework,
but retain the arbitrary Bernoulli parameter p (the earlier library version is
stated at p=n^(-α)).
-/

set_option autoImplicit false
noncomputable section
open Finset MeasureTheory ProbabilityTheory SimpleGraph Filter Topology
open scoped BigOperators
namespace RandomThresholds
open TopComb.RandomGraph

/-- Four-cycle K₂,₂ on the ordered four-element vertex set. -/
def squarePattern : SimpleGraph (Fin 4) where
  Adj a b := a.val % 2 ≠ b.val % 2
  symm := ⟨fun _ _ h => Ne.symm h⟩
  loopless := ⟨fun _ h => h rfl⟩

instance : DecidableRel squarePattern.Adj := fun a b => inferInstanceAs (Decidable (a.val % 2 ≠ b.val % 2))

def squareEdges : Finset (Sym2 (Fin 4)) := squarePattern.edgeFinset

theorem squareEdges_card : squareEdges.card = 4 := by decide

theorem squarePattern_edge_card (inst : Fintype ↑squarePattern.edgeSet) :
    (@edgeFinset _ squarePattern inst).card = 4 := by
  have he : @edgeFinset _ squarePattern inst = squareEdges := by
    ext e
    simp [squareEdges]
  rw [he, squareEdges_card]

theorem squarePattern_nonedge_card (inst : Fintype ↑squarePattern.edgeSet) :
    (pairsIn (univ : Finset (Fin 4)) \ (@edgeFinset _ squarePattern inst)).card = 2 := by
  classical
  have hsub : @edgeFinset _ squarePattern inst ⊆ pairsIn (univ : Finset (Fin 4)) := by
    intro e he
    exact mem_pairsIn.mpr ⟨squarePattern.not_isDiag_of_mem_edgeSet (mem_edgeFinset.mp he), fun _ _ => mem_univ _⟩
  rw [Finset.card_sdiff_of_subset hsub, card_pairsIn, squarePattern_edge_card, card_univ, Fintype.card_fin]
  decide

theorem squarePattern_balance (U : Finset (Fin 4)) : eIn squarePattern U ≤ U.card := by
  have hcard : U.card ≤ 4 := by simpa using Finset.card_le_univ U
  by_cases h4 : U.card = 4
  · rw [h4, eIn]
    exact (Finset.card_le_card inter_subset_left).trans (squarePattern_edge_card _).le
  · refine (eIn_le_choose squarePattern U).trans ?_
    have h3 : U.card ≤ 3 := by omega
    interval_cases U.card <;> decide

/-- The random variable counts increasing-labelled copies of a chordless square.
It suffices to count this subfamily of all ordered chordless squares. -/
abbrev squareCount {n : ℕ} (G : SimpleGraph (Fin n)) : ℝ := copyCount squarePattern G

theorem squareCount_expectation (n : ℕ) (p : unitInterval) :
    ∫ G, squareCount G ∂(flagGraphLaw n p) =
      (n.choose 4 : ℝ)*(p : ℝ)^4*(1-(p : ℝ))^2 := by
  change (∫ G, copyCount squarePattern G ∂(flagGraphLaw n p)) = _
  rw [integral_copyCount, squarePattern_edge_card, squarePattern_nonedge_card,
    Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  ring

/-- Induced square overlap at arbitrary Bernoulli p: two copies sharing j labels
require at least 8-j distinct present edges. -/
theorem square_overlap_probability {n : ℕ} (p : unitInterval)
    {S S' : Finset (Fin n)} (hS : S.card = 4) (hS' : S'.card = 4) :
    (flagGraphLaw n p).real (cpEvent squarePattern S ∩ cpEvent squarePattern S') ≤
      (p : ℝ)^(8-(S ∩ S').card) := by
  rw [cpEvent_eq squarePattern hS, cpEvent_eq squarePattern hS']
  let e := (S.orderEmbOfFin hS).toEmbedding
  let e' := (S'.orderEmbOfFin hS').toEmbedding
  refine (real_induced_inter_le (H := squarePattern) p e e').trans ?_
  have hU := card_union_add_card_inter (reqE squarePattern e) (reqE squarePattern e')
  have hE (f : Fin 4 ↪ Fin n) : (reqE squarePattern f).card = 4 := by
    rw [reqE, card_map, squarePattern_edge_card]
  rw [hE e, hE e'] at hU
  have hI := card_reqE_inter_le (H := squarePattern) e e'
  have hB := squarePattern_balance (univ.filter fun i => e i ∈ univ.map e')
  have hcard : (univ.filter fun i => e i ∈ univ.map e').card = (S ∩ S').card := by
    have h1 := card_filter_mem_map e e'
    have h2 : (univ.map e ∩ univ.map e').card = (S ∩ S').card := by
      dsimp [e,e']
      rw [map_orderEmbOfFin, map_orderEmbOfFin]
    exact h1.trans h2
  rw [hcard] at hB
  exact pow_le_pow_of_le_one p.2.1 p.2.2 (by omega)

/-- Variance at arbitrary p, bounding only genuinely overlapping root copies. -/
theorem squareCount_variance_le (n : ℕ) (p : unitInterval) :
    Var[squareCount; flagGraphLaw n p] ≤
      (∫ G, squareCount G ∂(flagGraphLaw n p)) +
      ∑ S ∈ powersetCard 4 (univ : Finset (Fin n)), ∑ S' ∈ powersetCard 4 univ,
        if 2 ≤ (S ∩ S').card then (p : ℝ)^(8-(S ∩ S').card) else 0 := by
  classical
  have hv := variance_sum_indicator_one_le (P := flagGraphLaw n p) (powersetCard 4 univ)
    (A := cpEvent squarePattern) (fun _ _ => measurableSet_simpleGraph _)
  rw [← PaperLib.ProbabilityTheory.integral_sum_indicator_one _ _ _
    (fun _ _ => measurableSet_simpleGraph _)] at hv
  refine hv.trans (add_le_add_right (sum_le_sum fun S hS => ?_) _)
  have hSm := (mem_powersetCard.mp hS).2
  have hle : ∀ S' ∈ powersetCard 4 (univ : Finset (Fin n)),
      (flagGraphLaw n p).real (cpEvent squarePattern S ∩ cpEvent squarePattern S') -
        (flagGraphLaw n p).real (cpEvent squarePattern S) *
        (flagGraphLaw n p).real (cpEvent squarePattern S') ≤
      if 2 ≤ (S ∩ S').card then (p : ℝ)^(8-(S ∩ S').card) else 0 := by
    intro S' hS'
    have hSm' := (mem_powersetCard.mp hS').2
    split_ifs with h
    · have h1 := square_overlap_probability p hSm hSm'
      have h2 : 0 ≤ (flagGraphLaw n p).real (cpEvent squarePattern S) *
        (flagGraphLaw n p).real (cpEvent squarePattern S') := mul_nonneg measureReal_nonneg measureReal_nonneg
      linarith
    · rw [cpEvent_eq squarePattern hSm, cpEvent_eq squarePattern hSm',
        real_induced_inter_of_card_le_one, sub_self]
      have h1 : (S ∩ S').card ≤ 1 := by omega
      rw [map_orderEmbOfFin, map_orderEmbOfFin]
      convert h1 using 2
      ext x; simp
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (filter_subset (fun S' => S' ≠ S) _)
    fun S' _ _ => by split_ifs; exact pow_nonneg p.2.1 _; exact le_rfl)
  convert sum_le_sum fun S' hS' => hle S' (mem_filter.mp hS').1 using 1
  exact Finset.sum_congr (by ext; simp) fun _ _ => rfl


/-- The finite sum over overlapping square copies, at arbitrary p with np≥1. -/
theorem square_overlap_sum_le (n : ℕ) (p : unitInterval) (hnp : 1 ≤ (n : ℝ)*(p : ℝ)) :
    (∑ S ∈ powersetCard 4 (univ : Finset (Fin n)), ∑ S' ∈ powersetCard 4 univ,
        if 2 ≤ (S ∩ S').card then (p : ℝ)^(8-(S ∩ S').card) else 0) ≤
      (n.choose 4 : ℝ) * (80 * (n : ℝ)^2 * (p : ℝ)^6) := by
  classical
  rw [show (n.choose 4 : ℝ)*(80*(n : ℝ)^2*(p : ℝ)^6) =
    ∑ _S ∈ powersetCard 4 (univ : Finset (Fin n)), 80*(n : ℝ)^2*(p : ℝ)^6 by
      rw [sum_const, nsmul_eq_mul, card_powersetCard, card_univ, Fintype.card_fin]]
  -- Keep each first root S fixed and group the second roots by overlap size j.
  refine Finset.sum_le_sum fun S hS => ?_
  have hSm := (mem_powersetCard.mp hS).2
  have hmaps : ∀ S' ∈ powersetCard 4 (univ : Finset (Fin n)), (S ∩ S').card ∈ range 5 :=
    fun S' _ => mem_range.mpr (by have := (card_le_card inter_subset_left : (S ∩ S').card ≤ S.card); omega)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have h80 : (80 : ℝ) * (n : ℝ)^2 * (p : ℝ)^6 =
      ∑ _j ∈ range 5, 16*(n : ℝ)^2*(p : ℝ)^6 := by norm_num [Finset.sum_const]; ring
  rw [h80]
  refine Finset.sum_le_sum fun j hj => ?_
  have hj4 : j ≤ 4 := by have := mem_range.mp hj; omega
  by_cases h2 : 2 ≤ j
  · have hle : ∀ S' ∈ (powersetCard 4 (univ : Finset (Fin n))).filter (fun S' => (S ∩ S').card = j),
        (if 2 ≤ (S ∩ S').card then (p : ℝ)^(8-(S ∩ S').card) else 0) =
          (p : ℝ)^(8-j) := fun S' hS' => by simp [(mem_filter.mp hS').2,h2]
    rw [Finset.sum_congr rfl hle, Finset.sum_const, nsmul_eq_mul]
    have hc := card_powersetCard_inter_eq_le (V := Fin n) hSm j
    rw [Fintype.card_fin] at hc
    have hc' : (#((powersetCard 4 (univ : Finset (Fin n))).filter
        fun S' => (S ∩ S').card = j) : ℝ) ≤ 16*(n : ℝ)^(4-j) := by exact_mod_cast hc
    have hprod : (n : ℝ)^(4-j)*(p : ℝ)^(8-j) ≤ (n : ℝ)^2*(p : ℝ)^6 := by
      calc
        _ ≤ _ * ((n : ℝ)*(p : ℝ))^(j-2) := le_mul_of_one_le_right
          (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (pow_nonneg p.2.1 _)) (one_le_pow₀ hnp)
        _ = _ := by
          rw [mul_pow, mul_mul_mul_comm, ← pow_add, ← pow_add]
          congr 2 <;> omega
    calc
      _ ≤ (16*(n : ℝ)^(4-j))*(p : ℝ)^(8-j) :=
        mul_le_mul_of_nonneg_right hc' (pow_nonneg p.2.1 _)
      _ = 16*((n : ℝ)^(4-j)*(p : ℝ)^(8-j)) := by ring
      _ ≤ _ := by linarith
  · have hzero : ∀ S' ∈ (powersetCard 4 (univ : Finset (Fin n))).filter
        (fun S' => (S ∩ S').card = j),
        (if 2 ≤ (S ∩ S').card then (p : ℝ)^(8-(S ∩ S').card) else 0) = 0 :=
      fun S' hS' => by simp [(mem_filter.mp hS').2,h2]
    rw [Finset.sum_congr rfl hzero, Finset.sum_const_zero]
    exact mul_nonneg (by positivity) (pow_nonneg p.2.1 _)


/-- A finite quantitative lower-tail estimate for actual induced squares. -/
theorem squareCount_lower_tail (n : ℕ) (p : unitInterval)
    (hn : 8 ≤ n) (hp : 0 < (p : ℝ)) (hp1 : (p : ℝ) ≤ 1/2)
    (hnp : 1 ≤ (n : ℝ)*(p : ℝ)) :
    (flagGraphLaw n p).real {G | squareCount G < (n : ℝ)^4*(p : ℝ)^4/3072} ≤
      6144/((n : ℝ)^4*(p : ℝ)^4) +
      (320*1536^2)/((n : ℝ)^2*(p : ℝ)^2) := by
  let EY := ∫ G, squareCount G ∂(flagGraphLaw n p)
  have hn0 : (0 : ℝ) < n := by positivity
  have hN : (n : ℝ)^4/384 ≤ (n.choose 4 : ℝ) := by
    have h := Nat.pow_le_choose (α := ℝ) 4 n
    have hh : (n : ℝ)/2 ≤ ((n+1-4 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      have h8 : (8 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    calc
      _ = ((n : ℝ)/2)^4/24 := by ring
      _ ≤ ((n+1-4 : ℕ) : ℝ)^4/24 := by gcongr
      _ ≤ _ := by norm_num at h ⊢; exact h
  have hEy : (n : ℝ)^4*(p : ℝ)^4/1536 ≤ EY := by
    rw [show EY = (n.choose 4 : ℝ)*(p : ℝ)^4*(1-(p : ℝ))^2 from squareCount_expectation n p]
    have h1 : (1/2 : ℝ)^2 ≤ (1-(p : ℝ))^2 := by
      exact pow_le_pow_left₀ (by norm_num) (by linarith) _
    calc
      _ = ((n : ℝ)^4/384)*((p : ℝ)^4*(1/2)^2) := by ring
      _ ≤ (n.choose 4 : ℝ)*((p : ℝ)^4*(1-(p : ℝ))^2) :=
        mul_le_mul hN (mul_le_mul_of_nonneg_left h1 (pow_nonneg p.2.1 _))
          (by positivity) (Nat.cast_nonneg _)
      _ = _ := by ring
  have hEpos : 0 < EY := lt_of_lt_of_le (by positivity) hEy
  have hv := (squareCount_variance_le n p).trans
    (add_le_add (le_refl EY) (square_overlap_sum_le n p hnp))
  have hsub : {G : SimpleGraph (Fin n) | squareCount G < (n : ℝ)^4*(p : ℝ)^4/3072} ⊆
      {G | EY/2 ≤ |squareCount G - EY|} := by
    intro G hG
    change squareCount G < (n : ℝ)^4*(p : ℝ)^4/3072 at hG
    change EY/2 ≤ |squareCount G - EY|
    rw [abs_sub_comm]
    exact le_trans (by linarith) (le_abs_self _)
  have hcheb := meas_ge_le_variance_div_sq (μ := flagGraphLaw n p)
    (memLp_copyCount squarePattern p) (half_pos hEpos)
  have hcheb' : (flagGraphLaw n p).real {G | EY/2 ≤ |squareCount G - EY|} ≤
      Var[squareCount; flagGraphLaw n p]/(EY/2)^2 := by
    rw [measureReal_def]
    exact ENNReal.toReal_le_of_le_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _)) hcheb
  have hNup : (n.choose 4 : ℝ) ≤ (n : ℝ)^4 := by exact_mod_cast Nat.choose_le_pow n 4
  calc
    _ ≤ _ := measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ _ := hcheb'
    _ ≤ (EY + (n.choose 4 : ℝ)*(80*(n : ℝ)^2*(p : ℝ)^6))/(EY/2)^2 :=
      div_le_div_of_nonneg_right hv (sq_nonneg _)
    _ = 4/EY + (320*(n.choose 4 : ℝ)*(n : ℝ)^2*(p : ℝ)^6)/EY^2 := by
      field_simp [hEpos.ne']; ring
    _ ≤ 4/((n : ℝ)^4*(p : ℝ)^4/1536) +
        (320*(n : ℝ)^4*(n : ℝ)^2*(p : ℝ)^6)/((n : ℝ)^4*(p : ℝ)^4/1536)^2 := by
      refine add_le_add (div_le_div_of_nonneg_left (by norm_num) (by positivity) hEy) ?_
      gcongr
    _ = _ := by field_simp [hn0.ne', hp.ne']; ring


/-- At p=c n^(-1/3), np tends to infinity. -/
theorem scaled_flag_np_atTop {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) :
    Tendsto (fun n : ℕ => (n : ℝ)*(scaledParam 3 c n : ℝ)) atTop atTop := by
  have h := (tendsto_rpow_atTop (show (0 : ℝ) < 2/3 by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hh := h.const_mul_atTop hc
  refine hh.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hp : (0 : ℝ) < n := by positivity
  rw [scaledParam_coe hn hc.le hc1]
  change c*(n : ℝ)^(2/3 : ℝ) = (n : ℝ)*(c*(n : ℝ)^(-(1/(3:ℝ))))
  calc
    _ = c*((n : ℝ)^(1:ℝ)*(n : ℝ)^(-(1/(3:ℝ)))) := by
      rw [← Real.rpow_add hp]
      norm_num
    _ = _ := by rw [Real.rpow_one]; ring

/-- Genuine high-probability square count at the flag critical density scale.
This does not assume a combinatorial certificate bound or a topological conclusion. -/
theorem whp_squareCount_lower {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) :
    WHP (scaledParam 3 c) (fun n G =>
      (n : ℝ)^4*(scaledParam 3 c n : ℝ)^4/3072 ≤ squareCount G) := by
  apply whp_iff_tendsto_zero.mpr
  simp only [not_le]
  have hnp := scaled_flag_np_atTop hc hc1
  have hp : Tendsto (fun n : ℕ => (scaledParam 3 c n : ℝ)) atTop (𝓝 0) := by
    simpa using polylog_scaledParam_tends_zero (by norm_num : 0 < 3) hc.le hc1 0
  have hpow (k : ℕ) (hk : 0 < k) :
      Tendsto (fun n : ℕ => (n : ℝ)^k*(scaledParam 3 c n : ℝ)^k) atTop atTop := by
    have h := (tendsto_rpow_atTop (show (0 : ℝ) < k by exact_mod_cast hk)).comp hnp
    simpa only [Function.comp_apply, Real.rpow_natCast, mul_pow, Function.comp_def] using h
  have hsum : Tendsto (fun n : ℕ =>
      6144/((n : ℝ)^4*(scaledParam 3 c n : ℝ)^4) +
      (320*1536^2)/((n : ℝ)^2*(scaledParam 3 c n : ℝ)^2)) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := (6144 : ℝ))).div_atTop (hpow 4 (by norm_num))).add
      ((tendsto_const_nhds (x := (320*1536^2 : ℝ))).div_atTop (hpow 2 (by norm_num)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Eventually.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [eventually_ge_atTop 8, hnp.eventually_ge_atTop 1,
    hp.eventually_le_const (show (0 : ℝ) < 1/2 by norm_num)] with n hn hnp' hp1
  have hp' : 0 < (scaledParam 3 c n : ℝ) := by
    rw [scaledParam_coe (by omega : 1 ≤ n) hc.le hc1]
    positivity
  exact squareCount_lower_tail n _ hn hp' hp1 hnp'

end RandomThresholds

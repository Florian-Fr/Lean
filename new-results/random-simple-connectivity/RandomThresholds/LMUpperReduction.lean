import RandomThresholds.LMColumnSupply
open MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical
noncomputable section
namespace RandomThresholds.LMUpperReduction
open LMRootNull LMClosureLimit LMColumnSupply LMClosureCoupling
open AbstractSimplicialComplex AbstractSimplicialComplex.EdgePathClass

theorem rootNull_of_simplyConnected {n : ℕ} (Y : Set (Finset (Fin n))) (r x y : Fin n)
    (h : SimplyConnectedSpace (K Y).Realization) : RootNull Y r x y := by
  let := h
  have hsub : Subsingleton ((K Y).EdgePathGroup r) :=
    ⟨fun a b => ((K Y).edgePathGroupMulEquivFundamentalGroup r).injective (Subsingleton.elim _ _)⟩
  let A := (e Y r x).comp (e Y x y)
  let B := e Y r y
  have H : A.comp B.inv=EdgePathClass.id r := hsub.elim _ _
  have H' := congrArg (fun p => p.comp B) H
  simp only [comp_assoc,inv_comp,comp_id,id_comp] at H'
  exact H'

theorem lm_SC_mono {n : ℕ} (hn : 0<n) {Y Z : Set (Finset (Fin n))}
    (hYZ : Y⊆Z) (hY : SimplyConnectedSpace (K Y).Realization) :
    SimplyConnectedSpace (K Z).Realization := by
  let r : Fin n := ⟨0,hn⟩
  exact simplyConnected_of_all_rootNull Z r fun x y =>
    rootNull_mono hYZ _ _ _ (rootNull_of_simplyConnected Y r x y hY)

theorem lm_increasing_event {n : ℕ} (p r : unitInterval) (hpr : (p:ℝ)≤(r:ℝ))
    (E : Set (Set (Finset (Fin n)))) (hE : ∀ Y Z,Y∈E→Y⊆Z→Z∈E) :
    (lmLaw n p).real E ≤ (lmLaw n r).real E := by
  by_cases hp : (p:ℝ)=1
  · have heq : p=r := Subtype.ext (by linarith [r.2.2])
    rw [heq]
  · have hp' : (p:ℝ)<1 := lt_of_le_of_ne p.2.2 hp
    let q := residualParam p r hpr hp'
    let μ := (lmLaw n p).prod (lmLaw n q)
    let f : Set (Finset (Fin n)) × Set (Finset (Fin n)) → Set (Finset (Fin n)) := fun z => z.1∪z.2
    have hf : Measurable f := measurable_of_finite _
    have heq : μ.map f=lmLaw n r := by
      change ((lmLaw n p).prod (lmLaw n q)).map _=_
      rw [independent_lm_union_law,union_residualParam]
    have hincl : E ×ˢ (Set.univ : Set (Set (Finset (Fin n)))) ⊆ f ⁻¹' E :=
      fun z hz => hE _ _ hz.1 Set.subset_union_left
    have hb := measureReal_mono (μ := μ) hincl
    change ((lmLaw n p).prod (lmLaw n q)).real _≤μ.real _ at hb
    rw [measureReal_prod_prod _ _] at hb
    simp only [measureReal_def,measure_univ,ENNReal.toReal_one,mul_one] at hb
    rw [←Measure.map_apply hf (Set.toFinite E).measurableSet,heq] at hb
    exact hb

theorem lm_failure_decreasing {n : ℕ} (hn : 0<n) (p r : unitInterval)
    (hpr : (p:ℝ)≤(r:ℝ)) :
    (lmLaw n r).real (lmSCFailure n) ≤ (lmLaw n p).real (lmSCFailure n) := by
  let E := (lmSCFailure n)ᶜ
  have H := lm_increasing_event p r hpr E (fun Y Z hY hYZ => by
    change ¬¬SimplyConnectedSpace (K Z).Realization
    change ¬¬SimplyConnectedSpace (K Y).Realization at hY
    exact not_not.mpr (lm_SC_mono hn hYZ (not_not.mp hY)))
  unfold E at H
  rw [probReal_compl_eq_one_sub (Set.toFinite _).measurableSet,
    probReal_compl_eq_one_sub (Set.toFinite _).measurableSet] at H
  linarith

theorem unionParam_le (p q : unitInterval) : (unionParam p q:ℝ)≤(p:ℝ)+(q:ℝ) := by
  rw [unionParam_val]
  linarith [mul_nonneg p.2.1 q.2.1]

theorem closureParam_le (p q : unitInterval) : (closureParam p q:ℝ)≤(p:ℝ)+5*(q:ℝ) := by
  unfold closureParam
  linarith [unionParam_le p q,unionParam_le (unionParam p q) q,
    unionParam_le (unionParam (unionParam p q) q) q,
    unionParam_le (unionParam (unionParam (unionParam p q) q) q) q,
    unionParam_le (unionParam (unionParam (unionParam (unionParam p q) q) q) q) q]

/-- Above the critical coefficient it now suffices to prove the uniform
    supercritical witness-block supply in the actual LM model. All reserve,
    groupoid, closure, and asymptotic steps are discharged here. -/
theorem lm_upper_of_supply
    (h : ∀ c : ℝ,lmCritical<c→c≤1→∃ ρ : ℝ,0<ρ∧UniformBlockSupply (scaledParam 2 c) ρ) :
    LMUpperThreshold := by
  intro c hc
  have hcrit : 0<lmCritical := by unfold lmCritical; positivity
  have hcrit1 : lmCritical<1 := by
    unfold lmCritical
    have hS := Real.sq_sqrt (by norm_num : (0:ℝ)≤27)
    have h0 := Real.sqrt_nonneg (27:ℝ)
    nlinarith
  let C := min c 1
  have hC : lmCritical<C := lt_min hc hcrit1
  have hC1 : C≤1 := min_le_right _ _
  let c0 := (lmCritical+C)/2
  have hc0 : lmCritical<c0 := by dsimp [c0]; linarith
  have hc01 : c0≤1 := by dsimp [c0]; linarith
  have hc00 : 0<c0 := hcrit.trans hc0
  let δ := (C-c0)/8
  have hδ : 0<δ := by dsimp [δ,c0]; linarith
  have hδ1 : δ≤1 := by dsimp [δ]; linarith
  obtain ⟨ρ,hρ,hSupply⟩ := h c0 hc0 hc01
  have hlim := lmSC_of_supply hδ hδ1 hρ (scaledParam 2 c0) hSupply
  have hz : Tendsto (fun n => (lmLaw n (scaledParam 2 c n)).real (lmSCFailure n)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun _ => measureReal_nonneg) ?_
    filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    let p := scaledParam 2 c0 n
    let q := scaledParam 2 δ n
    have hp : (closureParam (unionParam (unionParam p q) q) q:ℝ) ≤ (scaledParam 2 C n:ℝ) := by
      have H := closureParam_le (unionParam (unionParam p q) q) q
      have H1 := unionParam_le p q
      have H2 := unionParam_le (unionParam p q) q
      have H3 : (closureParam (unionParam (unionParam p q) q) q:ℝ)≤(p:ℝ)+7*(q:ℝ) := by linarith
      refine H3.trans ?_
      dsimp [p,q]
      rw [scaledParam_coe hn hc00.le hc01,scaledParam_coe hn hδ.le hδ1,
        scaledParam_coe hn (hcrit.trans hC).le hC1]
      have hh : c0+7*δ≤C := by dsimp [δ] at hδ ⊢; linarith
      nlinarith [mul_nonneg (sub_nonneg.mpr hh) (Real.rpow_nonneg (Nat.cast_nonneg n) (-(1/(2:ℝ))))]
    have hpp : (scaledParam 2 C n:ℝ)≤(scaledParam 2 c n:ℝ) := by
      unfold scaledParam
      rw [Set.coe_projIcc,Set.coe_projIcc]
      exact max_le_max le_rfl (min_le_min le_rfl (mul_le_mul_of_nonneg_right
        (show C≤c from min_le_left _ _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)))
    exact lm_failure_decreasing (by omega) _ _ (hp.trans hpp)
  have hone := tendsto_const_nhds (x := (1:ℝ)).sub hz
  simp only [sub_zero] at hone
  refine hone.congr ?_
  intro n
  have hE : {Y : Set (Finset (Fin n)) | SimplyConnectedSpace (K Y).Realization} = (lmSCFailure n)ᶜ := by
    ext Y; simp [lmSCFailure]
  rw [hE,probReal_compl_eq_one_sub (Set.toFinite _).measurableSet]
end RandomThresholds.LMUpperReduction

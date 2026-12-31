import RandomThresholds.LMSprinkleGraph
open Finset Filter Topology MeasureTheory ProbabilityTheory SimpleGraph
open scoped Classical BigOperators
noncomputable section
namespace RandomThresholds.LMColumnSupply
open LMRootNull LMSprinkleGraph LMClosureQuantitative LMClosureLimit LMClosureCoupling
variable {n s : ℕ}

def largeClass (Y : Set (Finset (Fin n))) (r x : Fin n) (m : ℕ) : Prop :=
  ∃ C : Finset (Fin n),m≤C.card ∧ r∉C ∧ x∉C ∧
    ∀ z∈C,∀ w∈C,twoEdge Y r z x=twoEdge Y r w x

theorem largeClass_of_reachable (ι : Fin s ↪ Fin n) (r x : Fin n)
    (hr : ∀ a,r≠ι a) (hx : ∀ a,x≠ι a)
    (Y : Set (Finset (Fin n))) (G : SimpleGraph (Fin s)) (hG : SoundGraph ι r x Y G)
    (S : Finset (Fin s)) (v : Fin s) (m : ℕ)
    (hm : m≤(reachableLabels G S v).card) : largeClass Y r x m := by
  let C := (reachableLabels G S v).map ι
  refine ⟨C,by simpa [C] using hm,?_,?_,?_⟩
  · intro h
    obtain ⟨a,_,ha⟩ := mem_map.mp h
    exact hr a ha.symm
  · intro h
    obtain ⟨a,_,ha⟩ := mem_map.mp h
    exact hx a ha.symm
  · intro z hz w hw
    obtain ⟨a,ha,rfl⟩ := mem_map.mp hz
    obtain ⟨b,hb,rfl⟩ := mem_map.mp hw
    have ha' : G.Reachable v a := by
      simp only [reachableLabels,mem_filter] at ha
      exact ha.2
    have hb' : G.Reachable v b := by
      simp only [reachableLabels,mem_filter] at hb
      exact hb.2
    exact sound_reachable ι r x Y G hG (ha'.symm.trans hb')

theorem first_stage_giant_class_tail (q : unitInterval)
    (ι : Fin s ↪ Fin n) (r x : Fin n) (hrx : r≠x)
    (hr : ∀ a,r≠ι a) (hx : ∀ a,x≠ι a)
    (Y : Set (Finset (Fin n))) (G0 : SimpleGraph (Fin s)) (hG : SoundGraph ι r x Y G0)
    (F : Finset (Finset (Fin s))) (m : ℕ) (hm : 0<m)
    (hF : (↑F : Set (Finset (Fin s))).PairwiseDisjoint id)
    (hS : 3*m≤(mergeUnion F).card)
    (hconn : ∀ A∈F,∀ z∈A,∀ w∈A,G0.Reachable z w) :
    (lmLaw n q).real {Z | ¬largeClass (Y∪Z) r x m} ≤
      Real.exp ((F.card:ℝ)*Real.log 2-(q:ℝ)^2*(m:ℝ)^2) := by
  have hsub : {Z : Set (Finset (Fin n)) | ¬largeClass (Y∪Z) r x m} ⊆
      {Z | ∀ v∈mergeUnion F,(reachableLabels (G0⊔graph ι r x Z) (mergeUnion F) v).card<m} := by
    intro Z hZ v _
    by_contra! hlarge
    exact hZ (largeClass_of_reachable ι r x hr hx (Y∪Z) _ (sound_sup_sprinkle ι r x Y Z G0 hG)
      (mergeUnion F) v m hlarge)
  exact (measureReal_mono hsub (measure_ne_top _ _)).trans
    (lm_sprinkle_giant_failure_bound q ι r x hrx hr hx G0 F m hm hF hS hconn)

/-- Root-null degree lower bound for a large class after one more independent
    root-triangle reserve. -/
theorem large_class_to_degree_tail (q : unitInterval)
    (Y : Set (Finset (Fin n))) (r x : Fin n) (hrx : r≠x)
    (m : ℕ) (h : largeClass Y r x m) :
    (lmLaw n q).real {Z | (neighbors (Y∪Z) r x).card<m} ≤
      Real.exp (-(q:ℝ)*m) := by
  obtain ⟨C,hC,hr,hx,hclass⟩ := h
  have hsub : {Z : Set (Finset (Fin n)) | (neighbors (Y∪Z) r x).card<m} ⊆
      {Z | ¬(∀ z∈C,RootNull (Y∪Z) r x z)} := by
    intro Z hZ hN
    have hCN : C⊆neighbors (Y∪Z) r x := by
      intro z hz
      exact mem_filter.mpr ⟨mem_univ _,hrx.symm,
        fun e => hr (e ▸ hz),fun e => hx (e ▸ hz),hN z hz⟩
    exact (not_lt_of_ge (hC.trans (card_le_card hCN))) hZ
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans
    ((class_killed_uniform q Y r x C hrx hr hx hclass).trans ?_)
  have hpow := pow_le_pow_of_le_one (sub_nonneg.mpr q.2.2)
    (by linarith [q.2.1] : 1-(q:ℝ)≤1) hC
  have he := pow_le_pow_left₀ (sub_nonneg.mpr q.2.2)
    (by linarith [Real.add_one_le_exp (-(q:ℝ))] : 1-(q:ℝ)≤Real.exp (-(q:ℝ))) m
  rw [←Real.exp_nat_mul,mul_comm] at he
  exact hpow.trans he

theorem root_killing_layer (p q : unitInterval) (r x : Fin n) (hrx : r≠x) (m : ℕ) :
    (lmLaw n (unionParam p q)).real {Y | (neighbors Y r x).card<m} ≤
      (lmLaw n p).real {Y | ¬largeClass Y r x m}+Real.exp (-(q:ℝ)*m) := by
  refine lm_union_failure_bound n p q _ _ (Real.exp_nonneg _) ?_
  intro Y hY
  exact large_class_to_degree_tail q Y r x hrx m (not_not.mp hY)

/-- Convert a uniform column degree tail into the near-quadratic density
    needed by the verified closure theorem. Dependence between columns is
    immaterial: this is only Markov's inequality for their total failures. -/
theorem density_bad_bound (p : unitInterval) (r : Fin n) (m b : ℕ) (hn : 4≤n)
    (hmb : 8*b≤m) {ε : ℝ} (he : 0≤ε)
    (hcol : ∀ x≠r,(lmLaw n p).real {Y | (neighbors Y r x).card<m}≤ε) :
    (lmLaw n p).real {Y | ¬denseGood Y r b}≤4*ε := by
  let U : Finset (Fin n) := univ.erase r
  let Bad := fun x : Fin n => {Y : Set (Finset (Fin n)) | (neighbors Y r x).card<m}
  have hsub : {Y : Set (Finset (Fin n)) | ¬denseGood Y r b} ⊆
      {Y | (n:ℝ)/4≤rootEventCount U Bad Y} := by
    intro Y hY
    by_contra hsmall
    let F := U.filter fun x => Y∈Bad x
    let A := U\F
    have hF : (F.card:ℝ)=rootEventCount U Bad Y := by
      unfold F rootEventCount
      simp only [Set.indicator_apply,Pi.one_apply,←Finset.sum_filter,sum_const,nsmul_eq_mul,mul_one]
    have hF' : (F.card:ℝ)<(n:ℝ)/4 := by
      rw [hF]
      exact lt_of_not_ge hsmall
    have hU : U.card=n-1 := by simp [U]
    have hs : F⊆U := filter_subset _ _
    have hA : A.card=U.card-F.card := card_sdiff_of_subset hs
    have hcount : n≤4*A.card := by
      have hFnat : 4*F.card<n := by
        exact_mod_cast (show 4*(F.card:ℝ)<n by linarith)
      omega
    have hdeg : ∀ x∈A,m≤(neighbors Y r x).card := by
      intro x hx
      have h := (mem_sdiff.mp hx).2
      by_contra! hn
      exact h (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,hn⟩)
    have H : A.card*m≤∑ x : Fin n,(neighbors Y r x).card := by
      calc
        _ = ∑ _x∈A,m := by simp
        _ ≤ ∑ x∈A,(neighbors Y r x).card := sum_le_sum hdeg
        _ ≤ _ := sum_le_sum_of_subset (subset_univ _)
    apply hY
    unfold denseGood
    calc
      2*b*n ≤ 2*b*(4*A.card) := Nat.mul_le_mul_left _ hcount
      _ = A.card*(8*b) := by ring
      _ ≤ A.card*m := Nat.mul_le_mul_left _ hmb
      _ ≤ _ := H
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans ?_
  refine (rootEventCount_markov (lmLaw n p) U Bad (fun _ _ => (Set.toFinite _).measurableSet)
    (by positivity : 0<(n:ℝ)/4)).trans ?_
  have hsum : ∑ x∈U,(lmLaw n p).real (Bad x)≤(n:ℝ)*ε := by
    calc
      _ ≤ ∑ _x∈U,ε := sum_le_sum fun x hx => hcol x (ne_of_mem_erase hx)
      _ = (U.card:ℝ)*ε := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast
        (show U.card≤n by simpa using card_le_univ U)) he
  have hn0 : (0:ℝ)<n := by positivity
  apply (div_le_iff₀ (by positivity : 0<(n:ℝ)/4)).mpr
  nlinarith

def columnN := floorPower (199/200)
theorem pow_column : PowExact (fun n => (columnN n:ℝ)) (199/200) :=
  floorPower_growth (by norm_num)

theorem denseBad_of_uniform_column_tail (p : ℕ → unitInterval) (ε : ℕ → ℝ)
    (he : ∀ n,0≤ε n) (hε : Tendsto ε atTop (𝓝 0))
    (hcol : ∀ᶠ n : ℕ in atTop,∀ (r x : Fin n),x≠r→
      (lmLaw n (p n)).real {Y | (neighbors Y r x).card<columnN n}≤ε n) :
    Tendsto (fun n => (lmLaw n (p n)).real (denseBad n)) atTop (𝓝 0) := by
  have hm := powUpper_eventually_le (powUpper_constMul pow_b.1 (c := 8) (by norm_num))
    pow_column.2 (by norm_num)
  have hlim := hε.const_mul 4
  simp only [mul_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [hcol,hm,eventually_ge_atTop (4:ℕ)] with n hcol hm hn
  have hn0 : 0<n := Nat.lt_of_lt_of_le (by decide : 0<4) hn
  have hm' : 8*bN n≤columnN n := by exact_mod_cast hm
  rw [denseBad,dite_eq_left hn0]
  exact density_bad_bound (p n) ⟨0,hn0⟩ (columnN n) (bN n) hn hm' (he n)
    (fun x hx => hcol _ x hx)

theorem denseBad_of_uniform_class_tail {c : ℝ} (hc : 0<c) (hc1 : c≤1)
    (p : ℕ → unitInterval) (ε : ℕ → ℝ)
    (he : ∀ n,0≤ε n) (hε : Tendsto ε atTop (𝓝 0))
    (hcol : ∀ᶠ n : ℕ in atTop,∀ (r x : Fin n),x≠r→
      (lmLaw n (p n)).real {Y | ¬largeClass Y r x (columnN n)}≤ε n) :
    Tendsto (fun n => (lmLaw n (unionParam (p n) (scaledParam 2 c n))).real (denseBad n))
      atTop (𝓝 0) := by
  have hp : PowExact (fun n => (scaledParam 2 c n:ℝ)) (-1/2) := by
    convert powExact_scaledParam (by norm_num : 0<2) hc hc1 using 1; norm_num
  have hExp : Tendsto (fun n => Real.exp (-(scaledParam 2 c n:ℝ)*columnN n)) atTop (𝓝 0) := by
    simpa only [neg_mul,one_mul] using
      powUpper_exp_neg_tends_zero (powExact_const (c := 1) (by norm_num)).1
        (powLower_mul hp.2 pow_column.2) (by norm_num)
  let ε' := fun n => ε n+Real.exp (-(scaledParam 2 c n:ℝ)*columnN n)
  have hε' : Tendsto ε' atTop (𝓝 0) := by simpa only [ε',add_zero] using hε.add hExp
  refine denseBad_of_uniform_column_tail _ ε'
    (fun n => add_nonneg (he n) (Real.exp_nonneg _)) hε' ?_
  filter_upwards [hcol] with n hcol r x hx
  exact (root_killing_layer (p n) (scaledParam 2 c n) r x hx.symm (columnN n)).trans
    (add_le_add (hcol r x hx) le_rfl)

theorem lmSC_of_uniform_class_tail {c : ℝ} (hc : 0<c) (hc1 : c≤1)
    (p : ℕ → unitInterval) (ε : ℕ → ℝ)
    (he : ∀ n,0≤ε n) (hε : Tendsto ε atTop (𝓝 0))
    (hcol : ∀ᶠ n : ℕ in atTop,∀ (r x : Fin n),x≠r→
      (lmLaw n (p n)).real {Y | ¬largeClass Y r x (columnN n)}≤ε n) :
    Tendsto (fun n => (lmLaw n (closureParam (unionParam (p n) (scaledParam 2 c n))
      (scaledParam 2 c n))).real (lmSCFailure n)) atTop (𝓝 0) :=
  closure_of_dense hc hc1 _ (denseBad_of_uniform_class_tail hc hc1 p ε he hε hcol)
/-- A witness-graph supply certificate. Disjoint blocks may have been
    selected adaptively from the actual earlier sampled faces. -/
def blockSupply (Y : Set (Finset (Fin n))) (r x : Fin n) (M k : ℕ) : Prop :=
  ∃ (s : ℕ) (ι : Fin s ↪ Fin n) (G : SimpleGraph (Fin s)) (F : Finset (Finset (Fin s))),
    (∀ a,r≠ι a) ∧ (∀ a,x≠ι a) ∧ SoundGraph ι r x Y G ∧
    (↑F : Set (Finset (Fin s))).PairwiseDisjoint id ∧
    M≤(mergeUnion F).card ∧ (∀ A∈F,k≤A.card) ∧
    (∀ A∈F,∀ z∈A,∀ w∈A,G.Reachable z w)

theorem supply_to_class_layer (p q : unitInterval) (r x : Fin n) (hrx : r≠x)
    (M k m : ℕ) (hk : 0<k) (hm : 0<m) (hM : 3*m≤M) :
    (lmLaw n (unionParam p q)).real {Y | ¬largeClass Y r x m} ≤
      (lmLaw n p).real {Y | ¬blockSupply Y r x M k}+
        Real.exp ((n:ℝ)/k*Real.log 2-(q:ℝ)^2*(m:ℝ)^2) := by
  refine lm_union_failure_bound n p q _ _ (Real.exp_nonneg _) ?_
  intro Y hY
  simp only [Set.mem_ofPred_eq,not_not] at hY
  obtain ⟨s,ι,G,F,hr,hx,hG,hF,hS,hsize,hconn⟩ := hY
  have hs : s≤n := by simpa using Fintype.card_le_of_injective ι ι.injective
  have hN : (mergeUnion F).card≤n := (show (mergeUnion F).card ≤ s by simpa using card_le_univ (mergeUnion F)).trans hs
  have hcount := block_count_of_min_size F n k hk hF hsize hN
  refine (first_stage_giant_class_tail q ι r x hrx hr hx Y G hG F m hm hF (hM.trans hS) hconn).trans ?_
  apply Real.exp_le_exp.mpr
  nlinarith [mul_nonneg (sub_nonneg.mpr hcount) (Real.log_nonneg (by norm_num : (1:ℝ)≤2))]

theorem largeClass_weaken {Y : Set (Finset (Fin n))} {r x : Fin n} {m M : ℕ}
    (h : m≤M) : largeClass Y r x M→largeClass Y r x m := by
  rintro ⟨C,hC,hr,hx,hK⟩
  exact ⟨C,h.trans hC,hr,hx,hK⟩

def linearTarget (ρ : ℝ) (n : ℕ) : ℕ := ⌊ρ*(n:ℝ)⌋₊

theorem linearTarget_growth {ρ : ℝ} (hρ : 0<ρ) :
    PowExact (fun n => (linearTarget ρ n:ℝ)) 1 := by
  exact powExact_floor_of_growth (powExact_constMul powExact_nat hρ) (by norm_num)

theorem linearTarget_compare {ρ : ℝ} (hρ : 0<ρ) :
    ∀ᶠ n : ℕ in atTop, columnN n≤linearTarget (ρ/4) n ∧
      0<linearTarget (ρ/4) n ∧ 3*linearTarget (ρ/4) n≤linearTarget ρ n := by
  have hT := linearTarget_growth (show 0<ρ/4 by positivity)
  have h1 := powUpper_eventually_le pow_column.1 hT.2 (by norm_num)
  have h2 := powUpper_eventually_le (powExact_const (c := 1) (by norm_num)).1 hT.2 (by norm_num)
  have h3 : ∀ᶠ n : ℕ in atTop, (4:ℝ)≤ρ*n := by
    have h := (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hρ
    exact h.eventually_ge_atTop _
  filter_upwards [h1,h2,h3] with n h1 h2 h3
  refine ⟨by exact_mod_cast h1,by exact_mod_cast h2,?_⟩
  have H := Nat.floor_le (show 0≤(ρ/4)*(n:ℝ) by positivity)
  have H' := Nat.lt_floor_add_one (ρ*(n:ℝ))
  have H'' : 3*(linearTarget (ρ/4) n:ℝ)≤linearTarget ρ n := by
    unfold linearTarget
    nlinarith
  exact_mod_cast H''

theorem sprinkle_linear_damping {c ρ : ℝ} (hc : 0<c) (hc1 : c≤1) (hρ : 0<ρ)
    (k : ℕ) (_hk : 0<k) (hK : Real.log 2/(k:ℝ)≤c^2*ρ^2/128) :
    ∀ᶠ n : ℕ in atTop,
      (n:ℝ)/k*Real.log 2-(scaledParam 2 c n:ℝ)^2*(linearTarget (ρ/4) n:ℝ)^2
        ≤ -(c^2*ρ^2/128)*(n:ℝ) := by
  have h3 : ∀ᶠ n : ℕ in atTop,(8:ℝ)≤ρ*n :=
    ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hρ).eventually_ge_atTop _
  filter_upwards [h3,eventually_ge_atTop (1:ℕ)] with n h3 hn
  have hn0 : (0:ℝ)<n := by positivity
  have hq : (scaledParam 2 c n:ℝ)^2*(n:ℝ)=c^2 := by
    rw [scaledParam_coe hn hc.le hc1,mul_pow,←Real.rpow_mul_natCast (Nat.cast_nonneg _)]
    have H : -(1/(2:ℝ)) * (2:ℝ)=-1 := by norm_num
    norm_num at *
    rw [Real.rpow_neg_one]
    field_simp
  have hm : ρ*(n:ℝ)/8≤linearTarget (ρ/4) n := by
    unfold linearTarget
    nlinarith [Nat.lt_floor_add_one ((ρ/4)*(n:ℝ))]
  have hsq := pow_le_pow_left₀ (by positivity : 0≤ρ*(n:ℝ)/8) hm 2
  have hmul := mul_le_mul_of_nonneg_left hsq (sq_nonneg (scaledParam 2 c n:ℝ))
  have hbound : c^2*ρ^2*(n:ℝ)/64 ≤ (scaledParam 2 c n:ℝ)^2*(linearTarget (ρ/4) n:ℝ)^2 := by
    calc
      _ = (scaledParam 2 c n:ℝ)^2*(ρ*(n:ℝ)/8)^2 := by rw [←hq]; ring
      _ ≤ _ := hmul
  have hK' := mul_le_mul_of_nonneg_right hK hn0.le
  have he : (n:ℝ)/k*Real.log 2=Real.log 2/k*n := by ring
  rw [he]
  linarith

/-- The uniform positive-mass supply of large path classes from the
    supercritical finite witness exploration, the hypothesis of the
    conditional reduction `LMUpperReduction.lm_upper_of_supply`. -/
def UniformBlockSupply (p : ℕ → unitInterval) (ρ : ℝ) : Prop :=
  ∀ k : ℕ,0<k→∃ ε : ℕ → ℝ,(∀ n,0≤ε n) ∧ Tendsto ε atTop (𝓝 0) ∧
    ∀ᶠ n : ℕ in atTop,∀ (r x : Fin n),x≠r→
      (lmLaw n (p n)).real {Y | ¬blockSupply Y r x (linearTarget ρ n) k}≤ε n

theorem uniform_class_of_supply {c ρ : ℝ} (hc : 0<c) (hc1 : c≤1) (hρ : 0<ρ)
    (p : ℕ → unitInterval) (h : UniformBlockSupply p ρ) :
    ∃ ε : ℕ → ℝ,(∀ n,0≤ε n) ∧ Tendsto ε atTop (𝓝 0) ∧
      ∀ᶠ n : ℕ in atTop,∀ (r x : Fin n),x≠r→
        (lmLaw n (unionParam (p n) (scaledParam 2 c n))).real
          {Y | ¬largeClass Y r x (columnN n)}≤ε n := by
  let β : ℝ := c^2*ρ^2/128
  have hβ : 0<β := by dsimp [β]; positivity
  obtain ⟨k,hk⟩ := exists_nat_gt (Real.log 2/β+1)
  have hkpos : 0<k := by
    have hlog : 0≤Real.log 2/β := div_nonneg (Real.log_nonneg (by norm_num)) hβ.le
    have H : (0:ℝ)<k := by linarith
    exact_mod_cast H
  have hK : Real.log 2/(k:ℝ)≤β := by
    apply (div_le_iff₀ (by exact_mod_cast hkpos)).mpr
    have hh : Real.log 2≤(k:ℝ)*β := by
      apply (div_le_iff₀ hβ).mp
      linarith
    simpa [mul_comm] using hh
  obtain ⟨ε,hε0,hε,hBad⟩ := h k hkpos
  let E := fun n : ℕ => ε n+Real.exp (-β*(n:ℝ))
  have hExp : Tendsto (fun n : ℕ => Real.exp (-β*(n:ℝ))) atTop (𝓝 0) := by
    have H := powUpper_exp_neg_tends_zero (powExact_const (c := 1) (by norm_num)).1
      (powLower_constMul powExact_nat.2 hβ) (by norm_num)
    simpa only [one_mul,neg_mul] using H
  refine ⟨E,fun n => add_nonneg (hε0 n) (Real.exp_nonneg _),?_,?_⟩
  · simpa only [E,add_zero] using hε.add hExp
  · filter_upwards [hBad,linearTarget_compare hρ,sprinkle_linear_damping hc hc1 hρ k hkpos hK]
      with n hBad hT hD r x hx
    have hsub : {Y : Set (Finset (Fin n)) | ¬largeClass Y r x (columnN n)} ⊆
        {Y | ¬largeClass Y r x (linearTarget (ρ/4) n)} :=
      fun Y hY hL => hY (largeClass_weaken hT.1 hL)
    refine (measureReal_mono hsub (measure_ne_top _ _)).trans ?_
    refine (supply_to_class_layer (p n) (scaledParam 2 c n) r x hx.symm
      (linearTarget ρ n) k (linearTarget (ρ/4) n) hkpos hT.2.1 hT.2.2).trans ?_
    exact add_le_add (hBad r x hx) (Real.exp_le_exp.mpr hD)

theorem lmSC_of_supply {c ρ : ℝ} (hc : 0<c) (hc1 : c≤1) (hρ : 0<ρ)
    (p : ℕ → unitInterval) (h : UniformBlockSupply p ρ) :
    Tendsto (fun n => (lmLaw n (closureParam
      (unionParam (unionParam (p n) (scaledParam 2 c n)) (scaledParam 2 c n))
      (scaledParam 2 c n))).real (lmSCFailure n)) atTop (𝓝 0) := by
  obtain ⟨ε,hε0,hε,hcol⟩ := uniform_class_of_supply hc hc1 hρ p h
  exact lmSC_of_uniform_class_tail hc hc1 _ ε hε0 hε hcol

end RandomThresholds.LMColumnSupply


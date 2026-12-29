module

public import TopComb.Probability.RandomGraph.DeferredOracleGrowth
public import TopComb.Probability.RandomGraph.NewmanFirstMoment
public import TopComb.Probability.RandomGraph.PoissonPeeling

@[expose] public section

/-! # Actual coface and exceptional-edge probability bounds -/

noncomputable section

open MeasureTheory ProbabilityTheory SimpleGraph Finset Set Filter Topology unitInterval
open scoped Classical NNReal

namespace TopComb.RandomGraph

theorem poissonTail_mono_rate {a b : ℝ≥0} (h : a≤b) (j : ℕ) :
    poissonTail a j ≤ poissonTail b j := by
  let S : Set ℕ := {m | j≤m}
  let μ := (poissonMeasure a).prod (poissonMeasure (b-a))
  have he : a+(b-a)=b := by exact add_tsub_cancel_of_le h
  have hs : S ×ˢ (Set.univ : Set ℕ) ⊆ (fun z : ℕ × ℕ => z.1+z.2) ⁻¹' S :=
    fun z hz => Nat.le_trans hz.1 (Nat.le_add_right _ _)
  have hm := measureReal_mono (μ := μ) hs
  rw [show μ.real (S ×ˢ Set.univ) = poissonTail a j by simp [μ,S,poissonTail,measureReal_prod_prod]] at hm
  rw [← he]
  change poissonTail a j ≤ (poissonMeasure (a+(b-a))).real S
  rw [← poissonMeasure_conv_poissonMeasure,Measure.conv,
    map_measureReal_apply (by fun_prop) MeasurableSet.of_discrete]
  exact hm

theorem poissonTail_le_exp_two (a : ℝ≥0) (D : ℕ) :
    poissonTail a D ≤ Real.exp a / (2:ℝ)^D := by
  have hi : Integrable (fun m : ℕ => (2:ℝ)^m) (poissonMeasure a) := by
    apply integrable_poissonMeasure_iff.2
    simp only [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (by norm_num : (0:ℝ)≤2) _)]
    have h := (NormedSpace.expSeries_div_hasSum_exp ((a:ℝ)*2)).summable.mul_left (Real.exp (-(a:ℝ)))
    convert h using 1
    ext m
    rw [mul_pow]
    ring
  have hp := mul_meas_ge_le_integral_of_nonneg (μ := poissonMeasure a)
    (Filter.Eventually.of_forall fun m : ℕ => pow_nonneg (by norm_num : (0:ℝ)≤2) m) hi ((2:ℝ)^D)
  have hsub : {m : ℕ | D≤m} ⊆ {m : ℕ | (2:ℝ)^D ≤ (2:ℝ)^m} :=
    fun m hm => pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) hm
  apply (le_div_iff₀ (by positivity)).2
  have hh := mul_le_mul_of_nonneg_left (measureReal_mono (μ := poissonMeasure a) hsub)
    (by positivity : 0≤(2:ℝ)^D)
  rw [show (∫ m : ℕ, (2:ℝ)^m ∂poissonMeasure a) = Real.exp a by
    convert integral_poisson_no_success a (-1) using 1 <;> norm_num] at hp
  simpa [poissonTail,mul_comm] using hh.trans hp

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Uniform coface-cap failure is bounded by a Poisson tail times the number
of d-subsets. The one-vertex per-trial rate can be chosen as a'/n. -/
theorem real_not_cofaceCap_le (p q : I) (d D : ℕ) (a a' : ℝ≥0)
    (hq : (p:ℝ)^d ≤ q) (ha : (q:ℝ) ≤ 1-Real.exp (-(a:ℝ)))
    (ha' : Fintype.card V • a ≤ a') :
    (G(V,p)).real {G | ¬ CofaceCap G d D} ≤
      ((Fintype.card V).choose d : ℝ) * poissonTail a' (D+1) := by
  let roots := (Finset.univ : Finset V).powersetCard d
  let ev := fun S : Finset V => {G | D+1 ≤ (ridgeArrivals G S S).card}
  have hs : {G : SimpleGraph V | ¬ CofaceCap G d D} ⊆ ⋃ S ∈ roots,ev S := by
    intro G hG
    have hh : ∃ S : Finset V, S.card=d ∧ D < (ridgeArrivals G S S).card := by
      simpa [CofaceCap] using hG
    obtain ⟨S,hS,hb⟩ := hh
    exact mem_iUnion.2 ⟨S,mem_iUnion.2 ⟨mem_powersetCard.2 ⟨subset_univ _,hS⟩,hb⟩⟩
  apply (measureReal_mono (μ := G(V,p)) hs (measure_ne_top _ _)).trans
  apply (measureReal_biUnion_finset_le roots ev).trans
  have hbound S (hS : S ∈ roots) : (G(V,p)).real (ev S) ≤ poissonTail a' (D+1) := by
    let E : DeferredEvidence V := ⟨∅,∅⟩
    have he : E.event = Set.univ := by ext G; simp [E,DeferredEvidence.event,bundleSuccess,failedBundles]
    have hcard := (mem_powersetCard.1 hS).2
    have h := real_ridgeArrivals_le_poisson p q E S S a (D+1)
      (by simp [E,DeferredEvidence.loopless]) subset_rfl (by simp [E]) (by simpa [hcard] using hq) ha
    rw [he,Set.univ_inter,probReal_univ,mul_one] at h
    exact h.trans (poissonTail_mono_rate ((nsmul_le_nsmul_left (show 0 ≤ a by exact zero_le) (card_le_univ (Finset.univ \ S))).trans ha') _)
  calc
    _ ≤ ∑ _S ∈ roots, poissonTail a' (D+1) := sum_le_sum hbound
    _ = _ := by simp [roots,card_powersetCard]

/-- A union bound over actual roots and the first bad completed round,
conditional only on the global coface-cap event. -/
theorem real_cofaceCap_bad_hits_le (p : I) (d D J L : ℕ) :
    (G(V,p)).real {G | CofaceCap G d D ∧ ∃ root : Finset V,
      root.card=d+1 ∧ G.IsClique (root : Set V) ∧ J < (runCliqueOracle d root L).hits G} ≤
      ((Fintype.card V).choose (d+1) : ℝ) * (L+1:ℝ) *
        (((oracleGrowth d D J L)^2).choose (J+1) : ℝ) * (p:ℝ)^(J+1) := by
  let roots := (Finset.univ : Finset V).powersetCard (d+1)
  let rounds := range (L+1)
  let B := oracleGrowth d D J L
  let ev := fun (root : Finset V) (k : ℕ) => {G : SimpleGraph V |
    G.IsClique (root : Set V) ∧ (runCliqueBreadth G d root k).arrived.card ≤ B ∧
      J+1 ≤ (runCliqueOracle d root k).hits G}
  have hs : {G : SimpleGraph V | CofaceCap G d D ∧ ∃ root : Finset V,
      root.card=d+1 ∧ G.IsClique (root : Set V) ∧ J < (runCliqueOracle d root L).hits G}
      ⊆ ⋃ root ∈ roots, ⋃ k ∈ rounds, ev root k := by
    intro G hG
    obtain ⟨hcap,root,hcard,hroot,hbad⟩ := hG
    obtain ⟨k,hk,hb,hsize⟩ := exists_first_bad_round_bounded G d D J hcap root hroot hcard L hbad
    exact mem_iUnion.2 ⟨root,mem_iUnion.2 ⟨mem_powersetCard.2 ⟨subset_univ _,hcard⟩,
      mem_iUnion.2 ⟨k,mem_iUnion.2 ⟨mem_range.2 (by omega),hroot,hsize,hb⟩⟩⟩⟩
  apply (measureReal_mono (μ := G(V,p)) hs (measure_ne_top _ _)).trans
  apply (measureReal_biUnion_finset_le roots _).trans
  have hbound root : (G(V,p)).real (⋃ k ∈ rounds, ev root k) ≤
      (L+1:ℝ) * (((B^2).choose (J+1):ℕ):ℝ) * (p:ℝ)^(J+1) := by
    apply (measureReal_biUnion_finset_le rounds _).trans
    have he k : (G(V,p)).real (ev root k) ≤
        (((B^2).choose (J+1):ℕ):ℝ) * (p:ℝ)^(J+1) := by
      apply (real_root_marked_hits_le p d root k B (J+1)).trans
      exact mul_le_of_le_one_right (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg p.2.1 _))
        (by simp)
    calc
      _ ≤ ∑ _k ∈ rounds, (((B^2).choose (J+1):ℕ):ℝ) * (p:ℝ)^(J+1) :=
        sum_le_sum (fun k _ => he k)
      _ = _ := by simp [rounds]; ring
  calc
    _ ≤ ∑ _root ∈ roots, (L+1:ℝ) * (((B^2).choose (J+1):ℕ):ℝ) * (p:ℝ)^(J+1) :=
      sum_le_sum (fun root _ => hbound root)
    _ = _ := by simp [roots,B,card_powersetCard]; ring

end TopComb.RandomGraph

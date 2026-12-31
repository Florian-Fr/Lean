import RandomThresholds.ActivePoleProbability
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

set_option autoImplicit false
noncomputable section
open Finset MeasureTheory ProbabilityTheory SimpleGraph Filter Topology
open scoped BigOperators Classical
namespace RandomThresholds
open RootRelabel RootAggregate RootActiveUniform ActualWitnessPaths WitnessCounting WitnessTransport CanonicalWitnessTypes

def goodColumns {n : ℕ} (G : SimpleGraph (Fin n)) (r : Fin n) : Finset (Fin n) :=
  (univ.erase r).filter (fun x => giantColumn G r x (giantColumnTarget n))

def badColumns {n : ℕ} (G : SimpleGraph (Fin n)) (r : Fin n) : Finset (Fin n) :=
  (univ.erase r).filter (fun x => ¬ giantColumn G r x (giantColumnTarget n))

/-- Markov, not independence, converts high-probability individual
column statements to a graph with many good columns. -/
theorem badColumn_count_tail {n : ℕ} (p : unitInterval) (r : Fin n) (ε : ℝ)
    (hε : 0≤ε) (hn : 0<n)
    (h : ∀ x : Fin n, x≠r →
      (flagGraphLaw n p).real {G | ¬ giantColumn G r x (giantColumnTarget n)} ≤ ε) :
    (flagGraphLaw n p).real {G | (n:ℝ)/4 ≤ (badColumns G r).card} ≤ 4*ε := by
  let μ := flagGraphLaw n p
  let F := (univ.erase r : Finset (Fin n))
  let E := fun x => {G : SimpleGraph (Fin n) | ¬ giantColumn G r x (giantColumnTarget n)}
  let X := fun G : SimpleGraph (Fin n) => ∑ x ∈ F, (E x).indicator (1 : SimpleGraph (Fin n) → ℝ) G
  have hX (G : SimpleGraph (Fin n)) : X G = (badColumns G r).card := by
    unfold X badColumns
    rw [card_filter,Nat.cast_sum]
    exact sum_congr rfl (fun x _ => by by_cases hh : giantColumn G r x (giantColumnTarget n) <;> simp [E,hh])
  have hmean : ∫ G,X G ∂μ ≤ (n:ℝ)*ε := by
    unfold X
    rw [PaperLib.ProbabilityTheory.integral_sum_indicator_one μ F E (fun _ _ => (Set.toFinite _).measurableSet)]
    calc
      _ ≤ ∑ _x ∈ F, ε := sum_le_sum fun x hx => h x (mem_erase.mp hx).1
      _ = (F.card:ℝ)*ε := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast (show F.card ≤ n from by simpa using F.card_le_univ)) hε
  have hInt : Integrable X μ := integrable_finsetSum F (fun x _ =>
    (integrable_const (1:ℝ)).indicator (Set.toFinite _).measurableSet)
  have hnn (G : SimpleGraph (Fin n)) : 0≤X G := by rw [hX]; positivity
  have ht := mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall hnn) hInt ((n:ℝ)/4)
  change (n:ℝ)/4*μ.real {G | (n:ℝ)/4≤X G} ≤ ∫ G,X G ∂μ at ht
  simp_rw [hX] at ht hmean
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  have hh := (le_div_iff₀ (show 0<(n:ℝ)/4 by positivity)).mpr
    (show μ.real {G | (n:ℝ)/4 ≤ (badColumns G r).card}*((n:ℝ)/4) ≤ (n:ℝ)*ε by linarith)
  convert hh using 1
  field_simp [hn'.ne']

theorem goodColumn_count_tail {n : ℕ} (p : unitInterval) (r : Fin n) (ε : ℝ)
    (hε : 0≤ε) (hn : 4≤n)
    (h : ∀ x : Fin n, x≠r →
      (flagGraphLaw n p).real {G | ¬ giantColumn G r x (giantColumnTarget n)} ≤ ε) :
    (flagGraphLaw n p).real {G | ((goodColumns G r).card:ℝ)<(n:ℝ)/2} ≤ 4*ε := by
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans (badColumn_count_tail p r ε hε (by omega) h)
  intro G hG
  have hpart : (goodColumns G r).card+(badColumns G r).card = n-1 := by
    unfold goodColumns badColumns
    rw [card_filter_add_card_filter_not]
    simp
  have hpart' : ((goodColumns G r).card:ℝ)+(badColumns G r).card = (n:ℝ)-1 := by
    have H := congrArg (fun z : ℕ => (z:ℝ)) hpart
    rw [Nat.cast_add,Nat.cast_sub (by omega : 1≤n),Nat.cast_one] at H
    exact H
  have hn' : (4:ℝ)≤n := by exact_mod_cast hn
  change ((goodColumns G r).card:ℝ)<(n:ℝ)/2 at hG
  change (n:ℝ)/4 ≤ (badColumns G r).card
  linarith

def columnRoot (n : ℕ) (hn : 0<n) : Fin n := ⟨0,hn⟩

/-- A high probability estimate for many columns on one fixed root,
uniformly at each n for every possible root. -/
theorem many_good_columns_uniform {K : Type*} [Fintype K] (typ : K → DiskType)
    (T : ∀ h, BalancedTemplate (typ h)) (hcan : CanonicalTypes typ T)
    (hSound : ∀ h, DiskTemplateSound (Tp typ T h))
    {c d : ℝ} (hc : 0<c) (hc1 : c≤1) (hd : 0<d) (hd1 : d≤1)
    (hSuper : 1<lambda typ (c^3)) (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ n : ℕ in atTop, ∀ r : Fin n,
      (flagGraphLaw n (unionParam (scaledParam 3 c n) (scaledParam 3 d n))).real
        {G | ((goodColumns G r).card:ℝ)<(n:ℝ)/2} ≤ ε := by
  filter_upwards [giantColumn_failure_uniform typ T hcan hSound hc hc1 hd hd1 hSuper
    (ε/4) (by positivity),eventually_ge_atTop (4:ℕ)] with n h hn r
  have H := goodColumn_count_tail (unionParam (scaledParam 3 c n) (scaledParam 3 d n))
    r (ε/4) (by positivity) hn (fun x hx => h r x hx.symm)
  linarith

def chooseColumn {n : ℕ} (G : SimpleGraph (Fin n)) (r x : Fin n) : Finset (Fin n) :=
  if h : giantColumn G r x (giantColumnTarget n) then Classical.choose h else ∅

theorem chooseColumn_spec {n : ℕ} (G : SimpleGraph (Fin n)) (r x : Fin n)
    (h : giantColumn G r x (giantColumnTarget n)) :
    giantColumnTarget n ≤ (chooseColumn G r x).card ∧
      GiantPathFamily G r {x} (fun _ => chooseColumn G r x) := by
  simp only [chooseColumn,h,dite_true]
  exact Classical.choose_spec h

theorem many_columns_to_incidence_eventually :
    ∀ᶠ n : ℕ in atTop, ∀ (G : SimpleGraph (Fin n)) (r : Fin n),
      (n:ℝ)/2 ≤ (goodColumns G r).card →
      (neighborLabels G r).card ≤ rectDf n →
      (∀ U ∈ powersetCard 3 (univ : Finset (Fin n)), (commonRootNeighbors G U).card ≤ giantTripleCap n) →
      GiantFamilyIncidence G := by
  have hN : PowExact (fun n : ℕ => (n:ℝ)) 1 := by simpa using powExact_rpow 1
  have hT := floorPower_growth (by norm_num [slack] : 0<1/3-slack/2)
  have hI := floorPower_growth (by norm_num [slack] : 0<4/3-slack)
  have hnum := powUpper_eventually_le hI.1 (powLower_constMul (powLower_mul hN.2 hT.2) (c := 1/2) (by norm_num)) (by norm_num [slack])
  filter_upwards [hnum] with n hnum G r hB hA hC
  let B := goodColumns G r
  let A := neighborLabels G r
  let S := chooseColumn G r
  have hspec (x : Fin n) (hx : x ∈ B) := chooseColumn_spec G r x (mem_filter.mp hx).2
  have hpaths : GiantPathFamily G r B S := by
    intro x hx
    exact (hspec x hx).2 x (mem_singleton_self _)
  have hsub (x : Fin n) (hx : x ∈ B) : S x ⊆ A := by
    intro z hz
    obtain ⟨p,hp⟩ := hpaths x hx
    obtain ⟨hrz,_,_⟩ := hp z hz
    exact mem_filter.mpr ⟨mem_univ _,hrz⟩
  have hinter (x : Fin n) (hx : x ∈ B) (y : Fin n) (hy : y ∈ B) (hxy : x≠y) :
      (S x ∩ S y).card ≤ giantTripleCap n := by
    have hxr := (mem_erase.mp (mem_filter.mp hx).1).1
    have hyr := (mem_erase.mp (mem_filter.mp hy).1).1
    let U : Finset (Fin n) := {r,x,y}
    have hU : U ∈ powersetCard 3 (univ : Finset (Fin n)) := by
      exact mem_powersetCard.mpr ⟨subset_univ _,by simp [U,hxy,Ne.symm hxr,Ne.symm hyr]⟩
    have hs : S x ∩ S y ⊆ commonRootNeighbors G U := by
      intro z hz
      obtain ⟨hzx,hzy⟩ := mem_inter.mp hz
      obtain ⟨p,hp⟩ := hpaths x hx
      obtain ⟨q,hq⟩ := hpaths y hy
      obtain ⟨hrz,hxz,_⟩ := hp z hzx
      obtain ⟨_,hyz,_⟩ := hq z hzy
      simp [commonRootNeighbors,U,hrz,hxz.symm,hyz.symm,hrz.ne.symm,hxz.ne,hyz.ne]
    exact (card_le_card hs).trans (hC U hU)
  have htotal : (giantIncidenceTarget n:ℝ) ≤ ∑ x ∈ B, ((S x).card:ℝ) := by
    change (giantIncidenceTarget n:ℝ) ≤ (1/2)*((n:ℝ)*giantColumnTarget n) at hnum
    calc
      _ ≤ (n:ℝ)/2*giantColumnTarget n := by linarith
      _ ≤ (B.card:ℝ)*giantColumnTarget n := mul_le_mul_of_nonneg_right hB (Nat.cast_nonneg _)
      _ = ∑ _x ∈ B, (giantColumnTarget n:ℝ) := by simp
      _ ≤ _ := sum_le_sum fun x hx => by exact_mod_cast (hspec x hx).1
  exact ⟨r,A,B,S,hpaths,hA,hsub,hinter,htotal⟩


def giantGraphBounds {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  (∀ r, (neighborLabels G r).card ≤ rectDf n) ∧
  ∀ U ∈ powersetCard 3 (univ : Finset (Fin n)), (commonRootNeighbors G U).card ≤ giantTripleCap n

theorem giantGraphBounds_mono {n : ℕ} {G H : SimpleGraph (Fin n)} (h : G≤H)
    (hH : giantGraphBounds H) : giantGraphBounds G := by
  constructor
  · intro r
    have hs : neighborLabels G r ⊆ neighborLabels H r := by
      intro u hu
      exact mem_filter.mpr ⟨mem_univ _,h (mem_filter.mp hu).2⟩
    exact (card_le_card hs).trans (hH.1 r)
  · intro U hU
    have hs : commonRootNeighbors G U ⊆ commonRootNeighbors H U := by
      intro u hu
      unfold commonRootNeighbors at *
      exact mem_filter.mpr ⟨(mem_filter.mp hu).1,(mem_filter.mp hu).2.1,fun x hx => h ((mem_filter.mp hu).2.2 x hx)⟩
    exact (card_le_card hs).trans (hH.2 U hU)

theorem giantTripleCap_log_eventually :
    ∀ᶠ n : ℕ in atTop, ⌈12*Real.log (n:ℝ)⌉₊ ≤ giantTripleCap n := by
  have hδ : 0<slack := by norm_num [slack]
  have h := powUpper_eventually_le
    (powUpper_constMul (powExact_rpow (slack/2)).1 (c := 24/slack) (by positivity))
    (powExact_rpow slack).2 (by norm_num [slack])
  filter_upwards [h,eventually_ge_atTop (1:ℕ)] with n hn hn'
  have hnpos : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have ht := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hnpos (slack/2))
  rw [Real.log_rpow hnpos] at ht
  have hlog : 12*Real.log (n:ℝ) ≤ (24/slack)*(n:ℝ)^(slack/2) := by
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hδ).mpr
    nlinarith
  unfold giantTripleCap ceilPower
  exact Nat.ceil_mono (hlog.trans hn)

theorem giantGraphBounds_whp {c : ℝ} (hc : 0<c) (hc1 : c≤1) :
    Tendsto (fun n => (flagGraphLaw n (scaledParam 3 c n)).real {G | ¬giantGraphBounds G}) atTop (𝓝 0) := by
  have hB := negligible_union (fun n => flagGraphLaw n (scaledParam 3 c n))
    (fun n => {G | ¬smallQuotientGraphGood c n G})
    (fun n => {G | ∃ U ∈ powersetCard 3 (univ : Finset (Fin n)),
      ⌈12*Real.log (n:ℝ)⌉₊ ≤ (commonRootNeighbors G U).card})
    (smallQuotientGraphGood_whp hc hc1) (whp_triple_common_neighbors_log hc.le hc1)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hB
    (Eventually.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [rect_eventual_conditions hc hc1,giantTripleCap_log_eventually] with n hrect hLog
  apply measureReal_mono _ (measure_ne_top _ _)
  intro G hG
  by_contra H
  simp only [Set.mem_union,Set.mem_ofPred_eq,not_or,not_not] at H
  apply hG
  refine ⟨fun u => (H.1.2.2.1 u).le.trans hrect.2.2.2.1,?_⟩
  intro U hU
  by_contra hu
  exact H.2 ⟨U,hU,hLog.trans (by omega)⟩

theorem giantGraphBounds_whp_dominated {c : ℝ} (hc : 0<c) (hc1 : c≤1)
    (p : ℕ → unitInterval) (hp : ∀ᶠ n : ℕ in atTop, (p n:ℝ) ≤ (scaledParam 3 c n:ℝ)) :
    Tendsto (fun n => (flagGraphLaw n (p n)).real {G | ¬giantGraphBounds G}) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (giantGraphBounds_whp hc hc1)
    (Eventually.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [hp] with n hn
  exact graphLaw_increasing_event (p n) (scaledParam 3 c n) hn {G | ¬giantGraphBounds G}
    (fun _ _ hG hGH hH => hG (giantGraphBounds_mono hGH hH))

/-- Actual eligible-family mass tends to one in the first two graph layers.
This uses only a finite supercritical sound catalogue; all observation,
conditioning, sprinkling, column aggregation and incidence estimates
are proved rather than posited. -/
theorem giantFamily_whp_from_catalogue {K : Type*} [Fintype K] (typ : K → DiskType)
    (T : ∀ h, BalancedTemplate (typ h)) (hcan : CanonicalTypes typ T)
    (hSound : ∀ h, DiskTemplateSound (Tp typ T h))
    {c d C : ℝ} (hc : 0<c) (hc1 : c≤1) (hd : 0<d) (hd1 : d≤1)
    (hC : 0<C) (hC1 : C≤1) (hSuper : 1<lambda typ (c^3))
    (hdom : ∀ᶠ n : ℕ in atTop,
      (unionParam (scaledParam 3 c n) (scaledParam 3 d n):ℝ) ≤ (scaledParam 3 C n:ℝ)) :
    Tendsto (fun n => (flagGraphLaw n (unionParam (scaledParam 3 c n) (scaledParam 3 d n))).real
      {G | ¬ GiantFamilyEligible G}) atTop (𝓝 0) := by
  let p := fun n => unionParam (scaledParam 3 c n) (scaledParam 3 d n)
  let Bad (n : ℕ) : Set (SimpleGraph (Fin n)) := {G | ∀ r : Fin n, ((goodColumns G r).card:ℝ)<(n:ℝ)/2}
  have hB : Tendsto (fun n => (flagGraphLaw n (p n)).real (Bad n)) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.2
    intro ε hε
    filter_upwards [many_good_columns_uniform typ T hcan hSound hc hc1 hd hd1 hSuper (ε/2) (by positivity),
      eventually_ge_atTop (1:ℕ)] with n h hn
    rw [Real.dist_eq,sub_zero,abs_of_nonneg measureReal_nonneg]
    let r : Fin n := ⟨0,by omega⟩
    have hsub : Bad n ⊆ {G : SimpleGraph (Fin n) | ((goodColumns G r).card:ℝ)<(n:ℝ)/2} :=
      fun G hG => hG r
    exact lt_of_le_of_lt ((measureReal_mono hsub (measure_ne_top _ _)).trans (h r)) (by linarith)
  have hC' := giantGraphBounds_whp_dominated hC hC1 p hdom
  have hU := negligible_union (fun n => flagGraphLaw n (p n)) Bad (fun n => {G | ¬giantGraphBounds G}) hB hC'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hU
    (Eventually.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [many_columns_to_incidence_eventually,giantFamilyIncidence_to_eligible_eventually] with n hI hE
  apply measureReal_mono _ (measure_ne_top _ _)
  intro G hG
  by_contra H
  simp only [Set.mem_union,Set.mem_ofPred_eq,not_or,not_not,Bad] at H
  push Not at H
  obtain ⟨r,hr⟩ := H.1
  exact hG (hE G (hI G r hr (H.2.1 r) H.2.2))

end RandomThresholds

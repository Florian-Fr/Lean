import RandomThresholds.GiantColumnAggregate
import RandomThresholds.LinkSpectralLimit

set_option autoImplicit false
noncomputable section
open Finset MeasureTheory ProbabilityTheory SimpleGraph Filter Topology
open scoped BigOperators Classical
namespace RandomThresholds
open RootRelabel RootAggregate RootActiveUniform ActualWitnessPaths WitnessCounting WitnessTransport CanonicalWitnessTypes

def firstTwoParam (c d : ℝ) (n : ℕ) : unitInterval :=
  unionParam (scaledParam 3 c n) (scaledParam 3 d n)

def finalResidualParam (c d C : ℝ) (n : ℕ) : unitInterval :=
  if h : (firstTwoParam c d n:ℝ) ≤ (scaledParam 3 C n:ℝ) ∧ (firstTwoParam c d n:ℝ) < 1 then
    residualParam (firstTwoParam c d n) (scaledParam 3 C n) h.1 h.2 else 0

theorem firstTwoParam_le_eventually {c d C : ℝ} (hc : 0<c) (hd : 0<d)
    (hC : C≤1) (hcd : c+d<C) : ∀ᶠ n : ℕ in atTop,
    (firstTwoParam c d n:ℝ) ≤ (scaledParam 3 C n:ℝ) ∧
    (C-c-d)*(n:ℝ)^(-(1/3:ℝ)) ≤ (scaledParam 3 C n:ℝ)-(firstTwoParam c d n:ℝ) := by
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  unfold firstTwoParam
  rw [unionParam_val]
  rw [scaledParam_coe hn hc.le (by linarith),scaledParam_coe hn hd.le (by linarith),scaledParam_coe hn (by linarith) hC]
  have hn' : 0≤(n:ℝ)^(-(1/3:ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  norm_num
  have h := mul_nonneg (mul_nonneg hc.le hn') (mul_nonneg hd.le hn')
  have h2 := mul_nonneg (show 0≤C-c-d by linarith) hn'
  constructor <;> nlinarith

theorem firstTwoParam_lt_one_eventually {c d C : ℝ} (hc : 0<c) (hd : 0<d)
    (hC : C≤1) (hcd : c+d<C) :
    ∀ᶠ n : ℕ in atTop, (firstTwoParam c d n:ℝ)<1 := by
  have h := powUpper_tends_zero (powExact_scaledParam (by norm_num : 0<3) (show 0<C by linarith) hC).1 (by norm_num)
  filter_upwards [firstTwoParam_le_eventually hc hd hC hcd, h.eventually_lt_const (by norm_num : (0:ℝ)<1)] with n hn ht
  exact hn.1.trans_lt ht

theorem finalResidualParam_union_eventually {c d C : ℝ} (hc : 0<c) (hd : 0<d)
    (hC : C≤1) (hcd : c+d<C) :
    ∀ᶠ n : ℕ in atTop, unionParam (firstTwoParam c d n) (finalResidualParam c d C n) = scaledParam 3 C n := by
  filter_upwards [firstTwoParam_le_eventually hc hd hC hcd,firstTwoParam_lt_one_eventually hc hd hC hcd] with n hn hlt
  have h : (firstTwoParam c d n:ℝ) ≤ (scaledParam 3 C n:ℝ) ∧ (firstTwoParam c d n:ℝ)<1 := ⟨hn.1,hlt⟩
  simp [finalResidualParam,h,union_residualParam]

theorem finalResidualParam_growth {c d C : ℝ} (hc : 0<c) (hd : 0<d)
    (hC : C≤1) (hcd : c+d<C) :
    PowLower (fun n => (finalResidualParam c d C n:ℝ)) (-(1/3:ℝ)) := by
  refine ⟨C-c-d,by linarith,?_⟩
  filter_upwards [firstTwoParam_le_eventually hc hd hC hcd,firstTwoParam_lt_one_eventually hc hd hC hcd] with n hn hlt
  have h : (firstTwoParam c d n:ℝ) ≤ (scaledParam 3 C n:ℝ) ∧ (firstTwoParam c d n:ℝ)<1 := ⟨hn.1,hlt⟩
  simp only [finalResidualParam,h]
  change (C-c-d)*(n:ℝ)^(-(1/3:ℝ)) ≤
      ((scaledParam 3 C n:ℝ)-(firstTwoParam c d n:ℝ))/(1-(firstTwoParam c d n:ℝ))
  have h0 : 0≤(C-c-d)*(n:ℝ)^(-(1/3:ℝ)) := mul_nonneg (by linarith) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  apply (le_div_iff₀ (by linarith)).mpr
  nlinarith [mul_nonneg h0 (firstTwoParam c d n).2.1,hn.2]

/-- Complete actual flag upper probability argument at C≤1 once a finite
genuine supercritical irreducible-disk catalogue at c<C is supplied.
All random graph laws, conditioning, moments, root aggregation,
sprinkling, cover spectra, small quotient exclusion and topological
simple connectivity transfer are kernel-verified. -/
theorem flag_upper_from_catalogue_le_one {K : Type*} [Fintype K] (typ : K → DiskType)
    (T : ∀ h, BalancedTemplate (typ h)) (hcan : CanonicalTypes typ T)
    (hSound : ∀ h, DiskTemplateSound (Tp typ T h))
    {c C : ℝ} (hc : 0<c) (hcc : c<C) (hC1 : C≤1)
    (hSuper : 1<lambda typ (c^3)) :
    Tendsto (fun n => (flagGraphLaw n (scaledParam 3 C n)).real
      {G | SimplyConnectedSpace G.cliqueComplex.Realization}) atTop (𝓝 1) := by
  let d := (C-c)/3
  have hd : 0<d := by dsimp [d]; linarith
  have hcd : c+d<C := by dsimp [d]; linarith
  have hC : 0<C := hc.trans hcc
  have hdom := (firstTwoParam_le_eventually hc hd hC1 hcd).mono (fun _ h => h.1)
  have hfamily := giantFamily_whp_from_catalogue typ T hcan hSound hc (by linarith) hd (by linarith)
    hC hC1 hSuper hdom
  exact giant_family_probability_transfer hC hC1 (firstTwoParam c d) (finalResidualParam c d C)
    (finalResidualParam_union_eventually hc hd hC1 hcd) (finalResidualParam_growth hc hd hC1 hcd)
    hfamily (LinkSpectralLimit.graphLinkRayleigh_whp hC hC1)

/-- The sole remaining geometric premise for the sharp flag upper bound:
finite canonical balanced irreducible disks of total activity greater
than one, with actual geometric soundness. -/
def FlagSupercriticalCatalogue : Prop :=
  ∀ c : ℝ, flagCritical<c → c≤1 →
    ∃ (K : Type) (fK : Fintype K) (typ : K → DiskType)
      (T : ∀ h, BalancedTemplate (typ h)),
      @CanonicalTypes K typ T ∧ (∀ h, DiskTemplateSound (Tp typ T h)) ∧
      @lambda K typ fK (c^3)>1

theorem flag_upper_le_one_of_catalogues (hcat : FlagSupercriticalCatalogue) :
    ∀ C : ℝ, flagCritical<C → C≤1 →
      Tendsto (fun n => (flagGraphLaw n (scaledParam 3 C n)).real
        {G | SimplyConnectedSpace G.cliqueComplex.Realization}) atTop (𝓝 1) := by
  intro C hC hC1
  let c := (flagCritical+C)/2
  have hcc : flagCritical<c := by dsimp [c]; linarith
  have hcC : c<C := by dsimp [c]; linarith
  obtain ⟨K,fK,typ,T,hcan,hSound,hSuper⟩ := hcat c hcc (by linarith)
  let := fK
  exact flag_upper_from_catalogue_le_one typ T hcan hSound
    (lt_trans flagCritical_pos hcc) hcC hC1 hSuper


open AbstractSimplicialComplex
open AbstractSimplicialComplex.EdgePathClass

/-- A common-neighbor guarantee permits every newly added edge to be
replaced by an old two-edge path within a genuine triangle in the
larger clique complex. -/
def CommonNeighborProperty {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∀ u v, u≠v → ∃ z, G.Adj u z ∧ G.Adj z v

theorem commonNeighbor_mono {n : ℕ} {G H : SimpleGraph (Fin n)} (h : G≤H) :
    CommonNeighborProperty G → CommonNeighborProperty H := by
  intro hg u v huv
  obtain ⟨z,huz,hzv⟩ := hg u v huv
  exact ⟨z,h huz,h hzv⟩

theorem edgePathMono_ofEdge {V : Type*} {K L : AbstractSimplicialComplex V}
    (h : K≤L) {u v : V} (he : K.IsEdge u v) :
    edgePathClassMono h (ofEdge he) = ofEdge (edge_mono h he) := rfl

theorem edgePathClassMono_surjective_commonNeighbor {n : ℕ} {G H : SimpleGraph (Fin n)}
    (h : G≤H) (hg : CommonNeighborProperty G) (u v : Fin n) :
    Function.Surjective (edgePathClassMono (SimpleGraph.cliqueComplex_mono h) (u:=u) (v:=v)) := by
  let hK := SimpleGraph.cliqueComplex_mono h
  intro p
  obtain ⟨p,rfl⟩ := Quotient.exists_rep p
  induction p with
  | nil => exact ⟨EdgePathClass.id _,rfl⟩
  | @cons a b x he p ih =>
    obtain ⟨q,hq⟩ := ih
    have hEdge : ∃ q' : G.cliqueComplex.EdgePathClass a b, edgePathClassMono hK q' = ofEdge he := by
      rcases (clique_isEdge_iff H).mp he with hEq | hAdj
      · subst b
        exact ⟨ofEdge (G.cliqueComplex.isEdge_self _),rfl⟩
      · by_cases hG : G.Adj a b
        · exact ⟨ofEdge ((clique_isEdge_iff G).mpr (.inr hG)),rfl⟩
        · obtain ⟨z,haz,hzb⟩ := hg a b hAdj.ne
          let e1 := (clique_isEdge_iff G).mpr (.inr haz)
          let e2 := (clique_isEdge_iff G).mpr (.inr hzb)
          refine ⟨(ofEdge e1).comp (ofEdge e2),?_⟩
          rw [edgePathClassMono_comp,edgePathMono_ofEdge,edgePathMono_ofEdge]
          exact ofEdge_comp_ofEdge _ _ _ (clique_isTriangle_of_adj H (h haz) (h hzb) hAdj)
    obtain ⟨q',hq'⟩ := hEdge
    refine ⟨q'.comp q,?_⟩
    rw [edgePathClassMono_comp,hq',hq]
    rfl

/-- The augmented simple-connectivity condition is monotone, unlike
simple connectivity by itself under arbitrary graph edge additions. -/
theorem simplyConnected_commonNeighbor_mono {n : ℕ} (hn : 0<n)
    {G H : SimpleGraph (Fin n)} (h : G≤H)
    (hg : SimplyConnectedSpace G.cliqueComplex.Realization ∧ CommonNeighborProperty G) :
    SimplyConnectedSpace H.cliqueComplex.Realization ∧ CommonNeighborProperty H := by
  let r : Fin n := ⟨0,hn⟩
  have hH := commonNeighbor_mono h hg.2
  have hconn : H.Connected := by
    let : Nonempty (Fin n) := ⟨r⟩
    constructor
    intro u v
    by_cases he : u=v
    · subst v; exact ⟨.nil⟩
    · obtain ⟨z,h1,h2⟩ := hH u v he
      exact h1.reachable.trans h2.reachable
  let := hg.1
  have hsub : Subsingleton (G.cliqueComplex.EdgePathGroup r) :=
    ⟨fun u v => (G.cliqueComplex.edgePathGroupMulEquivFundamentalGroup r).injective (Subsingleton.elim _ _)⟩
  have hsurj := edgePathClassMono_surjective_commonNeighbor h hg.2 r r
  have hsubH : Subsingleton (H.cliqueComplex.EdgePathGroup r) := by
    constructor
    intro u v
    obtain ⟨a,ha⟩ := hsurj u
    obtain ⟨b,hb⟩ := hsurj v
    rw [← ha,← hb,hsub.elim a b]
  exact ⟨clique_simplyConnected_of_edgePath_subsingleton H r hconn hsubH,hH⟩

theorem commonNeighbor_whp {c : ℝ} (hc : 0<c) (hc1 : c≤1) :
    Tendsto (fun n => (flagGraphLaw n (scaledParam 3 c n)).real {G | ¬CommonNeighborProperty G}) atTop (𝓝 0) := by
  have h := graphLowerGood_whp hc hc1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [spectral_repair_conditions_eventually] with n hs
  have hk : 0<graphMinCodegree n := Nat.pos_of_ne_zero (fun hz => by simp [hz] at hs)
  apply measureReal_mono _ (measure_ne_top _ _)
  intro G hG hg
  apply hG
  intro u v huv
  obtain ⟨z,hz⟩ := card_pos.mp (hk.trans_le (hg.2 u v huv))
  obtain ⟨h1,h2⟩ := (mem_commonNeighborLabels G u v z).mp hz
  exact ⟨z,h1,h2.symm⟩

theorem scaledParam_eventually_coe_arbitrary {C : ℝ} (hC : 0<C) :
    ∀ᶠ n : ℕ in atTop, (scaledParam 3 C n:ℝ) = C*(n:ℝ)^(-(1/3:ℝ)) := by
  have h := powUpper_eventually_le (powUpper_constMul (powExact_rpow (-(1/3:ℝ))).1 hC)
    (powExact_const (c := 1) zero_lt_one).2 (by norm_num)
  filter_upwards [h,eventually_ge_atTop (1:ℕ)] with n hn hn'
  unfold scaledParam
  rw [Set.projIcc_of_mem]
  · norm_num
  · exact ⟨by positivity,by simpa using hn⟩

/-- Extension from a verified upper bound at any smaller positive
coefficient at most one to every larger coefficient, even after
truncation of the binomial parameter. -/
theorem flag_upper_monotone_commonNeighbor {c C : ℝ} (hc : 0<c) (hc1 : c≤1) (hcc : c≤C)
    (hSC : Tendsto (fun n => (flagGraphLaw n (scaledParam 3 c n)).real
      {G | SimplyConnectedSpace G.cliqueComplex.Realization}) atTop (𝓝 1)) :
    Tendsto (fun n => (flagGraphLaw n (scaledParam 3 C n)).real
      {G | SimplyConnectedSpace G.cliqueComplex.Realization}) atTop (𝓝 1) := by
  have hSCbad : Tendsto (fun n => (flagGraphLaw n (scaledParam 3 c n)).real
      {G | ¬ SimplyConnectedSpace G.cliqueComplex.Realization}) atTop (𝓝 0) := by
    have H := (tendsto_const_nhds (x := (1:ℝ))).sub hSC
    simp only [sub_self] at H
    apply H.congr
    intro n
    exact (probReal_compl_eq_one_sub (Set.toFinite ({G : SimpleGraph (Fin n) |
      SimplyConnectedSpace G.cliqueComplex.Realization})).measurableSet).symm
  have hB := negligible_union (fun n => flagGraphLaw n (scaledParam 3 c n))
    (fun n => {G | ¬ SimplyConnectedSpace G.cliqueComplex.Realization})
    (fun n => {G | ¬CommonNeighborProperty G}) hSCbad (commonNeighbor_whp hc hc1)
  have haug := tendsto_prob_one_of_bad (fun n => flagGraphLaw n (scaledParam 3 c n))
    (fun n => {G | SimplyConnectedSpace G.cliqueComplex.Realization ∧ CommonNeighborProperty G})
    (fun n => {G | ¬ SimplyConnectedSpace G.cliqueComplex.Realization} ∪ {G | ¬CommonNeighborProperty G})
    (fun _ => (Set.toFinite _).measurableSet) hB (Eventually.of_forall (fun n G H => by
      by_contra h
      simp only [Set.mem_union,Set.mem_ofPred_eq,not_or,not_not] at h
      exact H h))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' haug tendsto_const_nhds ?_
    (Eventually.of_forall fun _ => measureReal_le_one)
  filter_upwards [scaledParam_eventually_coe_arbitrary (hc.trans_le hcc),eventually_ge_atTop (1:ℕ)] with n hC hn
  have hparam : (scaledParam 3 c n:ℝ) ≤ (scaledParam 3 C n:ℝ) := by
    rw [scaledParam_coe hn hc.le hc1,hC]
    simpa using mul_le_mul_of_nonneg_right hcc (Real.rpow_nonneg (Nat.cast_nonneg _) (-(1/3:ℝ)))
  exact (graphLaw_increasing_event _ _ hparam {G | SimplyConnectedSpace G.cliqueComplex.Realization ∧ CommonNeighborProperty G}
    (fun G H hG hGH => simplyConnected_commonNeighbor_mono (by omega) hGH hG)).trans
      (measureReal_mono (fun _ hG => hG.1) (measure_ne_top _ _))

/-- Full exact upper threshold, at every coefficient above the
critical (4/27)^(1/3), relative only to the actual finite geometric
catalogue supply. -/
theorem flag_upper_of_catalogues (hcat : FlagSupercriticalCatalogue) : FlagUpperThreshold := by
  intro C hC
  by_cases hC1 : C≤1
  · exact flag_upper_le_one_of_catalogues hcat C hC hC1
  · have h1 : flagCritical<1 := by
      by_contra h
      have h' : 1≤flagCritical := le_of_not_gt h
      have H := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1) h' 3
      rw [flagCritical_cube] at H
      norm_num at H
    exact flag_upper_monotone_commonNeighbor (c := 1) (by norm_num) (by norm_num)
      (by linarith) (flag_upper_le_one_of_catalogues hcat 1 h1 (by norm_num))

end RandomThresholds

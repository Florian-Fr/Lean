import RandomThresholds.GiantSection

set_option autoImplicit false
noncomputable section
open Finset MeasureTheory ProbabilityTheory SimpleGraph Filter Topology
open scoped BigOperators Classical
namespace RandomThresholds

def GiantFamilyEligible {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ (B : Finset (Fin n)) (S : Fin n → Finset (Fin n)),
    (∃ r : Fin n, GiantPathFamily G r B S) ∧
      giantEligibleTarget n ≤ (eligibleEdges B S).card

def GiantFamilyIncidence {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ (r : Fin n) (A B : Finset (Fin n)) (S : Fin n → Finset (Fin n)),
    GiantPathFamily G r B S ∧ A.card ≤ rectDf n ∧
      (∀ x ∈ B, S x ⊆ A) ∧
      (∀ x ∈ B, ∀ y ∈ B, x ≠ y → (S x ∩ S y).card ≤ giantTripleCap n) ∧
      (giantIncidenceTarget n:ℝ) ≤ ∑ x ∈ B, ((S x).card:ℝ)

theorem giantFamilyIncidence_to_eligible_eventually :
    ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n), GiantFamilyIncidence G → GiantFamilyEligible G := by
  filter_upwards [giant_eligible_eventually] with n h G hg
  obtain ⟨r,A,B,S,hp,hA,hS,hC,hT⟩ := hg
  exact ⟨B,S,⟨r,hp⟩,h A B S hA hS hC hT⟩

def chooseGiantFamily {n : ℕ} (G : SimpleGraph (Fin n)) :
    Finset (Fin n) × (Fin n → Finset (Fin n)) :=
  if h : GiantFamilyEligible G then
    (Classical.choose h,Classical.choose (Classical.choose_spec h)) else (∅,fun _ => ∅)

theorem chooseGiantFamily_spec {n : ℕ} (G : SimpleGraph (Fin n)) (h : GiantFamilyEligible G) :
    (∃ r : Fin n, GiantPathFamily G r (chooseGiantFamily G).1 (chooseGiantFamily G).2) ∧
      giantEligibleTarget n ≤ (eligibleEdges (chooseGiantFamily G).1 (chooseGiantFamily G).2).card := by
  simp only [chooseGiantFamily,h,dite_true]
  exact Classical.choose_spec (Classical.choose_spec h)

/-- Transfer of actual homotopy path-class mass to simple connectivity,
with an independent reserve layer, under genuine link Rayleigh
concentration and the two exact graph-law parameters. -/
theorem giant_family_probability_transfer {c : ℝ} (hc : 0<c) (hc1 : c≤1)
    (p0 p1 : ℕ → unitInterval)
    (hparam : ∀ᶠ n : ℕ in atTop, unionParam (p0 n) (p1 n) = scaledParam 3 c n)
    (hreserve : PowLower (fun n => (p1 n:ℝ)) (-(1/3:ℝ)))
    (hfamily : Tendsto (fun n => (flagGraphLaw n (p0 n)).real
      {G | ¬ GiantFamilyEligible G}) atTop (𝓝 0))
    (hlink : Tendsto (fun n => (flagGraphLaw n (scaledParam 3 c n)).real
      {G | ¬ GraphLinkRayleigh G (giantRayleigh n)}) atTop (𝓝 0)) :
    Tendsto (fun n => (flagGraphLaw n (scaledParam 3 c n)).real
      {G | SimplyConnectedSpace G.cliqueComplex.Realization}) atTop (𝓝 1) := by
  let Ω (n : ℕ) := SimpleGraph (Fin n) × SimpleGraph (Fin n)
  let μ (n : ℕ) := (flagGraphLaw n (p0 n)).prod (flagGraphLaw n (p1 n))
  let f (n : ℕ) : Ω n → SimpleGraph (Fin n) := fun z => z.1 ⊔ z.2
  let A (n : ℕ) : Set (SimpleGraph (Fin n)) := {G | ¬ GiantFamilyEligible G}
  let BadR (n : ℕ) : Set (Ω n) := {z |
    (presentTestCount (eligibleEdges (chooseGiantFamily z.1).1 (chooseGiantFamily z.1).2) z.2:ℝ) ≤
      (p1 n:ℝ)*giantEligibleTarget n/4}
  let BadF (n : ℕ) : Set (SimpleGraph (Fin n)) :=
    {G | ¬ smallQuotientGraphGood c n G} ∪ {G | ¬ GraphLinkRayleigh G (giantRayleigh n)}
  have hBadF := negligible_union (fun n => flagGraphLaw n (scaledParam 3 c n))
    (fun n => {G | ¬ smallQuotientGraphGood c n G}) (fun n => {G | ¬ GraphLinkRayleigh G (giantRayleigh n)})
    (smallQuotientGraphGood_whp hc hc1) hlink
  have hmap : ∀ᶠ n : ℕ in atTop, (μ n).map (f n) = flagGraphLaw n (scaledParam 3 c n) :=
    hparam.mono fun n hn => (independent_graph_union_law n (p0 n) (p1 n)).trans (congrArg (flagGraphLaw n) hn)
  have hF : Tendsto (fun n => (μ n).real ((f n) ⁻¹' BadF n)) atTop (𝓝 0) := by
    apply hBadF.congr'
    filter_upwards [hmap] with n hn
    rw [← hn,measureReal_def,Measure.map_apply (measurable_of_finite _) (Set.toFinite _).measurableSet,← measureReal_def]
  have hA : Tendsto (fun n => (μ n).real (A n ×ˢ (Set.univ : Set (SimpleGraph (Fin n))))) atTop (𝓝 0) := by
    apply hfamily.congr
    intro n
    simp [μ,measureReal_def,A]
  have hRBound (n : ℕ) : (μ n).real (BadR n) ≤
    (flagGraphLaw n (p0 n)).real (A n) + Real.exp (-(p1 n:ℝ)*giantEligibleTarget n/4) :=
    third_round_consistent_count_failure (flagGraphLaw n (p0 n)) (p1 n)
      (fun G => (chooseGiantFamily G).1) (fun G => (chooseGiantFamily G).2) (A n) (giantEligibleTarget n)
      (fun G hG => (chooseGiantFamily_spec G (not_not.mp hG)).2)
  have hgrowth := powLower_mul hreserve (floorPower_growth (by norm_num : (0:ℝ)<2-1/200)).2
  have hExp : Tendsto (fun n => Real.exp (-(p1 n:ℝ)*giantEligibleTarget n/4)) atTop (𝓝 0) := by
    have h := powUpper_exp_neg_tends_zero (powExact_const (c := 1) zero_lt_one).1
      (powLower_constMul hgrowth (c := 1/4) (by norm_num)) (by norm_num)
    convert h using 1
    funext n
    unfold giantEligibleTarget
    simp only [one_mul]
    congr 1
    ring
  have hR : Tendsto (fun n => (μ n).real (BadR n)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa [A] using hfamily.add hExp) (fun _ => measureReal_nonneg) hRBound
  have hB := negligible_union μ (fun n => A n ×ˢ (Set.univ : Set (SimpleGraph (Fin n))))
    BadR hA hR
  have hU := negligible_union μ (fun n => (A n ×ˢ (Set.univ : Set (SimpleGraph (Fin n)))) ∪ BadR n)
    (fun n => (f n) ⁻¹' BadF n) hB hF
  have hreserveNum := powUpper_eventually_le
    (powUpper_constMul (floorPower_growth (by norm_num : (0:ℝ)<5/3-1/100)).1 (c := 4) (by norm_num))
    hgrowth (by norm_num)
  have hGood := tendsto_prob_one_of_bad μ
    (fun n => (f n) ⁻¹' {G | SimplyConnectedSpace G.cliqueComplex.Realization})
    (fun n => ((A n ×ˢ (Set.univ : Set (SimpleGraph (Fin n)))) ∪ BadR n) ∪ (f n) ⁻¹' BadF n)
    (fun _ => (Set.toFinite _).measurableSet) hU (by
      filter_upwards [giant_pathFamily_final_eventually hc hc1,hreserveNum] with n hFinal hres z hz
      by_contra H
      simp only [Set.mem_union,not_or,Set.mem_prod,Set.mem_univ,and_true,Set.mem_preimage,
        A,BadR,BadF,Set.mem_ofPred_eq,not_not] at H
      obtain ⟨r,hr⟩ := (chooseGiantFamily_spec z.1 H.1.1).1
      have hcnt : giantReserveTarget n ≤ presentTestCount
          (eligibleEdges (chooseGiantFamily z.1).1 (chooseGiantFamily z.1).2) z.2 := by
        have HH : ¬ (presentTestCount (eligibleEdges (chooseGiantFamily z.1).1 (chooseGiantFamily z.1).2) z.2:ℝ) ≤
          (p1 n:ℝ)*giantEligibleTarget n/4 := H.1.2
        have hh := lt_of_not_ge HH
        change 4*(giantReserveTarget n:ℝ) ≤ (p1 n:ℝ)*giantEligibleTarget n at hres
        exact_mod_cast (show (giantReserveTarget n:ℝ) ≤ (presentTestCount (eligibleEdges (chooseGiantFamily z.1).1 (chooseGiantFamily z.1).2) z.2:ℝ) from by linarith)
      exact hz (hFinal z.1 z.2 (f n z) le_sup_left le_sup_right H.2.1 H.2.2
        r _ _ hr hcnt))
  apply hGood.congr'
  filter_upwards [hmap] with n hn
  rw [← hn,measureReal_def,measureReal_def,Measure.map_apply (measurable_of_finite _) (Set.toFinite _).measurableSet]

end RandomThresholds

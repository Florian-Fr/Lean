module

public import TopComb.Probability.RandomGraph.DeferredAddressedSurvival
public import TopComb.Probability.RandomGraph.NewmanOracleAsymptotics
public import TopComb.Probability.RandomGraph.ActualCrosspolytopeRank

@[expose] public section

/-! # First-phase probabilistic assembly from the actual bounded-root bush event

Every other graph event and the topological conclusion are established in
the imported modules. Until the concrete online-label witness theorem is
assembled, the remaining uniform root bush tail is kept explicit.
-/

noncomputable section

open MeasureTheory ProbabilityTheory SimpleGraph Finset Set Filter Topology unitInterval
open scoped Classical NNReal

namespace TopComb.RandomGraph

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The actual bad event at a fixed root, restricted to the coface and
exception budgets. No hypothetical independent graph is used. -/
def RootBushBad (d D J L R : ℕ) (root : Finset V) (G : SimpleGraph V) : Prop :=
  CofaceCap G d D ∧ (runCliqueOracle d root L).hits G ≤ J ∧
    ∃ h : root ∈ allCliqueFaces G ∧ root.card=d+1,
      ¬ NoDeepOrdinaryBush G d L R (⟨root,h⟩ : DFace d (allCliqueFaces G))

/-- Union over all actual root cliques. -/
theorem real_any_rootBushBad_le (p : I) (d D J L R : ℕ) (K : ℝ)
    (hK : 0≤K) (hroot : ∀ root : Finset V, root.card=d+1 →
      (G(V,p)).real {G | RootBushBad d D J L R root G} ≤ K) :
    (G(V,p)).real {G | ∃ root : Finset V, RootBushBad d D J L R root G} ≤
      (Fintype.card V : ℝ)^(d+1)*K := by
  let roots := (Finset.univ : Finset V).powersetCard (d+1)
  let ev := fun root : Finset V => {G | RootBushBad d D J L R root G}
  have hs : {G : SimpleGraph V | ∃ root : Finset V, RootBushBad d D J L R root G} ⊆
      ⋃ root ∈ roots, ev root := by
    rintro G ⟨root,h⟩
    obtain ⟨hh,_⟩ := h.2.2
    exact mem_iUnion.2 ⟨root,mem_iUnion.2 ⟨mem_powersetCard.2 ⟨subset_univ _,hh.2⟩,h⟩⟩
  apply (measureReal_mono (μ := G(V,p)) hs (measure_ne_top _ _)).trans
  apply (measureReal_biUnion_finset_le roots ev).trans
  calc
    _ ≤ ∑ _root ∈ roots, K := sum_le_sum (fun root h => hroot root (mem_powersetCard.1 h).2)
    _ = ((Fintype.card V).choose (d+1) : ℝ)*K := by simp [roots,card_powersetCard]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_pow _ _) hK

/-- The explicit budget choices satisfy the mark-level interval condition. -/
theorem oracleRoundCap_mark_capacity (S d N n : ℕ) :
    S*(2*oracleWitnessDepth d N n+1) <
      oracleRoundCap S d N n-oracleWitnessDepth d N n+1 := by
  unfold oracleRoundCap
  let r := oracleWitnessDepth d N n
  change S*(2*r+1) < (2*S+3)*(r+1)-r+1
  have he : (2*S+3)*(r+1) = S*(2*r+1)+r+(S+2*r+3) := by ring
  omega

/-- Final first-phase collapse assuming only the actual fixed-root bush
probability estimate. This is a precise remaining proof obligation, not a
claimed unconditional WHP theorem. -/
theorem whp_almostHighCollapsible_of_rootBushBound {a : ℝ} {b : ℝ≥0} {d J N : ℕ}
    (ha : 0≤a) (hab : a < (b:ℝ)) (hd : 2≤d) (hJ : d*(d+1)<J+1)
    (hN : SuperPolySmall (fun n => peelingProb d (b:ℝ) (oracleWitnessDepth d N n)))
    (hroot : ∀ᶠ n : ℕ in atTop, ∀ root : Finset (Fin n), root.card=d+1 →
      let S := 1+J*(d+J).choose d
      (G(Fin n,criticalEdgeProb a d n)).real
        {G | RootBushBad d (oracleDegreeCap d n) J (oracleRoundCap S d N n)
          (oracleWitnessDepth d N n) root G} ≤
        (((d+1)*S : ℕ):ℝ) * (oracleAddressCap d S N 2 n : ℝ) *
          peelingProb d (b:ℝ) (oracleWitnessDepth d N n)) :
    WHP (criticalEdgeProb a d) (fun _n G => AlmostHighCollapsible d (allCliqueFaces G)) := by
  let S := 1+J*(d+J).choose d
  let D := oracleDegreeCap d
  let L := oracleRoundCap S d N
  let R := oracleWitnessDepth d N
  let B := fun n => oracleGrowth d (D n) J (L n)
  have hbad : WHP (criticalEdgeProb a d) (fun n G =>
      ¬ ∃ root : Finset (Fin n), RootBushBad d (D n) J (L n) (R n) root G) := by
    rw [whp_iff_tendsto_zero]
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_oracle_address_budget hd (show 0≤(b:ℝ) by positivity) hN S 2)
      (Eventually.of_forall fun _ => measureReal_nonneg)
    filter_upwards [hroot] with n hn
    let K := (((d+1)*S : ℕ):ℝ) * (oracleAddressCap d S N 2 n : ℝ) *
      peelingProb d (b:ℝ) (R n)
    have hk : 0≤K := by exact mul_nonneg (by positivity) (peelingProb_nonneg (by positivity) _)
    have hb := real_any_rootBushBad_le (V := Fin n) (criticalEdgeProb a d n) d (D n) J
      (L n) (R n) K hk (fun root hr => hn root hr)
    simpa [K,S,D,L,R,not_not,mul_assoc] using hb
  have hcap := whp_oracle_caps ha hab hd hJ S N
  have hdense := whp_newmanDegreeDensity_critical ha (by omega : 0<d) (subpower_growthCap hd S N J)
  apply ((hcap.and hbad).and hdense).mono
  intro n G h
  obtain ⟨⟨⟨hcapG,hhits⟩,hno⟩,hdenseG⟩ := h
  apply graph_almostHighCollapsible_of_exploration G hd
    (show R n≤L n by unfold R L oracleRoundCap; nlinarith)
    (show oracleGrowth d (D n) J (L n)≤B n by rfl)
    (oracleRoundCap_mark_capacity S d N n) hcapG
    (fun root => hhits root.val root.property.2 root.property.1) ?_ hdenseG
  intro root
  by_contra hn
  exact hno ⟨root.val,hcapG,hhits root.val root.property.2 root.property.1,root.property,hn⟩

end TopComb.RandomGraph

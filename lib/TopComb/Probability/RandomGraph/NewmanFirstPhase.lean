module

public import TopComb.Probability.RandomGraph.DeferredActualRootBush
public import TopComb.Probability.RandomGraph.NewmanFirstPhaseCorollaries
public import TopComb.Probability.RandomGraph.DeferredOnlineBushSurvival

@[expose] public section

/-! # Newman's subcritical first phase: final parameter selection -/

noncomputable section

open MeasureTheory ProbabilityTheory SimpleGraph Filter Topology unitInterval
open scoped Classical NNReal

namespace TopComb.RandomGraph

/-- The strict interval below Newman's threshold permits a fixed
dominating Poisson rate and explicit logarithmic exploration parameters. -/
theorem whp_newman_first_phase_of_onlineWitness
    (hWitness : ∀ n, ActualOnlineBushWitness (Fin n))
    {d : ℕ} {a : ℝ} (hd : 2≤d) (ha : 0<a) (hsub : a<peelingThreshold d) :
    WHP (criticalEdgeProb a d) (fun _ G => AlmostHighCollapsible d (allCliqueFaces G)) := by
  obtain ⟨b',hab',hbsub⟩ := exists_between hsub
  let b : ℝ≥0 := ⟨b',le_of_lt (ha.trans hab')⟩
  have hb : 0≤(b:ℝ) := by exact b.2
  have hab : a<(b:ℝ) := hab'
  have hs := peelingSubcritical_of_lt_threshold hbsub
  obtain ⟨N₀,hN₀⟩ := exists_superPolySmall_oracleWitnessDepth hd hb hs
  let N := N₀+1
  have hN : SuperPolySmall (fun n => peelingProb d (b:ℝ) (oracleWitnessDepth d N n)) :=
    hN₀.mono (Eventually.of_forall fun n =>
      peelingProb_antitone hd hb hs (by simp [oracleWitnessDepth,N]))
  let J := d*(d+1)+1
  have hJ : d*(d+1)<J+1 := by dsimp [J]; omega
  apply whp_almostHighCollapsible_of_rootBushBound ha.le hab hd hJ hN
  filter_upwards [eventually_critical_rate_domination ha.le hab (by omega : 0<d)] with n hn
  intro root hroot
  obtain ⟨hq,hrate,hnrate⟩ := hn
  let S := 1+J*(d+J).choose d
  let D := oracleDegreeCap d n
  let L := oracleRoundCap S d N n
  let R := oracleWitnessDepth d N n
  have hR : 0<R := by dsimp [R,oracleWitnessDepth,N]; omega
  have h := real_rootBushBad_le_of_witness (V:=Fin n) (hWitness n)
    (criticalEdgeProb a d n) (criticalBundleProb a d n) (oracleTrialRate b n) b
    d D J L R (by omega : 0<d) hR hq hrate (by simpa using hnrate) root
  have hpow : (D*d+1:ℝ)^(L+1) ≤ (d*D+1:ℝ)^(L+R+2) := by
    rw [mul_comm (D:ℝ) (d:ℝ)]
    apply pow_le_pow_right₀ (le_add_of_nonneg_left (by positivity : (0:ℝ)≤(d:ℝ)*D))
    omega
  change (G(Fin n,criticalEdgeProb a d n)).real {G | RootBushBad d D J L R root G} ≤
    (((d+1)*S:ℕ):ℝ) * (oracleAddressCap d S N 2 n : ℝ)*peelingProb d (b:ℝ) R
  apply h.trans
  simp only [oracleSeedCap,S,oracleAddressCap,D,L,R,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_pow]
  apply mul_le_mul_of_nonneg_right _ (peelingProb_nonneg hb _)
  exact mul_le_mul_of_nonneg_left hpow (by positivity)


/-- **First assertion of Newman's Conjecture 7.1.** At the critical scale
p=(a/n)^(1/d), for every d≥2 and 0<a<gamma_d, the actual binomial random
flag complex is almost d-collapsible with high probability.

The stronger statement here retains every low-dimensional face during the
high collapse. The clipped probability at finitely many small n is equal
to the claimed probability eventually. -/
theorem whp_newman_first_phase {d : ℕ} {a : ℝ}
    (hd : 2≤d) (ha : 0<a) (hsub : a<peelingThreshold d) :
    WHP (criticalEdgeProb a d) (fun _ G => AlmostHighCollapsible d (allCliqueFaces G)) :=
  whp_newman_first_phase_of_onlineWitness (fun n => actualOnlineBushWitness (Fin n)) hd ha hsub

/-- Ordinary simplicial collapse to mutually vertex-disjoint embedded
cross-polytope boundaries, with all original embedded copies surviving. -/
theorem whp_newman_first_phase_disjoint {d : ℕ} {a : ℝ}
    (hd : 2≤d) (ha : 0<a) (hsub : a<peelingThreshold d) :
    WHP (criticalEdgeProb a d) (fun n G =>
      ∃ L : PreAbstractSimplicialComplex (Fin n),
        PreAbstractSimplicialComplex.CollapsesTo G.cliqueComplex.toPreAbstractSimplicialComplex L ∧
        VertexDisjointCrosspolytopeTopFamily d L.faces ∧
        (∀ f : CrossVertex d ↪ Fin n, CrossCopy G f → ∀ c, crosspolytopeFacet f c ∈ L)) :=
  whp_collapse_to_disjoint_crosspolytope_of_almost ha.le hd (whp_newman_first_phase hd ha hsub)

/-- Integral top singular homology is free and has its exact original
cross-polytope boundary count as rank, with high probability. -/
theorem whp_newman_first_phase_integral_rank {d : ℕ} {a : ℝ}
    (hd : 2≤d) (ha : 0<a) (hsub : a<peelingThreshold d) :
    WHP (criticalEdgeProb a d) (fun _ G =>
      Module.Free ℤ (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) d).obj
        (ModuleCat.of ℤ ℤ)).obj (TopCat.of G.cliqueComplex.Realization)) ∧
      flagTopIntegralRank d G = crossCount d G) :=
  whp_singularHomology_rank_of_whp_almostHighCollapsible ha.le hd (whp_newman_first_phase hd ha hsub)

/-- The integral rank in degree d converges to the point masses of the
Poisson distribution with parameter a^(2(d+1))/(2^(d+1)(d+1)!). -/
theorem tendsto_newman_first_phase_integral_rank_poisson {d : ℕ} {a : ℝ}
    (hd : 2≤d) (ha : 0<a) (hsub : a<peelingThreshold d) (k : ℕ) :
    Tendsto (fun n : ℕ => (G(Fin n,criticalEdgeProb a d n)).real {G | flagTopIntegralRank d G=k})
      atTop (𝓝 ((poissonMeasure (⟨crossPoissonMean a d,crossPoissonMean_nonneg ha.le d⟩ : ℝ≥0)).real {k})) :=
  tendsto_flagTopIntegralRank_poisson_of_almost ha.le hd (whp_newman_first_phase hd ha hsub) k

end TopComb.RandomGraph

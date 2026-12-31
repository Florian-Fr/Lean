import RandomThresholds.Probability
import TopComb.Probability.RandomGraph.TorsionRandomModel
import TopComb.Probability.RandomGraph.NewmanFlagFundamentalGroup

/-!
# Statements in the actual random-complex models

These definitions express the two simple-connectivity threshold claims using the fundamental
group of the geometric realization, rather than homology or existence of an embedded disk.
The transfer lemmas below prove the final measure-theoretic step from failure events. Their
explicit hypotheses include the deterministic and certificate-counting steps of the proofs.
-/

set_option autoImplicit false
noncomputable section
open Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace RandomThresholds

/-- Nontrivial fundamental group at some base point of the actual LM complex. -/
def LMNontrivialPi1 (n : ℕ) : Set (Set (Finset (Fin n))) :=
  {Y | ∃ x : (TopComb.LinialMeshulam.lmSimplicial 2 Y).Realization,
    Nontrivial (FundamentalGroup (TopComb.LinialMeshulam.lmSimplicial 2 Y).Realization x)}

/-- Nontrivial fundamental group at some base point of the actual flag complex. -/
def FlagNontrivialPi1 (n : ℕ) : Set (SimpleGraph (Fin n)) :=
  {G | ∃ x : G.cliqueComplex.Realization,
    Nontrivial (FundamentalGroup G.cliqueComplex.Realization x)}

/-- Actual LM lower threshold proposition. -/
def LMLowerThreshold : Prop :=
  ∀ c : ℝ, 0 < c → c < lmCritical →
    Tendsto (fun n : ℕ => (lmLaw n (scaledParam 2 c n)).real (LMNontrivialPi1 n)) atTop (𝓝 1)

/-- Actual flag lower threshold proposition. -/
def FlagLowerThreshold : Prop :=
  ∀ c : ℝ, 0 < c → c < flagCritical →
    Tendsto (fun n : ℕ => (flagGraphLaw n (scaledParam 3 c n)).real (FlagNontrivialPi1 n)) atTop (𝓝 1)

/-- Actual LM simple connectivity upper threshold proposition, using Mathlib's
topological definition. This is distinct from merely having trivial homology. -/
def LMUpperThreshold : Prop :=
  ∀ c : ℝ, lmCritical < c →
    Tendsto (fun n : ℕ => (lmLaw n (scaledParam 2 c n)).real
      {Y | SimplyConnectedSpace (TopComb.LinialMeshulam.lmSimplicial 2 Y).Realization}) atTop (𝓝 1)

/-- Actual flag simple connectivity upper threshold proposition. -/
def FlagUpperThreshold : Prop :=
  ∀ c : ℝ, flagCritical < c →
    Tendsto (fun n : ℕ => (flagGraphLaw n (scaledParam 3 c n)).real
      {G | SimplyConnectedSpace G.cliqueComplex.Realization}) atTop (𝓝 1)

/-- A negligible superset of the failure event implies probability tending to one. -/
theorem tendsto_prob_one_of_bad {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (E Bad : ∀ n, Set (Ω n)) (hE : ∀ n, MeasurableSet (E n))
    (hbad : Tendsto (fun n => (μ n).real (Bad n)) atTop (𝓝 0))
    (hsub : ∀ᶠ n in atTop, (E n)ᶜ ⊆ Bad n) :
    Tendsto (fun n => (μ n).real (E n)) atTop (𝓝 1) := by
  have hzero : Tendsto (fun n => (μ n).real ((E n)ᶜ)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbad
      (Eventually.of_forall fun _ => measureReal_nonneg)
      (hsub.mono fun n hn => measureReal_mono hn (measure_ne_top _ _))
  have h := (tendsto_const_nhds (x := (1 : ℝ))).sub hzero
  simp only [sub_zero] at h
  refine h.congr ?_
  intro n
  rw [probReal_compl_eq_one_sub (hE n)]
  ring

/-- LM lower-threshold reduction to negligible failure certificates. -/
theorem lm_lower_of_bad (c : ℝ) (Bad : ∀ n, Set (Set (Finset (Fin n))))
    (hbad : Tendsto (fun n => (lmLaw n (scaledParam 2 c n)).real (Bad n)) atTop (𝓝 0))
    (hsub : ∀ᶠ n in atTop, (LMNontrivialPi1 n)ᶜ ⊆ Bad n) :
    Tendsto (fun n => (lmLaw n (scaledParam 2 c n)).real (LMNontrivialPi1 n)) atTop (𝓝 1) :=
  tendsto_prob_one_of_bad (fun n => lmLaw n (scaledParam 2 c n))
    LMNontrivialPi1 Bad (fun _ => (Set.toFinite _).measurableSet) hbad hsub

/-- Flag lower-threshold reduction to negligible failure certificates. -/
theorem flag_lower_of_bad (c : ℝ) (Bad : ∀ n, Set (SimpleGraph (Fin n)))
    (hbad : Tendsto (fun n => (flagGraphLaw n (scaledParam 3 c n)).real (Bad n)) atTop (𝓝 0))
    (hsub : ∀ᶠ n in atTop, (FlagNontrivialPi1 n)ᶜ ⊆ Bad n) :
    Tendsto (fun n => (flagGraphLaw n (scaledParam 3 c n)).real (FlagNontrivialPi1 n)) atTop (𝓝 1) :=
  tendsto_prob_one_of_bad (fun n => flagGraphLaw n (scaledParam 3 c n))
    FlagNontrivialPi1 Bad (fun _ => (Set.toFinite _).measurableSet) hbad hsub

/-- A union of two exceptional events still has vanishing probability. -/
theorem negligible_union {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)] (E F : ∀ n, Set (Ω n))
    (hE : Tendsto (fun n => (μ n).real (E n)) atTop (𝓝 0))
    (hF : Tendsto (fun n => (μ n).real (F n)) atTop (𝓝 0)) :
    Tendsto (fun n => (μ n).real (E n ∪ F n)) atTop (𝓝 0) := by
  have hh : Tendsto (fun n => (μ n).real (E n) + (μ n).real (F n)) atTop (𝓝 0) := by
    simpa using hE.add hF
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
    (Eventually.of_forall fun _ => measureReal_nonneg)
    (Eventually.of_forall fun n => measureReal_union_le _ _)

end RandomThresholds

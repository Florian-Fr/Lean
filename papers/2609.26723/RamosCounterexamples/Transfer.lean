module

public import RamosCounterexamples.Block
public import TopComb.MassPartition.GaussCriterion
public import TopComb.MassPartition.Projection
public import TopComb.MassPartition.Density
public import TopComb.PhaseRetrieval.Basic

/-!
# From phase retrieval to Gaussian counterexamples

The covariance matrices are `diag(I,Aᵢ)` and the centers are the first standard
basis vectors and the origin. This is an explicit construction of the measures
in Lemma 3.2, including the case of a zero-dimensional residual space.
-/

@[expose] public section

noncomputable section

namespace RamosCounterexamples

open TopComb.MassPartition TopComb.PhaseRetrieval

open MeasureTheory ProbabilityTheory Matrix

/-- The concrete block construction underlying Lemma 3.2. -/
theorem gaussian_counterexample_of_nonsingular {k r : ℕ}
    (A : Fin (k + 1) → Matrix (Fin r) (Fin r) ℝ)
    (hA : ∀ i, (A i).PosDef) (hNS : TopComb.PhaseRetrieval.Nonsingular A) :
    ∃ c : Fin (k + 1) → E (k + r),
      ∃ S : Fin (k + 1) → Matrix (Fin (k + r)) (Fin (k + r)) ℝ,
        (∀ i, (S i).PosDef) ∧
        ¬ CommonEquipartition (fun i => multivariateGaussian (c i) (S i)) := by
  refine ⟨independentCenters k r, fun i => extendCovariance k (A i),
    fun i => extendCovariance_posDef (hA i), ?_⟩
  rintro ⟨u, a, v, b, h⟩
  have hu := (h (Fin.last k)).normal_left_ne_zero
  have hv := (h (Fin.last k)).normal_right_ne_zero
  have hc i := (isEquipartition_multivariateGaussian_iff
    (extendCovariance_posDef (hA i)) hu hv).mp (h i)
  have hul := (independentCenters_normal (fun i => (hc i).1)).2
  have hvl := (independentCenters_normal (fun i => (hc i).2.1)).2
  have hur := secondBlock_ne_zero hu hul
  have hvr := secondBlock_ne_zero hv hvl
  have hzero : ∀ i, (fun j : Fin r => u (Fin.natAdd k j)) ⬝ᵥ
      A i *ᵥ (fun j => v (Fin.natAdd k j)) = 0 := by
    intro i
    have hi := (hc i).2.2
    rw [extendCovariance_pairing] at hi
    have hz : (fun j : Fin k => u.ofLp (Fin.castAdd r j)) = 0 := funext hul
    simpa only [hz, zero_dotProduct, zero_add] using hi
  exact (hNS _ _ hzero).elim hur hvr

end RamosCounterexamples

namespace RamosCounterexamples

open TopComb.MassPartition TopComb.PhaseRetrieval

open ProbabilityTheory

variable {m r d : ℕ}

/-- **Lemma 3.2.** Phase retrieval by `m` PSD forms in dimension `r` gives
`m` nondegenerate Gaussian measures in dimension `m+r-1` without a
common equipartition. At least one measure is necessary. -/
theorem gaussian_counterexample_of_prpsd (h : PRPSD m r) (hm : 1 ≤ m) :
    ∃ c : Fin m → E (m + r - 1),
      ∃ S : Fin m → Matrix (Fin (m + r - 1)) (Fin (m + r - 1)) ℝ,
        (∀ i, (S i).PosDef) ∧
        ¬ CommonEquipartition (fun i => multivariateGaussian (c i) (S i)) := by
  cases m with
  | zero => omega
  | succ k =>
    obtain ⟨A, hA, hNS⟩ := h.exists_posDef_nonsingular
    rw [show k.succ + r - 1 = k + r by omega]
    exact gaussian_counterexample_of_nonsingular A hA hNS

/-- The Gaussian universal property fails in every dimension below `m+r`. -/
theorem not_gaussEquipartProp_of_prpsd (h : PRPSD m r) (hm : 1 ≤ m)
    (hd : d ≤ m + r - 1) : ¬ GaussEquipartProp m d := by
  intro hg
  obtain ⟨c, S, hS, hn⟩ := gaussian_counterexample_of_prpsd h hm
  exact hn (hg.mono_dimension hd c S hS)

/-- **Equation (4), geometric form.** Every dimension below `m+r` has a
counterexample among absolutely continuous probability measures. -/
theorem not_equipartProp_of_prpsd (h : PRPSD m r) (hm : 1 ≤ m)
    (hd : d ≤ m + r - 1) : ¬ EquipartProp m d :=
  fun he => not_gaussEquipartProp_of_prpsd h hm hd he.gaussian

/-- **Equation (5), geometric form.** An equipartition theorem below `m+r`
excludes phase retrieval by `m` PSD measurements in dimension `r`. -/
theorem not_prpsd_of_equipartProp (hm : 1 ≤ m)
    (h : ∃ d ≤ m + r - 1, EquipartProp m d) : ¬ PRPSD m r := by
  rintro hpr
  obtain ⟨d, hd, he⟩ := h
  exact not_equipartProp_of_prpsd hpr hm hd he

end RamosCounterexamples

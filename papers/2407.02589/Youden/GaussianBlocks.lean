module
public import Youden.Defs
public import Mathlib.Probability.Independence.CharacteristicFunction

@[expose] public section
noncomputable section
namespace Youden
open MeasureTheory ProbabilityTheory Set
open scoped NNReal

/-- The sum of k independent unit Gaussians has variance k. -/
theorem sample_sum_preserving (k : ℕ) :
    MeasurePreserving (fun z : Fin k → ℝ => ∑ i, z i) (gaussSamples k) (gaussianReal 0 k) := by
  have : IsProbabilityMeasure (gaussSamples k) := by unfold gaussSamples; infer_instance
  refine ⟨by fun_prop, Measure.ext_of_charFun ?_⟩
  rw [gaussSamples, charFun_map_sum_pi_eq_prod]
  funext t
  simp [charFun_gaussianReal, ← Complex.exp_nat_mul]
  congr 1
  ring

/-- Compress the last k independent observations to their sum; the first m
observations remain independent of that sum. -/
theorem block_sum_preserving (m k : ℕ) :
    MeasurePreserving (fun z : Fin (m+k) → ℝ =>
      (∑ j : Fin k, z (Fin.natAdd m j), fun i : Fin m => z (Fin.castAdd k i)))
      (gaussSamples (m+k)) ((gaussianReal 0 k).prod (gaussSamples m)) := by
  have : IsProbabilityMeasure (gaussSamples m) := by unfold gaussSamples; infer_instance
  have : IsProbabilityMeasure (gaussSamples k) := by unfold gaussSamples; infer_instance
  let e : Fin m ⊕ Fin k ≃ Fin (m+k) := finSumFinEquiv
  have rel := measurePreserving_piCongrLeft (fun _ : Fin m ⊕ Fin k => gaussianReal 0 1) e.symm
  have split := measurePreserving_sumPiEquivProdPi (fun _ : Fin m ⊕ Fin k => gaussianReal 0 1)
  have blocks := split.comp rel
  have sum := (MeasurePreserving.id (gaussSamples m)).prod (sample_sum_preserving k)
  have swap : MeasurePreserving Prod.swap ((gaussSamples m).prod (gaussianReal 0 k))
      ((gaussianReal 0 k).prod (gaussSamples m)) := Measure.measurePreserving_swap
  have coord (z : Fin (m+k) → ℝ) (a : Fin m ⊕ Fin k) :
      MeasurableEquiv.piCongrLeft (fun _ => ℝ) e.symm z a = z (e a) := by
    simpa only [Equiv.symm_apply_apply] using
      (MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => ℝ) e.symm z (e a))
  convert (swap.comp sum).comp blocks using 1 <;> try rfl
  funext z
  apply Prod.ext
  · change (∑ j : Fin k, z (Fin.natAdd m j)) = ∑ j : Fin k, _
    exact Finset.sum_congr rfl fun j _ => (coord z (.inr j)).symm
  · exact funext fun i => (coord z (.inl i)).symm

theorem block_below_eq (m k : ℕ) :
    gaussSamples (m+k) {z | ∀ i : Fin m, z (Fin.castAdd k i) < (∑ j, z j) / ((m+k:ℕ):ℝ)} =
      ((gaussianReal 0 k).prod (gaussSamples m))
      {p | ∀ i, p.2 i < (p.1 + ∑ j, p.2 j) / ((m+k:ℕ):ℝ)} := by
  let S : Set (ℝ × (Fin m → ℝ)) :=
    {p | ∀ i, p.2 i < (p.1 + ∑ j, p.2 j) / ((m+k:ℕ):ℝ)}
  have hS : MeasurableSet S := by
    unfold S
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_lt (by fun_prop) (by fun_prop)
  rw [← (block_sum_preserving m k).measure_preimage hS.nullMeasurableSet]
  congr 1
  ext z
  change (∀ i, z (Fin.castAdd k i) < _) ↔ ∀ i, z (Fin.castAdd k i) < _
  rw [Fin.sum_univ_add, add_comm (∑ i : Fin m, z (Fin.castAdd k i))]

end Youden

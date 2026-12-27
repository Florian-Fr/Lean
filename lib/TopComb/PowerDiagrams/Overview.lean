module

public import TopComb.PowerDiagrams.ConvexBodyParts
public import TopComb.PowerDiagrams.UniqueWeights

/-!
# Power diagrams and convex partitions with parts of equal measure: overview

Let `μ` be a finite measure with a density on a finite-dimensional Euclidean space `E`. A power
diagram has *sites* `x i` and *weights* `w i`; its cells `TopComb.powerCell x w i` are closed,
convex and cover `E`.

## Power diagrams with prescribed measures of the cells

* `PowerDiagrams.exists_measure_powerCell_eq`: **for different sites and positive numbers `m i` with
  the sum `μ E` there are weights such that the `i`-th cell has the measure `m i`**;
* `PowerDiagrams.measure_symmDiff_powerCell_eq_zero`: the cells are unique up to null sets;
* `PowerDiagrams.tendsto_measure_symmDiff_powerCell_of_tendsto`,
  `PowerDiagrams.tendsto_measure_symmDiff_powerCell_of_etvDist`: the cells depend continuously on
  the sites, the measures of the cells and `μ`;
* `PowerDiagrams.existsUnique_weights`, `PowerDiagrams.exists_continuous_weights`: if the support of
  `μ` is convex, then also the weights are unique up to a common summand, and continuous.

## Partitions with parts of equal measure

* `EqualMeasurePartition μ ι`: the convex partitions of `E` with parts of equal measure, with the
  distance `∑ i, μ (P i ∆ Q i)`;
* `EqualMeasurePartition.ofSites`, `EqualMeasurePartition.toSites`: continuous equivariant maps from
  the configurations of `n` different points to the partitions, and back;
* `EqualMeasurePartition.exists_equivariant_iff`: so both spaces have equivariant maps to the same
  spaces.

## Convex bodies

* `ConvexConvergence.tendsto_convexBody_iff`: **for convex bodies convergence in measure and
  convergence in the Hausdorff distance agree**;
* `EqualMeasurePartition.continuous_interBody`: the parts `K ∩ P i` of a convex body `K` depend
  continuously on the partition;
* `FullBody.continuous_equalPart`: the parts of equal measure of a convex body depend continuously
  on the body and the sites.

## Example

The final example states the result for the Lebesgue measure: every convex body `C` with interior
points is divided by `n` different sites into `n` convex bodies of the same volume, which depend
continuously on `C` and the sites in the Hausdorff distance.

## References

* F. Aurenhammer, F. Hoffmann, B. Aronov, *Minkowski-type theorems and least-squares clustering*,
  Algorithmica 20 (1998), 61–76.
* P. V. M. Blagojević, G. M. Ziegler, *Convex equipartitions via equivariant obstruction theory*,
  Israel J. Math. 200 (2014), 49–77 (arXiv:1202.5504).
* A. Akopyan, S. Avvakumov, R. Karasev, *Convex fair partitions into an arbitrary number of pieces*
  (arXiv:1804.03057).
-/

public section

open MeasureTheory Set

namespace TopComb

example {n d : ℕ} [NeZero n] :
    ∃ part : {C : ConvexBody (EuclideanSpace ℝ (Fin d)) //
        (interior (C : Set (EuclideanSpace ℝ (Fin d)))).Nonempty} ×
          {x : Fin n → EuclideanSpace ℝ (Fin d) // Function.Injective x} →
        Fin n → ConvexBody (EuclideanSpace ℝ (Fin d)),
      Continuous part ∧ ∀ C x,
        (⋃ i, (part (C, x) i : Set (EuclideanSpace ℝ (Fin d)))) = C.1 ∧
        (∀ i, volume (part (C, x) i : Set (EuclideanSpace ℝ (Fin d))) =
          volume (C.1 : Set (EuclideanSpace ℝ (Fin d))) / n) ∧
        ∀ σ : Equiv.Perm (Fin n), part (C, permuteSites σ x) = tupAct σ (part (C, x)) := by
  let E := EuclideanSpace ℝ (Fin d)
  have hs (C : ConvexBody E) : (C : Set E) ⊆ (volume : Measure E).support := by
    rw [Measure.support_eq_univ]
    exact subset_univ _
  have hac : (volume : Measure E) ≪ volume := .refl _
  let full (C : {C : ConvexBody E // (interior (C : Set E)).Nonempty}) :
      FullBody (volume : Measure E) := ⟨C.1, C.2, hs C.1⟩
  have hfull : Continuous full := continuous_subtype_val.subtype_mk _
  refine ⟨fun p i => ((full p.1).equalPart hac p.2 i).1, ?_, fun C x => ⟨?_, fun i => ?_, ?_⟩⟩
  · exact continuous_pi fun i => continuous_subtype_val.comp
      ((FullBody.continuous_equalPart hac i).comp (hfull.prodMap continuous_id))
  · exact (full C).iUnion_equalPart hac x
  · simpa using (full C).measure_equalPart hac x i
  · intro σ
    ext1 i
    exact congrArg Subtype.val ((full C).equalPart_permuteSites hac σ x i)

end TopComb

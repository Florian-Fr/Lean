module

public import TopComb.RealChains.Dimension
public import TopComb.RealChains.Locus

/-!
# Concentration of surface measure on the maximal rank strata

All smaller strata have measure zero in the Hausdorff dimension of
the entire locus. Every rank stratum of maximal dimension has
positive surface measure.
-/

@[expose] public section

noncomputable section

open Set Module TopComb.ChainOpt Filter MeasureTheory
open scoped Topology ENNReal Classical

namespace TopComb.RealChains

open scoped MeasureTheory NNReal
open MeasureTheory.Measure

variable {n : ℕ} {a r : ℕ → ℕ}
variable [MeasurableSpace (Ambient n a)] [BorelSpace (Ambient n a)]

/-- The dimension of the whole real variety. -/
theorem locus_dimension (n : ℕ) (a : ℕ → ℕ) :
    dimH (locus n a) = top n a := by
  obtain ⟨s,hs⟩ := maximum_exists n a
  rw [top_eq hs]
  refine le_antisymm ?_ ?_
  · rw [cover,dimH_bUnion (countable n a)]
    refine iSup₂_le fun r hr => ?_
    obtain ⟨d,hd,rfl⟩ := hr
    have h := feasible (mem_ranks hd)
    exact (upper h).trans (Nat.cast_le.mpr (hs.2 _ h))
  rw [← dimension hs.1]
  exact dimH_mono (fun _ h => h.1)

theorem null_of_smaller (h : Feasible n a r) (hl : ¬ Maximum n a r) :
    μH[(top n a : ℝ)] (stratum n a r) = 0 := by
  have hd : TopComb.ChainOpt.dim n a r < top n a := by
    by_contra! g
    exact hl ⟨h,fun s hs => ((maximum_exists n a).choose_spec.2 s hs).trans g⟩
  have he : dimH (stratum n a r) < ((top n a : ℝ≥0) : ℝ≥0∞) := by
    rw [dimension h]
    exact_mod_cast hd
  simpa using hausdorffMeasure_of_dimH_lt he

/-- Hausdorff measure on the variety before weighting by the density. -/
def surface (n : ℕ) (a : ℕ → ℕ) [MeasurableSpace (Ambient n a)] [BorelSpace (Ambient n a)] :=
  (μH[(top n a : ℝ)] : Measure (Ambient n a)).restrict (locus n a)

theorem surface_positive (h : Maximum n a r) :
    surface n a (stratum n a r) ≠ 0 := by
  rw [surface,restrict_apply' (closed n a).measurableSet,
    inter_eq_self_of_subset_left (show stratum n a r ⊆ locus n a from fun _ hx => hx.1),
    top_eq h]
  exact positive h.1

theorem concentrated (n : ℕ) (a : ℕ → ℕ)
    [MeasurableSpace (Ambient n a)] [BorelSpace (Ambient n a)] :
    ∀ᵐ d ∂surface n a, d ∈ locus n a ∧ Maximum n a (ranks d) := by
  let B := {r ∈ ranks '' locus n a | ¬ Maximum n a r}
  have hc : B.Countable := (countable n a).mono (fun _ h => h.1)
  rw [surface,ae_restrict_iff' (closed n a).measurableSet,ae_iff]
  apply measure_mono_null (t := ⋃ r ∈ B, stratum n a r)
  · intro d hd
    simp only [mem_ofPred_eq,not_imp] at hd
    exact mem_iUnion₂.mpr ⟨ranks d,⟨⟨d,hd.1,rfl⟩,fun h => hd.2 ⟨hd.1,h⟩⟩,mem_ranks hd.1⟩
  apply (measure_biUnion_null_iff hc).mpr
  intro r hr
  obtain ⟨⟨d,hd,rfl⟩,h⟩ := hr
  exact null_of_smaller (feasible (mem_ranks hd)) h

end TopComb.RealChains

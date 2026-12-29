module

public import TopComb.ManyMeasures.ConvexPartition
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.MeasureTheory.Measure.Support

/-!
# Realizing prescribed masses within one region

Lemma 5.1 of McCourt, McGinnis and Zerbib, arXiv:2612.18899.
A nonzero cell is refined by conditioning the measure on it.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set TopComb.ManyMeasures

namespace TopComb.NestedPartitions

/-- The ambient plane. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- A family of candidate partitions with labels in `ι`. -/
abbrev Family (ι : Type) := Set (ι → Set Plane)

/-- Full disproportionality in Definition 1.1 of arXiv:2612.18899.
The witness must be a convex partition even if the family is
described by a geometric condition alone. -/
def Full {ι : Type} [Fintype ι] (F : Family ι) : Prop :=
  ∀ (μ : Measure Plane) [IsProbabilityMeasure μ], μ ≪ volume →
    Bornology.IsBounded μ.support → ∀ a : ι → ℝ, (∀ i, 0 < a i) → (∑ i, a i) = 1 →
      ∃ C ∈ F, IsConvexPartition C ∧ ∀ i, μ.real (C i) = a i

variable {ι κ : Type} {μ : Measure Plane} {C : ι → Set Plane}

/-- The boundary formulation of convex partitions used in arXiv:2612.18899. -/
theorem common_boundary (h : IsConvexPartition C) {i j : ι} (hne : i ≠ j) :
    C i ∩ C j ⊆ frontier (C i) ∩ frontier (C j) := by
  have sep {u v : ι} (h' : u ≠ v) : Disjoint (interior (C u)) (C v) := by
    have hd := (h.disjoint_interior h').closure_right isOpen_interior
    rwa [(h.convex v).closure_interior_eq_closure_of_nonempty_interior
      (h.interior_nonempty v), (h.isClosed v).closure_eq] at hd
  exact fun _ hx => ⟨⟨subset_closure hx.1, fun h' => disjoint_left.mp (sep hne) h' hx.2⟩,
    ⟨subset_closure hx.2, fun h' => disjoint_left.mp (sep hne.symm) h' hx.1⟩⟩

theorem interior_of_mass (hμ : μ ≪ volume) {R : Set Plane} (hc : Convex ℝ R)
    (hp : 0 < μ.real R) : (interior R).Nonempty := by
  rw [nonempty_iff_ne_empty]
  intro he
  have hz : volume R = 0 := by
    rw [← measure_congr (interior_ae_eq_of_null_frontier (hc.addHaar_frontier volume)), he,
      measure_empty]
  exact hp.ne' (by rw [measureReal_def, hμ hz, ENNReal.toReal_zero])

/-- The local form of Lemma 5.1, with the masses measured before normalization. -/
theorem Full.cut [Fintype κ] {F : Family κ} (hf : Full F) [IsFiniteMeasure μ]
    (hμ : μ ≪ volume) (hb : Bornology.IsBounded μ.support)
    {R : Set Plane} (hR : MeasurableSet R) (hp : 0 < μ.real R)
    (a : κ → ℝ) (ha : ∀ j, 0 < a j) (hs : ∑ j, a j = μ.real R) :
    ∃ D ∈ F, IsConvexPartition D ∧ ∀ j, μ.real (R ∩ D j) = a j := by
  have hn : μ R ≠ 0 := (measureReal_ne_zero_iff (measure_ne_top μ R)).mp hp.ne'
  have := cond_isProbabilityMeasure hn
  have hν : cond μ R ≪ μ := cond_absolutelyContinuous
  obtain ⟨D, hd, hc, hm⟩ := hf (cond μ R) (hν.trans hμ) (hb.subset hν.support_mono)
    (fun j => a j / μ.real R) (fun j => div_pos (ha j) hp)
    (by rw [← Finset.sum_div, hs, div_self hp.ne'])
  refine ⟨D, hd, hc, fun j => ?_⟩
  have e := hm j
  rw [measureReal_def, cond_apply hR, ENNReal.toReal_mul, ENNReal.toReal_inv,
    mul_comm, ← div_eq_mul_inv] at e
  exact (div_left_inj₀ hp.ne').mp e

end TopComb.NestedPartitions

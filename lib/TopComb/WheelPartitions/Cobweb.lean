module

public import TopComb.WheelPartitions.Cover
public import TopComb.WheelPartitions.Continuity

/-!
# Cobweb partitions from rotating quartering pairs
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace

namespace TopComb.WheelPartitions.Cobweb

variable {μ : Measure Plane} {u : Idx → Plane} {b : Idx → ℝ}

variable {P : Type*} [TopologicalSpace P] [FirstCountableTopology P]

theorem family_masses [IsFiniteMeasure μ] (ha : μ ≪ volume)
    (u : P → Idx → Plane) (b : P → Four) (hu : Continuous u) (hb : Continuous b)
    (hq : ∀ x, Quarters μ (u x) (b x))
    (hr : ∃ x y, (∀ i, u y i = u x (i+1)) ∧ ∀ i, b y i = b x (i+1)) :
    Family (fun x => masses μ (u x) (b x)) := by
  refine ⟨continuous_masses ha (hu.comp continuous_fst) (hb.comp continuous_fst)
    continuous_snd (fun z => hq z.1), fun _ => masses_zero, fun _ => masses_mono,
    fun _ _ _ => measureReal_nonneg, ?_⟩
  obtain ⟨x, y, he, he'⟩ := hr
  refine ⟨x, y, fun r => ?_⟩
  rw [funext he, funext he']
  rfl

/-- The cobweb conclusion of Theorem 1.4 of arXiv:2612.18899 for a compact
connected family of quartering pairs containing a cyclically relabeled pair.
The argument works directly with the given absolutely continuous measure. -/
theorem exists_cobweb_of_quarters [IsProbabilityMeasure μ]
    (ha : μ ≪ volume) {c : ℝ} (hc : 0 < c) (hc' : c < 1)
    [CompactSpace P] [ConnectedSpace P]
    (u : P → Idx → Plane) (b : P → Four) (hu : Continuous u) (hb : Continuous b)
    (hq : ∀ x, Quarters μ (u x) (b x))
    (hr : ∃ x y, (∀ i, u y i = u x (i+1)) ∧ ∀ i, b y i = b x (i+1)) :
    ∃ T E : Idx → Set Plane, IsCobweb T E ∧ (∀ i, μ.real (T i) = c/4) ∧
      ∀ i, μ.real (E i) = (1-c)/4 := by
  have hf := family_masses ha u b hu hb hq hr
  have ht (x : P) (i : Idx) : ∃ R : ℝ, c/4 < masses μ (u x) (b x) (fun _ => R) i :=
    (((hq x).tendsto_masses i).eventually (lt_mem_nhds (by linarith : c/4 < 1/4))).exists
  obtain ⟨x, r, hp, _, he⟩ := hf.prescribe hc ht
  refine ⟨_, _, (hq x).isCobweb ha hp, he, fun i => ?_⟩
  rw [(hq x).exterior_mass ha hp i, he i]
  ring

end TopComb.WheelPartitions.Cobweb

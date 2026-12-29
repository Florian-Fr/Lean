module

public import TopComb.WheelPartitions.Normals
public import TopComb.PowerDiagrams.Cells
public import Mathlib.MeasureTheory.Measure.Support

/-!
# Masses of the affine cells

An absolutely continuous measure assigns zero mass to all ties, so that
the cell masses sum to one and vary continuously with the parameters.
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace

namespace TopComb.WheelPartitions

variable {m : ℕ} {μ : Measure Plane} {F : Frame m}

theorem Frame.Valid.tie_null (h : F.Valid) (ha : μ ≪ volume) {i j : Label m} (hij : i ≠ j) :
    μ {p | F.score i p = F.score j p} = 0 := by
  refine measure_mono_null ?_
    (PowerDiagrams.measure_setOf_inner_eq ha (sub_ne_zero.mpr (h.normals.ne hij))
      (F.score j 0 - F.score i 0))
  intro p hp
  change F.score i p = F.score j p at hp
  change ⟪F.normal i - F.normal j, p⟫ = _
  rw [inner_sub_left]
  rw [F.score_linear i, F.score_linear j] at hp
  linarith

theorem Frame.Valid.total [IsProbabilityMeasure μ] (h : F.Valid) (ha : μ ≪ volume) :
    ∑ i, μ.real (F.cell i) = 1 := by
  have hd : Pairwise (Function.onFun (AEDisjoint μ) F.cell) := by
    intro i j hij
    refine measure_mono_null ?_ (h.tie_null ha hij)
    exact fun _ hx => le_antisymm (hx.2 _) (hx.1 _)
  have he := measure_iUnion₀ hd fun i => (F.closed_cell i).measurableSet.nullMeasurableSet
  rw [tsum_fintype, F.cover, measure_univ] at he
  unfold Measure.real
  rw [← ENNReal.toReal_sum (by intros; finiteness), ← he, ENNReal.toReal_one]

variable {P : Type*} [TopologicalSpace P] [FirstCountableTopology P]
  {s : Set P} {g : P → Frame m}

theorem mass_continuous [IsFiniteMeasure μ] (ha : μ ≪ volume)
    (hv : ∀ x ∈ s, (g x).Valid)
    (hc : ∀ i p, ContinuousOn (fun x => (g x).score i p) s) (i : Label m) :
    ContinuousOn (fun x => μ.real ((g x).cell i)) s := by
  intro x hx
  have hae : ∀ᵐ p ∂μ, ∀ j, i ≠ j → (g x).score i p ≠ (g x).score j p := by
    rw [ae_all_iff]
    intro j
    by_cases h : i = j
    · exact ae_of_all _ fun _ hij => (hij h).elim
    rw [ae_iff]
    exact measure_mono_null (fun p hp => by simpa [h] using hp) ((hv x hx).tie_null ha h)
  refine (ENNReal.tendsto_toReal (measure_ne_top μ ((g x).cell i))).comp
    (tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure (𝓝[s] x)
      ((g x).closed_cell i).measurableSet (As := fun y => (g y).cell i)
      (fun y => ((g y).closed_cell i).measurableSet) ?_)
  filter_upwards [hae] with p hp
  have he : ∀ᶠ y in 𝓝[s] x, ∀ j,
      ((g y).score j p ≤ (g y).score i p ↔ (g x).score j p ≤ (g x).score i p) := by
    rw [eventually_all]
    intro j
    rcases eq_or_ne i j with rfl | hij
    · simp
    rcases (hp j hij).lt_or_gt with hl | hl
    · filter_upwards [(hc i p x hx).eventually_lt (hc j p x hx) hl] with y hy
      exact iff_of_false hy.not_ge hl.not_ge
    · filter_upwards [(hc j p x hx).eventually_lt (hc i p x hx) hl] with y hy
      exact iff_of_true hy.le hl.le
  exact he.mono fun y hy => forall_congr' hy

theorem mass_zero [IsFiniteMeasure μ] {x : P} (i : Label m)
    (hz : ∀ᵐ p ∂μ, ∀ᶠ y in 𝓝[s] x, p ∉ (g y).cell i) :
    Tendsto (fun y => μ.real ((g y).cell i)) (𝓝[s] x) (𝓝 0) := by
  have ht := tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure
    (μ := μ) (𝓝[s] x) MeasurableSet.empty (As := fun y => (g y).cell i)
    (fun y => ((g y).closed_cell i).measurableSet)
    (hz.mono fun p hp => hp.mono fun _ h => iff_of_false h (Set.notMem_empty p))
  rw [measure_empty] at ht
  simpa [Measure.real, Function.comp_def] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht

theorem ae_avoid_line (ha : μ ≪ volume) {a b : ℝ} (hne : a ≠ 0 ∨ b ≠ 0) (c : ℝ) :
    ∀ᵐ p ∂μ, a*p 0 + b*p 1 ≠ c := by
  have hv : (!₂[a,b] : Plane) ≠ 0 := by
    intro he
    rcases hne with h | h
    · exact h (congrArg (fun x : Plane => x 0) he)
    · exact h (congrArg (fun x : Plane => x 1) he)
  rw [ae_iff]
  simpa [PiLp.inner_apply, Fin.sum_univ_two, mul_comm] using
    PowerDiagrams.measure_setOf_inner_eq ha hv c

end TopComb.WheelPartitions

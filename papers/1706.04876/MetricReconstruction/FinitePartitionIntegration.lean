module

public import TopComb.MetricThickening.Continuity
public import Mathlib.Topology.PartitionOfUnity

@[expose] public section

noncomputable section

open Metric Set
open scoped Topology

namespace TopComb.FiniteProbability

universe u v

variable {X : Type u} [MetricSpace X]

/-- Integrate each coordinate of a finite partition of unity against a probability law. -/
def integratePartition {V : Type v} [Fintype V]
    (ρ : PartitionOfUnity V X univ) (μ : FiniteProbability X) : FiniteProbability V :=
  ⟨⟨Finsupp.equivFunOnFinite.symm (fun a => μ.linearExt (ρ a)),
    fun a => Finset.sum_nonneg (fun x _ => mul_nonneg (μ.nonneg x) (ρ.nonneg a x)), by
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
      change ∑ a, μ.linearExt (ρ a) = 1
      simp only [FiniteProbability.linearExt, Finsupp.sum]
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, ρ.sum_finsupport' (mem_univ _) (Finset.subset_univ _), mul_one]
      exact μ.total⟩⟩

@[simp] theorem integratePartition_weights {V : Type v} [Fintype V]
    (ρ : PartitionOfUnity V X univ) (μ : FiniteProbability X) (a : V) :
    (integratePartition ρ μ).weights a = μ.linearExt (ρ a) := by
  simp [integratePartition, FiniteProbability.weights]

/-- Boundedness of each coordinate gives continuity of partition integration
in the Wasserstein metrics. -/
theorem continuous_integratePartition {V : Type v} [Fintype V] [MetricSpace V]
    (ρ : PartitionOfUnity V X univ) : Continuous (integratePartition ρ) := by
  classical
  let D := diam (univ : Set V)
  have hD (a b : V) : dist a b ≤ D :=
    dist_le_diam_of_mem Set.finite_univ.isBounded (mem_univ a) (mem_univ b)
  rw [continuous_iff_continuousAt]
  intro μ
  have hc (a : V) : Continuous (fun ν => (integratePartition ρ ν).weights a) := by
    simp_rw [integratePartition_weights]
    exact FiniteProbability.continuous_linearExt (ρ a).continuous
      ⟨1, fun x => (abs_of_nonneg (ρ.nonneg a x)).symm ▸ ρ.le_one a x⟩
  have hb : Continuous (fun ν =>
      D * ∑ a, |(integratePartition ρ ν).weights a - (integratePartition ρ μ).weights a|) :=
    continuous_const.mul (continuous_finsetSum _ fun a _ => ((hc a).sub continuous_const).abs)
  have hd (ν : FiniteProbability X) :
      dist (integratePartition ρ ν) (integratePartition ρ μ) ≤
        D * ∑ a, |(integratePartition ρ ν).weights a - (integratePartition ρ μ).weights a| :=
    FiniteProbability.wasserstein1_le_mul_sum_abs _ _
      (fun a _ b _ => hD a b) (Finset.subset_univ _) (Finset.subset_univ _)
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hzero : Filter.Tendsto
      (fun ν => D * ∑ a, |(integratePartition ρ ν).weights a - (integratePartition ρ μ).weights a|)
      (𝓝 μ) (𝓝 (0 : ℝ)) := by
    simpa using hb.tendsto μ
  exact tendsto_const_nhds.squeeze hzero (fun _ => dist_nonneg) hd

/-- An output coordinate is in the support exactly when it sees an input atom. -/
theorem mem_integratePartition_support_iff {V : Type v} [Fintype V]
    {ρ : PartitionOfUnity V X univ} {μ : FiniteProbability X} {a : V} :
    a ∈ (integratePartition ρ μ).weights.support ↔ ∃ x ∈ μ.weights.support, ρ a x ≠ 0 := by
  classical
  constructor
  · intro ha
    by_contra! hn
    apply (Finsupp.mem_support_iff.mp ha)
    rw [integratePartition_weights]
    exact Finset.sum_eq_zero (fun x hx => by simp [hn x hx])
  · rintro ⟨x, hx, ha⟩
    rw [Finsupp.mem_support_iff, integratePartition_weights]
    exact ne_of_gt (Finset.sum_pos'
      (fun y _ => mul_nonneg (μ.nonneg y) (ρ.nonneg a y))
      ⟨x, hx, mul_pos
        (lt_of_le_of_ne (μ.nonneg x) (Finsupp.mem_support_iff.mp hx).symm)
        (lt_of_le_of_ne (ρ.nonneg a x) ha.symm)⟩)

end TopComb.FiniteProbability

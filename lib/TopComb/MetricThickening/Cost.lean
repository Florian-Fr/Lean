module

public import TopComb.MetricThickening.Transport
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

/-!
# Finite Wasserstein transport cost

The distance is the infimum of the costs of finite nonnegative couplings. Weak
duality bounds differences of integrals of one-Lipschitz functions by this distance.
-/

noncomputable section

open Finsupp Finset Set

namespace TopComb.FiniteProbability

variable {X : Type*} [MetricSpace X]

namespace Coupling

variable {μ ν : FiniteProbability X}

/-- The first transport cost of a finite coupling. -/
def cost (π : Coupling μ ν) : ℝ := π.weights.sum fun p t => t * dist p.1 p.2

theorem cost_nonneg (π : Coupling μ ν) : 0 ≤ π.cost :=
  Finset.sum_nonneg fun p _ => mul_nonneg (π.nonneg p) dist_nonneg

theorem cost_diag (μ : FiniteProbability X) : (diag μ).cost = 0 := by
  simp [cost, diag, Finsupp.sum_mapDomain_index, add_mul]

theorem cost_swap (π : Coupling μ ν) : π.swap.cost = π.cost := by
  simp [cost, swap, Finsupp.sum_mapDomain_index, add_mul, dist_comm]

theorem cost_map_le {Y : Type*} [MetricSpace Y] (f : X → Y)
    (hf : ∀ x y, dist (f x) (f y) ≤ dist x y) (π : Coupling μ ν) :
    (π.map f f).cost ≤ π.cost := by
  unfold cost map
  rw [Finsupp.sum_mapDomain_index (by simp) (by simp [add_mul])]
  exact Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (hf p.1 p.2) (π.nonneg p)

theorem linearExt_sub_le_cost {f : X → ℝ} (hf : LipschitzWith 1 f) (π : Coupling μ ν) :
    linearExt f μ - linearExt f ν ≤ π.cost := by
  rw [← π.sum_fst f, ← π.sum_snd f, ← Finsupp.sum_sub]
  apply Finset.sum_le_sum
  intro p _
  have h : f p.1 - f p.2 ≤ dist p.1 p.2 := by
    exact (le_abs_self _).trans (by simpa [Real.dist_eq] using hf.dist_le_mul p.1 p.2)
  simpa [mul_sub] using mul_le_mul_of_nonneg_left h (π.nonneg p)

end Coupling

/-- The finite primal first Wasserstein distance. -/
def wasserstein1 (μ ν : FiniteProbability X) : ℝ :=
  sInf (Set.range (Coupling.cost : Coupling μ ν → ℝ))

theorem costs_nonempty (μ ν : FiniteProbability X) :
    (Set.range (Coupling.cost : Coupling μ ν → ℝ)).Nonempty :=
  ⟨_, ⟨Coupling.prod μ ν, rfl⟩⟩

theorem costs_bddBelow (μ ν : FiniteProbability X) :
    BddBelow (Set.range (Coupling.cost : Coupling μ ν → ℝ)) :=
  ⟨0, fun _ ⟨π, hπ⟩ => hπ ▸ π.cost_nonneg⟩

theorem wasserstein1_nonneg (μ ν : FiniteProbability X) : 0 ≤ wasserstein1 μ ν :=
  le_csInf (costs_nonempty μ ν) fun _ ⟨π, hπ⟩ => hπ ▸ π.cost_nonneg

theorem wasserstein1_le_cost {μ ν : FiniteProbability X} (π : Coupling μ ν) :
    wasserstein1 μ ν ≤ π.cost :=
  csInf_le (costs_bddBelow μ ν) ⟨π, rfl⟩

theorem le_wasserstein1 {μ ν : FiniteProbability X} {a : ℝ}
    (h : ∀ π : Coupling μ ν, a ≤ π.cost) : a ≤ wasserstein1 μ ν :=
  le_csInf (costs_nonempty μ ν) fun _ ⟨π, hπ⟩ => hπ ▸ h π

theorem exists_cost_lt {μ ν : FiniteProbability X} {a : ℝ} (h : wasserstein1 μ ν < a) :
    ∃ π : Coupling μ ν, π.cost < a := by
  obtain ⟨c, ⟨π, rfl⟩, hc⟩ := (csInf_lt_iff (costs_bddBelow μ ν)
    (costs_nonempty μ ν)).mp h
  exact ⟨π, hc⟩

theorem wasserstein1_self (μ : FiniteProbability X) : wasserstein1 μ μ = 0 :=
  le_antisymm ((wasserstein1_le_cost (Coupling.diag μ)).trans_eq (Coupling.cost_diag μ))
    (wasserstein1_nonneg μ μ)

theorem wasserstein1_comm (μ ν : FiniteProbability X) : wasserstein1 μ ν = wasserstein1 ν μ := by
  apply le_antisymm
  · exact le_wasserstein1 fun π => (wasserstein1_le_cost π.swap).trans_eq π.cost_swap
  · exact le_wasserstein1 fun π => (wasserstein1_le_cost π.swap).trans_eq π.cost_swap

theorem wasserstein1_map_le {Y : Type*} [MetricSpace Y] (f : X → Y)
    (hf : ∀ x y, dist (f x) (f y) ≤ dist x y) (μ ν : FiniteProbability X) :
    wasserstein1 (map f μ) (map f ν) ≤ wasserstein1 μ ν :=
  le_wasserstein1 fun π => (wasserstein1_le_cost (π.map f f)).trans (π.cost_map_le f hf)

theorem linearExt_sub_le_wasserstein1 {f : X → ℝ} (hf : LipschitzWith 1 f)
    (μ ν : FiniteProbability X) : linearExt f μ - linearExt f ν ≤ wasserstein1 μ ν :=
  le_wasserstein1 fun π => π.linearExt_sub_le_cost hf

end TopComb.FiniteProbability

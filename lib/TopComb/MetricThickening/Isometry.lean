module

public import TopComb.MetricThickening.Metric

@[expose] public section

/-!
# Isometric pushforward of finite laws

An isometric embedding preserves the Wasserstein metric. Every coupling of the
image laws is supported in the image, so it pulls back to a coupling of the original
laws with exactly the same cost.
-/

noncomputable section

open Finsupp Finset

namespace TopComb.FiniteProbability

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

/-- Pushforward by an isometric embedding preserves the first Wasserstein metric. -/
theorem isometry_map (f : X → Y) (hf : Isometry f) : Isometry (map f) := by
  classical
  apply Isometry.of_dist_eq
  intro μ ν
  change wasserstein1 (map f μ) (map f ν) = wasserstein1 μ ν
  apply le_antisymm
  · exact wasserstein1_map_le f (fun x y => (hf.dist_eq x y).le) μ ν
  · apply le_wasserstein1
    intro π
    let : Nonempty X := μ.toStdSimplex.nonempty
    let g : Y → X := Function.invFun f
    have hg : Function.LeftInverse g f := Function.leftInverse_invFun hf.injective
    have hmap (ξ : FiniteProbability X) : map g (map f ξ) = ξ := by
      rw [map_map, show g ∘ f = id from funext hg, map_id]
    have hcost : (π.map g g).cost = π.cost := by
      unfold Coupling.cost Coupling.map
      rw [Finsupp.sum_mapDomain_index (by simp) (by simp [add_mul])]
      apply Finset.sum_congr rfl
      intro p hp
      obtain ⟨hp₁, hp₂⟩ := Finset.mem_product.mp (π.support_subset hp)
      obtain ⟨x, _, hx⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hp₁)
      obtain ⟨y, _, hy⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hp₂)
      change π.weights p * dist (g p.1) (g p.2) = π.weights p * dist p.1 p.2
      rw [← hx, ← hy, hg, hg, hf.dist_eq]
    have hb := (wasserstein1_le_cost (π.map g g)).trans_eq hcost
    simpa only [hmap] using hb

end TopComb.FiniteProbability

namespace TopComb.MetricThickening

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y] {δ : ℝ}

/-- Isometric embeddings induce isometric embeddings of metric thickenings
(arXiv:2106.14677, §2.3). -/
theorem isometry_map (f : X → Y) (hf : Isometry f) :
    Isometry (map (δ := δ) f (fun x y => (hf.dist_eq x y).le)) :=
  Isometry.of_dist_eq fun μ ν =>
    (FiniteProbability.isometry_map f hf).dist_eq μ.toFiniteProbability ν.toFiniteProbability

end TopComb.MetricThickening

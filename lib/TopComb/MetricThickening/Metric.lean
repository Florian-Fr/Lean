module

public import TopComb.MetricThickening.Basic
public import TopComb.MetricThickening.Wasserstein
public import TopComb.MetricThickening.CommonSupport

@[expose] public section

/-!
# The metric and involutions of a thickening

A metric thickening inherits the first Wasserstein metric on finite probability laws.
Dirac masses embed isometrically, and distance-nonincreasing maps act by one-Lipschitz
maps; isometric embeddings act by isometries (`MetricThickening.Isometry`). The action of an
isometric involution is free whenever the scale is smaller than every orbit diameter (§2.3 of
arXiv:2106.14677).
-/

noncomputable section

namespace TopComb.MetricThickening

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y] {δ : ℝ}

/-- The first Wasserstein metric restricted to laws of bounded support diameter. -/
instance : MetricSpace (MetricThickening X δ) :=
  MetricSpace.induced toFiniteProbability toFiniteProbability_injective inferInstance

theorem dist_eq_wasserstein1 (μ ν : MetricThickening X δ) :
    dist μ ν = FiniteProbability.wasserstein1 μ.toFiniteProbability ν.toFiniteProbability := rfl

theorem dist_eq (μ ν : MetricThickening X δ) :
    dist μ ν = dist μ.toFiniteProbability ν.toFiniteProbability := rfl

theorem isometry_toFiniteProbability :
    Isometry (toFiniteProbability : MetricThickening X δ → FiniteProbability X) :=
  Isometry.of_dist_eq fun _ _ => rfl

/-- Dirac masses preserve distances. -/
theorem isometry_dirac (hδ : 0 ≤ δ) : Isometry (dirac (X := X) hδ) :=
  Isometry.of_dist_eq FiniteProbability.dist_dirac

theorem lipschitzWith_map (f : X → Y) (hf : ∀ x y, dist (f x) (f y) ≤ dist x y) :
    LipschitzWith 1 (map (δ := δ) f hf) := by
  apply LipschitzWith.mk_one
  intro μ ν
  exact FiniteProbability.wasserstein1_map_le f hf μ.toFiniteProbability ν.toFiniteProbability

theorem continuous_map (f : X → Y) (hf : ∀ x y, dist (f x) (f y) ≤ dist x y) :
    Continuous (map (δ := δ) f hf) := (lipschitzWith_map f hf).continuous

theorem involutive_map (f : X → X) (hf : ∀ x y, dist (f x) (f y) ≤ dist x y)
    (hi : Function.Involutive f) : Function.Involutive (map (δ := δ) f hf) := by
  intro μ
  apply ext
  simp only [weights_map, ← Finsupp.mapDomain_comp,
    show f ∘ f = id from funext hi, Finsupp.mapDomain_id]

/-- The induced involution has no fixed points below every orbit diameter. -/
theorem map_ne_self (f : X → X) (hf : Isometry f)
    (hδ : ∀ x, δ < dist x (f x)) (μ : MetricThickening X δ) :
    map f (fun x y => (hf.dist_eq x y).le) μ ≠ μ := by
  classical
  intro heq
  obtain ⟨x, hx⟩ := μ.support_nonempty
  have hfx : f x ∈ μ.weights.support := by
    rw [← heq, weights_map, Finsupp.mapDomain_support_of_injective hf.injective]
    exact Finset.mem_image.mpr ⟨x, hx, rfl⟩
  exact (not_le_of_gt (hδ x)) (μ.dist_le x hx (f x) hfx)

/-- One-Lipschitz real functions give lower bounds for Wasserstein distance. -/
theorem linearExt_sub_le_dist {f : X → ℝ} (hf : LipschitzWith 1 f)
    (μ ν : MetricThickening X δ) : linearExt f μ - linearExt f ν ≤ dist μ ν :=
  FiniteProbability.linearExt_sub_le_dist hf μ.toFiniteProbability ν.toFiniteProbability

/-- The finite-coordinate estimate for a simplex of probability laws. -/
theorem dist_le_mul_sum_abs {μ ν : MetricThickening X δ} {s : Finset X} {D : ℝ}
    (hD : ∀ x ∈ s, ∀ y ∈ s, dist x y ≤ D)
    (hμ : (μ.weights.support : Set X) ⊆ s) (hν : (ν.weights.support : Set X) ⊆ s) :
    dist μ ν ≤ D * ∑ x ∈ s, |μ.weights x - ν.weights x| :=
  FiniteProbability.wasserstein1_le_mul_sum_abs μ.toFiniteProbability ν.toFiniteProbability
    hD hμ hν

end TopComb.MetricThickening

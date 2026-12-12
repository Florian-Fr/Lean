module

public import TopComb.MetricThickening.FiniteProbability

@[expose] public section

/-!
# Vietoris–Rips metric thickenings

The points of a metric thickening are finite probability laws whose supports have
diameter at most a specified scale, as in §2.3 of arXiv:2106.14677. Its Wasserstein
metric is supplied by `MetricThickening.Metric`. Negative scales give an empty space.
-/

noncomputable section

namespace TopComb

/-- A finite probability law with support diameter at most `δ`. -/
structure MetricThickening (X : Type*) [MetricSpace X] (δ : ℝ) extends FiniteProbability X where
  dist_le : ∀ x ∈ toFiniteProbability.weights.support,
    ∀ y ∈ toFiniteProbability.weights.support, dist x y ≤ δ

namespace MetricThickening

variable {X Y Z : Type*} [MetricSpace X] [MetricSpace Y] [MetricSpace Z] {δ : ℝ}

/-- The finitely supported masses of a point of the thickening. -/
def weights (μ : MetricThickening X δ) : X →₀ ℝ := μ.toFiniteProbability.weights

@[ext] theorem ext {μ ν : MetricThickening X δ} (h : μ.weights = ν.weights) : μ = ν := by
  cases μ
  cases ν
  congr 1
  exact FiniteProbability.ext h

theorem toFiniteProbability_injective :
    Function.Injective (toFiniteProbability : MetricThickening X δ → FiniteProbability X) :=
  fun _ _ h => ext (congrArg FiniteProbability.weights h)

@[simp] theorem nonneg (μ : MetricThickening X δ) (x : X) : 0 ≤ μ.weights x :=
  μ.toFiniteProbability.nonneg x

@[simp] theorem total (μ : MetricThickening X δ) : μ.weights.sum (fun _ t => t) = 1 :=
  μ.toFiniteProbability.total

theorem support_nonempty (μ : MetricThickening X δ) : μ.weights.support.Nonempty :=
  μ.toFiniteProbability.support_nonempty

theorem pos_of_mem_support (μ : MetricThickening X δ) {x : X}
    (hx : x ∈ μ.weights.support) : 0 < μ.weights x :=
  lt_of_le_of_ne (μ.nonneg x) (Finsupp.mem_support_iff.mp hx).symm

theorem scale_nonneg (μ : MetricThickening X δ) : 0 ≤ δ := by
  obtain ⟨x, hx⟩ := μ.support_nonempty
  simpa only [dist_self] using μ.dist_le x hx x hx

/-- A negative scale admits no finite probability law. -/
theorem isEmpty_of_neg (hδ : δ < 0) : IsEmpty (MetricThickening X δ) :=
  ⟨fun μ => (not_le_of_gt hδ) μ.scale_nonneg⟩

/-- The Dirac law at a point, at any nonnegative scale. -/
def dirac (hδ : 0 ≤ δ) (x : X) : MetricThickening X δ where
  toFiniteProbability := FiniteProbability.dirac x
  dist_le := by
    classical
    intro y hy z hz
    simp only [FiniteProbability.weights_dirac, Finsupp.support_single _ one_ne_zero,
      Finset.mem_singleton] at hy hz
    simpa only [hy, hz, dist_self] using hδ

@[simp] theorem weights_dirac (hδ : 0 ≤ δ) (x : X) :
    (dirac hδ x).weights = Finsupp.single x 1 := rfl

/-- Push forward a law along a distance-nonincreasing map. -/
def map (f : X → Y) (hf : ∀ x y, dist (f x) (f y) ≤ dist x y)
    (μ : MetricThickening X δ) : MetricThickening Y δ where
  toFiniteProbability := FiniteProbability.map f μ.toFiniteProbability
  dist_le := by
    classical
    intro y hy z hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hy)
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hz)
    exact (hf x w).trans (μ.dist_le x hx w hw)

@[simp] theorem weights_map (f : X → Y) (hf : ∀ x y, dist (f x) (f y) ≤ dist x y)
    (μ : MetricThickening X δ) : (map f hf μ).weights = μ.weights.mapDomain f := rfl

@[simp] theorem map_id (μ : MetricThickening X δ) :
    map id (fun _ _ => le_rfl) μ = μ := by
  apply ext
  simp only [weights_map, Finsupp.mapDomain_id]

theorem map_map (f : X → Y) (hf : ∀ x y, dist (f x) (f y) ≤ dist x y)
    (g : Y → Z) (hg : ∀ x y, dist (g x) (g y) ≤ dist x y) (μ : MetricThickening X δ) :
    map g hg (map f hf μ) = map (g ∘ f) (fun x y => (hg _ _).trans (hf x y)) μ := by
  apply ext
  exact Finsupp.mapDomain_comp.symm

/-- Integration against a point of the thickening. -/
def linearExt (f : X → ℝ) (μ : MetricThickening X δ) : ℝ :=
  FiniteProbability.linearExt f μ.toFiniteProbability

@[simp] theorem linearExt_dirac (f : X → ℝ) (hδ : 0 ≤ δ) (x : X) :
    linearExt f (dirac hδ x) = f x := FiniteProbability.linearExt_dirac f x

theorem linearExt_map (f : Y → ℝ) (g : X → Y)
    (hg : ∀ x y, dist (g x) (g y) ≤ dist x y) (μ : MetricThickening X δ) :
    linearExt f (map g hg μ) = linearExt (f ∘ g) μ :=
  FiniteProbability.linearExt_map f g μ.toFiniteProbability

end MetricThickening
end TopComb

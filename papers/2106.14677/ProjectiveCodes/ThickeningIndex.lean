module

public import ProjectiveCodes.ThickeningPositive
public import ProjectiveCodes.ThickeningCover
public import TopComb.Index.Cohomological

@[expose] public section

/-!
# Cohomological index of metric thickenings

The numerical clauses of Theorems 2–4 of arXiv:2106.14677 use the Stiefel–Whitney height of the
canonical orbit double cover. The empty space has value `⊥`, representing `-1`, and unbounded
height has value `⊤`. Sphere thickenings have a free antipodal action below scale `π`. The
positive-test hypothesis of Theorem 4 also forces the induced action to be free, because the
resulting odd sphere map has no fixed points.
-/

noncomputable section

open TopComb TopComb.Rips TopComb.OddMaps TopComb.Examples

namespace ProjectiveCodes

/-- Antipodal pushforward is continuous for the Wasserstein metric. -/
theorem continuous_sphereInv (d : ℕ) (δ : ℝ) : Continuous (sphereInv d δ) :=
  MetricThickening.continuous_sphereInv d δ

/-- The antipodal action on a sphere thickening is free below scale `π` (§2.3 of
arXiv:2106.14677). -/
theorem sphereInv_ne_self {d : ℕ} {δ : ℝ} (hδ : δ < Real.pi)
    (μ : SphereThickening d δ) : sphereInv d δ μ ≠ μ :=
  MetricThickening.map_ne_self _ GeoSphere.isometry_neg
    (fun x => by simpa only [GeoSphere.dist_self_neg] using hδ) μ

/-- The numerical coindex conclusion of Theorem 2 of arXiv:2106.14677. -/
theorem theorem_2_coindex {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) {δ : ℝ}
    (hδ : Real.pi - projCode d (n + 1) ≤ δ) :
    (n : WithBot ℕ∞) ≤ coindex (sphereInv d δ) (sphereInv_involutive d δ) :=
  (theorem_2 hd hn hδ).le_coindex (sphereInv_involutive d δ)

/-- The index chain in Theorem 2 of arXiv:2106.14677 for the free antipodal action. -/
theorem theorem_2_index_bounds {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) {δ : ℝ}
    (hpi : δ < Real.pi) (hδ : Real.pi - projCode d (n + 1) ≤ δ) :
    (n : WithBot ℕ∞) ≤ coindex (sphereInv d δ) (sphereInv_involutive d δ) ∧
      coindex (sphereInv d δ) (sphereInv_involutive d δ) ≤
        cohomIndex (sphereInv d δ) (sphereInv_involutive d δ) :=
  ⟨theorem_2_coindex hd hn hδ,
    coindex_le_cohomIndex (sphereInv_involutive d δ) (continuous_sphereInv d δ)
      (sphereInv_ne_self hpi)⟩

/-- The cohomological index lower bound of Theorem 2 of arXiv:2106.14677. -/
theorem theorem_2_cohomIndex {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) {δ : ℝ}
    (hpi : δ < Real.pi) (hδ : Real.pi - projCode d (n + 1) ≤ δ) :
    (n : WithBot ℕ∞) ≤ cohomIndex (sphereInv d δ) (sphereInv_involutive d δ) :=
  (theorem_2_index_bounds hd hn hpi hδ).1.trans (theorem_2_index_bounds hd hn hpi hδ).2

/-- The cohomological index upper bound of Theorem 3 of arXiv:2106.14677. The projective cover
forces `n ≥ 1`, and the statement includes the empty thickening at negative scales. -/
theorem theorem_3_cohomIndex {d n : ℕ} {δ : ℝ} (hδ : 0 < δ) (x : Fin n → RP d)
    (hx : ∀ y, ∃ j, pdist y (x j) < δ) :
    cohomIndex (sphereInv d (Real.pi - 2 * δ))
      (sphereInv_involutive d (Real.pi - 2 * δ)) ≤ ((n - 1 : ℕ) : WithBot ℕ∞) := by
  obtain ⟨z⟩ := sphere_nonempty d
  obtain ⟨i, _⟩ := hx (projection d z)
  have hn : 1 ≤ n := by have := i.isLt; omega
  have hmap := theorem_3 hδ x hx
  exact (hmap.indexLE hn).cohomIndex_le (sphereInv_involutive d (Real.pi - 2 * δ))
    (continuous_sphereInv d (Real.pi - 2 * δ)) hmap.ne_fixed

/-- The cohomological index upper bound of Theorem 4 of arXiv:2106.14677, for `n ≥ 1`.
Freeness of the thickening follows from the positive-test hypothesis. -/
theorem theorem_4_cohomIndex {X : Type} [MetricSpace X] (τ : X → X) (hτ : Isometry τ)
    (hinv : Function.Involutive τ) (hfree : ∀ x, τ x ≠ x) {δ : ℝ} (hδ : 0 < δ) {n : ℕ}
    (hn : 1 ≤ n) (V : Submodule ℝ C(X, ℝ)) [FiniteDimensional ℝ V]
    (hdim : Module.finrank ℝ V = n) (hodd : ∀ f ∈ V, ∀ x, f (τ x) = -f x)
    (hpos : ∀ A : Set X, (∀ a ∈ A, ∀ b ∈ A, dist a b ≤ δ) →
      ∃ f ∈ V, ∀ a ∈ A, 0 < f a) :
    cohomIndex (MetricThickening.map (δ := δ) τ (fun x y => (hτ.dist_eq x y).le))
      (MetricThickening.involutive_map τ _ hinv) ≤ ((n - 1 : ℕ) : WithBot ℕ∞) := by
  have hmap := theorem_4 τ hτ hinv hfree hδ V hdim hodd hpos
  exact (hmap.indexLE hn).cohomIndex_le (MetricThickening.involutive_map τ _ hinv)
    (MetricThickening.continuous_map τ _) hmap.ne_fixed

/-- At dimension zero, the hypotheses of Theorem 4 of arXiv:2106.14677 force an empty
thickening, whose cohomological index is `-1`. -/
theorem theorem_4_cohomIndex_zero {X : Type} [MetricSpace X] (τ : X → X) (hτ : Isometry τ)
    (hinv : Function.Involutive τ) (hfree : ∀ x, τ x ≠ x) {δ : ℝ} (hδ : 0 < δ)
    (V : Submodule ℝ C(X, ℝ)) [FiniteDimensional ℝ V] (hdim : Module.finrank ℝ V = 0)
    (hodd : ∀ f ∈ V, ∀ x, f (τ x) = -f x)
    (hpos : ∀ A : Set X, (∀ a ∈ A, ∀ b ∈ A, dist a b ≤ δ) →
      ∃ f ∈ V, ∀ a ∈ A, 0 < f a) :
    cohomIndex (MetricThickening.map (δ := δ) τ (fun x y => (hτ.dist_eq x y).le))
      (MetricThickening.involutive_map τ _ hinv) = ⊥ := by
  let : IsEmpty (MetricThickening X δ) :=
    (theorem_4 τ hτ hinv hfree hδ V hdim hodd hpos).isEmpty
  exact cohomIndex_of_isEmpty _

end ProjectiveCodes

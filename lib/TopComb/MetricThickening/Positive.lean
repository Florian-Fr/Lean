module

public import TopComb.MetricThickening.Continuity
public import TopComb.Index.OddSphereMap
public import TopComb.OddMaps.NormalizedFamily
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.Analysis.Convex.Combination

@[expose] public section

/-!
# Positive tests and odd maps from metric thickenings

A finite family of continuous odd functions gives an odd map from a thickening to
a sphere if a linear combination is strictly positive on every small finite set.
The family is divided by a common positive denominator before integration, so no
boundedness or compactness hypothesis is needed. This is Theorem 4 of arXiv:2106.14677.

A bounded continuous odd vector map whose values on every small finite set avoid the origin in
their convex hull extends linearly to a nonvanishing odd map on the thickening, as in the proof of
Lemma 2.2 of arXiv:2106.14677 (`oddSphereMap_of_zero_notMem_convexHull`).
-/

noncomputable section

open scoped BigOperators

namespace TopComb.MetricThickening

open TopComb.OddMaps

variable {X : Type*} [MetricSpace X] {δ : ℝ}

/-- Positive linear combinations on every small finite set give a continuous odd sphere map
from the metric thickening (Theorem 4 of arXiv:2106.14677). -/
theorem oddSphereMap_of_positive {τ : X → X} (hτ : Isometry τ) {n : ℕ}
    (f : Fin n → C(X, ℝ)) (hodd : ∀ i x, f i (τ x) = -f i x)
    (hpos : ∀ A : Finset X, A.Nonempty →
      (∀ a ∈ A, ∀ b ∈ A, dist a b ≤ δ) →
      ∃ c : Fin n → ℝ, ∀ a ∈ A, 0 < ∑ i, c i * f i a) :
    OddSphereMap (map (δ := δ) τ (fun x y => (hτ.dist_eq x y).le)) n := by
  classical
  let g := normalizedFamily f
  apply oddSphereMap_of_coordinates (fun i μ => linearExt (g i) μ)
  · intro i
    exact continuous_linearExt (g i).continuous
      ⟨1, abs_normalizedFamily_le_one f i⟩
  · intro i μ
    rw [linearExt_map]
    change μ.weights.sum (fun x t => t * g i (τ x)) =
      -(μ.weights.sum fun x t => t * g i x)
    simp only [g, normalizedFamily_odd f hodd, mul_neg, Finsupp.sum,
      Finset.sum_neg_distrib]
  · intro μ
    by_contra h
    have hz : ∀ i, linearExt (g i) μ = 0 := by simpa using h
    obtain ⟨c, hc⟩ := hpos μ.weights.support μ.support_nonempty μ.dist_le
    have hp : 0 < ∑ x ∈ μ.weights.support, μ.weights x * (∑ i, c i * g i x) := by
      apply Finset.sum_pos
      · intro x hx
        exact mul_pos (μ.pos_of_mem_support hx) (sum_normalizedFamily_pos f c x (hc x hx))
      · exact μ.support_nonempty
    have heq : (∑ x ∈ μ.weights.support, μ.weights x * (∑ i, c i * g i x)) =
        ∑ i, c i * linearExt (g i) μ := by
      simp only [linearExt, FiniteProbability.linearExt, weights, Finsupp.sum,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro x _
      ring
    rw [heq] at hp
    simp only [hz, mul_zero, Finset.sum_const_zero, lt_self_iff_false] at hp

/-- The finite-dimensional subspace form of the positive-test theorem for metric thickenings
(Theorem 4 of arXiv:2106.14677). -/
theorem oddSphereMap_of_positiveSubmodule {τ : X → X} (hτ : Isometry τ) {n : ℕ}
    (V : Submodule ℝ C(X, ℝ)) [FiniteDimensional ℝ V] (hdim : Module.finrank ℝ V = n)
    (hodd : ∀ f ∈ V, ∀ x, f (τ x) = -f x)
    (hpos : ∀ A : Set X, (∀ a ∈ A, ∀ b ∈ A, dist a b ≤ δ) →
      ∃ f ∈ V, ∀ a ∈ A, 0 < f a) :
    OddSphereMap (map (δ := δ) τ (fun x y => (hτ.dist_eq x y).le)) n := by
  classical
  let b := Module.finBasisOfFinrankEq ℝ V hdim
  apply oddSphereMap_of_positive hτ (fun i => (b i).val)
  · exact fun i x => hodd _ (b i).property x
  · intro A _ hA
    obtain ⟨f, hf, hfp⟩ := hpos (A : Set X) hA
    refine ⟨fun i => b.repr ⟨f, hf⟩ i, ?_⟩
    intro x hx
    have hb := congrArg (fun v : V => v.val x) (b.sum_repr ⟨f, hf⟩)
    have heq : ∑ i, b.repr ⟨f, hf⟩ i * (b i).val x = f x := by
      simpa only [Submodule.coe_sum, Submodule.coe_smul, ContinuousMap.sum_apply,
        ContinuousMap.smul_apply, smul_eq_mul] using hb
    rw [heq]
    exact hfp x hx

/-- A bounded continuous odd map to `ℝⁿ` whose values on every finite set of diameter at most `δ`
do not contain the origin in their convex hull extends linearly to a continuous odd map from the
metric thickening to the unit sphere of `ℝⁿ` (the argument of Lemma 2.2 of arXiv:2106.14677). -/
theorem oddSphereMap_of_zero_notMem_convexHull {τ : X → X} (hτ : Isometry τ) {n : ℕ}
    (f : C(X, EuclideanSpace ℝ (Fin n))) (hb : ∃ C, ∀ x, ‖f x‖ ≤ C)
    (hodd : ∀ x, f (τ x) = -f x)
    (hhull : ∀ A : Finset X, (∀ a ∈ A, ∀ b ∈ A, dist a b ≤ δ) →
      (0 : EuclideanSpace ℝ (Fin n)) ∉ convexHull ℝ (f '' (A : Set X))) :
    OddSphereMap (map (δ := δ) τ (fun x y => (hτ.dist_eq x y).le)) n := by
  classical
  obtain ⟨C, hC⟩ := hb
  apply oddSphereMap_of_coordinates (fun i μ => linearExt (fun x => f x i) μ)
  · intro i
    refine continuous_linearExt ((PiLp.continuous_apply 2 _ i).comp f.continuous) ⟨C, ?_⟩
    intro x
    exact (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (f x) i).trans (hC x)
  · intro i μ
    rw [linearExt_map]
    change μ.weights.sum (fun x t => t * f (τ x) i) =
      -(μ.weights.sum fun x t => t * f x i)
    simp only [hodd, PiLp.neg_apply, mul_neg, Finsupp.sum, Finset.sum_neg_distrib]
  · intro μ
    by_contra h
    push Not at h
    have hsum : ∑ x ∈ μ.weights.support, μ.weights x • f x = 0 := by
      ext i
      have hi := h i
      simp only [linearExt, FiniteProbability.linearExt, Finsupp.sum] at hi
      simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, PiLp.zero_apply]
      exact hi
    have htot : ∑ x ∈ μ.weights.support, μ.weights x = 1 := μ.total
    have hmem : μ.weights.support.centerMass μ.weights f ∈
        convexHull ℝ (f '' (μ.weights.support : Set X)) :=
      μ.weights.support.centerMass_mem_convexHull (fun x _ => μ.nonneg x)
        (by rw [htot]; exact one_pos) (fun x hx => ⟨x, hx, rfl⟩)
    rw [Finset.centerMass_eq_of_sum_1 _ _ htot, hsum] at hmem
    exact hhull μ.weights.support μ.dist_le hmem

end TopComb.MetricThickening

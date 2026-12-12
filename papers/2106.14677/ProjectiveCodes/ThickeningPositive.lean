module

public import ProjectiveCodes.Thickening
public import TopComb.MetricThickening.Positive
public import TopComb.OddMaps.ProjCodeDimension

@[expose] public section

/-!
# Positive functions and metric-thickening obstructions

Theorem 4 of arXiv:2106.14677 normalizes a basis of continuous odd functions by a common positive
denominator before extending it to finite probability laws. This gives the odd sphere map without
a boundedness hypothesis on the functions. Combining this upper bound with Theorem 2 proves
Theorem 1 through metric thickenings and Borsuk–Ulam.
-/

noncomputable section

open TopComb TopComb.Rips TopComb.OddMaps TopComb.Examples

namespace ProjectiveCodes

/-- Theorem 4 of arXiv:2106.14677 for a metric space with an isometric free involution. -/
theorem theorem_4 {X : Type*} [MetricSpace X] (τ : X → X) (hτ : Isometry τ)
    (_hinv : Function.Involutive τ) (_hfree : ∀ x, τ x ≠ x) {δ : ℝ} (_hδ : 0 < δ) {n : ℕ}
    (V : Submodule ℝ C(X, ℝ)) [FiniteDimensional ℝ V] (hdim : Module.finrank ℝ V = n)
    (hodd : ∀ f ∈ V, ∀ x, f (τ x) = -f x)
    (hpos : ∀ A : Set X, (∀ a ∈ A, ∀ b ∈ A, dist a b ≤ δ) →
      ∃ f ∈ V, ∀ a ∈ A, 0 < f a) :
    OddSphereMap (MetricThickening.map (δ := δ) τ (fun x y => (hτ.dist_eq x y).le)) n :=
  MetricThickening.oddSphereMap_of_positiveSubmodule hτ V hdim hodd hpos

/-- The mapping-index upper bound of Theorem 4 of arXiv:2106.14677, including the empty target
sphere at `n = 0`. -/
theorem theorem_4_index {X : Type*} [MetricSpace X] (τ : X → X) (hτ : Isometry τ)
    (hinv : Function.Involutive τ) (hfree : ∀ x, τ x ≠ x) {δ : ℝ} (hδ : 0 < δ) {n : ℕ}
    (V : Submodule ℝ C(X, ℝ)) [FiniteDimensional ℝ V] (hdim : Module.finrank ℝ V = n)
    (hodd : ∀ f ∈ V, ∀ x, f (τ x) = -f x)
    (hpos : ∀ A : Set X, (∀ a ∈ A, ∀ b ∈ A, dist a b ≤ δ) →
      ∃ f ∈ V, ∀ a ∈ A, 0 < f a) :
    index (MetricThickening.map (δ := δ) τ (fun x y => (hτ.dist_eq x y).le)) ≤
      (((n : ℝ) - 1 : ℝ) : WithTop ℝ) :=
  (theorem_4 τ hτ hinv hfree hδ V hdim hodd hpos).index_le

/-- Theorem 1 of arXiv:2106.14677 by its metric-thickening proof: Theorems 2 and 4 contradict
Borsuk–Ulam if every small set admits a strictly positive function. -/
theorem theorem_1_thickening {d n : ℕ} (hn : 1 ≤ n) (V : Submodule ℝ C(S d, ℝ))
    (hodd : ∀ f ∈ V, ∀ x, f (-x) = -f x) (hdim : Module.finrank ℝ V = n) :
    ∃ A : Set (S d), (∀ a ∈ A, ∀ b ∈ A, θ a b ≤ Real.pi - projCode d (n + 1)) ∧
      ∀ f ∈ V, ¬ ∀ a ∈ A, 0 < f a := by
  classical
  by_cases hd : 1 ≤ d
  · have hδ : 0 < Real.pi - projCode d (n + 1) := by
      have hp := projCode_le_pi_div_two d (show 2 ≤ n + 1 by omega)
      linarith [Real.pi_pos]
    by_contra h
    push Not at h
    let W : Submodule ℝ C(GeoSphere d, ℝ) := V
    have hdimW : Module.finrank ℝ W = n := hdim
    let : Module.Finite ℝ W := Module.finite_of_finrank_pos (by omega)
    have hpos : ∀ A : Set (GeoSphere d),
        (∀ a ∈ A, ∀ b ∈ A, dist a b ≤ Real.pi - projCode d (n + 1)) →
        ∃ f ∈ W, ∀ a ∈ A, 0 < f a := fun A hA => h A hA
    have hu : OddSphereMap (sphereInv d (Real.pi - projCode d (n + 1))) n :=
      theorem_4 (fun x : GeoSphere d => -x) GeoSphere.isometry_neg neg_neg
        (fun x => (projectiveDoubleCover d).free x) hδ W hdimW hodd hpos
    have hlo := (theorem_2 hd hn (δ := Real.pi - projCode d (n + 1)) le_rfl).le_index
    have hbad := WithTop.coe_le_coe.mp (hlo.trans hu.index_le)
    linarith
  · have hd0 : d = 0 := by omega
    subst d
    have hz := projCode_zero_dim (show 2 ≤ n + 1 by omega)
    obtain ⟨x⟩ := sphere_nonempty 0
    refine ⟨Set.univ, ?_, fun f hf hp => ?_⟩
    · intro a _ b _
      simpa only [θ, hz, sub_zero] using InnerProductGeometry.angle_le_pi a.val b.val
    · have hx := hp x (Set.mem_univ _)
      have hnx := hp (-x) (Set.mem_univ _)
      rw [hodd f hf x] at hnx
      linarith

end ProjectiveCodes

module

public import TopComb.TopologicalPach.ManifoldCriterion
public import TopComb.TopologicalPach.DiagonalManifoldDegree
public import Mathlib.Geometry.Manifold.Instances.Sphere

/-! # Sharp Pach families for compact manifolds with zero top-class pullback

For a compact connected topological manifold, the actual mod-two diagonal class and
fundamental class discharge the geometric hypotheses of the supported-diagonal
criterion. It therefore suffices for the pullback of the unique nonzero top
cohomology class to vanish. Products of two positive-dimensional spheres, including
the torus, give unconditional examples.
-/

@[expose] public section
noncomputable section
namespace TopComb.TopologicalPach

open CategoryTheory MonoidalCategory Module TauCeti Real Finset Metric
open TopComb.Postnikov (H pull)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

/-- For a compact connected topological manifold without boundary, a map from the
colorful join has a sharply sized Pach family whenever it kills the unique nonzero
mod-two top class. No diagonal class, orientability, or triangulation is assumed. -/
theorem compactManifold_sharp_pach_of_top_pullback_zero
    {M E : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
    {d : ℕ} (hd : finrank ℝ E = d) (hd2 : 2 ≤ d) (x : M) :
    ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) [NeZero n]
      (f : C((complex d n).Realization, M)),
      pull f K₂ d (modTwoTopClass hd x) = 0 →
      ∃ (p : M) (s : ℕ), c * (log n) ^ ((d-1:ℕ):ℝ)⁻¹ ≤ s ∧
        ∃ P : Fin (d+1) → Finset (Fin n), (∀ i, #(P i) = s) ∧
          ∀ a : Fin (d+1) → Fin n, (∀ i, a i ∈ P i) →
            ∃ z, z.val.support ⊆ transversal a ∧ f z = p := by
  obtain ⟨D, m, _, hs⟩ := exists_normalized_manifold_diagonal (B := M) hd (by omega)
  exact sharp_pach_of_supported_diagonal_one_class hd2 D m hs (modTwoTopClass hd x)
    (fun v hv => modTwoTopClass_unique hd x v hv)

private theorem connectedSpace_positiveSphere (a : ℕ) :
    ConnectedSpace (TopCat.sphere.{0} (a+1)) := by
  have h : (1 : Cardinal) < Module.rank ℝ (EuclideanSpace ℝ (Fin (a+1+1))) := by
    rw [← Module.finrank_eq_rank]
    have hn : 1 < Module.finrank ℝ (EuclideanSpace ℝ (Fin (a+1+1))) := by simp
    exact_mod_cast hn
  have hc := isConnected_sphere h 0 (show (0 : ℝ) ≤ 1 by norm_num)
  exact Homeomorph.ulift.connectedSpace_iff.2 (isConnected_iff_connectedSpace.1 hc)

/-- The sharp Pach lower bound for every product of two positive-dimensional spheres. -/
theorem positiveSphereProduct_sharp_pach_equal (a b : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) [NeZero n]
      (f : C((complex ((a+1)+(b+1)) n).Realization,
        (TopCat.sphere.{0} (a+1) ⊗ TopCat.sphere.{0} (b+1) : TopCat))),
      ∃ (p : (TopCat.sphere.{0} (a+1) ⊗ TopCat.sphere.{0} (b+1) : TopCat))
        (s : ℕ), c * (log n) ^ ((((a+1)+(b+1))-1:ℕ):ℝ)⁻¹ ≤ s ∧
        ∃ P : Fin (((a+1)+(b+1))+1) → Finset (Fin n), (∀ i, #(P i) = s) ∧
          ∀ v : Fin (((a+1)+(b+1))+1) → Fin n, (∀ i, v i ∈ P i) →
            ∃ x, x.val.support ⊆ transversal v ∧ f x = p := by
  let S := TopCat.sphere.{0} (a+1)
  let T := TopCat.sphere.{0} (b+1)
  let A := EuclideanSpace ℝ (Fin (a+1))
  let B := EuclideanSpace ℝ (Fin (b+1))
  let M := (S ⊗ T : TopCat)
  let : T2Space S := inferInstanceAs
    (T2Space (ULift.{0} (Metric.sphere (0 : EuclideanSpace ℝ (Fin (a+1+1))) 1)))
  let : T2Space T := inferInstanceAs
    (T2Space (ULift.{0} (Metric.sphere (0 : EuclideanSpace ℝ (Fin (b+1+1))) 1)))
  let : CompactSpace S := inferInstanceAs
    (CompactSpace (ULift.{0} (Metric.sphere (0 : EuclideanSpace ℝ (Fin (a+1+1))) 1)))
  let : CompactSpace T := inferInstanceAs
    (CompactSpace (ULift.{0} (Metric.sphere (0 : EuclideanSpace ℝ (Fin (b+1+1))) 1)))
  let : ConnectedSpace S := connectedSpace_positiveSphere a
  let : ConnectedSpace T := connectedSpace_positiveSphere b
  let : ChartedSpace A S := Homeomorph.ulift.symm.chartedSpace
  let : ChartedSpace B T := Homeomorph.ulift.symm.chartedSpace
  let : ChartedSpace (A × B) M := prodChartedSpace A S B T
  let : T2Space M := inferInstanceAs (T2Space (S × T))
  let : CompactSpace M := inferInstanceAs (CompactSpace (S × T))
  let : ConnectedSpace M := inferInstanceAs (ConnectedSpace (S × T))
  have hd : finrank ℝ (A × B) = (a+1)+(b+1) := by
    rw [finrank_prod]
    simp [A, B]
  obtain ⟨p⟩ : Nonempty M := inferInstance
  obtain ⟨c, hc, h⟩ := compactManifold_sharp_pach_of_top_pullback_zero hd (by omega) p
  refine ⟨c, hc, fun n _ f => h n f ?_⟩
  have he : (a+1)+(b+1) = (b+1)+(a+1) := Nat.add_comm _ _
  generalize hp : modTwoTopClass hd p = u
  -- Match the order of the sphere-product slant degree.
  exact (show ∀ j, j = (b+1)+(a+1) → ∀ v : H M K₂ j, pull f K₂ j v = 0 by
    intro j hj
    subst j
    exact pull_sphereProduct_of_complex_eq_zero (a := a) (b := b) f)
      _ he u

/-- The torus has the linear-in-logarithm Pach lower bound. -/
theorem torus_sharp_pach_equal :
    ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) [NeZero n]
      (f : C((complex 2 n).Realization, (TopCat.sphere.{0} 1 ⊗ TopCat.sphere.{0} 1 : TopCat))),
      ∃ (p : (TopCat.sphere.{0} 1 ⊗ TopCat.sphere.{0} 1 : TopCat))
        (s : ℕ), c * log n ≤ s ∧
        ∃ P : Fin 3 → Finset (Fin n), (∀ i, #(P i) = s) ∧
          ∀ a : Fin 3 → Fin n, (∀ i, a i ∈ P i) →
            ∃ x, x.val.support ⊆ transversal a ∧ f x = p := by
  simpa using positiveSphereProduct_sharp_pach_equal 0 0

end TopComb.TopologicalPach

module

public import TopComb.TopologicalPach.PachNonsphere
public import TopComb.Manifold.TopologicalSurface.Double
public import TopComb.Cech.DoubleCoverSimplyConnected
public import TauCeti.AlgebraicTopology.Sphere.SimplyConnected
public import DifferentialGeometry.Topology.HighDimensional.PoincareHighDim

/-! # The nonsphere Pach theorem in dimensions covered by sphere recognition

The topological classification of compact surfaces proves the Poincaré
implication in dimension two. The vendored topological Poincaré theorem
proves it in dimensions at least five. Neither requires a PL or smooth
structure. Consequently the sharp nonsphere bound is unconditional in these
dimensions, and only the Poincaré implication in dimensions three and four
remains an explicit input for the all-dimensional theorem.
-/

@[expose] public section
noncomputable section

open Metric Set Topology TauCeti
open scoped ContinuousMap

namespace TopComb.TopologicalPach

/-- A Hausdorff topological two-manifold homotopy equivalent to `S²` is homeomorphic to it. -/
theorem poincare_two_topological {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
    (e : M ≃ₕ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    Nonempty (M ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  have := DifferentialGeometry.Topology.compactSpace_of_homotopyEquiv_sphere e
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    TauCeti.simplyConnectedSpace_sphere_euclideanSpace (n := 2) (by decide)
  have := e.simplyConnectedSpace
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) M
  have hloc : Cech.IsLocallyEuclidean 2 M := Cech.isLocallyEuclidean_of_chartedSpace
  obtain ⟨hM, hb⟩ := Surface.isManifoldWithBoundaryOfDim_of_planeCharts (fun x => by
    obtain ⟨φ, hφ, ⟨y, hy⟩⟩ := Cech.isLocallyEuclidean_iff.1 hloc x
    let k : ℂ ≃ₜ EuclideanSpace ℝ (Fin 2) := Complex.orthonormalBasisOneI.repr.toHomeomorph
    exact ⟨φ ∘ k, hφ.comp k.isOpenEmbedding, ⟨k.symm y, by simpa using hy⟩⟩)
  rcases Surface.disk_or_sphere_of_trivialDoubleCovers hM
    (Cech.trivialDoubleCoversOn_univ_of_simplyConnected M) with ⟨⟨f⟩⟩ | hs
  · exact absurd hb (Surface.manifoldBoundary_nonempty_of_disk hM f).ne_empty
  · exact hs

variable {M : Type} [TopologicalSpace M] [T2Space M] [ConnectedSpace M]

/-- The sharp topological Pach bound for every nonspherical Hausdorff two-manifold. -/
theorem sharp_pach_of_not_sphere_two [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
    (hn : ¬Nonempty (M ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) : SharpPach 2 M :=
  sharp_pach_of_not_sphere_of_poincare (by decide) (fun ⟨e⟩ => poincare_two_topological e) hn

/-- The sharp topological Pach bound for every nonspherical Hausdorff manifold of dimension ≥ 5. -/
theorem sharp_pach_of_not_sphere_high_dim {d : ℕ} [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
    (hd : 5 ≤ d) (hn : ¬Nonempty (M ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (d+1))) 1)) :
    SharpPach d M :=
  sharp_pach_of_not_sphere_of_poincare (by omega)
    (fun ⟨e⟩ => DifferentialGeometry.Topology.poincare_high_dim_topological hd e) hn

/-- The original nonsphere theorem, with Poincaré needed only in dimensions three and four. -/
theorem sharp_pach_of_not_sphere_of_low_dim_poincare {d : ℕ}
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] (hd : 2 ≤ d)
    (hPC : (d = 3 ∨ d = 4) → Nonempty (M ≃ₕ sphere (0 : EuclideanSpace ℝ (Fin (d+1))) 1) →
      Nonempty (M ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (d+1))) 1))
    (hn : ¬Nonempty (M ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (d+1))) 1)) : SharpPach d M := by
  by_cases h2 : d = 2
  · subst d
    exact sharp_pach_of_not_sphere_two hn
  by_cases h5 : 5 ≤ d
  · exact sharp_pach_of_not_sphere_high_dim h5 hn
  exact sharp_pach_of_not_sphere_of_poincare hd (hPC (by omega)) hn

end TopComb.TopologicalPach

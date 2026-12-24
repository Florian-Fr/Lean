module

public import TopComb.Homotopy.ManifoldCWType
public import TopComb.TransformationGroups.SigmaHomology.ManifoldHomology
import DifferentialGeometry.Topology.HighDimensional.PoincareHighDim
import PaperLib.AlgebraicTopology.Sphere.MooreBouquet

/-!
# Simply connected closed manifolds with the homology of a sphere

A simply connected closed manifold with the integral homology of `Sⁿ`, `n ≥ 2`, is homotopy
equivalent to `Sⁿ`, and for `n ≥ 5` it is homeomorphic to `Sⁿ` by the topological Poincaré theorem.
Homology `TopComb.IntegralHomology` is integral singular homology, and `Sⁿ` is the unit sphere of
`ℝⁿ⁺¹`.

* `TopComb.nonempty_homotopyEquiv_sphere_of_homology`: the homotopy equivalence for simply connected
  spaces of CW type, by the theorems of Hurewicz and Whitehead;
* `TopComb.nonempty_homotopyEquiv_sphere_of_manifold`: the homotopy equivalence for closed
  manifolds, which have CW type by `TopComb.cwType_of_chartedSpace`;
* `TopComb.nonempty_homeomorph_sphere_of_homology`: the homeomorphism for `n ≥ 5`;
* `TopComb.homology_of_isIntCohomologySphere`: a closed manifold which is an integral Čech
  cohomology sphere has the integral homology of a sphere, by Poincaré duality;
* `TopComb.nonempty_homeomorph_sphere_of_isIntCohomologySphere`: a simply connected closed
  `n`-manifold, `n ≥ 5`, which is an integral Čech cohomology `n`-sphere is homeomorphic to `Sⁿ`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits AlgebraicTopology Metric
open scoped ContinuousMap Manifold

namespace TopComb

/-- **Recognition of homotopy spheres**: a simply connected space of CW type with the integral
homology of `S^d`, `d ≥ 2`, is homotopy equivalent to `S^d`. -/
theorem nonempty_homotopyEquiv_sphere_of_homology {X : Type} [TopologicalSpace X]
    [SimplyConnectedSpace X] [TauCeti.CWType X] {d : ℕ} (hd : 2 ≤ d)
    (h₀ : ∀ q, q ≠ 0 → q ≠ d → Subsingleton (IntegralHomology q X))
    (h : Nonempty (IntegralHomology d X ≃+ ℤ)) :
    Nonempty (X ≃ₕ sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) := by
  obtain ⟨e⟩ := h
  have hzero (k : ℕ) (hk : 2 ≤ k) (hkd : k ≠ d) :
      IsZero (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ ℤ)).obj
        (TopCat.of X)) :=
    have : Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of X)) := h₀ k (by omega) hkd
    ModuleCat.isZero_of_subsingleton _
  let e' : (((singularHomologyFunctor (ModuleCat.{0} ℤ) d).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of X)) ≃+ ℤ := e
  obtain ⟨a⟩ := TopCat.nonempty_homotopyEquiv_sphereBouquet_of_fintype hd hzero
    (e'.toIntLinearEquiv.trans (Finsupp.uniqueLinearEquiv ℤ ℤ ()).symm)
  obtain ⟨-, ⟨b⟩⟩ := TopCat.nonempty_homotopyEquiv_sphere_sphereBouquet_one hd
  rw [Fintype.card_unit] at a
  let u : TopCat.sphere.{0} d ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 := Homeomorph.ulift
  exact ⟨a.trans (b.symm.trans u.toHomotopyEquiv)⟩

section Manifold

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] {n : ℕ}

/-- **Simply connected closed homology spheres are homotopy spheres**: a simply connected closed
`n`-manifold, `n ≥ 2`, with the integral homology of `Sⁿ` is homotopy equivalent to `Sⁿ`. -/
theorem nonempty_homotopyEquiv_sphere_of_manifold [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [SimplyConnectedSpace M] (hn : 2 ≤ n)
    (h₀ : ∀ q, q ≠ 0 → q ≠ n → Subsingleton (IntegralHomology q M))
    (h : Nonempty (IntegralHomology n M ≃+ ℤ)) :
    Nonempty (M ≃ₕ sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
  have := cwType_of_chartedSpace (𝓡 n) M
  nonempty_homotopyEquiv_sphere_of_homology hn h₀ h

/-- **The Poincaré theorem for homology spheres**: a simply connected closed topological
`n`-manifold, `n ≥ 5`, with the integral homology of `Sⁿ` is homeomorphic to `Sⁿ`. -/
theorem nonempty_homeomorph_sphere_of_homology [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [SimplyConnectedSpace M] (hn : 5 ≤ n)
    (h₀ : ∀ q, q ≠ 0 → q ≠ n → Subsingleton (IntegralHomology q M))
    (h : Nonempty (IntegralHomology n M ≃+ ℤ)) :
    Nonempty (M ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) := by
  obtain ⟨e⟩ := nonempty_homotopyEquiv_sphere_of_manifold (by omega) h₀ h
  exact DifferentialGeometry.Topology.poincare_high_dim_topological hn e

/-- **Integral cohomology spheres have the homology of a sphere**: let `M` be a connected closed
`n`-manifold, `n ≥ 2`, which is an integral Čech cohomology `n`-sphere. Then `H_q(M; ℤ) = 0` for
`q ≠ 0, n`, and `H_n(M; ℤ) ≅ ℤ`. -/
theorem homology_of_isIntCohomologySphere [ConnectedSpace M] (hn : 2 ≤ n)
    (hM : Cech.IsLocallyEuclidean n M) (hS : Cech.IsIntCohomologySphere M n) :
    (∀ q, q ≠ 0 → q ≠ n → Subsingleton (IntegralHomology q M)) ∧
      Nonempty (IntegralHomology n M ≃+ ℤ) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h₁ := (hS.isModCohomologySphere 2).subsingleton_of_ne one_ne_zero (by omega : 1 ≠ n)
  refine ⟨fun q h₀ hq => ?_, ?_⟩
  · obtain hlt | hgt := lt_or_gt_of_ne hq
    · obtain ⟨e⟩ := nonempty_cohomology_equiv_integralHomology hM h₁ (Nat.sub_add_cancel hlt.le)
      have := hS.subsingleton (i := n - q) (by omega) (by omega)
      exact e.symm.toEquiv.subsingleton
    · exact subsingleton_integralHomology_of_lt hM hgt
  · obtain ⟨e⟩ := nonempty_cohomology_equiv_integralHomology hM h₁ (Nat.zero_add n)
    obtain ⟨f⟩ := Cech.nonempty_intCohomology_zero_equiv (X := M)
    exact ⟨e.symm.trans f.toAddEquiv⟩

/-- **The Poincaré theorem for integral cohomology spheres**: a simply connected compact Hausdorff
space which is locally Euclidean of dimension `n ≥ 5` and an integral Čech cohomology `n`-sphere is
homeomorphic to `Sⁿ`. -/
theorem nonempty_homeomorph_sphere_of_isIntCohomologySphere [SimplyConnectedSpace M] (hn : 5 ≤ n)
    (hM : Cech.IsLocallyEuclidean n M) (hS : Cech.IsIntCohomologySphere M n) :
    Nonempty (M ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) := by
  let _ := (nonempty_chartedSpace_of_isLocallyEuclidean hM).some
  obtain ⟨h₀, h⟩ := homology_of_isIntCohomologySphere (by omega) hM hS
  exact nonempty_homeomorph_sphere_of_homology hn h₀ h

end Manifold

end TopComb

module

public import TopComb.Cohomology.Projective.Symplectic
public import TopologicalFLM.Aspherical
public import TauCeti.Geometry.Symplectic.Manifold.Volume
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Positivity
public import TauCeti.Geometry.Manifold.DeRham.PoincarePairing
public import TopComb.Cohomology.DeRham.Symplectic
public import TopologicalFLM.GeometricPowers

/-! The symplectic orientation makes the normalized top wedge power positive.
Stokes' theorem then detects the top power in ordinary de Rham cohomology. -/

public section
noncomputable section
namespace TopologicalFLM.Geometry
open TopComb TopComb.Geometry

open TauCeti
open scoped ContDiff Manifold

variable {m : ℕ} {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [Nonempty X] [ChartedSpace (Eu m) X] [IsManifold 𝓘(ℝ, Eu m) ∞ X]
  {σ : SmoothTwoForm 𝓘(ℝ, Eu m) X}

/-- The vertex bound for a closed symplectic manifold, with the comparison to singular
cohomology as its only cohomological hypothesis. -/
theorem symplectic_vertices_of_deRham_comparison {V : Type} [Fintype V] (K : AbstractSimplicialComplex V)
    (D : DeRhamCupComparison m X) (h : σ.IsSymplectic) (e : ContinuousMap.HomotopyEquiv K.Realization X) :
    Postnikov.Estimates 2 (2*m) (Fintype.card V) :=
  cohomologically_symplectic K m e (symplectic_singular_powers D h)

/-- In real dimension two the mod-two top class suffices for the symplectic vertex bound
on every nonempty closed surface. -/
theorem closed_surface_vertices {S V : Type} [TopologicalSpace S] [T2Space S]
    [CompactSpace S] [Nonempty S] [ChartedSpace (Eu 1) S] [Fintype V] (K : AbstractSimplicialComplex V)
    (e : ContinuousMap.HomotopyEquiv K.Realization S) : Postnikov.Estimates 2 2 (Fintype.card V) := by
  let M := Postnikov.hom S 2
  obtain ⟨x,hx⟩ : ∃ x : Postnikov.H S M 2, x ≠ 0 := by
    exact (congrArg (fun d => ∃ x : Postnikov.H S (Postnikov.hom S d) d, x ≠ 0)
      (show Module.finrank ℝ (Eu 1) = 2 from symplectic_model_finrank 1)).mp (Postnikov.top_class S (Eu 1))
  have hp := Postnikov.pull_ne e hx
  have hn := Postnikov.nodes K (by decide : 0 < 2) hp
  obtain ⟨Z,j,_,_,hj⟩ := Postnikov.cohomology_surj K (r := 2) hn
  obtain ⟨y,hy⟩ := hj (ZMod 2) _ M 2 le_rfl (Postnikov.pull e.toFun M 2 x)
  apply Postnikov.estimates hn (le_of_not_gt (fun hd => ?_))
  have : Subsingleton (Postnikov.H Z.set M 2) := ModuleCat.subsingleton_of_isZero
    (TauCeti.isZero_singularCohomology_of_isEmpty_cell_gt Z.set _ M Z.dim hd)
  exact hp (hy.symm.trans ((congrArg (Postnikov.pull j M 2) (Subsingleton.elim y 0)).trans (map_zero _)))

end TopologicalFLM.Geometry

module

public import TopComb.Cohomology.DeRham.SmoothSingular
public import TopologicalFLM.SymplecticVolume
public import TauCeti.Geometry.Manifold.SmoothSingular.DeRham
import TopComb.Cohomology.DeRham.Theorem
import TopComb.Cohomology.DeRham.WedgeIntegration
import TauCeti.Algebra.Homology.ModuleCat.Basic
import TauCeti.Algebra.Homology.ShortComplex.PreservesHomology
import TauCeti.AlgebraicTopology.SimplicialSet.Cochains.IntegralComparison
import TauCeti.Algebra.Homology.HomologicalComplex.Basic
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import TopComb.Cohomology.DeRham.SingularComparison
public import TopologicalFLM.GeometricPowers

/-! Integration on smooth simplices defines a map to ordinary real singular
cohomology. We transport it to the integral-chain convention used for cup
products in the vertex estimates. The transported map takes wedge products to
cup products (`deRhamToSingular_wedge`). Hence the top wedge power of a
symplectic form gives a nonzero cup power, and closed symplectic manifolds
satisfy the vertex estimate (`symplectic_vertices`). -/

public section
noncomputable section
namespace TopologicalFLM.Geometry
open TopComb TopComb.Geometry
open CategoryTheory Limits HomologicalComplex TauCeti
open scoped Manifold ContDiff Simplicial
attribute [local instance 1500] ModuleCat.instLinear

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) (M : Type) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [LocallyCompactSpace M] [SecondCountableTopology M]


section Symplectic

variable {j : ℕ} {X V : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [Nonempty X]
  [ChartedSpace (Eu (j+1)) X] [IsManifold 𝓘(ℝ,Eu (j+1)) ∞ X] [Fintype V]

/-- **Closed symplectic manifolds.** A finite simplicial complex homotopy equivalent to a closed
symplectic manifold of dimension `2(j + 1)` satisfies the vertex estimate with `p = 2` and
`n = 2(j + 1)`: the `(j + 1)`-st cup power of the class of the symplectic form is nonzero. -/
theorem symplectic_vertices (K : AbstractSimplicialComplex V)
    (σ : SmoothTwoForm 𝓘(ℝ,Eu (j+1)) X) (h : σ.IsSymplectic)
    (e : ContinuousMap.HomotopyEquiv K.Realization X) :
    Postnikov.Estimates 2 (2*(j+1)) (Fintype.card V) := by
  let : SecondCountableTopology X := ChartedSpace.secondCountable_of_sigmaCompact (Eu (j+1)) X
  let J := 𝓘(ℝ,Eu (j+1))
  let α : closedForms J X 2 := ⟨σ,(mem_closedForms _ _).2 ((SmoothForm.isClosed_def _).1 h.isClosed)⟩
  have power := posPower_deRhamToSingular J X α j (wedgePow_mem_closedForms J X α j)
  apply cohomologically_symplectic K (j+1) e
  intro l hl
  obtain rfl : j=l := by omega
  refine ⟨deRhamToSingular J X 2 (deRhamCohomology.mk J 2 α), fun hz => ?_⟩
  rw [power,deRhamToSingular_eq_zero_iff] at hz
  exact symplectic_top_deRham_ne_zero (Nat.succ_pos _) h.isNondegenerate
    ((DeRham.integration_bijective J _).1 (hz.trans (map_zero _).symm))

end Symplectic
end TopologicalFLM.Geometry

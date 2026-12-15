module

public import GHSpheres.Rips
public import TopComb.Rips.Critical.GeoSphere
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Cone

@[expose] public section

/-!
# The Vietoris–Rips complex of the sphere at its diameter

If every two points of `X` are at distance at most `r`, every nonempty finite subset of `X` is a
simplex of `VR(X; r)`: the complex is a simplex, a cone with apex any point of `X`, so its
realization is contractible (`contractibleSpace_ripsComplex_of_forall_dist_le`). Since `π` is the
diameter of `Sⁿ` with the geodesic metric, `VR(Sⁿ; π)` is contractible
(`contractibleSpace_ripsComplex_pi`), as stated in §5 of arXiv:2301.00246.
-/

noncomputable section
namespace GHSpheres

open AbstractSimplicialComplex TopComb.Rips

/-- If all distances in a nonempty space `X` are at most `r`, then `VR(X; r)` is contractible. -/
theorem contractibleSpace_ripsComplex_of_forall_dist_le (X : Type*) [PseudoMetricSpace X]
    [Nonempty X] {r : ℝ} (hr : 0 ≤ r) (h : ∀ x y : X, dist x y ≤ r) :
    ContractibleSpace (ripsComplex X hr).Realization := by
  classical
  obtain ⟨v⟩ := ‹Nonempty X›
  have hc : PreAbstractSimplicialComplex.IsCone (ripsComplex X hr).toPreAbstractSimplicialComplex
      v :=
    ⟨(ripsComplex X hr).singleton_mem v,
      fun σ _ => ⟨Finset.insert_nonempty _ _, fun x _ y _ => h x y⟩⟩
  exact contractibleSpace_realization_of_isCone hc

/-- §5 of arXiv:2301.00246: since `π` is the diameter of `Sⁿ`, the Vietoris–Rips complex
`VR(Sⁿ; π)` is contractible. -/
theorem contractibleSpace_ripsComplex_pi (n : ℕ) :
    ContractibleSpace (ripsComplex (GeoSphere n) Real.pi_pos.le).Realization :=
  contractibleSpace_ripsComplex_of_forall_dist_le _ _ GeoSphere.dist_le_pi

end GHSpheres

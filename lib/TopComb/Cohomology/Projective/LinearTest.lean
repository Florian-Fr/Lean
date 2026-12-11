module

public import TopComb.Cohomology.Projective.LineProjection
public import TopComb.Homotopy.GrassmannStability
import all TauCeti.Topology.Algebra.Projectivization

public section

/-!
# Projectivized linear injections

The projectivization of a complex linear injection is three-connected
when the source has dimension at least two.

From the formalization of arXiv:2609.10402 (`papers/2609.10402`):
`TopologicalFLM/ProjectiveLinearTest.lean`.
-/

noncomputable section
namespace TopComb.Geometry
open TauCeti Projectivization ContinuousMap
open scoped LinearAlgebra.Projectivization

variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]

def projectiveLinear (f : V →ₗ[ℂ] W) (hf : Function.Injective f) : C(ℙ ℂ V,ℙ ℂ W) :=
  ⟨map f hf,continuous_map hf f.continuous_of_finiteDimensional⟩

private theorem iso_connected {N M : ℕ} (L : ComplexEuclidean N →ₗᵢ[ℂ] ComplexEuclidean M)
    (hN : 1<N) (hNM : N<M) : (projectiveLinear L.toLinearMap L.injective).IsNConnected 3 := by
  let e := (euclideanLinesHomeomorph N).toHomotopyEquiv
  let h := (euclideanLinesHomeomorph M).symm.toHomotopyEquiv
  have eq : projectiveLinear L.toLinearMap L.injective = h.toFun.comp ((grassmannIsometricMap L 1).comp e.toFun) := by
    ext p : 1
    apply (euclideanLinesHomeomorph M).injective
    change euclideanLinesHomeomorph M (map L.toLinearMap L.injective p) = euclideanLinesHomeomorph M
      ((euclideanLinesHomeomorph M).symm (grassmannIsometricMap L 1 (euclideanLinesHomeomorph N p)))
    rw [Homeomorph.apply_symm_apply]
    apply finiteGrassmannian.toEuclidean_injective
    rw [euclideanLinesHomeomorph_plane,grassmannIsometricMap_toEuclidean,euclideanLinesHomeomorph_plane]
    induction p using ind with | h v hv =>
      simp [map_mk,submodule_mk,Submodule.map_span]
  rw [eq]
  exact (h.isWeakHomotopyEquivalence.isNConnected 3).comp
    (((complex_grassmannian_inclusion_connected L hN hNM).mono (by omega)).comp
      (e.isWeakHomotopyEquivalence.isNConnected 3))

/-- Restriction along the projectivization of any complex linear injection
from `ℂⁿ`, `n ≥ 2`, induces an isomorphism in degree two. -/
theorem projective_linear_connected {N : ℕ} (f : ComplexEuclidean N →ₗ[ℂ] W)
    (hf : Function.Injective f) (hN : 1<N) : (projectiveLinear f hf).IsNConnected 3 := by
  let M := Module.finrank ℂ W
  obtain ⟨e'⟩ : Nonempty (W ≃ₗ[ℂ] ComplexEuclidean M) :=
    FiniteDimensional.nonempty_linearEquiv_iff_finrank_eq.mpr (by simp [M,ComplexEuclidean])
  let e := e'.toContinuousLinearEquiv
  let F := e.toLinearMap.comp f
  have hF : Function.Injective F := e.injective.comp hf
  have dim : Module.finrank ℂ F.range = N := by
    rw [LinearMap.finrank_range_of_inj hF]; simp [ComplexEuclidean]
  have hNM : N ≤ M := by
    have hh := Submodule.finrank_le F.range
    simpa only [dim,ComplexEuclidean,finrank_euclideanSpace_fin] using hh
  rcases hNM.eq_or_lt with h | h
  · have bij := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (f := f) (by simpa [ComplexEuclidean,M] using h)).mp hf
    let φ := (LinearEquiv.ofBijective f ⟨hf,bij⟩).toContinuousLinearEquiv.mapProjectivization
    exact φ.toHomotopyEquiv.isWeakHomotopyEquivalence.isNConnected 3
  · let R := ((stdOrthonormalBasis ℂ F.range).reindex (finCongr dim)).repr
    let J := F.range.subtypeₗᵢ.comp R.symm.toLinearIsometry
    let d := ((LinearEquiv.ofInjective F hF).trans R.toLinearEquiv).toContinuousLinearEquiv
    let φ := d.mapProjectivization.toHomotopyEquiv
    let ψ := e.symm.mapProjectivization.toHomotopyEquiv
    have eq : projectiveLinear f hf = ψ.toFun.comp ((projectiveLinear J.toLinearMap J.injective).comp φ.toFun) := by
      ext p : 1
      induction p using ind with | h v hv =>
        change mk ℂ (f v) _ = mk ℂ (e.symm (J (d v))) _
        have hh : J (d v) = F v := congrArg Subtype.val (R.symm_apply_apply ((LinearEquiv.ofInjective F hF) v))
        apply (mk_eq_mk_iff' ℂ _ _ _ _).mpr
        exact ⟨1,by rw [one_smul,hh]; exact e.symm_apply_apply (f v)⟩
    rw [eq]
    exact (ψ.isWeakHomotopyEquivalence.isNConnected 3).comp
      ((iso_connected J hN h).comp (φ.isWeakHomotopyEquivalence.isNConnected 3))

end TopComb.Geometry

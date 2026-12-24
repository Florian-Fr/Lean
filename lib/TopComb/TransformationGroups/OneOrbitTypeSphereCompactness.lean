module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Noncompact
public import TopComb.Cech.HomeomorphVanishing
public import TopComb.Cech.ManifoldSingularIso
public import TopComb.Volovikov.FieldAcyclic
public import TopComb.TransformationGroups.OneOrbitTypeSphere

/-!
# Manifolds that are rational cohomology spheres are compact

`TopComb.compactSpace_of_isRatCohomologySphere`: a connected, second countable `n`-manifold which
is a rational Čech cohomology `n`-sphere is compact, as the homology spheres of Theorem IV.6.1 of
G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972), p. 196. For a
noncompact connected `n`-manifold `Hₙ(M; ℚ) = 0`, hence `Hⁿ(M; ℚ) = 0`, and Čech and singular
cohomology agree on manifolds.
-/

@[expose] public section

noncomputable section

open Set Topology CategoryTheory TopComb.Cech Module

namespace TopComb

universe u

/-- **Top rational cohomology of a noncompact manifold vanishes**: `Ȟⁿ(M; ℚ) = 0` for a connected,
noncompact, second countable `n`-manifold `M`, `n ≥ 1`. -/
theorem subsingleton_cohomology_of_noncompactSpace {M : Type u} [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [ConnectedSpace M] [NoncompactSpace M] {m : ℕ}
    [ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) M] :
    Subsingleton (cohomology PUnit.{1} M ∅ (Smith.fieldCoeff.{0, u} ℚ) (m + 1)) := by
  have := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin (m + 1))) M
  -- a homeomorphic space in the lowest universe
  obtain ⟨f, hf⟩ := TopologicalSpace.exists_embedding_l_infty M
  let e : M ≃ₜ range f := hf.toHomeomorph
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) (range f) :=
    { atlas := range fun y => e.symm.toOpenPartialHomeomorph.trans (chartAt _ (e.symm y))
      chartAt := fun y => e.symm.toOpenPartialHomeomorph.trans (chartAt _ (e.symm y))
      mem_chart_source := fun y => by simp
      chart_mem_atlas := fun y => ⟨y, rfl⟩ }
  have := e.symm.isEmbedding.secondCountableTopology
  have : ConnectedSpace (range f) := e.surjective.connectedSpace e.continuous
  have : NoncompactSpace (range f) :=
    not_compactSpace_iff.1 fun _ => not_compactSpace_iff.2 ‹NoncompactSpace M› e.symm.compactSpace
  have := isIso_cechToSingular_of_chartedSpace (X := range f) ℚ (ModuleCat.of ℚ ℚ)
    (EuclideanSpace ℝ (Fin (m + 1))) (m + 1)
  have hD : Subsingleton (singularCohomologyOf (TopCat.of (range f)) ℚ (ModuleCat.of ℚ ℚ)
      (m + 1)) := (Volovikov.isZero_singularHomology_iff_subsingleton_singularCohomology ℚ
    (TopCat.of (range f)) (m + 1)).1 (TauCeti.isZero_singularHomology_of_noncompactSpace
      (M := range f) (ModuleCat.of ℚ ℚ) (E := EuclideanSpace ℝ (Fin (m + 1)))
      finrank_euclideanSpace_fin le_rfl)
  have hC : Subsingleton (cohomology PUnit.{1} (range f) ∅ (ModuleCat.of ℚ ℚ) (m + 1)) :=
    (asIso (cechToSingular (TopCat.of (range f)) ℚ (ModuleCat.of ℚ ℚ)
      (m + 1))).toLinearEquiv.toEquiv.subsingleton
  exact subsingleton_cohomology_succ_of_homeomorph e (ULift.moduleEquiv : ULift.{u} ℚ ≃ₗ[ℚ] ℚ) hC

/-- **Rational homology spheres are compact**: a connected, second countable `n`-manifold which is
a rational Čech cohomology `n`-sphere is compact. -/
theorem compactSpace_of_isRatCohomologySphere {M : Type u} [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [ConnectedSpace M] {n : ℕ}
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] (hS : IsRatCohomologySphere M n) :
    CompactSpace M := by
  by_contra hM
  have := not_compactSpace_iff.1 hM
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (pos_of_isRatCohomologySphere hS).ne'
  have h := hS (m + 1)
  have := subsingleton_cohomology_of_noncompactSpace (M := M) (m := m)
  rw [rankENat_eq_zero] at h
  simp at h

end TopComb

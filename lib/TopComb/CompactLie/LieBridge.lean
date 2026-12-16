module

public import TopComb.CompactLie.Orthogonal
public import TauCeti.Geometry.Manifold.ModelTransport.Interior
public import TauCeti.Geometry.Manifold.Algebra.LieGroup
public import TauCeti.Geometry.Lie.Interior
public import TauCeti.Geometry.Lie.Subgroup.Embedded
public import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra

/-!
# Lie groups as closed subgroups of orthogonal groups

Two models of a finite-dimensional real Lie group appear in the library: Mathlib's smooth
structure `LieGroup I ∞ G` on a group with charts in a model `I` on a finite-dimensional real space
`E`, and PaperLib's property `TopologicalGroup.IsFiniteDimRealLieGroup G` (Hausdorff, with a smooth
Lie group structure for charts in some `ℝᵈ`). This file compares them and proves, for compact
groups, the characterization of Lie groups as the closed subgroups of the orthogonal groups
(Theorem 0.5.1 of G. E. Bredon, *Introduction to Compact Transformation Groups*, Academic Press,
1972) and of the groups without small subgroups (Corollary 0.4.5).

* `isFiniteDimRealLieGroup_of_lieGroup`: a group with a smooth structure `LieGroup I ∞ G` on a
  finite-dimensional model is `IsFiniteDimRealLieGroup`. Charts are transported along a linear
  isomorphism `E ≃ ℝᵈ` and taken off `I` with TauCeti's interior charts, since a Lie group has no
  boundary points.
* `isFiniteDimRealLieGroup_of_isClosed`: a closed subgroup of `O(n)` is a Lie group, by TauCeti's
  closed-subgroup theorem in the group of units of `End(ℝⁿ)`.
* `isFiniteDimRealLieGroup_iff_exists_orthogonal` (Theorem 0.5.1) and
  `hasNoSmallSubgroups_iff_exists_orthogonal` (Corollary 0.4.5).
-/

@[expose] public section

open scoped Manifold ContDiff Topology

namespace TopComb

/-! ### From the smooth structure to the property -/

/-- The identity of `G` as an isomorphism of topological groups onto TauCeti's copy
`BoundarylessModel I G`. -/
private def boundarylessModelEquiv {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (G : Type*) [TopologicalSpace G]
    [Group G] : G ≃ₜ* TauCeti.BoundarylessModel I G where
  toEquiv := Equiv.refl G
  map_mul' _ _ := rfl
  continuous_toFun := continuous_id
  continuous_invFun := continuous_id

/-- **A smooth Lie group structure gives a Lie group**: a group `G` with a smooth Lie group
structure `LieGroup I ∞ G`, modelled on a finite-dimensional real space, is a Hausdorff group with
a smooth Lie group structure for charts in `ℝᵈ`, `d = dim E`. -/
theorem isFiniteDimRealLieGroup_of_lieGroup {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) (G : Type*) [TopologicalSpace G] [ChartedSpace H G] [Group G]
    [LieGroup I ∞ G] : TopologicalGroup.IsFiniteDimRealLieGroup G := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  let d := Module.finrank ℝ E
  let e : E ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
    ContinuousLinearEquiv.ofFinrankEq finrank_euclideanSpace_fin.symm
  let I₁ := I.transContinuousLinearEquiv e
  have : LieGroup I₁ ∞ G := IsLocalDiffeomorph.lieGroup (MonoidHom.id G)
    (ContinuousLinearEquiv.toTransContinuousLinearEquiv I G e).isLocalDiffeomorph
    Function.surjective_id
  have : ContMDiffMul I₁ 1 G := ContMDiffMul.of_le (n := ∞) (by simp)
  have : IsManifold I₁ 1 G := IsManifold.of_le (n := ∞) (by simp)
  have : BoundarylessManifold I₁ G := ContMDiffMul.boundarylessManifold
  let cs := TauCeti.BoundarylessModel.interiorChartedSpace I₁ (M := G)
  have hL : LieGroup (𝓡 d) ∞ (TauCeti.BoundarylessModel I₁ G) :=
    TauCeti.BoundarylessModel.interiorLieGroup I₁
  have : T2Space (TauCeti.BoundarylessModel I₁ G) := inferInstanceAs (T2Space G)
  exact TopologicalGroup.IsFiniteDimRealLieGroup.of_continuousMulEquiv ⟨inferInstance, d, cs, hL⟩
    (boundarylessModelEquiv I₁ G)

/-! ### Closed subgroups of `O(n)` -/

/-- `O(n)` as a subgroup of the group of units of `End(ℝⁿ)`, the general linear group with
Mathlib's Lie group structure. -/
private noncomputable def orthogonalToUnits (n : ℕ) : Matrix.orthogonalGroup (Fin n) ℝ →*
    (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))ˣ :=
  (Units.map (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) : Matrix (Fin n) (Fin n) ℝ →*
    (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)))).comp Unitary.toUnits

private theorem continuous_orthogonalToUnits (n : ℕ) : Continuous (orthogonalToUnits n) := by
  have hL : Continuous (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)) :=
    LinearMap.continuous_of_finiteDimensional
      (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).toAlgEquiv.toLinearMap
  exact Units.isOpenEmbedding_val.isEmbedding.continuous_iff.mpr
    (hL.comp continuous_subtype_val)

private theorem injective_orthogonalToUnits (n : ℕ) : Function.Injective (orthogonalToUnits n) :=
  fun _ _ h => Subtype.ext ((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).injective
    (congrArg Units.val h))

/-- **Closed subgroups of `O(n)` are Lie groups**: a closed subgroup `K` of `O(n)` is
`IsFiniteDimRealLieGroup`. Its image in the general linear group of `ℝⁿ` is compact, hence closed,
and TauCeti's closed-subgroup theorem gives it a smooth Lie group structure. -/
theorem isFiniteDimRealLieGroup_of_isClosed {n : ℕ}
    {K : Subgroup (Matrix.orthogonalGroup (Fin n) ℝ)}
    (hK : IsClosed (K : Set (Matrix.orthogonalGroup (Fin n) ℝ))) :
    TopologicalGroup.IsFiniteDimRealLieGroup K := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK.isCompact
  let ψ := (orthogonalToUnits n).comp K.subtype
  have hψ : Continuous ψ := (continuous_orthogonalToUnits n).comp continuous_subtype_val
  have hinj : Function.Injective ψ :=
    (injective_orthogonalToUnits n).comp Subtype.val_injective
  have hcl : IsClosed (SetLike.coe ψ.range) := by
    rw [MonoidHom.coe_range]; exact (isCompact_range hψ).isClosed
  let I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
  obtain ⟨d⟩ :=
    TauCeti.Lie.nonempty_embeddedLieSubgroupData_lieSubalgebraOfSubgroup_of_isClosed (I := I) hcl
  let _ := d.chartedSpace
  have _ := d.lieGroup
  exact (isFiniteDimRealLieGroup_of_lieGroup
    𝓘(ℝ, (TauCeti.Lie.lieSubalgebraOfSubgroup (I := I) ψ.range).toSubmodule)
      ψ.range).of_continuousMulEquiv
    (ContinuousMonoidHom.equivRangeOfIsEmbedding ⟨ψ, hψ⟩ (hψ.isClosedEmbedding hinj).isEmbedding)

/-! ### Theorem 0.5.1 and Corollary 0.4.5 -/

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [CompactSpace G]

/-- **Theorem 0.5.1**: a compact group is a Lie group if and only if it is isomorphic, as a
topological group, to a closed subgroup of `O(n)` for some `n`. "Lie group" is PaperLib's smooth
`IsFiniteDimRealLieGroup` (the book asks for analytic coordinates, p. 22). See Bredon,
*Introduction to Compact Transformation Groups*, Theorem 0.5.1 (p. 23). -/
theorem isFiniteDimRealLieGroup_iff_exists_orthogonal :
    TopologicalGroup.IsFiniteDimRealLieGroup G ↔
      ∃ (n : ℕ) (K : Subgroup (Matrix.orthogonalGroup (Fin n) ℝ)),
        IsClosed (K : Set (Matrix.orthogonalGroup (Fin n) ℝ)) ∧ Nonempty (G ≃ₜ* K) := by
  refine ⟨fun hG => exists_isClosed_orthogonal_of_hasNoSmallSubgroups hG.hasNoSmallSubgroups, ?_⟩
  rintro ⟨n, K, hK, ⟨e⟩⟩
  exact (isFiniteDimRealLieGroup_of_isClosed hK).of_continuousMulEquiv e

/-- **Corollary 0.4.5**: a compact group has no small subgroups (some neighbourhood of `1`
contains no subgroup other than `{1}`) if and only if it is isomorphic, as a topological group, to
a closed subgroup of `O(n)` for some `n`. See Bredon, *Introduction to Compact Transformation
Groups*, Corollary 0.4.5 (p. 21). -/
theorem hasNoSmallSubgroups_iff_exists_orthogonal :
    TopologicalGroup.HasNoSmallSubgroups G ↔
      ∃ (n : ℕ) (K : Subgroup (Matrix.orthogonalGroup (Fin n) ℝ)),
        IsClosed (K : Set (Matrix.orthogonalGroup (Fin n) ℝ)) ∧ Nonempty (G ≃ₜ* K) := by
  refine ⟨exists_isClosed_orthogonal_of_hasNoSmallSubgroups, ?_⟩
  rintro ⟨n, K, hK, ⟨e⟩⟩
  exact (isFiniteDimRealLieGroup_of_isClosed hK).hasNoSmallSubgroups.of_continuousMulEquiv e

end TopComb

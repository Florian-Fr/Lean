module

public import TauCeti.Geometry.Lie.Subgroup.Quotient
public import PaperLib.Topology.LocallyCompactGroupLie.Basic
import TauCeti.Geometry.Manifold.Submersion.Basic
import TopComb.CompactLie.LieBridge

/-!
# Quotients of Lie groups by closed normal subgroups

The homogeneous space `G/N` of a closed subgroup `N` of a Lie group `G` is a smooth manifold, by
TauCeti's `Subgroup.isManifold_quotientOfIsClosed`. For a normal subgroup `N` the quotient group with
this structure is a Lie group (`lieGroup_quotientOfIsClosed`), of dimension at most the dimension of
`G` (`finrank_quotientModelSpace_le`).
-/

@[expose] public section

open Manifold Module
open scoped ContDiff

namespace TopComb

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {MG : Type*} [TopologicalSpace MG] (I : ModelWithCorners ℝ E MG)
  {G : Type*} [TopologicalSpace G] [ChartedSpace MG G] [Group G] [LieGroup I ∞ G]
  [I.Boundaryless]

/-- **Quotient Lie groups.** For a closed normal subgroup `N` of a Lie group `G`, the quotient group
`G/N` with the smooth structure of the homogeneous space is a Lie group. -/
theorem lieGroup_quotientOfIsClosed {N : Subgroup G} [N.Normal] (hN : IsClosed (N : Set G)) :
    letI := Subgroup.quotientChartedSpaceOfIsClosed I hN
    LieGroup 𝓘(ℝ, Subgroup.QuotientModelSpace I N) ∞ (G ⧸ N) := by
  let _ := Subgroup.quotientChartedSpaceOfIsClosed I hN
  have := Subgroup.isManifold_quotientOfIsClosed (I := I) hN
  have : IsManifold I ∞ G := inferInstance
  have hq := Subgroup.isSubmersion_quotientMk (I := I) hN
  have hs : Function.Surjective (QuotientGroup.mk : G → G ⧸ N) := QuotientGroup.mk_surjective
  have hqq := hq.prodMap hq
  have h1 : ContMDiff (𝓘(ℝ, Subgroup.QuotientModelSpace I N).prod
      𝓘(ℝ, Subgroup.QuotientModelSpace I N)) 𝓘(ℝ, Subgroup.QuotientModelSpace I N) ∞
      (fun p : (G ⧸ N) × (G ⧸ N) => p.1 * p.2) := by
    refine (hqq.contMDiff_comp_iff (hs.prodMap hs) le_rfl).1 ?_
    exact hq.contMDiff.comp (contMDiff_mul I ∞)
  have h2 : ContMDiff 𝓘(ℝ, Subgroup.QuotientModelSpace I N)
      𝓘(ℝ, Subgroup.QuotientModelSpace I N) ∞ (fun p : G ⧸ N => p⁻¹) := by
    refine (hq.contMDiff_comp_iff hs le_rfl).1 ?_
    exact hq.contMDiff.comp (contMDiff_inv I ∞)
  exact { contMDiff_mul := h1, contMDiff_inv := h2 }

/-- The dimension of a homogeneous space of `G` is at most the dimension of `G`. -/
theorem finrank_quotientModelSpace_le {N : Subgroup G} (hN : IsClosed (N : Set G)) :
    finrank ℝ (Subgroup.QuotientModelSpace I N) ≤ finrank ℝ E := by
  have := Subgroup.finrank_quotientModelSpace_add_finrank_lieSubalgebraOfSubgroup I N hN
  omega

/-- The quotient of a compact Lie group by a closed normal subgroup is a compact Lie group. -/
theorem isFiniteDimRealLieGroup_quotient {G : Type*} [Group G] [TopologicalSpace G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) {N : Subgroup G} [N.Normal]
    (hN : IsClosed (N : Set G)) : TopologicalGroup.IsFiniteDimRealLieGroup (G ⧸ N) := by
  obtain ⟨-, d, cs, hd⟩ := hG
  let _ := cs
  have : LieGroup (𝓡 d) ∞ G := hd
  let _ := Subgroup.quotientChartedSpaceOfIsClosed (𝓡 d) hN
  have := lieGroup_quotientOfIsClosed (𝓡 d) hN
  exact isFiniteDimRealLieGroup_of_lieGroup 𝓘(ℝ, Subgroup.QuotientModelSpace (𝓡 d) N) (G ⧸ N)

end TopComb

module

public import TopComb.NonpositiveCurvatureGroups.Preissmann
public import TopComb.GromovHyperbolic.HyperbolicGroups
import TopComb.GromovHyperbolic.NegativeCurvature
import TauCeti.AlgebraicTopology.FundamentalGroup.Homeomorph
import TauCeti.AlgebraicTopology.FundamentalGroup.Product

/-!
# Compact spaces of negative curvature

Let `X` be a compact length space of curvature at most `κ < 0`.

* `isHyperbolicGroup_fundamentalGroup`: the fundamental group of `X` is a hyperbolic group.
* `subsingleton_or_subsingleton_of_homeomorph_prod`: if `X` is homeomorphic to a product `Y × Z`,
  then the fundamental group of `Y` or of `Z` is trivial.

For curvature at most `0` the fundamental group is finitely generated (`fg_fundamentalGroup`).

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, AMS, 2001, Section 8.4.
* A. Preissmann, *Quelques propriétés globales des espaces de Riemann* (1943).
-/

@[expose] public section

open TauCeti Metric TopComb.LengthStructures TopComb.LengthSpaces TopComb.MetricCoverings
open TopComb.GromovHyperbolic TopComb.QuasiIsometries

namespace TopComb.NonpositiveCurvatureGroups

variable {X : Type*} [MetricSpace X] [IsLengthSpace X] [CompactSpace X]

/-- **The fundamental group of a compact length space is finitely generated** if the space is
semilocally simply connected. -/
theorem fg_fundamentalGroup [SemilocallySimplyConnectedSpace X] (x₀ : X) :
    Group.FG (FundamentalGroup X x₀) := by
  obtain ⟨D, hD⟩ := exists_forall_exists_dist_smul_le_universalCover x₀
    (UniversalCover.basepointLift x₀ : UniversalCover x₀)
  exact group_fg_of_finite_displacementSet ⟨D, hD⟩ (finite_displacementSet_universalCover x₀ _)

/-- **The fundamental group of a compact space of negative curvature is hyperbolic** (D. Burago,
Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Section 8.4). The space is a compact
length space of curvature at most `κ < 0`. -/
theorem isHyperbolicGroup_fundamentalGroup {κ : ℝ} (hκ : κ < 0) [CurvatureLE κ X] (x₀ : X) :
    IsHyperbolicGroup (FundamentalGroup X x₀) := by
  have := semilocallySimplyConnectedSpace_of_curvatureLE (X := X) κ
  have := isCATSpace_universalCover x₀ hκ.le
  have := isGromovHyperbolic_of_isCATSpace (X := UniversalCover x₀) hκ
  obtain ⟨D, hD⟩ := exists_forall_exists_dist_smul_le_universalCover x₀
    (UniversalCover.basepointLift x₀ : UniversalCover x₀)
  exact isHyperbolicGroup_of_orbit ⟨D, hD⟩ (finite_displacementSet_universalCover x₀ _)

/-- **A compact space of negative curvature is not a product of two spaces that are not simply
connected**: let `X` be a compact length space of curvature at most `κ < 0` that is homeomorphic to
`Y × Z`. Then the fundamental group of `Y` or the fundamental group of `Z` is trivial. -/
theorem subsingleton_or_subsingleton_of_homeomorph_prod {κ : ℝ} (hκ : κ < 0) [CurvatureLE κ X]
    {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z] (e : X ≃ₜ Y × Z) (y : Y) (z : Z) :
    Subsingleton (FundamentalGroup Y y) ∨ Subsingleton (FundamentalGroup Z z) := by
  let φ : FundamentalGroup X (e.symm (y, z)) ≃* FundamentalGroup Y y × FundamentalGroup Z z :=
    (FundamentalGroup.homeomorphMulEquivOfEq e (e.apply_symm_apply _)).trans
      (FundamentalGroup.prodMulEquiv y z)
  by_contra! h
  obtain ⟨h₁, h₂⟩ := h
  obtain ⟨a, ha⟩ := exists_ne (1 : FundamentalGroup Y y)
  obtain ⟨b, hb⟩ := exists_ne (1 : FundamentalGroup Z z)
  have ha' : φ.symm (a, 1) ≠ 1 := fun h => ha (congrArg Prod.fst (φ.symm.map_eq_one_iff.1 h))
  have hb' : φ.symm (1, b) ≠ 1 := fun h => hb (congrArg Prod.snd (φ.symm.map_eq_one_iff.1 h))
  have hcomm : Commute (φ.symm (a, 1)) (φ.symm (1, b)) := by
    rw [Commute, SemiconjBy, ← map_mul, ← map_mul]
    simp
  obtain ⟨c, ⟨m, hm⟩, n, hn⟩ := exists_mem_zpowers_of_commute_fundamentalGroup hκ hcomm
  simp only at hm hn
  have hn0 : n ≠ 0 := by rintro rfl; exact hb' (by rw [← hn, zpow_zero])
  -- `a ^ n = c ^ (m n) = b ^ m`, so `a ^ n = 1`
  have h1 : φ.symm (a, 1) ^ n = φ.symm (1, b) ^ m := by
    rw [← hm, ← hn, ← zpow_mul, ← zpow_mul, mul_comm]
  rw [← map_zpow, ← map_zpow, φ.symm.injective.eq_iff] at h1
  have h2 : φ.symm (a, 1) ^ n = 1 := by
    rw [← map_zpow, map_eq_one_iff _ φ.symm.injective]
    refine Prod.ext ?_ (by simp)
    simpa using congrArg Prod.fst h1
  exact not_isOfFinOrder_fundamentalGroup hκ.le ha' (isOfFinOrder_iff_zpow_eq_one.2 ⟨n, hn0, h2⟩)

end TopComb.NonpositiveCurvatureGroups

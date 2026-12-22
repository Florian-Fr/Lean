module

public import TopComb.TransformationGroups.FixedStratumCohomology
public import TopComb.Cech.OrientationIntegral

/-!
# Two-torsion in `Ȟᵏ(A⁺, ∞; ℤ)` for nonorientable strata

Bredon, *Introduction to Compact Transformation Groups*, the remark after Proposition IV.3.9
(p. 185), the integral part: for a compact Lie group `G` acting locally smoothly on a locally
compact, Hausdorff, second countable space `M`, a subgroup `K`, a closed set `A` containing
`G(M^K)` and a nonorientable `k`-manifold `U ⊆ A ∩ M_(K)` open in `A`, the group `Ȟᵏ(A⁺, ∞; ℤ)`
contains `2`-torsion.

* **Cells detected mod `2`** (`TopComb.exists_isOpenCell_injective_toInftyMap_zmod_two`): the
  cells of the proof of Proposition IV.3.9 (`TopComb.exists_isProperMap_isOpenCell_of_subset`)
  give, inside any neighbourhood of a point of `U`, an open `k`-cell `P` of `A` whose group
  `Ȟᵏ(A⁺, A⁺ − P; 𝔽₂)` injects into `Ȟᵏ(A⁺, ∞; 𝔽₂)`
  (`TopComb.Cech.injective_toInftyMap_zmod_two_of_isProperMap`).
* **Two-torsion** (`TopComb.exists_two_torsion_cohomology_of_subset`): `U` has a nonorientable
  component `C` (`TopComb.Cech.isOrientable_iff_connectedComponent`), open in `A`; a cell `P ⊆ C`
  as above gives an element of order `2` of `Ȟᵏ(A⁺, ∞; ℤ)`
  (`TopComb.Cech.exists_two_torsion_of_not_isOrientable`).
-/

@[expose] public section

noncomputable section

open Set Topology MulAction Function Pointwise
open scoped ContDiff

namespace TopComb

universe u

section Main

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {G : Type u} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [CompactSpace G] {M : Type u} [TopologicalSpace M] [T2Space M] [LocallyCompactSpace M]
  [SecondCountableTopology M] [MulAction G M] [ContinuousSMul G M]

include I

/-- **Cells of `A` detected mod `2`** (Bredon, *Introduction to Compact Transformation Groups*,
the proof of Proposition IV.3.9 and the remark after it, pp. 184–185): for a compact Lie group
`G` acting locally smoothly on a locally compact, Hausdorff, second countable space `M`, a
subgroup `K`, a closed set `A` containing `G(M^K)`, a set `U ⊆ M_(K)` open in `A` with a point
`x₀` at which `U` is locally Euclidean of dimension `k`, and a set `S` open in `A` containing
`x₀`, there is an open `k`-cell `P ⊆ S` of `A` such that `Ȟᵏ(A⁺, A⁺ − P; 𝔽₂) → Ȟᵏ(A⁺, ∞; 𝔽₂)`
is injective. -/
theorem exists_isOpenCell_injective_toInftyMap_zmod_two (hM : IsLocallySmooth G M)
    (K : Subgroup G) {A : Set M} (hA : IsClosed A) (hKA : pointsOfTypeLE G K ⊆ A) {U : Set M}
    (hU : IsOpen (Subtype.val ⁻¹' U : Set A)) (hUK : U ⊆ pointsOfType G K) {k : ℕ} {x₀ : M}
    (hx₀ : x₀ ∈ U) (hk : IsLocallyEuclideanAt (⟨x₀, hx₀⟩ : U) k) {S : Set M}
    (hS : IsOpen (Subtype.val ⁻¹' S : Set A)) (hx₀S : x₀ ∈ S) :
    ∃ P : Set A, Cech.IsOpenCell k P ∧ P ⊆ Subtype.val ⁻¹' S ∧
      Function.Injective (Cech.toInftyMap (Smith.fieldCoeff.{0, u} (ZMod 2)) k P).hom := by
  obtain ⟨W, _, _, _, ψ, V, hW, hψ, hV, hψV, hpre, hP, hPS⟩ :=
    exists_isProperMap_isOpenCell_of_subset I hM K hA hKA hU hUK hx₀ hk hS hx₀S
  have : LocallyCompactSpace A := hA.isClosedEmbedding_subtypeVal.locallyCompactSpace
  exact ⟨ψ '' V, hP, hPS, Cech.injective_toInftyMap_zmod_two_of_isProperMap hW hψ hV hψV hpre⟩

/-- **Two-torsion for nonorientable strata** (Bredon, *Introduction to Compact Transformation
Groups*, the remark after Proposition IV.3.9 (p. 185), over `ℤ`): for a compact Lie group `G`
acting locally smoothly on a locally compact, Hausdorff, second countable space `M`, a subgroup
`K`, a closed set `A` containing `G(M^K)` (the points of type at most `G/K`), and a set
`U ⊆ M_(K)` open in `A` which is a nonorientable `k`-manifold, `Ȟᵏ(A⁺, ∞; ℤ)` contains an
element of order `2`. -/
theorem exists_two_torsion_cohomology_of_subset (hM : IsLocallySmooth G M) (K : Subgroup G)
    {A : Set M} (hA : IsClosed A) (hKA : pointsOfTypeLE G K ⊆ A) {U : Set M}
    (hU : IsOpen (Subtype.val ⁻¹' U : Set A)) (hUK : U ⊆ pointsOfType G K) {k : ℕ}
    (hUk : Cech.IsLocallyEuclidean k U) (hUo : ¬ Cech.IsOrientable ℤ k U) :
    ∃ c : Cech.cohomology PUnit.{1} (OnePoint A) {OnePoint.infty} Cech.intCoeff.{u} k,
      c ≠ 0 ∧ 2 • c = 0 := by
  have : LocallyCompactSpace A := hA.isClosedEmbedding_subtypeVal.locallyCompactSpace
  have hUA : U ⊆ A := fun x hx => hKA (pointsOfType_subset_pointsOfTypeLE (hUK hx))
  have := hUk.locallyConnectedSpace
  have := hUk.locallyCompactSpace
  -- a nonorientable component `C` of `U`
  obtain ⟨u, hu⟩ : ∃ u : U, ¬ Cech.IsOrientable ℤ k (connectedComponent u) := by
    by_contra h
    push Not at h
    exact hUo (Cech.isOrientable_iff_connectedComponent.2 h)
  have hCo : IsOpen (connectedComponent u) := isOpen_connectedComponent
  have hιU : IsOpenEmbedding (inclusion hUA) := by
    refine ⟨IsEmbedding.inclusion hUA, ?_⟩
    rw [range_inclusion]
    exact hU
  let j : connectedComponent u → A := inclusion hUA ∘ Subtype.val
  have hj : IsOpenEmbedding j := hιU.comp hCo.isOpenEmbedding_subtypeVal
  have : PreconnectedSpace (connectedComponent u) :=
    Subtype.preconnectedSpace isPreconnected_connectedComponent
  -- a cell `P` of `A` inside `C`, detected mod `2`
  let S : Set M := Subtype.val '' range j
  have hSj : (Subtype.val ⁻¹' S : Set A) = range j :=
    preimage_image_eq _ Subtype.val_injective
  obtain ⟨P, hP, hPS, hinj⟩ := exists_isOpenCell_injective_toInftyMap_zmod_two I hM K hA hKA hU
    hUK u.2 (Cech.isLocallyEuclidean_iff.1 hUk u) (S := S) (by rw [hSj]; exact hj.isOpen_range)
    ⟨⟨u, hUA u.2⟩, ⟨⟨u, mem_connectedComponent⟩, rfl⟩, rfl⟩
  have hPj : P ⊆ range j := fun p hp => by
    rw [← hSj]
    exact hPS hp
  have hP' := hP.preimage_of_isOpenEmbedding hj hPj
  refine Cech.exists_two_torsion_of_not_isOrientable hj (hUk.subtype hCo) hu hP' ?_
  rwa [image_preimage_eq_of_subset hPj]

end Main

end TopComb

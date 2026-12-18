module

public import TopComb.Cech.Regular
public import TopComb.Cech.StarRefinement

@[expose] public section

/-!
# Equivariant star refinements

Bredon, *Introduction to Compact Transformation Groups*, Lemma III.6.3 (pp. 136–137), second
part: a `G`-covering `𝒰` of a paracompact Hausdorff `G`-space, `G` finite, has a `G`-covering
star refinement with an equivariant star projection.

The book takes `𝒱 = f⁻¹L` for a `G`-partition of unity `f` subordinate to `𝒰` and `L` the second
barycentric subdivision of the nerve, and quotes Dugundji for the star property. Here the star
property is proved from the coordinates of the subdivision homeomorphisms
(`TopComb.Cech.sdSdCover_star`): two members of `f⁻¹L` that meet correspond to two nested chains
of faces of the nerve, and both lie in the inverse image of the open star of a vertex of the least
face of the first chain. The covering `𝒱` is moreover regular and locally finite. The equivariant
star projection is chosen on orbit representatives
(`TopComb.Cech.GCovering.IsStarRefinement.exists_equivariant`).

* `Cech.GCovering.exists_isStarRefinement`: the covering with its regularity, local finiteness
  and an equivariant star projection.
-/

noncomputable section

open Set

namespace TopComb.Cech.GCovering

universe u

variable {G : Type*} [Group G] {X : Type u} [TopologicalSpace X] [MulAction G X]

/-- The open covering with the members of a `G`-covering. -/
abbrev toCovering (𝒰 : GCovering G X) : Covering X :=
  ofSets 𝒰.sets 𝒰.isOpen 𝒰.sUnion_eq

/-- **Lemma III.6.3, second part** (Bredon, p. 137): every `G`-covering `𝒰` of a paracompact
Hausdorff `G`-space, `G` finite, has a `G`-covering star refinement `𝒱`, regular and locally
finite, with an equivariant star projection `p : 𝒱 → 𝒰`. -/
theorem exists_isStarRefinement [Finite G] [ContinuousConstSMul G X] [ParacompactSpace X]
    [T2Space X] (𝒰 : GCovering G X) :
    ∃ (𝒱 : GCovering G X) (p : 𝒱.Vertex → 𝒰.Vertex), 𝒱.IsRegular ∧
      LocallyFinite (fun V : 𝒱.Vertex => V.val) ∧ IsStarRefinement 𝒱 𝒰 ∧
      IsStarProjection 𝒱 𝒰 p ∧ ∀ (g : G) (V : 𝒱.Vertex), p (g • V) = g • p V := by
  obtain ⟨𝒱, hreg, hlf, href, hstar, -⟩ := exists_regular_star_refinement (G := G) 𝒰.toCovering
  choose U hU hVU using hstar
  let p₀ : 𝒱.Vertex → 𝒰.Vertex := fun V =>
    ⟨U V, hU V, V.nonempty.mono (hVU V V (by rw [inter_self]; exact V.nonempty))⟩
  have hp₀ : IsStarProjection 𝒱 𝒰 p₀ := fun V V' h => hVU V V' h
  have hstar' : IsStarRefinement 𝒱 𝒰 := ⟨href, p₀, hp₀⟩
  obtain ⟨p, hp, hpe⟩ := hstar'.exists_equivariant
  exact ⟨𝒱, p, hreg, hlf, hstar', hp, hpe⟩

end TopComb.Cech.GCovering

module

public import TopComb.Cech.StarRegular
public import TopComb.Cech.FixedPoints

/-!
# Star refinements adapted to fixed points

Two facts used for Theorems III.6.6 and III.6.7 of G. E. Bredon, *Introduction to Compact
Transformation Groups* (p. 140): a projection followed by a star projection is a star projection,
and every `G`-covering of a paracompact Hausdorff `G`-space (`G` finite) has a `G`-covering
refinement with an equivariant star projection whose invariant members meet `X^G`, and meet
`A^G` when they meet a given closed set `A`.

* `Cech.GCovering.IsStarProjection.comp_isProjection`: `q ∘ p` is a star projection when `q` is
  a star projection and `p` a projection.
* `Cech.GCovering.exists_isStarProjection_fixedMeets`: the refinement.
-/

@[expose] public section

noncomputable section

open Set

namespace TopComb.Cech.GCovering

universe u

variable {G H K : Type*} {X : Type u} [Group G] [MulAction G X] [Group H] [MulAction H X]
  [Group K] [MulAction K X] [TopologicalSpace X]

/-- A projection followed by a star projection is a star projection: if `W` and `W'` meet, so
do `p W ⊇ W` and `p W' ⊇ W'`, hence `W' ⊆ p W' ⊆ q (p W)`. -/
theorem IsStarProjection.comp_isProjection {𝒲 : GCovering K X} {𝒱 : GCovering H X}
    {𝒰 : GCovering G X} {q : 𝒱.Vertex → 𝒰.Vertex} {p : 𝒲.Vertex → 𝒱.Vertex}
    (hq : IsStarProjection 𝒱 𝒰 q) (hp : IsProjection 𝒲 𝒱 p) : IsStarProjection 𝒲 𝒰 (q ∘ p) :=
  fun W W' h => (hp W').trans (hq (p W) (p W') (h.mono (inter_subset_inter (hp W') (hp W))))

/-- **Star refinements adapted to fixed points** (Bredon, pp. 139–140). Let `G` be finite, `X`
paracompact Hausdorff and `A` closed. Every `G`-covering `𝒰` has a `G`-covering refinement `𝒱`
with an equivariant star projection `p : 𝒱 → 𝒰` such that every invariant member of `𝒱` meets
`X^G`, and meets `A^G` when it meets `A`. -/
theorem exists_isStarProjection_fixedMeets [Finite G] [ContinuousConstSMul G X]
    [ParacompactSpace X] [T2Space X] (𝒰 : GCovering G X) {A : Set X} (hA : IsClosed A) :
    ∃ (𝒱 : GCovering G X) (p : 𝒱.Vertex → 𝒰.Vertex), 𝒱.Refines 𝒰 ∧
      IsStarProjection 𝒱 𝒰 p ∧ (∀ (g : G) (V : 𝒱.Vertex), p (g • V) = g • p V) ∧
      𝒱.FixedMeets A ∧ 𝒱.FixedMeets univ := by
  obtain ⟨𝒱₁, p₁, -, -, hstar, hp₁, hp₁e⟩ := exists_isStarRefinement 𝒰
  obtain ⟨𝒱, h𝒱, hA', hX⟩ := exists_refines_fixedMeets (G := G) 𝒱₁ hA
  obtain ⟨q, hq, hqe⟩ := h𝒱.exists_equivariant
  refine ⟨𝒱, p₁ ∘ q, h𝒱.trans hstar.1, hp₁.comp_isProjection hq, fun g V => ?_, hA', hX⟩
  simp only [Function.comp_apply, hqe, hp₁e]

end TopComb.Cech.GCovering

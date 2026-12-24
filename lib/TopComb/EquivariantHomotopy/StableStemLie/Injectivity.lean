module

public import TopComb.EquivariantHomotopy.RepresentationSpheresLie.SelfMaps
public import TopComb.EquivariantHomotopy.StableStemLie.BurnsideImage

/-!
# The degrees determine the stable self-maps of `S⁰` for a compact Lie group

Let `G` be a compact Lie group. By the equivariant Hopf theorem for the spheres of complex
representations two pointed `G`-maps `f, g : S^V → S^V`, `V^G ≠ 0`, with the same degrees
`deg f^H = deg g^H` for the closed subgroups `H` are pointed `G`-homotopic. Two elements of `ω₀ᴳ`
are represented by self-maps of one sphere `S^V` with `V^G ≠ 0`. Hence an element of `ω₀ᴳ` is
determined by its degrees (T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, p. 156 and
II.(8.13), Exercise 5).

* `TopComb.stableStemOver_ext_of_finite_weyl`: the degrees `d_H(z)` for the closed subgroups `H`
  with finite `NH/H` determine `z ∈ ω₀ᴳ`.
* `TopComb.stemToBurnside_injective`: the homomorphism `ω₀ᴳ → A(G)` given by the degrees is
  injective.
-/

@[expose] public section

noncomputable section

open Module

namespace TopComb

open AdmissibleReps

attribute [local instance] realSMulCommClass_of_complex

variable {G : Type} [Group G] [TopologicalSpace G] [CompactSpace G]

/-- **The degrees determine the elements of `ω₀ᴳ`** for a compact Lie group `G` (T. tom Dieck,
*Transformation Groups*, II.(8.13), Exercise 5): if `d_H(z) = d_H(w)` for all closed subgroups `H`
with finite `NH/H`, then `z = w`. -/
theorem stableStemOver_ext_of_finite_weyl (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    {z w : StableStemOver (continuous G)}
    (h : ∀ H : Subgroup G, IsClosed (H : Set G) → Finite (NormalizerQuotient H) →
      stemDegreeOver (continuous G) H z = stemDegreeOver (continuous G) H w) : z = w := by
  have := hG.isTopologicalGroup
  obtain ⟨V, hV, f, g, rfl, rfl⟩ := exists_common_stemClassOver z w
  have hc : ContinuousSMul G (TrivialLine G × V) := mem_continuous_iff.1 (line_prod_mem hV)
  refine stemClassOver_eq_of_homotopic _
    ((sphereSelfMap_homotopic_iff_of_lie hG (hasEvenGaps_line (V := V)) f g).2 fun H hH hW ↦ ?_)
  have h1 := h H hH hW
  rwa [stemDegreeOver_stemClassOver_line hV, stemDegreeOver_stemClassOver_line hV] at h1

variable [IsTopologicalGroup G] [T2Space G]
  [hG : Fact (TopologicalGroup.IsFiniteDimRealLieGroup G)]

/-- **The homomorphism `ω₀ᴳ → A(G)` is injective** (T. tom Dieck, *Transformation Groups*, p. 156
and II.(8.4)). -/
theorem stemToBurnside_injective : Function.Injective (stemToBurnside G) := fun _ _ h ↦
  stableStemOver_ext_of_finite_weyl hG.out fun H hH _ ↦
    congrArg (LieBurnsideRing.mark (.mk H hH)) h

end TopComb

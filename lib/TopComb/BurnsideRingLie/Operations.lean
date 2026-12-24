module

public import TopComb.BurnsideRingLie.Ring
public import TopComb.AdditiveInvariant.Over.OfCells

/-!
# Sums and products in the Burnside ring of a compact Lie group

T. tom Dieck, *Transformation Groups* (de Gruyter, 1987), p. 240. The addition and the
multiplication of `A(G)` are given by disjoint unions and by cartesian products of finite
`G`-complexes: `LieBurnsideRing.of_sum`, `LieBurnsideRing.of_eq_mul`. A finite complex `K` with
trivial action has the class `χ(K) · 1` (`LieBurnsideRing.of_trivial`); hence `X × K` represents
`-[X]` if `χ(K) = -1`.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction

universe u

namespace TopComb

open Cech

/-- **`χ((X ⊔ Y)^H) = χ(X^H) + χ(Y^H)`** for compact `G`-ENRs `X` and `Y`. -/
theorem fixedEulerChar_sum {G X Y : Type u} [Group G] [TopologicalSpace G] [TopologicalSpace X]
    [TopologicalSpace Y] [MulAction G X] [MulAction G Y] [CompactSpace X] [CompactSpace Y]
    (hX : IsGENR G X) (hY : IsGENR G Y) (H : Subgroup G) :
    fixedEulerChar H (X ⊕ Y) = fixedEulerChar H X + fixedEulerChar H Y := by
  have := hX.continuousSMul
  have := hY.continuousSMul
  have := hX.isENR.metrizableSpace
  have := hY.isENR.metrizableSpace
  let A := fixedSubMulAction H X
  let B := fixedSubMulAction H Y
  have : CompactSpace A :=
    isCompact_iff_compactSpace.1 (isClosed_fixedSubMulAction (H := H) (X := X)).isCompact
  have : CompactSpace B :=
    isCompact_iff_compactSpace.1 (isClosed_fixedSubMulAction (H := H) (X := Y)).isCompact
  let i : A ≃ₜ range (Sum.inl : A → A ⊕ B) := Topology.IsEmbedding.inl.toHomeomorph
  let j : B ≃ₜ range (Sum.inr : B → A ⊕ B) := Topology.IsEmbedding.inr.toHomeomorph
  have hA : CohomologyFG A ∅ intCoeff.{u} := (hX.fixedPoints H).isENR.cohomologyFG
  have hB : CohomologyFG B ∅ intCoeff.{u} := (hY.fixedPoints H).isENR.cohomologyFG
  have h₁ : fixedEulerChar H (X ⊕ Y) = eulerChar (A ⊕ B) ∅ :=
    (eulerChar_eq_of_homeomorph (fixedSubMulActionSumHomeomorph X Y H) preimage_empty).symm
  rw [h₁, eulerChar_of_disjoint_union (P := range (Sum.inl : A → A ⊕ B))
    (Q := range (Sum.inr : B → A ⊕ B)) isClosed_range_inl isClosed_range_inr
    isCompl_range_inl_range_inr.disjoint isCompl_range_inl_range_inr.sup_eq_top
    (cohomologyFG_of_homeomorph i.symm preimage_empty hA)
    (cohomologyFG_of_homeomorph j.symm preimage_empty hB),
    ← eulerChar_eq_of_homeomorph i (B := ∅) preimage_empty,
    ← eulerChar_eq_of_homeomorph j (B := ∅) preimage_empty]
  rfl

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [hG : Fact (TopologicalGroup.IsFiniteDimRealLieGroup G)]

attribute [local instance] finiteFixedOrbits_of_fact

namespace LieBurnsideRing

/-- **Addition in `A(G)`** (tom Dieck, *Transformation Groups*, p. 240): `[X] + [Y] = [X ⊔ Y]`. -/
theorem of_sum (X Y : FiniteGComplex G) : of (X.sum Y) = of X + of Y :=
  ext_mark fun H => by
    rw [map_add, mark_of, mark_of, mark_of]
    exact fixedEulerChar_sum (CompactGENR.ofFiniteGComplex hG.out X).isGENR
      (CompactGENR.ofFiniteGComplex hG.out Y).isGENR H.toSubgroup

/-- **Multiplication in `A(G)`** (tom Dieck, *Transformation Groups*, p. 240): `[Z] = [X] [Y]` for a
finite `G`-complex `Z` which is `G`-homeomorphic to `X × Y`. -/
theorem of_eq_mul (X Y Z : FiniteGComplex G) (e : Z.space ≃ₜ X.space × Y.space)
    (he : ∀ (g : G) z, e (g • z) = g • e z) : of Z = of X * of Y :=
  ext_mark fun H => by
    rw [map_mul, mark_of, mark_of, mark_of, fixedEulerChar_congr _ e he]
    exact fixedEulerChar_prod (CompactGENR.ofFiniteGComplex hG.out X).isGENR
      (CompactGENR.ofFiniteGComplex hG.out Y).isGENR H.toSubgroup

/-- **Trivial actions**: a finite `G`-complex `K` with trivial action has the class `χ(K) · 1`. In
particular `[X] [K] = -[X]` if `χ(K) = -1` (tom Dieck, *Transformation Groups*, p. 240). -/
theorem of_trivial (K : FiniteGComplex G) (hK : ∀ (g : G) (x : K.space), g • x = x) :
    of K = (eulerChar K.space ∅ : LieBurnsideRing G) :=
  ext_mark fun H => by
    rw [map_intCast, mark_of]
    refine eulerChar_eq_of_homeomorph
      { toFun := Subtype.val
        invFun := fun x => ⟨x, fun g _ => hK g x⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := continuous_subtype_val
        continuous_invFun := continuous_id.subtype_mk _ } preimage_empty

end LieBurnsideRing

end TopComb

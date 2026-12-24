module

public import TopComb.EulerCharacteristic.OrbitTypeSum
public import TopComb.EquivariantRetracts.Products
public import TopComb.EquivariantRetracts.FiniteComplex
public import TopComb.AdditiveInvariant.Over.Group

@[expose] public section

/-!
# The Euler characteristics `χ(X^K/NK)` and products with finite complexes

For a compact Lie group `G`, a compact `G`-ENR `X` and a closed subgroup `K` let
`fixedOrbitEulerChar K X = χ(X^K/NK)`.

* `Cech.eulerChar_union_add_inter`: `χ(P ∪ Q) + χ(P ∩ Q) = χ(P) + χ(Q)` for closed subspaces.
* `IsGENR.fixedOrbitEulerChar_union_add_inter`: the same for `χ(X^K/NK)`.
* `fixedOrbitEulerChar_sum`: `χ(X^K/NK)` is additive on disjoint unions.
* `productEulerInvariant`: for a fixed compact `G`-ENR `X`, the assignment
  `Y ↦ χ((X × Y)^K/NK)` is an additive invariant of finite `G`-complexes `Y`; hence it is determined
  by the numbers of cells of `Y`.
* `eulerChar_prod_negComplex`: `χ(Q × A) = -χ(Q)` for the wedge `A` of two circles.
-/

noncomputable section

open Set Topology CategoryTheory MulAction
open scoped Pointwise

universe u

namespace TopComb

open Cech

section Cech

variable {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X] {P Q : Set X}

omit [CompactSpace X] in
/-- **Additivity for a closed subspace**: `χ(X) = χ(X, P) + χ(P)`. -/
theorem Cech.eulerChar_eq_add_of_isClosed (hP : IsClosed P) (h : CohomologyFG X ∅ intCoeff.{u})
    (h₁ : CohomologyFG ↥P ∅ intCoeff.{u}) : eulerChar X ∅ = eulerChar X P + eulerChar ↥P ∅ :=
  eulerChar_triple hP (empty_subset P) (cohomologyFG_triple_quotient hP (empty_subset P) h h₁) h₁

/-- Additivity for a closed subspace `Q` of a closed subspace `P` of `X`. -/
theorem Cech.eulerChar_eq_add_of_subset (hP : IsClosed P) (hQ : IsClosed Q) (hQP : Q ⊆ P)
    (h : CohomologyFG ↥P ∅ intCoeff.{u}) (h₁ : CohomologyFG ↥Q ∅ intCoeff.{u}) :
    eulerChar ↥P ∅ = eulerChar ↥P (Subtype.val ⁻¹' Q) + eulerChar ↥Q ∅ := by
  have : CompactSpace ↥P := isCompact_iff_compactSpace.1 hP.isCompact
  let e : ↥(Subtype.val ⁻¹' Q : Set ↥P) ≃ₜ ↥Q :=
    { toFun := fun x => ⟨x.1.1, x.2⟩
      invFun := fun x => ⟨⟨x.1, hQP x.2⟩, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have he := eulerChar_eq_of_homeomorph e (A := ∅) (B := ∅) preimage_empty
  rw [← he]
  exact eulerChar_eq_add_of_isClosed (hQ.preimage continuous_subtype_val) h
    ((cohomologyFG_iff_of_homeomorph e (A := ∅) (B := ∅) preimage_empty).2 h₁)

/-- **Additivity on unions**: for closed subspaces `P`, `Q` with Čech cohomology of finite type,
the intersection and the union included, `χ(P ∪ Q) + χ(P ∩ Q) = χ(P) + χ(Q)`. -/
theorem Cech.eulerChar_union_add_inter (hP : IsClosed P) (hQ : IsClosed Q)
    (h₁ : CohomologyFG ↥P ∅ intCoeff.{u}) (h₂ : CohomologyFG ↥Q ∅ intCoeff.{u})
    (h₃ : CohomologyFG ↥(P ∩ Q) ∅ intCoeff.{u}) (h₄ : CohomologyFG ↥(P ∪ Q) ∅ intCoeff.{u}) :
    eulerChar ↥(P ∪ Q) ∅ + eulerChar ↥(P ∩ Q) ∅ = eulerChar ↥P ∅ + eulerChar ↥Q ∅ := by
  have : CompactSpace ↥P := isCompact_iff_compactSpace.1 hP.isCompact
  have : CompactSpace ↥(P ∪ Q) := isCompact_iff_compactSpace.1 (hP.union hQ).isCompact
  let g : ↥P → ↥(P ∪ Q) := inclusion subset_union_left
  have hpre : g ⁻¹' (Subtype.val ⁻¹' Q) = Subtype.val ⁻¹' (P ∩ Q) := by
    ext x
    exact ⟨fun hx => ⟨x.2, hx⟩, fun hx => hx.2⟩
  have hrel : eulerChar ↥P (g ⁻¹' (Subtype.val ⁻¹' Q)) =
      eulerChar ↥(P ∪ Q) (Subtype.val ⁻¹' Q) := by
    refine eulerChar_eq_of_relHomeomorph (continuous_inclusion _)
      (hQ.preimage continuous_subtype_val) (eq_univ_of_forall ?_) (inclusion_injective _).injOn
    rintro ⟨x, hx | hx⟩
    · exact Or.inl ⟨⟨x, hx⟩, rfl⟩
    · exact Or.inr hx
  rw [hpre] at hrel
  rw [eulerChar_eq_add_of_subset (hP.union hQ) hQ subset_union_right h₄ h₂,
    eulerChar_eq_add_of_subset hP (hP.inter hQ) inter_subset_left h₁ h₃, hrel]
  ring

end Cech

section GSpaces

variable {G : Type u} [Group G]

/-- **The Euler characteristic of `X^K/NK`.** -/
def fixedOrbitEulerChar (K : Subgroup G) (X : Type u) [TopologicalSpace X] [MulAction G X] : ℤ :=
  eulerChar (FixedOrbitSpace K X) ∅

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] [MulAction G X] [MulAction G Y]

/-- `χ(X^K/NK)` is invariant under `G`-homeomorphisms. -/
theorem fixedOrbitEulerChar_congr (K : Subgroup G) (e : X ≃ₜ Y)
    (he : ∀ (g : G) x, e (g • x) = g • e x) :
    fixedOrbitEulerChar K X = fixedOrbitEulerChar K Y :=
  eulerChar_eq_of_homeomorph (fixedOrbitSpaceCongr K e he) rfl

/-- `χ(∅^K/NK) = 0`. -/
theorem fixedOrbitEulerChar_of_isEmpty (K : Subgroup G) [IsEmpty X] :
    fixedOrbitEulerChar K X = 0 := by
  have : IsEmpty (FixedOrbitSpace K X) := by
    refine ⟨fun q => ?_⟩
    induction q using Quotient.inductionOn with | h y => exact isEmptyElim (y : X)
  exact eulerChar_of_isEmpty _ _

variable [TopologicalSpace G] [CompactSpace G]

/-- The spaces `X^K/NK` of a compact `G`-ENR are compact Euclidean neighborhood retracts. -/
theorem IsGENR.isENR_fixedOrbitSpace (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (h : IsGENR G X) {K : Subgroup G} (hK : IsClosed (K : Set G)) [CompactSpace X] :
    IsENR (FixedOrbitSpace K X) ∧ CompactSpace (FixedOrbitSpace K X) := by
  have := hG.isTopologicalGroup
  have := h.continuousSMul
  have := h.isENR.metrizableSpace
  have hN := Subgroup.isClosed_normalizer hK
  have : CompactSpace (Subgroup.normalizer (K : Set G)) :=
    isCompact_iff_compactSpace.1 hN.isCompact
  have : CompactSpace (fixedSubMulAction K X) :=
    isCompact_iff_compactSpace.1 (isClosed_fixedSubMulAction (H := K) (X := X)).isCompact
  exact ⟨(h.fixedPoints K).isENR_orbitSpace (isFiniteDimRealLieGroup_subgroup_of_isClosed hG _ hN),
    inferInstance⟩

/-- **Additivity of `χ(X^K/NK)` on unions** of closed `G`-subspaces which are, together with their
union and intersection, `G`-ENRs. -/
theorem IsGENR.fixedOrbitEulerChar_union_add_inter
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (h : IsGENR G X) [CompactSpace X]
    {K : Subgroup G} (hK : IsClosed (K : Set G)) {A B C D : SubMulAction G X}
    (hA : IsClosed (A : Set X)) (hB : IsClosed (B : Set X)) (hC : (C : Set X) = (A : Set X) ∩ B)
    (hD : (D : Set X) = (A : Set X) ∪ B) (hA' : IsGENR G A) (hB' : IsGENR G B) (hC' : IsGENR G C)
    (hD' : IsGENR G D) :
    fixedOrbitEulerChar K D + fixedOrbitEulerChar K C =
      fixedOrbitEulerChar K A + fixedOrbitEulerChar K B := by
  have := hG.isTopologicalGroup
  have := h.continuousSMul
  have := h.isENR.metrizableSpace
  obtain ⟨hE, _⟩ := h.isENR_fixedOrbitSpace hG hK
  have := hE.metrizableSpace
  have hN := Subgroup.isClosed_normalizer hK
  have : CompactSpace (Subgroup.normalizer (K : Set G)) :=
    isCompact_iff_compactSpace.1 hN.isCompact
  let P : SubMulAction G X → Set (FixedOrbitSpace K X) := fun S =>
    Quotient.mk _ '' (fixedPointsIn K S : Set (fixedSubMulAction K X))
  have hcl : ∀ S : SubMulAction G X, IsClosed (S : Set X) → IsClosed (P S) := fun S hS =>
    isClosed_image_mk (hS.preimage continuous_subtype_val) (by
      rintro n _ ⟨v, hv, rfl⟩
      exact (fixedPointsIn K S).smul_mem n hv)
  have hfg : ∀ S : SubMulAction G X, IsClosed (S : Set X) → IsGENR G S →
      CohomologyFG ↥(P S) ∅ intCoeff.{u} := fun S hS hS' => by
    have : CompactSpace S := isCompact_iff_compactSpace.1 hS.isCompact
    obtain ⟨h₁, _⟩ := hS'.isENR_fixedOrbitSpace hG hK
    have : CompactSpace ↥(P S) := (fixedOrbitSpaceSubHomeomorph K S).compactSpace
    exact (h₁.of_homeomorph (fixedOrbitSpaceSubHomeomorph K S)).cohomologyFG
  have hχ : ∀ S : SubMulAction G X, fixedOrbitEulerChar K S = eulerChar ↥(P S) ∅ := fun S =>
    eulerChar_eq_of_homeomorph (fixedOrbitSpaceSubHomeomorph K S) rfl
  have hPC : P C = P A ∩ P B := by
    ext q
    constructor
    · rintro ⟨v, hv, rfl⟩
      have hv : (v : X) ∈ (A : Set X) ∩ B := hC ▸ hv
      exact ⟨⟨v, hv.1, rfl⟩, ⟨v, hv.2, rfl⟩⟩
    · rintro ⟨⟨v, hv, rfl⟩, ⟨w, hw, hwv⟩⟩
      obtain ⟨n, hn⟩ : ∃ n : Subgroup.normalizer (K : Set G), n • v = w := Quotient.exact hwv
      have hv' : v ∈ fixedPointsIn K B := by
        rw [← inv_smul_smul n v, hn]
        exact (fixedPointsIn K B).smul_mem _ hw
      refine ⟨v, ?_, rfl⟩
      change (v : X) ∈ (C : Set X)
      rw [hC]
      exact ⟨hv, hv'⟩
  have hPD : P D = P A ∪ P B := by
    rw [← image_union]
    refine congrArg (Quotient.mk _ '' ·) (Set.ext fun v => ?_)
    change (v : X) ∈ (D : Set X) ↔ _
    rw [hD]
    rfl
  have hC₀ : IsClosed (C : Set X) := hC ▸ hA.inter hB
  have hD₀ : IsClosed (D : Set X) := hD ▸ hA.union hB
  rw [hχ, hχ, hχ, hχ, hPC, hPD]
  exact eulerChar_union_add_inter (hcl A hA) (hcl B hB) (hfg A hA hA') (hfg B hB hB')
    (hPC ▸ hfg C hC₀ hC') (hPD ▸ hfg D hD₀ hD')

/-- **`χ(X^K/NK)` is additive on disjoint unions** of compact `G`-ENRs. -/
theorem fixedOrbitEulerChar_sum (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hX : IsGENR G X) (hY : IsGENR G Y) [CompactSpace X] [CompactSpace Y] {K : Subgroup G}
    (hK : IsClosed (K : Set G)) :
    fixedOrbitEulerChar K (X ⊕ Y) = fixedOrbitEulerChar K X + fixedOrbitEulerChar K Y := by
  let A : SubMulAction G (X ⊕ Y) := ⟨range Sum.inl, by
    rintro g _ ⟨x, rfl⟩
    exact ⟨g • x, rfl⟩⟩
  let B : SubMulAction G (X ⊕ Y) := ⟨range Sum.inr, by
    rintro g _ ⟨x, rfl⟩
    exact ⟨g • x, rfl⟩⟩
  let C : SubMulAction G (X ⊕ Y) := ⟨∅, fun g x hx => hx.elim⟩
  let D : SubMulAction G (X ⊕ Y) := ⟨univ, fun g x hx => mem_univ _⟩
  have : IsEmpty C := ⟨fun x => x.2.elim⟩
  let eA : X ≃ₜ A := IsEmbedding.inl.toHomeomorph
  let eB : Y ≃ₜ B := IsEmbedding.inr.toHomeomorph
  let eD : X ⊕ Y ≃ₜ D := (Homeomorph.Set.univ _).symm
  have hXY := hX.sum hG hY
  have key := hXY.fixedOrbitEulerChar_union_add_inter hG hK (A := A) (B := B) (C := C) (D := D)
    isClosed_range_inl isClosed_range_inr
    (disjoint_iff_inter_eq_empty.1 isCompl_range_inl_range_inr.1).symm
    (isCompl_range_inl_range_inr.sup_eq_top).symm (hX.of_homeomorph eA fun _ _ => rfl)
    (hY.of_homeomorph eB fun _ _ => rfl) (Or.inl inferInstance)
    (hXY.of_homeomorph eD fun _ _ => rfl)
  rw [fixedOrbitEulerChar_of_isEmpty (X := C), add_zero,
    ← fixedOrbitEulerChar_congr K eA fun _ _ => rfl,
    ← fixedOrbitEulerChar_congr K eB fun _ _ => rfl,
    ← fixedOrbitEulerChar_congr K eD fun _ _ => rfl] at key
  exact key

/-- The product of a compact `G`-ENR `X` with a finite `G`-complex is a compact `G`-ENR. -/
theorem IsGENR.prod_finiteGComplex (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (h : IsGENR G X) [CompactSpace X] (Y : FiniteGComplex G) :
    IsGENR G (X × Y.space) ∧ CompactSpace (X × Y.space) := by
  have := hG.isTopologicalGroup
  have := Y.finite
  obtain ⟨_, -⟩ := Y.complex.compactSpace_metrizableSpace_of_finite hG
  exact ⟨h.prod hG (Y.isGENR hG), inferInstance⟩

/-- **The Euler characteristics of products as additive invariants**: for a compact `G`-ENR `X` and
a closed subgroup `K`, the assignment `Y ↦ χ((X × Y)^K/NK)` is an additive invariant of finite
`G`-complexes `Y`. -/
def productEulerInvariant (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (h : IsGENR G X) [CompactSpace X] {K : Subgroup G} (hK : IsClosed (K : Set G)) :
    FiniteAdditiveInvariant G ℤ where
  toFun Y := fixedOrbitEulerChar K (X × Y.space)
  congr' {Y Y'} f hf := by
    have := h.continuousSMul
    obtain ⟨k, ⟨h₁, hh₁⟩, ⟨h₂, hh₂⟩⟩ := hf
    let F : (⟨X × Y.space⟩ : GSpaceCat G) ⟶ ⟨X × Y'.space⟩ :=
      ⟨(ContinuousMap.id X).prodMap f.toFun, fun g x => Prod.ext rfl (f.map_smul g x.2)⟩
    have hF : GSpaceCat.IsGHomotopyEquiv F := by
      refine ⟨⟨(ContinuousMap.id X).prodMap k.toFun, fun g x => Prod.ext rfl (k.map_smul g x.2)⟩,
        ⟨⟨⟨fun p => (p.2.1, h₁ (p.1, p.2.2)), by fun_prop⟩, fun x => ?_, fun x => ?_⟩,
          fun t g x => ?_⟩, ⟨⟨⟨fun p => (p.2.1, h₂ (p.1, p.2.2)), by fun_prop⟩, fun x => ?_,
            fun x => ?_⟩, fun t g x => ?_⟩⟩
      · exact Prod.ext rfl (h₁.apply_zero x.2)
      · exact Prod.ext rfl (h₁.apply_one x.2)
      · exact Prod.ext rfl (hh₁ t g x.2)
      · exact Prod.ext rfl (h₂.apply_zero x.2)
      · exact Prod.ext rfl (h₂.apply_one x.2)
      · exact Prod.ext rfl (hh₂ t g x.2)
    obtain ⟨e⟩ := nonempty_fixedOrbitSpace_homotopyEquiv K hF
    obtain ⟨hY, hYc⟩ := h.prod_finiteGComplex hG Y
    obtain ⟨hY', hYc'⟩ := h.prod_finiteGComplex hG Y'
    have := (hY.isENR_fixedOrbitSpace hG hK).1.metrizableSpace
    have := (hY'.isENR_fixedOrbitSpace hG hK).1.metrizableSpace
    exact eulerChar_eq_of_homotopyEquiv e
  union' {Z A B} hA hB := by
    have := hG.isTopologicalGroup
    obtain ⟨hZ, _⟩ := h.prod_finiteGComplex hG Z
    let S : ∀ {E : Set Z.space}, Z.complex.IsSubcomplex E ∅ → SubMulAction G (X × Z.space) :=
      fun {E} hE => ⟨Prod.snd ⁻¹' E, fun g x hx => hE.toSubMulAction.smul_mem g hx⟩
    let e : ∀ {E : Set Z.space} (hE : Z.complex.IsSubcomplex E ∅),
        X × (FiniteGComplex.sub hE).space ≃ₜ S hE := fun {E} hE =>
      { toFun := fun p => ⟨(p.1, (p.2 : hE.toSubMulAction).1), (p.2 : hE.toSubMulAction).2⟩
        invFun := fun p => (p.1.1, (⟨p.1.2, p.2⟩ : hE.toSubMulAction))
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := (continuous_fst.prodMk
          (continuous_subtype_val.comp continuous_snd)).subtype_mk _
        continuous_invFun := (continuous_fst.comp continuous_subtype_val).prodMk
          ((continuous_snd.comp continuous_subtype_val).subtype_mk _) }
    have hS : ∀ {E : Set Z.space} (hE : Z.complex.IsSubcomplex E ∅), IsGENR G (S hE) :=
      fun {E} hE => (h.prod_finiteGComplex hG (.sub hE)).1.of_homeomorph (e hE) fun _ _ => rfl
    have hχ : ∀ {E : Set Z.space} (hE : Z.complex.IsSubcomplex E ∅),
        fixedOrbitEulerChar K (X × (FiniteGComplex.sub hE).space) =
          fixedOrbitEulerChar K (S hE) := fun {E} hE =>
      fixedOrbitEulerChar_congr K (e hE) fun _ _ => rfl
    have hAc : IsClosed (S hA : Set (X × Z.space)) := hA.isClosed.preimage continuous_snd
    have hBc : IsClosed (S hB : Set (X × Z.space)) := hB.isClosed.preimage continuous_snd
    have key := hZ.fixedOrbitEulerChar_union_add_inter hG hK hAc hBc (C := S (hA.inter hB))
      (D := S (hA.union hB)) rfl rfl (hS hA) (hS hB) (hS (hA.inter hB)) (hS (hA.union hB))
    rw [hχ hA, hχ hB, hχ (hA.inter hB), hχ (hA.union hB), ← key, add_comm]
  empty' Y hY := by
    have : IsEmpty (X × Y.space) := inferInstance
    exact fixedOrbitEulerChar_of_isEmpty K

@[simp] theorem productEulerInvariant_apply (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (h : IsGENR G X) [CompactSpace X] {K : Subgroup G} (hK : IsClosed (K : Set G))
    (Y : FiniteGComplex G) :
    productEulerInvariant hG h hK Y = fixedOrbitEulerChar K (X × Y.space) := rfl

end GSpaces

end TopComb

module

public import TopComb.Cech.ClosedUnionSequence
public import TopComb.Cech.CupProduct

/-!
# The product `a ⋆ b = δ(a|_{P ∩ Q} ∪ b|_{P ∩ Q})`

Let `Y` be a compact Hausdorff space (or paracompact Hausdorff) and `P, Q ⊆ Y` closed. For
`a ∈ Ȟᵖ(P)` and `b ∈ Ȟ^q(Q)` the class `a ⋆ b ∈ Ȟᵖ⁺^q⁺¹(P ∪ Q)` is the image of the product of the
restrictions to `P ∩ Q` under the connecting map of the Mayer–Vietoris sequence
(`TopComb.Cech.starProduct`).

* `TopComb.Cech.unionConnecting_map`, `TopComb.Cech.starProduct_map`: naturality for maps
  `f : Y' → Y` with `f(P') ⊆ P`, `f(Q') ⊆ Q`;
* `TopComb.Cech.starProduct_restrict`: the case of inclusions `P' ⊆ P`, `Q' ⊆ Q`.
-/

@[expose] public section

noncomputable section

open Set CategoryTheory Topology

universe v

namespace TopComb.Cech

variable {Y Y' : Type} [TopologicalSpace Y] [TopologicalSpace Y'] {R : Type} [CommRing R]

/-- **The map in Čech cohomology of a map of subsets** `S' → S` induced by `f : Y' → Y`. -/
abbrev subsetMap (M : ModuleCat.{0} R) (i : ℕ) (f : C(Y', Y)) {S' : Set Y'} {S : Set Y}
    (h : MapsTo f S' S) : cohomology PUnit.{1} ↥S (Subtype.val ⁻¹' ∅) M i →ₗ[R]
      cohomology PUnit.{1} ↥S' (Subtype.val ⁻¹' ∅) M i :=
  (cohomologyMap .rel M i (f.continuous.restrict h) (fun _ _ => rfl) (fun _ hx => hx)).hom

variable (M : ModuleCat.{0} R) (i : ℕ)

/-- Maps of subsets compose with restrictions. -/
theorem subsetMap_subsetRestrict (f : C(Y', Y)) {S' T' : Set Y'} {S T : Set Y}
    (h : MapsTo f S' S) (h' : MapsTo f T' T) (hS : S ⊆ T) (hT : S' ⊆ T')
    (x : cohomology PUnit.{1} ↥T (Subtype.val ⁻¹' ∅) M i) :
    subsetMap M i f h ((subsetRestrict ∅ M i hS).hom x) =
      (subsetRestrict ∅ M i hT).hom (subsetMap M i f h' x) :=
  cohomologyMap_apply_eq_apply (f.continuous.restrict h) (continuous_inclusion hS)
    (continuous_inclusion hT) (f.continuous.restrict h') (fun _ => rfl) (fun _ hx => hx)
    (fun _ hx => hx) (fun _ hx => hx) (fun _ hx => hx) x

section Connecting

variable [T2Space Y] [ParacompactSpace Y] [T2Space Y'] [ParacompactSpace Y'] {P Q : Set Y}
  {P' Q' : Set Y'} (hP : IsClosed P) (hQ : IsClosed Q) (hP' : IsClosed P') (hQ' : IsClosed Q')

/-- **Naturality of the Mayer–Vietoris connecting map of two closed subsets** for a map
`f : Y' → Y` with `f(P') ⊆ P` and `f(Q') ⊆ Q`. -/
theorem unionConnecting_map (f : C(Y', Y)) (hPP : MapsTo f P' P) (hQQ : MapsTo f Q' Q)
    (z : cohomology PUnit.{1} ↥(P ∩ Q) (Subtype.val ⁻¹' ∅) M i) :
    subsetMap M (i + 1) f (hPP.union_union hQQ)
        ((unionConnecting isClosed_empty hP hQ M i).hom z) =
      (unionConnecting isClosed_empty hP' hQ' M i).hom
        (subsetMap M i f (hPP.inter_inter hQQ) z) := by
  have : ParacompactSpace ↥(P ∪ Q) := (hP.union hQ).isClosedEmbedding_subtypeVal.paracompactSpace
  have : ParacompactSpace ↥(P' ∪ Q') :=
    (hP'.union hQ').isClosedEmbedding_subtypeVal.paracompactSpace
  have key := mvConnecting_naturality (isClosed_empty.preimage continuous_subtype_val)
    (hP.preimage continuous_subtype_val) (hQ.preimage continuous_subtype_val)
    (isClosed_empty.preimage continuous_subtype_val) (hP'.preimage continuous_subtype_val)
    (hQ'.preimage continuous_subtype_val) M i
    (f := MapsTo.restrict f _ _ (hPP.union_union hQQ)) (f.continuous.restrict _)
    (fun _ hx => hx)
    (eq_univ_of_forall fun x => x.2) (eq_univ_of_forall fun x => x.2)
    (fun _ hx => hPP hx) (fun _ hx => hQQ hx)
  have hk := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom key)
    ((unionInterEquiv ∅ M i P Q).symm z)
  refine hk.trans ?_
  change (mvConnecting _ _ _ _ M i).hom _ = (mvConnecting _ _ _ _ M i).hom
    ((unionInterEquiv ∅ M i P' Q').symm _)
  congr 1
  exact cohomologyMap_apply_eq_apply
    ((f.continuous.restrict (hPP.union_union hQQ)).restrict _)
    (unionInterHomeomorph P Q).symm.continuous (unionInterHomeomorph P' Q').symm.continuous
    (f.continuous.restrict (hPP.inter_inter hQQ)) (fun _ => rfl) _ _ _ _ z

end Connecting

section Star

variable [T2Space Y] [ParacompactSpace Y] [T2Space Y'] [ParacompactSpace Y'] {P Q : Set Y}
  {P' Q' : Set Y'} (hP : IsClosed P) (hQ : IsClosed Q) (hP' : IsClosed P') (hQ' : IsClosed Q')
  (R) (p q : ℕ)

/-- **The product `a ⋆ b = δ(a|_{P ∩ Q} ∪ b|_{P ∩ Q})`** of `a ∈ Ȟᵖ(P; R)` and `b ∈ Ȟ^q(Q; R)`, in
`Ȟᵖ⁺^q⁺¹(P ∪ Q; R)`. -/
def starProduct :
    cohomology PUnit.{1} ↥P (Subtype.val ⁻¹' ∅) (Smith.fieldCoeff.{0, 0} R) p →ₗ[R]
      cohomology PUnit.{1} ↥Q (Subtype.val ⁻¹' ∅) (Smith.fieldCoeff.{0, 0} R) q →ₗ[R]
        cohomology PUnit.{1} ↥(P ∪ Q) (Subtype.val ⁻¹' ∅) (Smith.fieldCoeff.{0, 0} R)
          (p + q + 1) :=
  ((cup (Smith.smulPairing R (Smith.fieldCoeff.{0, 0} R)) (empty_subset _) rfl).compl₁₂
    (subsetRestrict ∅ _ p (inter_subset_left : P ∩ Q ⊆ P)).hom
    (subsetRestrict ∅ _ q (inter_subset_right : P ∩ Q ⊆ Q)).hom).compr₂
      (unionConnecting isClosed_empty hP hQ _ (p + q)).hom

variable {R p q}

theorem starProduct_apply
    (a : cohomology PUnit.{1} ↥P (Subtype.val ⁻¹' ∅) (Smith.fieldCoeff.{0, 0} R) p)
    (b : cohomology PUnit.{1} ↥Q (Subtype.val ⁻¹' ∅) (Smith.fieldCoeff.{0, 0} R) q) :
    starProduct R hP hQ p q a b = (unionConnecting isClosed_empty hP hQ _ (p + q)).hom
      (cup (Smith.smulPairing R (Smith.fieldCoeff.{0, 0} R)) (empty_subset _) rfl
        ((subsetRestrict ∅ _ p (inter_subset_left : P ∩ Q ⊆ P)).hom a)
        ((subsetRestrict ∅ _ q (inter_subset_right : P ∩ Q ⊆ Q)).hom b)) :=
  rfl

/-- **Naturality of `⋆`**: `f^*(a ⋆ b) = f^*a ⋆ f^*b` for `f : Y' → Y` with `f(P') ⊆ P`,
`f(Q') ⊆ Q`. -/
theorem starProduct_map (f : C(Y', Y)) (hPP : MapsTo f P' P) (hQQ : MapsTo f Q' Q)
    (a : cohomology PUnit.{1} ↥P (Subtype.val ⁻¹' ∅) (Smith.fieldCoeff.{0, 0} R) p)
    (b : cohomology PUnit.{1} ↥Q (Subtype.val ⁻¹' ∅) (Smith.fieldCoeff.{0, 0} R) q) :
    subsetMap _ (p + q + 1) f (hPP.union_union hQQ) (starProduct R hP hQ p q a b) =
      starProduct R hP' hQ' p q (subsetMap _ p f hPP a) (subsetMap _ q f hQQ b) := by
  rw [starProduct_apply, starProduct_apply, unionConnecting_map _ _ hP hQ hP' hQ' f hPP hQQ,
    ← subsetMap_subsetRestrict _ _ f (hPP.inter_inter hQQ) hPP,
    ← subsetMap_subsetRestrict _ _ f (hPP.inter_inter hQQ) hQQ]
  congr 1
  exact cohomologyMap_cup _ _ _ _ _ _ _ _ _ _ _

/-- **Restriction to smaller subsets**: `(a ⋆ b)|_{P' ∪ Q'} = a|_{P'} ⋆ b|_{Q'}`. -/
theorem starProduct_restrict {P₁ Q₁ : Set Y} (hP₁ : IsClosed P₁) (hQ₁ : IsClosed Q₁)
    (hPP : P₁ ⊆ P) (hQQ : Q₁ ⊆ Q)
    (a : cohomology PUnit.{1} ↥P (Subtype.val ⁻¹' ∅) (Smith.fieldCoeff.{0, 0} R) p)
    (b : cohomology PUnit.{1} ↥Q (Subtype.val ⁻¹' ∅) (Smith.fieldCoeff.{0, 0} R) q) :
    (subsetRestrict ∅ _ (p + q + 1) (union_subset_union hPP hQQ)).hom
        (starProduct R hP hQ p q a b) =
      starProduct R hP₁ hQ₁ p q ((subsetRestrict ∅ _ p hPP).hom a)
        ((subsetRestrict ∅ _ q hQQ).hom b) :=
  starProduct_map hP hQ hP₁ hQ₁ (ContinuousMap.id Y) hPP hQQ a b

end Star

end TopComb.Cech

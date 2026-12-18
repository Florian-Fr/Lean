module

public import TopComb.Cech.DiskProduct
public import TopComb.Cech.Spheres

@[expose] public section

/-!
# Closed embeddings and closed excision for the Čech groups of pairs in a space

For a space `X` and `B ⊆ A ⊆ X` the Čech groups `Ȟⁿ_X(A, B; M)` (Bredon, *Introduction to Compact
Transformation Groups*, p. 139) are those of the pair `(A, B)` when `A` is closed and `X` is
Hausdorff. This file records the consequences used for the Thom isomorphism:

* `Cech.bijective_cohomologyInMap_homeomorph`: a homeomorphism `e : Y ≃ₜ Z` induces a bijection
  `Ȟⁿ_Z(Z, B) → Ȟⁿ_Y(Y, e⁻¹B)`;
* `Cech.bijective_cohomologyInMap_of_isClosedEmbedding`: a closed embedding `g : Y → X` onto a
  closed set `S ⊇ B` induces a bijection `Ȟⁿ_X(S, B) → Ȟⁿ_Y(Y, g⁻¹B)`;
* `Cech.bijective_cohomologyInMap_excision`: for closed sets `A₂`, `B₁` of a paracompact
  Hausdorff space `X` the restriction `Ȟⁿ_X(A₂ ∪ B₁, B₁) → Ȟⁿ_X(A₂, A₂ ∩ B₁)` is bijective (closed
  excision for the groups of pairs in `X`), from the closed excision of the Mayer–Vietoris
  sequence (`Cech.excisionEquiv`).
-/

noncomputable section

open Set CategoryTheory Limits Topology

namespace TopComb.Cech

universe u v

variable {R : Type v} [CommRing R] (M : ModuleCat.{max u v} R) (n : ℕ)

section Homeomorph

variable {Y Z : Type u} [TopologicalSpace Y] [TopologicalSpace Z]

/-- **Homeomorphisms and the groups of pairs**: a homeomorphism `e : Y ≃ₜ Z` induces a bijection
`Ȟⁿ_Z(Z, B'; M) → Ȟⁿ_Y(Y, B; M)` for `B = e⁻¹B'`. -/
theorem bijective_cohomologyInMap_homeomorph (e : Y ≃ₜ Z) {B : Set Y} {B' : Set Z}
    (hB : e ⁻¹' B' = B) :
    Function.Bijective (cohomologyInMap (G := PUnit.{1}) .rel M n e.continuous (punit_equivariant _)
      (subset_univ B) (subset_univ B') (fun _ _ => trivial) hB.ge).hom := by
  have h := cohomologyMap_comp_cohomologyToIn (k := .rel) (M := M) (n := n) e.continuous
    (punit_equivariant _) (hBA := subset_univ B) (hBA' := subset_univ B') (fun _ _ => trivial) hB.ge
  have := isIso_cohomologyToIn_univ PUnit.{1} .rel M n B
  have := isIso_cohomologyToIn_univ PUnit.{1} .rel M n B'
  have : IsIso (cohomologyMap (G := PUnit.{1}) .rel M n e.continuous (punit_equivariant _) hB.ge) :=
    (cohomologyIsoOfHomeomorph .rel M n e hB).isIso_hom
  have : IsIso (cohomologyToIn PUnit.{1} .rel (subset_univ B') M n ≫
      cohomologyInMap (G := PUnit.{1}) .rel M n e.continuous (punit_equivariant _)
      (subset_univ B) (subset_univ B') (fun _ _ => trivial) hB.ge) := by
    rw [← h]
    infer_instance
  have := IsIso.of_isIso_comp_left (cohomologyToIn PUnit.{1} .rel (subset_univ B') M n)
    (cohomologyInMap (G := PUnit.{1}) .rel M n e.continuous (punit_equivariant _)
      (subset_univ B) (subset_univ B') (fun _ _ => trivial) hB.ge)
  exact (ConcreteCategory.isIso_iff_bijective _).1 this

end Homeomorph

section Embedding

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] [T2Space X]

/-- **Closed embeddings and the groups of pairs**: a closed embedding `g : Y → X` with image `S`
induces a bijection `Ȟⁿ_X(S, B; M) → Ȟⁿ_Y(Y, g⁻¹B; M)` for `B ⊆ S`. -/
theorem bijective_cohomologyInMap_of_isClosedEmbedding {g : Y → X} (hg : IsClosedEmbedding g)
    {S B : Set X} (hS : range g = S) (hBS : B ⊆ S) {B' : Set Y} (hB : g ⁻¹' B = B') :
    Function.Bijective (cohomologyInMap (G := PUnit.{1}) .rel M n hg.continuous
      (punit_equivariant _)
      (subset_univ B') hBS (fun y _ => hS ▸ mem_range_self y) hB.ge).hom := by
  subst hS
  let e := hg.toIsEmbedding.toHomeomorph
  have hc := cohomologyInMap_comp_eq (G := PUnit.{1}) (k := .rel) (M := M) (n := n)
    (f := e) (g := Subtype.val) (h := g) e.continuous (punit_equivariant _) continuous_subtype_val
    (punit_equivariant _) hg.continuous (punit_equivariant _) (fun _ => rfl) (subset_univ B')
    (subset_univ (Subtype.val ⁻¹' B)) hBS (fun _ _ => trivial) (fun _ h => by
      rw [← hB] at h
      exact h) (fun x _ => x.2) (fun _ h => h) (fun y _ => mem_range_self y) hB.ge
  rw [hc, ModuleCat.hom_comp, LinearMap.coe_comp]
  refine Function.Bijective.comp ?_ ?_
  · refine bijective_cohomologyInMap_homeomorph M n e ?_
    rw [← hB]
    rfl
  · have := isIso_cohomologyInMap_subtypeVal_pair hBS M n hg.isClosed_range
    exact (ConcreteCategory.isIso_iff_bijective _).1 this

end Embedding

section Excision

variable {X : Type u} [TopologicalSpace X] [ParacompactSpace X] [T2Space X]

/-- Closed excision for the groups of pairs in `X`, in the form `Ȟⁿ_X(Y₁ ∪ Y₂, Y₂) →
Ȟⁿ_X(Y₁, Y₁ ∩ Y₂)`. -/
theorem bijective_cohomologyInMap_excision_aux {Y₁ Y₂ : Set X} (hY₁ : IsClosed Y₁)
    (hY₂ : IsClosed Y₂) :
    Function.Bijective (cohomologyInMap (G := PUnit.{1}) .rel M n continuous_id
      (punit_equivariant _)
      (inter_subset_left : Y₁ ∩ Y₂ ⊆ Y₁) (subset_union_right : Y₂ ⊆ Y₁ ∪ Y₂)
      (subset_union_left : Y₁ ⊆ Y₁ ∪ Y₂) inter_subset_right).hom := by
  set W := Y₁ ∪ Y₂ with hW
  have hWc : IsClosed W := hY₁.union hY₂
  have := hWc.isClosedEmbedding_subtypeVal.paracompactSpace
  set C₁ : Set W := Subtype.val ⁻¹' Y₁
  set C₂ : Set W := Subtype.val ⁻¹' Y₂
  have hC₁ : IsClosed C₁ := hY₁.preimage continuous_subtype_val
  have hC₂ : IsClosed C₂ := hY₂.preimage continuous_subtype_val
  have hcov : C₁ ∪ C₂ = univ := eq_univ_of_forall fun x => x.2
  let g : C₁ → X := fun x => x.1.1
  have hg : IsClosedEmbedding g :=
    hWc.isClosedEmbedding_subtypeVal.comp hC₁.isClosedEmbedding_subtypeVal
  have hrange : range g = Y₁ := by
    ext x
    exact ⟨fun ⟨y, hy⟩ => hy ▸ y.2, fun hx => ⟨⟨⟨x, Or.inl hx⟩, hx⟩, rfl⟩⟩
  -- the map of `g` on `Ȟ_X(Y₁, Y₁ ∩ Y₂)` is bijective
  have hg' := bijective_cohomologyInMap_of_isClosedEmbedding M n hg hrange
    (inter_subset_left : Y₁ ∩ Y₂ ⊆ Y₁) (B' := Subtype.val ⁻¹' C₂) (by
      ext x
      exact ⟨fun h => h.2, fun h => ⟨x.2, h⟩⟩)
  -- the map of the inclusion of `W` is bijective
  have hW' := bijective_cohomologyInMap_of_isClosedEmbedding M n
    hWc.isClosedEmbedding_subtypeVal Subtype.range_coe (subset_union_right : Y₂ ⊆ W)
    (B' := C₂) rfl
  -- the map of the inclusion `C₁ → W` on the groups of `W` relative to `C₂` is bijective
  have hexc : Function.Bijective (cohomologyInMap (G := PUnit.{1}) .rel M n
      continuous_subtype_val (punit_equivariant _) (subset_univ (Subtype.val ⁻¹' C₂ : Set C₁))
      (subset_univ C₂) (fun _ _ => trivial) (fun _ h => h)).hom := by
    have h := cohomologyMap_comp_cohomologyToIn (k := .rel) (M := M) (n := n)
      (continuous_subtype_val : Continuous (Subtype.val : C₁ → W)) (punit_equivariant _)
      (hBA := subset_univ (Subtype.val ⁻¹' C₂ : Set C₁)) (hBA' := subset_univ C₂)
      (fun _ _ => trivial) (fun _ h => h)
    have := isIso_cohomologyToIn_univ PUnit.{1} .rel M n (Subtype.val ⁻¹' C₂ : Set C₁)
    have := isIso_cohomologyToIn_univ PUnit.{1} .rel M n C₂
    have := isIso_cohomologyMap_excision hC₂ hC₁ hC₂ hcov subset_rfl M n
    have : IsIso (cohomologyToIn PUnit.{1} .rel (subset_univ C₂) M n ≫
        cohomologyInMap (G := PUnit.{1}) .rel M n continuous_subtype_val (punit_equivariant _)
        (subset_univ (Subtype.val ⁻¹' C₂ : Set C₁)) (subset_univ C₂) (fun _ _ => trivial)
        (fun _ h => h)) := by
      rw [← h]
      infer_instance
    exact (ConcreteCategory.isIso_iff_bijective _).1
      (IsIso.of_isIso_comp_left (cohomologyToIn PUnit.{1} .rel (subset_univ C₂) M n) _)
  have e₁ := cohomologyInMap_comp_eq (G := PUnit.{1}) (k := .rel) (M := M) (n := n)
    (f := g) (g := id) (h := g) hg.continuous (punit_equivariant _) continuous_id
      (punit_equivariant _)
    hg.continuous (punit_equivariant _) (fun _ => rfl) (subset_univ (Subtype.val ⁻¹' C₂ : Set C₁))
    (inter_subset_left : Y₁ ∩ Y₂ ⊆ Y₁) (subset_union_right : Y₂ ⊆ W)
    (fun x _ => hrange ▸ mem_range_self x) (fun x h => ⟨x.2, h⟩)
    (subset_union_left : Y₁ ⊆ W) inter_subset_right
    (fun x _ => Or.inl x.2) (fun _ h => h)
  have e₂ := cohomologyInMap_comp_eq (G := PUnit.{1}) (k := .rel) (M := M) (n := n)
    (f := (Subtype.val : C₁ → W)) (g := Subtype.val) (h := g) continuous_subtype_val
    (punit_equivariant _) continuous_subtype_val (punit_equivariant _) hg.continuous
      (punit_equivariant _)
    (fun _ => rfl) (subset_univ (Subtype.val ⁻¹' C₂ : Set C₁)) (subset_univ C₂)
    (subset_union_right : Y₂ ⊆ W) (fun _ _ => trivial) (fun _ h => h) (fun x _ => x.2)
    (fun _ h => h) (fun x _ => x.1.2) (fun _ h => h)
  have key : Function.Bijective ((cohomologyInMap (G := PUnit.{1}) .rel M n hg.continuous
      (punit_equivariant _) (subset_univ (Subtype.val ⁻¹' C₂ : Set C₁))
        (subset_union_right : Y₂ ⊆ W)
      (fun x _ => Or.inl x.2) (fun _ h => h)).hom) := by
    rw [e₂, ModuleCat.hom_comp, LinearMap.coe_comp]
    exact hexc.comp hW'
  rw [e₁, ModuleCat.hom_comp, LinearMap.coe_comp] at key
  exact (Function.Bijective.of_comp_iff' hg' _).1 key

/-- **Closed excision for the groups of pairs in a space** (Bredon, *Introduction to Compact
Transformation Groups*, p. 139): for closed sets `A₂`, `B₁` of a paracompact Hausdorff space `X`
and `A₁ = A₂ ∪ B₁`, `B₂ = A₂ ∩ B₁`, the restriction `Ȟⁿ_X(A₁, B₁; M) → Ȟⁿ_X(A₂, B₂; M)` is
bijective. -/
theorem bijective_cohomologyInMap_excision {A₁ B₁ A₂ B₂ : Set X} (hA₂ : IsClosed A₂)
    (hB₁ : IsClosed B₁) (h₁ : B₁ ⊆ A₁) (h₂ : B₂ ⊆ A₂) (hA : A₂ ⊆ A₁) (hB : B₂ ⊆ B₁)
    (hA₁ : A₁ ⊆ A₂ ∪ B₁) (hB₂ : A₂ ∩ B₁ ⊆ B₂) :
    Function.Bijective (cohomologyInMap (G := PUnit.{1}) .rel M n continuous_id
      (punit_equivariant _)
      h₂ h₁ hA hB).hom := by
  obtain rfl : A₁ = A₂ ∪ B₁ := hA₁.antisymm (union_subset hA h₁)
  obtain rfl : B₂ = A₂ ∩ B₁ := (subset_inter h₂ hB).antisymm hB₂
  exact bijective_cohomologyInMap_excision_aux M n hA₂ hB₁

/-- **Closed embeddings and excision**: a closed embedding `g : Y → X` into a paracompact
Hausdorff space with `g(Y) ⊆ A ⊆ g(Y) ∪ B` for a closed set `B ⊆ A` induces a bijection
`Ȟⁿ_X(A, B; M) → Ȟⁿ_Y(Y, g⁻¹B; M)`. -/
theorem bijective_cohomologyInMap_of_isClosedEmbedding_of_subset {Y : Type u}
    [TopologicalSpace Y] {g : Y → X} (hg : IsClosedEmbedding g) {A B : Set X} (hB : IsClosed B)
    (hBA : B ⊆ A) (hgA : range g ⊆ A) (hAg : A ⊆ range g ∪ B) {B' : Set Y}
    (hB' : g ⁻¹' B = B') :
    Function.Bijective (cohomologyInMap (G := PUnit.{1}) .rel M n hg.continuous
      (punit_equivariant _) (subset_univ B') hBA (fun y _ => hgA (mem_range_self y))
      hB'.ge).hom := by
  have e := cohomologyInMap_comp_eq (G := PUnit.{1}) (k := .rel) (M := M) (n := n)
    (f := g) (g := id) (h := g) hg.continuous (punit_equivariant _) continuous_id
    (punit_equivariant _) hg.continuous (punit_equivariant _) (fun _ => rfl)
    (subset_univ B') (inter_subset_left : range g ∩ B ⊆ range g) hBA
    (fun y _ => mem_range_self y) (fun y h => ⟨mem_range_self y, hB'.ge h⟩) hgA
    inter_subset_right (fun y _ => hgA (mem_range_self y)) hB'.ge
  rw [e, ModuleCat.hom_comp, LinearMap.coe_comp]
  refine Function.Bijective.comp ?_ (bijective_cohomologyInMap_excision M n hg.isClosed_range hB
    hBA inter_subset_left hgA inter_subset_right hAg subset_rfl)
  refine bijective_cohomologyInMap_of_isClosedEmbedding M n hg rfl inter_subset_left ?_
  rw [preimage_inter, preimage_range, univ_inter, hB']

end Excision

end TopComb.Cech

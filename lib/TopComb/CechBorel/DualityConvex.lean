module

public import TopComb.CechBorel.DualityFibre

/-!
# The Leray–Hirsch map of a product over unions of convex sets

Let `Z` be a compact Hausdorff space with a continuous injective map `j : Z → V` into a normed
space, `(X, A)` a pair of paracompact Hausdorff spaces and `θ : H → Ȟ^*(Z × (X, A); R)` bijective on
every fibre, `H` flat.

* `TopComb.Cech.isLerayHirsch_preimage_of_convex`: if `j(Z)` is convex and `D₁, …, D_k ⊆ V` are
  closed and convex, then the Leray–Hirsch map of `Z × (X, A) → Z` is bijective for
  `K = j⁻¹(D₁ ∪ ⋯ ∪ D_k)`. The proof is by induction on `k` for all `Z` at once: by strong excision
  the pair `(D₁ ∪ ⋯ ∪ D_k, D₂ ∪ ⋯ ∪ D_k)` is replaced by `D₁` and its intersections with
  `D₂, …, D_k`.
* `TopComb.Cech.isLerayHirsch_empty_of_convex_cover`: if `j(Z)` is a finite union of closed convex
  sets, then the Leray–Hirsch map of `Z × (X, A) → Z` is bijective for `K = ∅`.

These are the steps over a cell and its boundary in the proof of Bredon, *Introduction to Compact
Transformation Groups*, Theorem VII.1.4 (p. 372).
-/

@[expose] public section

noncomputable section

open CategoryTheory Set DirectSum TensorProduct Topology

universe u v w

namespace TopComb.Cech

variable {R : Type v} [CommRing R] {Z X : Type u} [TopologicalSpace Z] [TopologicalSpace X]
  {A : Set X} {H : ℕ → Type w} [∀ j, AddCommGroup (H j)] [∀ j, Module R (H j)]
  (θ : ∀ j, H j →ₗ[R] RelCohomology R (Z × X) (Prod.snd ⁻¹' A) j)

/-- The homomorphism `θ` over the points of a subset `C ⊆ Z`. -/
def restrictBase (C : Set Z) (j : ℕ) :
    H j →ₗ[R] RelCohomology R (C × X) (Prod.snd ⁻¹' A) j :=
  (cohomologyMap .rel (Smith.fieldCoeff.{v, u} R) j
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd :
      Continuous fun y : C × X => ((y.1 : Z), y.2)) (fun _ _ => rfl)
    (subset_rfl : Prod.snd ⁻¹' A ⊆ (fun y : C × X => ((y.1 : Z), y.2)) ⁻¹' (Prod.snd ⁻¹' A))).hom
      ∘ₗ θ j

variable {θ} in
theorem bijective_fibreRestrict_restrictBase
    (hθ : ∀ z j, Function.Bijective (fibreRestrict R Z A z j ∘ₗ θ j)) (C : Set Z) (z : C) (j : ℕ) :
    Function.Bijective (fibreRestrict R C A z j ∘ₗ restrictBase θ C j) := by
  have e : fibreRestrict R C A z j ∘ₗ restrictBase θ C j = fibreRestrict R Z A z j ∘ₗ θ j := by
    refine LinearMap.ext fun h => ?_
    exact cohomologyMap_cohomologyMap_apply _ j _ _ _ (fun _ => rfl) _ _ _ _
  rw [e]
  exact hθ z j

variable [CompactSpace Z] [T2Space Z] [ParacompactSpace X] [T2Space X] (hA : IsClosed A)

/-- **The step over a closed subset `C` of the base**: if the Leray–Hirsch map over `C` is
bijective for `C ∩ K₂`, then the Leray–Hirsch map over `Z` is bijective for `(C ∪ K₂, K₂)`. -/
theorem isLerayHirschIn_of_isClosed {C K₁ K₂ : Set Z} (hC : IsClosed C) (hK₁ : IsClosed K₁)
    (hK₂ : IsClosed K₂) (hK : K₂ ⊆ K₁) (hCK : C ∪ K₂ = K₁)
    (h : IsLerayHirsch (continuous_fst : Continuous (Prod.fst : C × X → C)) (restrictBase θ C)
      (Subtype.val ⁻¹' K₂)) :
    IsLerayHirschIn (continuous_fst : Continuous (Prod.fst : Z × X → Z))
      (hA.preimage continuous_snd) θ hK₁ hK₂ hK := by
  have := isCompact_iff_compactSpace.1 hC.isCompact
  have hv := hC.isClosedEmbedding_subtypeVal
  have hf : IsClosedEmbedding fun y : C × X => ((y.1 : Z), y.2) :=
    hv.prodMap IsClosedEmbedding.id
  refine IsLerayHirschIn.of_model _ _ θ hK₁ hK₂ hK h hv.continuous hv.isClosedMap hf.continuous
    hf.isClosedMap (fun _ => rfl) ?_ ?_ rfl ?_ rfl hv.injective.injOn hf.injective.injOn
    fun _ _ => rfl
  · rw [Subtype.range_coe, ← hCK]
    exact subset_union_left
  · rw [Subtype.range_coe, hCK]
  · rintro ⟨z, x⟩ hz
    rw [Subtype.range_coe] at hz
    exact ⟨(⟨z, hz⟩, x), rfl⟩

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [Module.Flat R (⨁ j, H j)]

include hA in
/-- **The Leray–Hirsch map over a convex set relative to a finite union of convex sets** is
bijective. -/
theorem isLerayHirsch_preimage_of_convex (L : List (Set V))
    (hL : ∀ D ∈ L, IsClosed D ∧ Convex ℝ D) :
    ∀ {Z : Type u} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z] {φ : Z → V}
      (_ : Continuous φ) (_ : Function.Injective φ) (_ : Convex ℝ (range φ))
      {θ : ∀ j, H j →ₗ[R] RelCohomology R (Z × X) (Prod.snd ⁻¹' A) j}
      (_ : ∀ z j, Function.Bijective (fibreRestrict R Z A z j ∘ₗ θ j)),
      IsLerayHirsch (continuous_fst : Continuous (Prod.fst : Z × X → Z)) θ
        (φ ⁻¹' ⋃ D ∈ L, D) := by
  induction L with
  | nil =>
    intro Z _ _ _ φ hφ hi hc θ hθ
    have e : φ ⁻¹' ⋃ D ∈ ([] : List (Set V)), D = ∅ := by simp
    rw [e]
    rcases isEmpty_or_nonempty Z with hZ | hZ
    · exact isLerayHirsch_of_eq_univ _ _ (eq_univ_of_forall fun z => (hZ.false z).elim)
    · have : ContractibleSpace (range φ) := hc.contractibleSpace (range_nonempty φ)
      have : ContractibleSpace Z :=
        (hφ.isClosedEmbedding hi).isEmbedding.toHomeomorph.contractibleSpace
      exact isLerayHirsch_empty_of_contractibleSpace θ hθ
  | cons D L ih =>
    intro Z _ _ _ φ hφ hi hc θ hθ
    have hL' : ∀ D ∈ L, IsClosed D ∧ Convex ℝ D := fun D hD => hL D (List.mem_cons_of_mem _ hD)
    have hD := hL D List.mem_cons_self
    have hK₂ : IsClosed (φ ⁻¹' ⋃ D ∈ L, D) :=
      ((List.finite_toSet L).isClosed_biUnion fun D hD => (hL' D hD).1).preimage hφ
    have hC : IsClosed (φ ⁻¹' D) := hD.1.preimage hφ
    have e : φ ⁻¹' D ∪ φ ⁻¹' ⋃ D ∈ L, D = φ ⁻¹' ⋃ D' ∈ D :: L, D' := by
      rw [← preimage_union]
      congr 1
      ext x
      simp
    have := isCompact_iff_compactSpace.1 hC.isCompact
    rw [← e]
    refine (ih hL' hφ hi hc hθ).of_in_right (hA.preimage continuous_snd) (hC.union hK₂) hK₂
      subset_union_right (isLerayHirschIn_of_isClosed θ hA hC _ hK₂ _ rfl ?_)
    refine ih hL' (φ := φ ∘ Subtype.val) (hφ.comp continuous_subtype_val)
      (hi.comp Subtype.val_injective) ?_ (bijective_fibreRestrict_restrictBase hθ _)
    rw [range_comp, Subtype.range_coe, image_preimage_eq_inter_range]
    exact hD.2.inter hc

include hA in
/-- **The Leray–Hirsch theorem for a product over a finite union of convex sets.** -/
theorem isLerayHirsch_empty_of_convex_cover {φ : Z → V} (hφ : Continuous φ)
    (hi : Function.Injective φ) (L : List (Set V)) (hL : ∀ D ∈ L, IsClosed D ∧ Convex ℝ D)
    (hLφ : ∀ D ∈ L, D ⊆ range φ) (hφL : range φ ⊆ ⋃ D ∈ L, D)
    (hθ : ∀ z j, Function.Bijective (fibreRestrict R Z A z j ∘ₗ θ j)) :
    IsLerayHirsch (continuous_fst : Continuous (Prod.fst : Z × X → Z)) θ ∅ := by
  have h₀ := isLerayHirsch_of_eq_univ (continuous_fst : Continuous (Prod.fst : Z × X → Z)) θ
    (K := φ ⁻¹' ⋃ D ∈ L, D) (eq_univ_of_forall fun z => hφL (mem_range_self z))
  clear hφL
  induction L with
  | nil => simpa using h₀
  | cons D L ih =>
    have hL' : ∀ D ∈ L, IsClosed D ∧ Convex ℝ D := fun D hD => hL D (List.mem_cons_of_mem _ hD)
    have hD := hL D List.mem_cons_self
    have hK₂ : IsClosed (φ ⁻¹' ⋃ D ∈ L, D) :=
      ((List.finite_toSet L).isClosed_biUnion fun D hD => (hL' D hD).1).preimage hφ
    have hC : IsClosed (φ ⁻¹' D) := hD.1.preimage hφ
    have e : φ ⁻¹' D ∪ φ ⁻¹' ⋃ D ∈ L, D = φ ⁻¹' ⋃ D' ∈ D :: L, D' := by
      rw [← preimage_union]
      congr 1
      ext x
      simp
    have := isCompact_iff_compactSpace.1 hC.isCompact
    rw [← e] at h₀
    refine ih hL' (fun D hD => hLφ D (List.mem_cons_of_mem _ hD))
      (h₀.of_in_left (hA.preimage continuous_snd) (hC.union hK₂) hK₂
        subset_union_right (isLerayHirschIn_of_isClosed θ hA hC _ hK₂ _ rfl ?_))
    refine isLerayHirsch_preimage_of_convex hA L hL' (φ := φ ∘ Subtype.val)
      (hφ.comp continuous_subtype_val) (hi.comp Subtype.val_injective) ?_
      (bijective_fibreRestrict_restrictBase hθ _)
    rw [range_comp, Subtype.range_coe, image_preimage_eq_inter_range,
      inter_eq_left.2 (hLφ D List.mem_cons_self)]
    exact hD.2

end TopComb.Cech

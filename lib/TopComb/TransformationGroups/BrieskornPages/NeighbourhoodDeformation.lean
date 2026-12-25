module

public import TopComb.Cech.ClosedRestriction
public import TopComb.Cech.FiniteDisjointUnion

/-!
# Closed subsets with deformations into every neighbourhood

Let `X` be a paracompact Hausdorff space and `F ⊆ X` closed. Suppose that for every open set
`U ⊇ F` there is a homotopy from the identity of `X` to a map with values in `U` that keeps `F` in
`F`. Then `Ȟⁿ(X, F; M) = 0` for all `n`, and the restriction `Ȟⁿ(X; M) → Ȟⁿ(F; M)` is an
isomorphism (`TopComb.Cech.subsingleton_cohomology_of_deformations`,
`TopComb.Cech.bijective_cohomologyRestriction_of_deformations`). The proof is the tautness of Čech
cohomology: a class of `Ȟⁿ(X, F)` comes from `Ȟⁿ(X, N)` for a neighbourhood `N` of `F`. No
retraction to `F` is needed.
-/

@[expose] public section

noncomputable section

open Set CategoryTheory Topology

universe u v

namespace TopComb.Cech

variable {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {R : Type v}
  [CommRing R] (M : ModuleCat.{max u v} R) (n : ℕ)

/-- **Deformations into every neighbourhood of `F`**: homotopies from the identity to a map into
`U` that keep `F` in `F`, for every open `U ⊇ F`. -/
def HasNeighbourhoodDeformations (F : Set X) : Prop :=
  ∀ U, IsOpen U → F ⊆ U → ∃ (D : C(X, X)) (H : (ContinuousMap.id X).Homotopy D),
    (∀ t, ∀ x ∈ F, H (t, x) ∈ F) ∧ ∀ x, D x ∈ U

variable {F : Set X}

/-- **The cohomology relative to `F` vanishes** if there are deformations into every
neighbourhood of `F`. -/
theorem subsingleton_cohomology_of_deformations (h : HasNeighbourhoodDeformations F) :
    Subsingleton (cohomology PUnit.{1} X F M n) := by
  refine subsingleton_of_forall_eq 0 fun x => ?_
  obtain ⟨N, ⟨_, hN⟩, y, rfl⟩ := (tautSystem_id F).exists_restrictMap_eq M n x
  obtain ⟨U, hU, hFU, hUN⟩ := mem_nhdsSet_iff_exists.1 hN
  obtain ⟨D, H, hF, hD⟩ := h U hU hFU
  have hFN : F ⊆ N := hFU.trans hUN
  have hDF : F ⊆ D ⁻¹' F := fun x hx => by
    have := hF 1 x hx
    rwa [H.apply_one] at this
  have e := cohomologyMap_eq_of_homotopy (k := .rel) (M := M) (n := n) H (A := F) (B := F) hF
    subset_rfl hDF
  have h0 : Subsingleton (cohomology PUnit.{1} X univ M n) :=
    ModuleCat.subsingleton_of_isZero (isZero_cohomology_univ .rel M n)
  set x := (restrictMap M n hFN).hom y with hx
  have h₁ : (cohomologyMap (G := PUnit.{1}) .rel M n (ContinuousMap.id X).continuous
      (fun _ _ => rfl) subset_rfl).hom x = x :=
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (cohomologyMap_eq_id .rel M n
      (ContinuousMap.id X).continuous (fun _ _ => rfl) rfl (A := F) subset_rfl)) x
  have h₂ : x = (cohomologyMap .rel M n continuous_id (punit_equivariant _)
      (show F ⊆ id ⁻¹' N from hFN)).hom y := by
    rw [hx, restrictMap, ← cohomologyMap_id_eq_restrict M n]
  refine h₁.symm.trans ((congrArg (fun φ => φ.hom x) e).trans ?_)
  rw [h₂]
  refine (cohomologyMap_apply_comp D.continuous continuous_id D.continuous (fun _ => rfl) hFN hDF
    (hDF.trans (preimage_mono hFN)) y).trans ?_
  have hDN : (univ : Set X) ⊆ D ⁻¹' N := fun x _ => hUN (hD x)
  refine (cohomologyMap_apply_comp (B₁ := univ) (f := id) (g := D) continuous_id D.continuous
    D.continuous (fun _ => rfl) hDN (subset_univ _) (hDF.trans (preimage_mono hFN)) y).symm.trans ?_
  rw [Subsingleton.elim ((cohomologyMap .rel M n D.continuous (fun _ _ => rfl) hDN).hom y) 0,
    map_zero]

/-- **The restriction to `F` is an isomorphism** if there are deformations into every
neighbourhood of the closed set `F`. -/
theorem bijective_cohomologyRestriction_of_deformations (hFc : IsClosed F)
    (h : HasNeighbourhoodDeformations F) :
    Function.Bijective (cohomologyRestriction F M n).hom := by
  have h₁ := subsingleton_cohomology_of_deformations M n h
  have h₂ := subsingleton_cohomology_of_deformations M (n + 1) h
  refine ⟨(injective_iff_map_eq_zero _).2 fun z hz => ?_, fun y => ?_⟩
  · obtain ⟨w, rfl⟩ := (exact_closedPair₁ F M n hFc z).1 hz
    rw [Subsingleton.elim w 0, map_zero]
  · exact (exact_closedPair₂ F M n hFc y).1 (Subsingleton.elim _ _)

/-- **The restriction between two closed subsets** `F ⊆ C` of a space, with deformations of `C`
into every neighbourhood of `F` in `C`. -/
theorem bijective_subsetRestrict_of_deformations {C F : Set X} (hC : IsClosed C)
    (hF : IsClosed F) (hFC : F ⊆ C)
    (h : HasNeighbourhoodDeformations (Subtype.val ⁻¹' F : Set ↥C)) :
    Function.Bijective (subsetRestrict ∅ M n hFC).hom := by
  have : ParacompactSpace C := hC.isClosedEmbedding_subtypeVal.paracompactSpace
  have h₁ := bijective_cohomologyRestriction_of_deformations M n
    (hF.preimage continuous_subtype_val) h
  let e := (cohomologyIsoOfHomeomorph .rel M n (preimageValHomeomorphOfSubset hFC).symm
    (A := (Subtype.val ⁻¹' ∅ : Set ↥F)) (B := ∅) rfl).toLinearEquiv
  have h₂ : ⇑(subsetRestrict ∅ M n hFC).hom =
      e ∘ (cohomologyRestriction (Subtype.val ⁻¹' F : Set ↥C) M n).hom := funext fun x =>
    (cohomologyMap_apply_comp (B := ∅) (preimageValHomeomorphOfSubset hFC).symm.continuous
      continuous_subtype_val (continuous_inclusion hFC) (fun _ => rfl) (empty_subset _)
      (fun _ h => h) (fun _ h => h) x).symm
  rw [h₂]
  exact e.bijective.comp h₁

end TopComb.Cech

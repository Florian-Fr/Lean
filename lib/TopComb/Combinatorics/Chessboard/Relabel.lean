module

public import PaperLib.AlgebraicTopology.SimplicialComplex.Shellability

/-!
# Relabeling a shelling

A bijection of vertex types transfers a shelling when it identifies the face predicates.
This compares the rook and indexed-join models in Theorem 3.2 of arXiv:1702.05466.
-/

@[expose] public section

open Finset PreAbstractSimplicialComplex

namespace TopComb

/-- A bijection identifying the faces transfers shellability. This is the relabeling used
between the chessboard models of Theorem 3.2 of arXiv:1702.05466. -/
theorem isShellable_of_equiv_image
    {α β : Type*} [DecidableEq α] [DecidableEq β]
    {K : PreAbstractSimplicialComplex α} {L : PreAbstractSimplicialComplex β} {d : ℕ}
    (e : α ≃ β) (hK : K.IsShellable d)
    (hmem : ∀ σ, σ ∈ L ↔ σ.image e.symm ∈ K) : L.IsShellable d := by
  obtain ⟨m, F, hF, hKF⟩ := isShellable_iff.mp hK
  refine isShellable_iff.mpr ⟨m, fun j => (F j).image e, ?_, ?_⟩
  · refine isShellingOrder_iff_finset.mpr ⟨?_, ?_⟩
    · intro j
      rw [card_image_of_injective _ e.injective]
      exact (isShellingOrder_iff_finset.mp hF).1 j
    · intro i j hij
      obtain ⟨q, x, hqj, hxj, hsub, hqx⟩ :=
        (isShellingOrder_iff_finset.mp hF).2 i j hij
      refine ⟨q, e x, hqj, mem_image_of_mem e hxj, ?_, ?_⟩
      · rw [← image_inter _ _ e.injective, ← image_inter _ _ e.injective]
        exact image_subset_image hsub
      · rw [← image_inter _ _ e.injective, hqx, image_erase e.injective]
  · refine SetLike.ext fun σ => ?_
    rw [hmem, hKF, mem_ofFacets_iff, mem_ofFacets_iff]
    constructor
    · rintro ⟨hne, j, hsub⟩
      refine ⟨hne.of_image, j, fun b hb => ?_⟩
      exact mem_image.mpr
        ⟨e.symm b, hsub (mem_image_of_mem _ hb), e.apply_symm_apply b⟩
    · rintro ⟨hne, j, hsub⟩
      refine ⟨hne.image e.symm, j, ?_⟩
      intro a hx
      obtain ⟨b, hb, hba⟩ := mem_image.mp hx
      obtain ⟨a', ha', hab⟩ := mem_image.mp (hsub hb)
      rw [← hba, ← hab, e.symm_apply_apply]
      exact ha'

end TopComb

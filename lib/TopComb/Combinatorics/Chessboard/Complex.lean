module

public import TopComb.Combinatorics.Chessboard.Facets
public import PaperLib.AlgebraicTopology.SimplicialComplex.Shellability

@[expose] public section

/-!
# Multiple chessboard complexes on their vertices

The multiple chessboard complex has one vertex for each square in a column of positive
capacity. Its faces are the nonempty legal rook configurations. This vertex type permits
zero capacities while retaining the definition of an abstract simplicial complex, in which
every ambient vertex is a face.

Shellability transfers from the legal rook precomplex by restricting its facets to these
vertices. This supplies the abstract-complex form of Theorem 3.1 of arXiv:1702.05466.
-/

open Finset PreAbstractSimplicialComplex

namespace TopComb

/-- Restricting to a subtype that contains every face vertex preserves a shelling.
This is the vertex restriction used for Theorem 3.1 of arXiv:1702.05466. -/
theorem isShellable_of_subtype_image
    {α : Type*} [DecidableEq α] {p : α → Prop} [DecidablePred p]
    {K : PreAbstractSimplicialComplex α} {L : PreAbstractSimplicialComplex (Subtype p)}
    {d : ℕ} (hK : K.IsShellable d)
    (hmem : ∀ σ, σ ∈ L ↔ σ.image Subtype.val ∈ K)
    (hsupport : ∀ σ ∈ K, ∀ x ∈ σ, p x) : L.IsShellable d := by
  obtain ⟨m, F, hF, hKF⟩ := isShellable_iff.mp hK
  have hcard := (isShellingOrder_iff_finset.mp hF).1
  have hfacet : ∀ j, F j ∈ K := by
    intro j
    rw [hKF, mem_ofFacets_iff]
    refine ⟨card_pos.mp ?_, j, subset_rfl⟩
    rw [hcard j]
    omega
  let G : Fin m → Finset (Subtype p) := fun j ↦ (F j).subtype p
  refine isShellable_iff.mpr ⟨m, G, ?_, ?_⟩
  · refine isShellingOrder_iff_finset.mpr ⟨?_, ?_⟩
    · intro j
      dsimp only [G]
      rw [card_subtype, filter_eq_self.mpr (hsupport (F j) (hfacet j)), hcard j]
    · intro i j hij
      obtain ⟨q, x, hqj, hxj, hsub, hqx⟩ :=
        (isShellingOrder_iff_finset.mp hF).2 i j hij
      let y : Subtype p := ⟨x, hsupport (F j) (hfacet j) x hxj⟩
      refine ⟨q, y, hqj, ?_, ?_, ?_⟩
      · exact mem_subtype.mpr hxj
      · intro z hz
        have hz' : z.val ∈ F i ∩ F j := by
          simpa only [G, mem_inter, mem_subtype] using hz
        simpa only [G, mem_inter, mem_subtype] using hsub hz'
      · ext z
        have hz : z.val ∈ F q ∩ F j ↔ z.val ∈ (F j).erase x := by rw [hqx]
        simpa only [G, mem_inter, mem_subtype, mem_erase, ne_eq, Subtype.ext_iff, y] using hz
  · refine SetLike.ext fun σ ↦ ?_
    rw [hmem, hKF, mem_ofFacets_iff, mem_ofFacets_iff]
    constructor
    · rintro ⟨hne, j, hsub⟩
      exact ⟨hne.of_image, j, fun a ha ↦ mem_subtype.mpr (hsub (mem_image_of_mem _ ha))⟩
    · rintro ⟨hne, j, hsub⟩
      refine ⟨hne.image Subtype.val, j, ?_⟩
      intro x hx
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
      exact mem_subtype.mp (hsub ha)

/-- The multiple chessboard complex of Theorem 3.1 of arXiv:1702.05466, with the squares
in positive-capacity columns as its vertices. -/
def multiChessCx {n : ℕ} (m : ℕ) (k : Fin n → ℕ) :
    AbstractSimplicialComplex {v : Fin m × Fin n // 0 < k v.2} where
  faces := {σ | σ.image Subtype.val ∈ Chessboard.legalPre univ k}
  isRelLowerSet_faces := by
    intro σ hσ
    obtain ⟨hne, hlower⟩ := (Chessboard.legalPre univ k).isRelLowerSet_faces hσ
    exact ⟨hne.of_image, fun τ hτσ hτ ↦
      hlower (image_subset_image hτσ) (hτ.image Subtype.val)⟩
  singleton_mem v := by
    change Finset.image Subtype.val ({v} : Finset {w : Fin m × Fin n // 0 < k w.2}) ∈
      Chessboard.legalPre univ k
    rw [image_singleton, Chessboard.mem_legalPre]
    refine ⟨singleton_nonempty _, ?_, ?_, ?_⟩
    · exact fun _ _ ↦ mem_univ _
    · intro x hx y hy _
      exact (mem_singleton.mp hx).trans (mem_singleton.mp hy).symm
    · intro i
      by_cases hi : v.val.2 = i
      · have hpos : 1 ≤ k i := by
          simpa only [hi] using Nat.succ_le_of_lt v.property
        simpa [Chessboard.column, filter_singleton, hi] using hpos
      · simp [Chessboard.column, filter_singleton, hi]

/-- Faces correspond exactly to legal rook configurations under the vertex inclusion. -/
@[simp]
theorem mem_multiChessCx {m n : ℕ} {k : Fin n → ℕ}
    {σ : Finset {v : Fin m × Fin n // 0 < k v.2}} :
    σ ∈ multiChessCx m k ↔ σ.image Subtype.val ∈ Chessboard.legalPre univ k := Iff.rfl

/-- Every square of a legal rook configuration lies in a column of positive capacity. -/
theorem Chessboard.capacity_pos_of_mem_legalPre
    {α : Type*} [DecidableEq α] {n : ℕ} {U : Finset α} {k : Fin n → ℕ}
    {σ : Finset (α × Fin n)} (hσ : σ ∈ legalPre U k) {v : α × Fin n}
    (hv : v ∈ σ) : 0 < k v.2 := by
  have hcol : 0 < (column σ v.2).card :=
    card_pos.mpr ⟨v.1, mem_column.mpr hv⟩
  exact hcol.trans_le ((mem_legalPre.mp hσ).2.2.2 v.2)

/-- A shelling of the legal rook precomplex gives a shelling of the abstract multiple
chessboard complex, as in Theorem 3.1 of arXiv:1702.05466. -/
theorem isShellable_multiChessCx_of_legalPre {m n d : ℕ} (k : Fin n → ℕ)
    (h : (Chessboard.legalPre (univ : Finset (Fin m)) k).IsShellable d) :
    (multiChessCx m k).IsShellable d := by
  rw [AbstractSimplicialComplex.isShellable_def]
  apply isShellable_of_subtype_image h
  · exact fun _ ↦ mem_multiChessCx
  · exact fun _ hσ _ hv ↦ Chessboard.capacity_pos_of_mem_legalPre hσ hv

end TopComb

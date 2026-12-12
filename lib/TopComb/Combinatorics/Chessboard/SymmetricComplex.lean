module

public import TopComb.Combinatorics.Chessboard.SymmetricBasic
public import TopComb.Combinatorics.Chessboard.Complex

/-!
# The symmetric multiple chessboard complex on its vertices

The faces are rook configurations satisfying the column capacities after some permutation.
When the total capacity is positive, every board square is a vertex; when it is zero, the
vertex type is empty. This realizes all nonnegative capacities in Theorem 3.2 of
arXiv:1702.05466 without adjoining singleton faces to zero-capacity configurations.
-/

@[expose] public section

open Finset

namespace TopComb

/-- The symmetric multiple chessboard complex of Theorem 3.2 of arXiv:1702.05466, on its
vertex set. All squares are vertices when the total capacity is positive. -/
def symmetricMultiChessCx {n : ℕ} (m : ℕ) (k : Fin n → ℕ) :
    AbstractSimplicialComplex {_v : Fin m × Fin n // 0 < ∑ i, k i} where
  faces := {σ | σ.image Subtype.val ∈ Chessboard.symmetricPre univ k}
  isRelLowerSet_faces := by
    intro σ hσ
    obtain ⟨hne, hlower⟩ := (Chessboard.symmetricPre univ k).isRelLowerSet_faces hσ
    exact ⟨hne.of_image, fun τ hτσ hτ =>
      hlower (image_subset_image hτσ) (hτ.image Subtype.val)⟩
  singleton_mem v := by
    change Finset.image Subtype.val ({v} : Finset {_w : Fin m × Fin n // 0 < ∑ i, k i}) ∈
      Chessboard.symmetricPre univ k
    rw [image_singleton, Chessboard.mem_symmetricPre]
    obtain ⟨j, hj⟩ : ∃ j, 0 < k j := by
      by_contra! h
      have hzero : ∑ i, k i = 0 := sum_eq_zero fun i _ => Nat.eq_zero_of_le_zero (h i)
      have hpos := v.property
      omega
    refine ⟨singleton_nonempty _, Equiv.swap v.val.2 j, ?_, ?_, ?_⟩
    · exact fun _ _ => mem_univ _
    · intro x hx y hy _
      exact (mem_singleton.mp hx).trans (mem_singleton.mp hy).symm
    · intro i
      by_cases hi : v.val.2 = i
      · subst i
        simpa [Chessboard.column, filter_singleton] using Nat.succ_le_of_lt hj
      · simp [Chessboard.column, filter_singleton, hi]

/-- Membership in the symmetric abstract complex is the permuted-capacity predicate. -/
@[simp]
theorem mem_symmetricMultiChessCx {m n : ℕ} {k : Fin n → ℕ}
    {σ : Finset {_v : Fin m × Fin n // 0 < ∑ i, k i}} :
    σ ∈ symmetricMultiChessCx m k ↔
      σ.image Subtype.val ∈ Chessboard.symmetricPre univ k := Iff.rfl

/-- A nonempty symmetric rook configuration requires positive total capacity. -/
theorem Chessboard.sum_pos_of_mem_symmetricPre
    {α : Type*} [DecidableEq α] {n : ℕ} {U : Finset α} {k : Fin n → ℕ}
    {σ : Finset (α × Fin n)} (hσ : σ ∈ symmetricPre U k) : 0 < ∑ i, k i :=
  (card_pos.mpr hσ.1).trans_le (card_le_of_mem_symmetricPre hσ)

/-- A shelling of the symmetric rook precomplex gives a shelling on its vertex set.
This is the abstract-complex interface for Theorem 3.2 of arXiv:1702.05466. -/
theorem isShellable_symmetricMultiChessCx_of_pre {m n d : ℕ} (k : Fin n → ℕ)
    (h : (Chessboard.symmetricPre (univ : Finset (Fin m)) k).IsShellable d) :
    (symmetricMultiChessCx m k).IsShellable d := by
  rw [AbstractSimplicialComplex.isShellable_def]
  apply isShellable_of_subtype_image h
  · exact fun _ => mem_symmetricMultiChessCx
  · exact fun _ hσ _ _ => Chessboard.sum_pos_of_mem_symmetricPre hσ

end TopComb

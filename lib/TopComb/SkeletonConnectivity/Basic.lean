module

public import TopComb.Polytopes.SimplexFaces
public import TopComb.Polytopes.Graph
public import Mathlib.Data.Set.Card.Arithmetic

/-! # The graphs of the skeleta of a polytope (arXiv:0801.0939) -/

@[expose] public section

namespace TopComb.SkeletonConnectivity
open Set Convex Polytopes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {P A B F H J : Set E} {r : ℕ}

/-- The faces of rank `r`, i.e. dimension `r-1` for nonempty faces. -/
def layer (P : Set E) (r : ℕ) := {A | IsFace P A ∧ faceRank A = r}

/-- The faces of rank `r` containing `F`. -/
def above (P F : Set E) (r : ℕ) := {A ∈ layer P r | F ⊆ A}

/-- Two sets contained in a common face of rank `r+1`. -/
def Together (P : Set E) (r : ℕ) (A B : Set E) : Prop :=
  ∃ H ∈ layer P (r+1), A ⊆ H ∧ B ⊆ H

/-- The graph `Gₖ(P)` of Athanasiadis. -/
def skeleton (P : Set E) (k : ℕ) : SimpleGraph (layer P (k+1)) where
  Adj A B := A ≠ B ∧ Together P (k+1) A.val B.val
  symm := ⟨fun _ _ h => by
    obtain ⟨hne, H, hH, hA, hB⟩ := h
    exact ⟨hne.symm, H, hH, hB, hA⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The connectivity in Theorem 1.1, using addition to express codimension two. -/
def bound (d k : ℕ) : ℕ := if k + 2 = d then d else (k + 1) * (d - k)

theorem layer_fin (hP : IsPolytope P) (r) : (layer P r).Finite :=
  hP.finite_faces.subset fun _ h => h.1

theorem above_fin (hP : IsPolytope P) (F r) : (above P F r).Finite :=
  (layer_fin hP r).subset fun _ h => h.1

theorem above_empty (P : Set E) (r) : above P ∅ r = layer P r := by
  ext
  simp [above]

theorem nonempty_of_rank (h : 0 < faceRank F) : F.Nonempty :=
  nonempty_iff_ne_empty.mpr (fun he => h.ne' (faceRank_eq_zero_iff.mpr he))

variable [FiniteDimensional ℝ E]

theorem rank_lt (hP : IsPolytope P) (hA : IsFace P A) (hB : IsFace P B)
    (h : A ⊂ B) : faceRank A < faceRank B :=
  faceRank_lt hP (F := ⟨A, hA⟩) (G := ⟨B, hB⟩) h

theorem rank_le (hP : IsPolytope P) (hA : IsFace P A) (hB : IsFace P B)
    (h : A ⊆ B) : faceRank A ≤ faceRank B := by
  rcases h.eq_or_ssubset with rfl | he
  · exact le_rfl
  exact (rank_lt hP hA hB he).le

theorem eq_of_rank (hP : IsPolytope P) (hA : IsFace P A) (hB : IsFace P B)
    (h : A ⊆ B) (hr : faceRank B ≤ faceRank A) : A = B :=
  h.antisymm (by by_contra hn; exact hr.not_gt (rank_lt hP hA hB ⟨h, hn⟩))

/-- Two distinct covers of a face intersect in precisely that face. -/
theorem cover_inter (hP : IsPolytope P) (hA : A ∈ layer P r)
    (hH : H ∈ above P A (r+1)) (hJ : J ∈ above P A (r+1)) (hne : H ≠ J) :
    H ∩ J = A := by
  have hl : faceRank (H ∩ J) < faceRank H := by
    refine rank_lt hP (hH.1.1.inter hJ.1.1) hH.1.1 ⟨inter_subset_left, fun he => ?_⟩
    exact hne (eq_of_rank hP hH.1.1 hJ.1.1 (he.trans inter_subset_right)
      (hJ.1.2.trans hH.1.2.symm).le)
  rw [hH.1.2] at hl
  exact (eq_of_rank hP hA.1 (hH.1.1.inter hJ.1.1)
    (subset_inter hH.2 hJ.2) (by rw [hA.2]; omega)).symm

end TopComb.SkeletonConnectivity

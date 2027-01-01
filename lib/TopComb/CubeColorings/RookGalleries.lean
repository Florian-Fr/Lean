module

public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The rank of the roots of a rook gallery

A rook gallery is a sequence of pairs `(a i, b i)` in which consecutive terms have the same first or
the same second entry. If zero is a convex combination of the vectors `e_{a i} - e_{b i}` of a
gallery with `m` terms, these vectors have rank at most `m - 2`. This is Lemma 5.1 of H. Wu and
N. Yang, arXiv:2607.19276.

* `TopComb.CubeColorings.rootVector`: the vector `e_a - e_b`;
* `TopComb.CubeColorings.IsRookGallery`: rook galleries;
* `TopComb.CubeColorings.finrank_span_rootVector_add_two_le`: Lemma 5.1 of arXiv:2607.19276.

The proof counts the entries. Each step of a gallery changes at most one of the two
entries, so the numbers of the first entries and of the second entries have the sum at most `m + 1`.
At least two entries occur in both places, and the rank is smaller than the number of all entries.
-/

@[expose] public section

namespace TopComb.CubeColorings

open Finset Module

variable {α : Type*} [DecidableEq α]

/-- The root `e_a - e_b` of a pair `(a, b)`. -/
def rootVector (l : α × α) : α → ℝ := Pi.single l.1 (1 : ℝ) - Pi.single l.2 (1 : ℝ)

theorem rootVector_swap (l : α × α) : rootVector l.swap = -rootVector l := (neg_sub _ _).symm

theorem rootVector_apply (l : α × α) (s : α) :
    rootVector l s = (if l.1 = s then 1 else 0) - if l.2 = s then 1 else 0 := by
  simp [rootVector, Pi.single_apply, eq_comm]

omit [DecidableEq α] in
/-- A **rook gallery**: consecutive terms have the same first or the same second entry. -/
def IsRookGallery {m : ℕ} (l : Fin m → α × α) : Prop :=
  ∀ (i : ℕ) (hi : i + 1 < m), (l ⟨i, (Nat.lt_succ_self i).trans hi⟩).1 = (l ⟨i + 1, hi⟩).1 ∨
    (l ⟨i, (Nat.lt_succ_self i).trans hi⟩).2 = (l ⟨i + 1, hi⟩).2

/-- The numbers of the first entries and of the second entries of a rook gallery. -/
theorem IsRookGallery.card_image_add_card_image_le {m : ℕ} {l : Fin (m + 1) → α × α}
    (h : IsRookGallery l) :
    #(univ.image fun i => (l i).1) + #(univ.image fun i => (l i).2) ≤ m + 2 := by
  suffices H : ∀ k ≤ m, #((univ.filter fun i : Fin (m + 1) => i.1 ≤ k).image fun i => (l i).1) +
      #((univ.filter fun i : Fin (m + 1) => i.1 ≤ k).image fun i => (l i).2) ≤ k + 2 by
    have h1 := H m le_rfl
    rwa [Finset.filter_true_of_mem fun i _ => Nat.lt_succ_iff.1 i.2] at h1
  intro k
  induction k with
  | zero =>
    intro _
    have h1 : (univ.filter fun i : Fin (m + 1) => i.1 ≤ 0) = {0} := by
      ext i
      rw [mem_filter, mem_singleton]
      exact ⟨fun h => Fin.ext (Nat.le_zero.1 h.2), fun h => ⟨mem_univ _, h ▸ le_rfl⟩⟩
    rw [h1, image_singleton, image_singleton, card_singleton, card_singleton]
  | succ k ih =>
    intro hk
    have hk' : k + 1 < m + 1 := Nat.lt_succ_of_le hk
    have h1 : (univ.filter fun i : Fin (m + 1) => i.1 ≤ k + 1) =
        insert ⟨k + 1, hk'⟩ (univ.filter fun i : Fin (m + 1) => i.1 ≤ k) := by
      ext i
      simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
      omega
    have hmem : (⟨k, by omega⟩ : Fin (m + 1)) ∈
        (univ.filter fun i : Fin (m + 1) => i.1 ≤ k) := by simp
    have h2 := ih (by omega)
    rw [h1, image_insert, image_insert]
    rcases h k hk' with h3 | h3
    · rw [← h3, insert_eq_of_mem (mem_image_of_mem (fun i => (l i).1) hmem)]
      have := card_insert_le (l ⟨k + 1, hk'⟩).2
        ((univ.filter fun i : Fin (m + 1) => i.1 ≤ k).image fun i => (l i).2)
      omega
    · rw [← h3, insert_eq_of_mem (mem_image_of_mem (fun i => (l i).2) hmem)]
      have := card_insert_le (l ⟨k + 1, hk'⟩).1
        ((univ.filter fun i : Fin (m + 1) => i.1 ≤ k).image fun i => (l i).1)
      omega

/-- The rank of roots is smaller than the number of their entries. -/
theorem finrank_span_rootVector_lt {κ : Type*} [Fintype κ] [Nonempty κ] (l : κ → α × α) :
    finrank ℝ (Submodule.span ℝ (Set.range fun i => rootVector (l i))) <
      #((univ.image fun i => (l i).1) ∪ univ.image fun i => (l i).2) := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty κ›
  set U := (univ.image fun i => (l i).1) ∪ univ.image fun i => (l i).2
  have h₀ : (l i₀).1 ∈ U := mem_union_left _ (mem_image_of_mem _ (mem_univ _))
  let T : Finset (α → ℝ) := (U.erase (l i₀).1).image fun s => rootVector (s, (l i₀).1)
  have hT : ∀ s ∈ U, rootVector (s, (l i₀).1) ∈ Submodule.span ℝ (T : Set (α → ℝ)) := by
    intro s hs
    by_cases h : s = (l i₀).1
    · rw [h, rootVector, sub_self]
      exact zero_mem _
    · exact Submodule.subset_span (mem_image_of_mem _ (mem_erase.2 ⟨h, hs⟩))
  have hle : Submodule.span ℝ (Set.range fun i => rootVector (l i)) ≤
      Submodule.span ℝ (T : Set (α → ℝ)) := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have h1 : rootVector (l i) = rootVector ((l i).1, (l i₀).1) - rootVector ((l i).2, (l i₀).1) :=
      (sub_sub_sub_cancel_right _ _ _).symm
    change rootVector (l i) ∈ _
    rw [h1]
    exact sub_mem (hT _ (mem_union_left _ (mem_image_of_mem _ (mem_univ _))))
      (hT _ (mem_union_right _ (mem_image_of_mem _ (mem_univ _))))
  have : FiniteDimensional ℝ (Submodule.span ℝ (T : Set (α → ℝ))) :=
    FiniteDimensional.span_finset ℝ T
  calc _ ≤ finrank ℝ (Submodule.span ℝ (T : Set (α → ℝ))) := Submodule.finrank_mono hle
    _ ≤ #T := finrank_span_finset_le_card T
    _ ≤ #(U.erase (l i₀).1) := card_image_le
    _ < #U := card_erase_lt_of_mem h₀

/-- Two entries occur in both places if zero is a convex combination of the roots. -/
theorem two_le_card_inter {κ : Type*} [Fintype κ] {l : κ → α × α} (hne : ∀ i, (l i).1 ≠ (l i).2)
    (h0 : (0 : α → ℝ) ∈ convexHull ℝ (Set.range fun i => rootVector (l i))) :
    2 ≤ #((univ.image fun i => (l i).1) ∩ univ.image fun i => (l i).2) := by
  classical
  obtain ⟨w, hw, hw1, hw0⟩ : ∃ w : κ → ℝ, (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧
      ∑ i, w i • rootVector (l i) = 0 := by
    rw [convexHull_range_eq_exists_affineCombination] at h0
    obtain ⟨s, w, hw, hw1, h⟩ := h0
    refine ⟨fun i => if i ∈ s then w i else 0, fun i => ?_, by simpa using hw1, ?_⟩
    · dsimp only
      split_ifs with hi
      · exact hw i hi
      · exact le_rfl
    · rw [s.affineCombination_eq_linear_combination _ _ hw1] at h
      simpa using h
  have hflow : ∀ s, (∑ i, if (l i).1 = s then w i else 0) =
      ∑ i, if (l i).2 = s then w i else 0 := by
    intro s
    have h1 := congrFun hw0 s
    simp only [Finset.sum_apply, Pi.smul_apply, rootVector_apply, smul_eq_mul, mul_sub, mul_ite,
      mul_one, mul_zero, Finset.sum_sub_distrib, Pi.zero_apply] at h1
    exact sub_eq_zero.1 h1
  obtain ⟨i, hi⟩ : ∃ i, 0 < w i := by
    by_contra h
    push Not at h
    have := Finset.sum_nonpos fun i (_ : i ∈ univ) => h i
    linarith
  have key : ∀ f g : κ → α, (∀ s, (∑ i, if f i = s then w i else 0) =
      ∑ i, if g i = s then w i else 0) → f i ∈ univ.image g := by
    intro f g hfg
    by_contra h
    have h1 : (∑ j, if g j = f i then w j else 0) = 0 := Finset.sum_eq_zero fun j _ =>
      ite_eq_right fun hj => (h (mem_image.2 ⟨j, mem_univ _, hj⟩)).elim
    rw [← hfg] at h1
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => by
      split_ifs
      · exact hw j
      · exact le_rfl).1 h1 i (mem_univ i)
    rw [ite_eq_left rfl] at h2
    exact hi.ne' h2
  refine one_lt_card.2 ⟨(l i).1, mem_inter.2 ⟨mem_image_of_mem (fun i => (l i).1) (mem_univ i),
    key (fun i => (l i).1) (fun i => (l i).2) hflow⟩, (l i).2,
    mem_inter.2 ⟨key (fun i => (l i).2) (fun i => (l i).1) fun s => (hflow s).symm,
      mem_image_of_mem (fun i => (l i).2) (mem_univ i)⟩, hne i⟩

/-- **The rank of a rook gallery** (Lemma 5.1 of arXiv:2607.19276). If zero is in the convex hull of
the roots of a rook gallery with `m` terms, the rank of the roots is at most `m - 2`. -/
theorem finrank_span_rootVector_add_two_le {m : ℕ} {l : Fin m → α × α}
    (hne : ∀ i, (l i).1 ≠ (l i).2) (h : IsRookGallery l)
    (h0 : (0 : α → ℝ) ∈ convexHull ℝ (Set.range fun i => rootVector (l i))) :
    finrank ℝ (Submodule.span ℝ (Set.range fun i => rootVector (l i))) + 2 ≤ m := by
  cases m with
  | zero => simp [Set.range_eq_empty] at h0
  | succ m =>
    have h1 := h.card_image_add_card_image_le
    have h2 := finrank_span_rootVector_lt l
    have h3 := two_le_card_inter hne h0
    have h4 := card_union_add_card_inter (univ.image fun i => (l i).1) (univ.image fun i => (l i).2)
    omega

end TopComb.CubeColorings

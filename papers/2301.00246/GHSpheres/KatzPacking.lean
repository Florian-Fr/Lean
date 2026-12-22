module

public import GHSpheres.KatzBase
public import GHSpheres.KatzGale
public import GHSpheres.KatzDeficit

@[expose] public section

/-!
# The five-line bound

Orient and sort the five vectors using the plane of linear relations. For each
omitted vector the two adjacent vectors in the cyclic order give a distinguished
edge in the signed relation. The tetrahedral inequality forces the value on this
edge to be strictly smaller than one of two other distinguished values. A maximum
among the five is thus impossible.
-/

noncomputable section
namespace GHSpheres.Katz
open Finset
open scoped RealInnerProductSpace

local notation "E" => EuclideanSpace ℝ (Fin 3)

private theorem pentagon {x y z u v : ℝ}
    (hx : x < u ∨ x < z) (hy : y < v ∨ y < u) (hz : z < x ∨ z < v)
    (hu : u < y ∨ u < x) (hv : v < z ∨ v < y) : False := by
  grind

private theorem impossible (b : Fin 5 → E) (hu : ∀ i, ‖b i‖ = 1)
    (h : ∀ i j, i ≠ j → |⟪b i, b j⟫| < cutoff)
    (hw : ∀ i : Fin 5, ∃ w : Fin 5 → ℝ, (∀ j, 0 < w j) ∧
      ∑ j, (if i < j then w j • b j else if j < i then -(w j • b j) else 0) = 0) :
    False := by
  have hl (i j) (hij : i ≠ j) := (abs_lt.mp (h i j hij)).1
  have hr (i j) (hij : i ≠ j) := (abs_lt.mp (h i j hij)).2
  refine pentagon (x := ⟪b 1, b 4⟫) (y := -⟪b 0, b 2⟫) (z := -⟪b 1, b 3⟫)
    (u := -⟪b 2, b 4⟫) (v := ⟪b 0, b 3⟫) ?_ ?_ ?_ ?_ ?_
  · obtain ⟨w, hw', he⟩ := hw 0
    norm_num [Fin.sum_univ_succ] at he
    have e := tetra_deficit
      (hu 4) (hu 1) (hu 2) (hu 3)
      (hw' 4) (hw' 1) (hw' 2) (hw' 3)
      (by convert he using 1; abel)
      (hl 4 1 (by decide))
      (hl 4 2 (by decide))
      (hl 4 3 (by decide))
      (hl 1 2 (by decide))
      (hl 1 3 (by decide))
      (hl 2 3 (by decide))
      (hr 4 1 (by decide))
    simpa only [inner_neg_left, inner_neg_right, neg_neg,
      real_inner_comm (b 1) (b 4),
      real_inner_comm (b 2) (b 4)] using e
  · obtain ⟨w, hw', he⟩ := hw 1
    norm_num [Fin.sum_univ_succ] at he
    have e := tetra_deficit
      (show ‖-b 0‖ = 1 by simp [hu])
      (hu 2) (hu 3) (hu 4)
      (hw' 0) (hw' 2) (hw' 3) (hw' 4)
      (by simp only [smul_neg]; convert he using 1; abel)
      (by rw [inner_neg_left, neg_lt_neg_iff]; exact (hr 0 2 (by decide)))
      (by rw [inner_neg_left, neg_lt_neg_iff]; exact (hr 0 3 (by decide)))
      (by rw [inner_neg_left, neg_lt_neg_iff]; exact (hr 0 4 (by decide)))
      (hl 2 3 (by decide))
      (hl 2 4 (by decide))
      (hl 3 4 (by decide))
      (by rw [inner_neg_left, neg_lt]; exact (hl 0 2 (by decide)))
    simpa only [inner_neg_left, inner_neg_right, neg_neg] using e
  · obtain ⟨w, hw', he⟩ := hw 2
    norm_num [Fin.sum_univ_succ] at he
    have e := tetra_deficit
      (show ‖-b 1‖ = 1 by simp [hu])
      (hu 3)
      (hu 4)
      (show ‖-b 0‖ = 1 by simp [hu])
      (hw' 1) (hw' 3) (hw' 4) (hw' 0)
      (by simp only [smul_neg]; convert he using 1; abel)
      (by rw [inner_neg_left, neg_lt_neg_iff]; exact (hr 1 3 (by decide)))
      (by rw [inner_neg_left, neg_lt_neg_iff]; exact (hr 1 4 (by decide)))
      (by rw [inner_neg_left, inner_neg_right, neg_neg]; exact (hl 1 0 (by decide)))
      (hl 3 4 (by decide))
      (by rw [inner_neg_right, neg_lt_neg_iff]; exact (hr 3 0 (by decide)))
      (by rw [inner_neg_right, neg_lt_neg_iff]; exact (hr 4 0 (by decide)))
      (by rw [inner_neg_left, neg_lt]; exact (hl 1 3 (by decide)))
    simpa only [inner_neg_left, inner_neg_right, neg_neg,
      real_inner_comm (b 0) (b 3)] using e
  · obtain ⟨w, hw', he⟩ := hw 3
    norm_num [Fin.sum_univ_succ] at he
    have e := tetra_deficit
      (show ‖-b 2‖ = 1 by simp [hu])
      (hu 4)
      (show ‖-b 0‖ = 1 by simp [hu])
      (show ‖-b 1‖ = 1 by simp [hu])
      (hw' 2) (hw' 4) (hw' 0) (hw' 1)
      (by simp only [smul_neg]; convert he using 1; abel)
      (by rw [inner_neg_left, neg_lt_neg_iff]; exact (hr 2 4 (by decide)))
      (by rw [inner_neg_left, inner_neg_right, neg_neg]; exact (hl 2 0 (by decide)))
      (by rw [inner_neg_left, inner_neg_right, neg_neg]; exact (hl 2 1 (by decide)))
      (by rw [inner_neg_right, neg_lt_neg_iff]; exact (hr 4 0 (by decide)))
      (by rw [inner_neg_right, neg_lt_neg_iff]; exact (hr 4 1 (by decide)))
      (by rw [inner_neg_left, inner_neg_right, neg_neg]; exact (hl 0 1 (by decide)))
      (by rw [inner_neg_left, neg_lt]; exact (hl 2 4 (by decide)))
    simpa only [inner_neg_left, inner_neg_right, neg_neg,
      real_inner_comm (b 0) (b 2),
      real_inner_comm (b 1) (b 4)] using e
  · obtain ⟨w, hw', he⟩ := hw 4
    norm_num [Fin.sum_univ_succ] at he
    have e := tetra_deficit
      (show ‖-b 3‖ = 1 by simp [hu])
      (show ‖-b 0‖ = 1 by simp [hu])
      (show ‖-b 1‖ = 1 by simp [hu])
      (show ‖-b 2‖ = 1 by simp [hu])
      (hw' 3) (hw' 0) (hw' 1) (hw' 2)
      (by simp only [smul_neg]; convert he using 1; abel)
      (by rw [inner_neg_left, inner_neg_right, neg_neg]; exact (hl 3 0 (by decide)))
      (by rw [inner_neg_left, inner_neg_right, neg_neg]; exact (hl 3 1 (by decide)))
      (by rw [inner_neg_left, inner_neg_right, neg_neg]; exact (hl 3 2 (by decide)))
      (by rw [inner_neg_left, inner_neg_right, neg_neg]; exact (hl 0 1 (by decide)))
      (by rw [inner_neg_left, inner_neg_right, neg_neg]; exact (hl 0 2 (by decide)))
      (by rw [inner_neg_left, inner_neg_right, neg_neg]; exact (hl 1 2 (by decide)))
      (by rw [inner_neg_left, inner_neg_right, neg_neg]; exact (hr 3 0 (by decide)))
    simpa only [inner_neg_left, inner_neg_right, neg_neg,
      real_inner_comm (b 0) (b 3),
      real_inner_comm (b 1) (b 3)] using e

/-- Among five lines in three dimensions there are two with acute angle
at most `arccos (1 / √5)`. -/
theorem five_lines (v : Fin 5 → E) (hu : ∀ i, ‖v i‖ = 1) :
    ∃ i j, i ≠ j ∧ cutoff ≤ |⟪v i, v j⟫| := by
  by_contra! hp
  obtain ⟨e, b, hb, hw⟩ := gale_sort v (relation_unique_zero v hu hp)
  apply impossible b _ _ hw
  · intro i
    rcases hb i with h | h <;> simp [h, hu]
  · intro i j hij
    have ht := hp (e i) (e j) (e.injective.ne hij)
    rcases hb i with hi | hi <;> rcases hb j with hj | hj <;>
      simpa only [hi, hj, inner_neg_left, inner_neg_right, abs_neg] using ht

/-- In a small five-point configuration, the close pair has positive inner product. -/
theorem pack (B : Finset E) (h : Small B) (hc : B.card = 5) :
    ∃ x ∈ B, ∃ y ∈ B, x ≠ y ∧ Close x y := by
  let e := (equivFinOfCardEq hc).symm
  obtain ⟨i, j, hij, he⟩ := five_lines (fun i => (e i).val)
    (fun i => h.unit _ (e i).property)
  refine ⟨_, (e i).property, _, (e j).property, (Subtype.val_injective.comp e.injective).ne hij, ?_⟩
  exact (le_abs.mp he).resolve_right (by linarith [h.dot _ (e i).property _ (e j).property])

end GHSpheres.Katz

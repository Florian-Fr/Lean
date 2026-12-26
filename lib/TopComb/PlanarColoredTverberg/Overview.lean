module

public import TopComb.PlanarColoredTverberg.Extremal
public import TopComb.ColoredTverberg.BaranyLarman

@[expose] public section

/-!
# The Bárány–Larman conjecture in the plane

At least `r` points of each of three colors in the plane contain `r` disjoint rainbow triangles with
a common point, for every `r`. This is the case `d = 2` of the conjecture of I. Bárány and
D. G. Larman, *A colored version of Tverberg's theorem*, J. London Math. Soc. (2) 45 (1992),
314–320, who proved it. The cases `d = 1`, `r = 2` and `r + 1` prime are in
`TopComb.ColoredTverberg.BaranyLarman`.

* `exists_rainbow_simplices_plane`: points given by labels, so that a point can occur several times;
* `exists_rainbow_simplices_plane_finset`: finite sets of points;
* `PlanarColoredTverberg.exists_common_point`: `r` points of each color, divided by permutations.

The paper was not available; the proof given here is elementary and uses neither topology nor
general position. Among all divisions of the points into rainbow triples and all points `x`, choose
one with the smallest maximal distance `δ` from `x` to the triangles, and then with the fewest
triangles at distance `δ` (`PlanarColoredTverberg.Extremal`). If `δ > 0`, then `x` is a convex
combination of its closest points on two or three triangles at distance `δ`. The six or nine points
of these triangles can be redistributed so that no distance is larger than `δ` and one is smaller
(`PlanarColoredTverberg.improves_two`, `PlanarColoredTverberg.improves_three`), a contradiction.
This exchange lemma is a finite case distinction in the order of the directions of the points
(`PlanarColoredTverberg.Contact`, `PlanarColoredTverberg.Cases`).
-/

open Finset

namespace TopComb

local notation "E" d:max => EuclideanSpace ℝ (Fin d)

variable {α : Type*} {r : ℕ}

/-- **The Bárány–Larman conjecture in the plane** (I. Bárány and D. G. Larman): points of the plane
in three colors, at least `r` of each color, contain `r` disjoint rainbow sets of three points whose
convex hulls have a common point. The points are given by a finite set `S` of labels, the positions
`p` and the colors `col`. -/
theorem exists_rainbow_simplices_plane (S : Finset α) (p : α → E 2) (col : α → Fin 3)
    (hcard : ∀ c, r ≤ (S.filter fun x => col x = c).card) :
    ∃ A : Fin r → Finset α, (∀ i, A i ⊆ S) ∧ (∀ i j, i ≠ j → Disjoint (A i) (A j)) ∧
      (∀ i c, ((A i).filter fun x => col x = c).card = 1) ∧
      (⋂ i, convexHull ℝ (p '' (A i : Set α))).Nonempty := by
  classical
  have hex (c) : ∃ f : Fin r → α, Function.Injective f ∧ ∀ i, f i ∈ S ∧ col (f i) = c := by
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card (Fin r) ≤ Fintype.card ↥(S.filter fun x => col x = c) by
        simpa using hcard c)
    exact ⟨fun i => (e i).val, Subtype.val_injective.comp e.injective,
      fun i => mem_filter.mp (e i).property⟩
  choose f hf hfS using hex
  obtain ⟨π, x, hx⟩ := PlanarColoredTverberg.exists_common_point fun c i => p (f c i)
  refine ⟨fun i => univ.image fun c => f c (π c i), fun i => ?_, fun i j hij => ?_, fun i c => ?_,
    x, Set.mem_iInter.2 fun i => ?_⟩
  · exact image_subset_iff.2 fun c _ => (hfS c _).1
  · refine disjoint_left.2 fun y h1 h2 => ?_
    obtain ⟨c, -, rfl⟩ := mem_image.1 h1
    obtain ⟨c', -, h3⟩ := mem_image.1 h2
    obtain rfl : c' = c := by rw [← (hfS c' (π c' j)).2, h3, (hfS c (π c i)).2]
    exact hij ((π c').injective (hf c' h3)).symm
  · rw [card_eq_one]
    refine ⟨f c (π c i), ?_⟩
    ext y
    simp only [mem_filter, mem_image, mem_univ, true_and, mem_singleton]
    constructor
    · rintro ⟨⟨c', rfl⟩, h⟩
      rw [(hfS _ _).2] at h
      rw [h]
    · rintro rfl
      exact ⟨⟨c, rfl⟩, (hfS _ _).2⟩
  · convert hx i using 2
    ext y
    simp

/-- **The Bárány–Larman conjecture in the plane, for sets of points**: three pairwise disjoint sets
of at least `r` points of the plane contain `r` pairwise disjoint sets `Aᵢ` with `|Aᵢ ∩ C_c| = 1`
for all `i`, `c`, whose convex hulls have a common point. -/
theorem exists_rainbow_simplices_plane_finset (C : Fin 3 → Finset (E 2))
    (hC : ∀ c c', c ≠ c' → Disjoint (C c) (C c')) (hcard : ∀ c, r ≤ (C c).card) :
    ∃ A : Fin r → Finset (E 2), (∀ i, A i ⊆ univ.biUnion C) ∧
      (∀ i j, i ≠ j → Disjoint (A i) (A j)) ∧ (∀ i c, (A i ∩ C c).card = 1) ∧
      (⋂ i, convexHull ℝ (A i : Set (E 2))).Nonempty := by
  classical
  obtain ⟨col, h1, h2⟩ := exists_coloring_of_pairwise_disjoint C hC
  obtain ⟨A, hA, hd, hc, h⟩ := exists_rainbow_simplices_plane (univ.biUnion C) id col
    fun c => by rw [h1]; exact hcard c
  exact ⟨A, hA, hd, fun i c => by rw [← h2 _ (hA i), hc], by simpa only [Set.image_id] using h⟩

end TopComb

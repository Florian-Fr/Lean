module

public import TopComb.Prescribable.Exact
public import TopComb.Por.StretchedTuples

/-!
# The affine map of a simplex onto the stretched moment curve

The general-position map used in the proofs of arXiv:1710.09434 (Theorem 2.2, Lemma 4.5) and
arXiv:1712.03456 (Lemma 2.2, Theorem 5.1): the affine map `affMap (stretchedPts d (N + 1))` of
`Δ_N` to `ℝ^d` that sends the vertex `i` to the `i`-th point of the stretched moment curve.

* `imagesMeet_affMap_iff`: the images of faces under an affine map meet exactly when the convex
  hulls of the vertex images meet.
* `not_imagesMeet_affMap_stretched`: `r` pairwise disjoint faces with at most `(r - 1)(d + 1)`
  vertices in all have images without a common point.
* `exists_isColorfulTuple_of_imagesMeet_affMap_stretched`: if the images of `r` pairwise disjoint
  faces meet, the faces contain a colorful tuple, with exactly `(r - 1)(d + 1) + 1` vertices.
-/

@[expose] public section

noncomputable section

open Finset

namespace TopComb

variable {r d N : ℕ}

/-- The images of faces under the affine map with vertex images `p v` meet exactly when the
convex hulls of the vertex images meet. -/
theorem imagesMeet_affMap_iff (p : Fin (N + 1) → Fin d → ℝ) (σ : Fin r → Finset (Fin (N + 1))) :
    ImagesMeet (affMap p) σ ↔ (⋂ i, convexHull ℝ (p '' (σ i : Set (Fin (N + 1))))).Nonempty := by
  simp only [ImagesMeet, affMap_image_face, Set.Nonempty, Set.mem_iInter]

/-- The images of pairwise disjoint faces under the affine map onto the stretched moment curve
meet exactly when the faces form a Tverberg tuple of the curve. -/
theorem imagesMeet_affMap_stretched_iff {σ : Fin r → Finset (Fin (N + 1))}
    (hσ : ∀ i j, i ≠ j → Disjoint (σ i) (σ j)) :
    ImagesMeet (affMap (stretchedPts d (N + 1))) σ ↔
      IsTverbergTuple (stretchedPts d (N + 1)) σ := by
  rw [imagesMeet_affMap_iff]
  exact ⟨fun h => ⟨hσ, h⟩, fun h => h.2⟩

/-- **General position of the stretched moment curve** (as used in the proofs of Theorem 2.2 and
Lemma 4.5 of arXiv:1710.09434 and of Lemma 2.2 of arXiv:1712.03456): `r` pairwise disjoint faces
with at most `(r - 1)(d + 1)` vertices in all have images without a common point. -/
theorem not_imagesMeet_affMap_stretched (hr : 1 ≤ r) {σ : Fin r → Finset (Fin (N + 1))}
    (hσ : ∀ i j, i ≠ j → Disjoint (σ i) (σ j)) (hcard : ∑ i, (σ i).card ≤ (r - 1) * (d + 1)) :
    ¬ ImagesMeet (affMap (stretchedPts d (N + 1))) σ := by
  rw [imagesMeet_affMap_stretched_iff hσ]
  intro h
  have := card_le_of_isTverbergTuple_stretchedPts hr h
  omega

/-- If the images of `r` pairwise disjoint faces under the affine map onto the stretched moment
curve meet, the faces contain a colorful tuple (the reduction to `(r - 1)(d + 1) + 1` vertices in
the proofs of arXiv:1710.09434 and of Theorem 5.1 of arXiv:1712.03456). -/
theorem exists_isColorfulTuple_of_imagesMeet_affMap_stretched (hr : 1 ≤ r)
    {σ : Fin r → Finset (Fin (N + 1))} (hσ : ∀ i j, i ≠ j → Disjoint (σ i) (σ j))
    (h : ImagesMeet (affMap (stretchedPts d (N + 1))) σ) :
    ∃ S : Fin r → Finset (Fin (N + 1)), (∀ j, S j ⊆ σ j) ∧ IsColorfulTuple r d S := by
  rw [imagesMeet_affMap_stretched_iff hσ] at h
  exact (isTverbergTuple_stretchedPts_iff hr σ hσ).mp h

end TopComb

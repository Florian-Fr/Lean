module

public import TopComb.LinAlg.AffineCodimensionBound
public import TopComb.Basic.Action

/-!
# Disjoint faces under affine maps in strong general position

The codimension count used after Corollary 4.7 of arXiv:1607.01003. If the vertices of `Δ_N`
are mapped to points of `ℝ^d` in strong general position (`StrongGenPos`, Perles–Sigron), then
`r` pairwise disjoint faces `σ₁, …, σ_r` with `∑ |σᵢ| < (r - 1) d + r`, that is with
`∑ (d - dim σᵢ) > d`, have images without a common point: the affine hulls of the images
intersect in codimension `min(∑ codim, d + 1) = d + 1`, so they do not meet.

* `affMap_mem_affineSpan_of_mem_face`: the affine map sends a face into the affine hull of the
  images of its vertices.
* `StrongGenPos.not_imagesMeet_affMap`: the codimension count.
* `exists_affMap_not_imagesMeet`: points in strong general position exist (`exists_strongGenPos`),
  so some affine map has the conclusion for all small tuples of disjoint faces at once.
-/

@[expose] public section

noncomputable section

open Finset

namespace TopComb

/-- The affine map `affMap p` sends the face `σ` into the affine hull of `p '' σ`. -/
theorem affMap_mem_affineSpan_of_mem_face {N d : ℕ} (p : Fin (N + 1) → Fin d → ℝ)
    {σ : Finset (Fin (N + 1))} {x : Fin (N + 1) → ℝ} (hx : x ∈ face σ) :
    affMap p x ∈ affineSpan ℝ (p '' (σ : Set (Fin (N + 1)))) := by
  obtain ⟨⟨hnn, hsum⟩, hsupp⟩ := hx
  have hzero : ∀ v ∉ σ, x v = 0 := fun v hv =>
    notMem_supp.mp fun hvs => hv (hsupp hvs)
  have hsum' : ∑ v ∈ σ, x v = 1 := by
    rw [← hsum]
    exact Finset.sum_subset (subset_univ _) fun v _ hv => hzero v hv
  have heq : affMap p x = σ.centerMass x p := by
    rw [Finset.centerMass, hsum', inv_one, one_smul, affMap]
    exact (Finset.sum_subset (subset_univ _) fun v _ hv => by rw [hzero v hv, zero_smul]).symm
  rw [heq]
  exact convexHull_subset_affineSpan _ <|
    σ.centerMass_mem_convexHull (fun v _ => hnn v) (by rw [hsum']; exact one_pos)
      fun v hv => Set.mem_image_of_mem p hv

/-- **The codimension count** after Corollary 4.7 of arXiv:1607.01003: for vertex images in
strong general position in `ℝ^d`, `r` pairwise disjoint faces with fewer than `(r - 1) d + r`
vertices in total (`∑ (d - dim σᵢ) > d`) have images without a common point. -/
theorem StrongGenPos.not_imagesMeet_affMap {N d r : ℕ} {p : Fin (N + 1) → Fin d → ℝ}
    (hp : StrongGenPos p) {σ : Fin r → Finset (Fin (N + 1))}
    (hdisj : ∀ i j, i ≠ j → Disjoint (σ i) (σ j))
    (hcard : ∑ i, #(σ i) < (r - 1) * d + r) : ¬ ImagesMeet (affMap p) σ := by
  rintro ⟨y, hy⟩
  have hmem : ∀ i, y ∈ affineSpan ℝ (p '' (σ i : Set (Fin (N + 1)))) := by
    intro i
    obtain ⟨x, hx, rfl⟩ := hy i
    exact affMap_mem_affineSpan_of_mem_face p hx
  have hle := hp.sum_acodim_le_of_mem σ (fun i j hij => hdisj i j hij) y hmem
  have hlow : r * (d + 1) ≤
      ∑ i, #(σ i) + ∑ i, acodim d (affineSpan ℝ (p '' (σ i : Set (Fin (N + 1))))) := by
    rw [← sum_add_distrib]
    calc r * (d + 1) = ∑ _i : Fin r, (d + 1) := by simp
      _ ≤ _ := sum_le_sum fun i _ => dim_add_one_le_card_add_acodim p (σ i)
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp at hcard
  have hexp : r * (d + 1) = (r - 1) * d + r + d := by
    obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    ring
  omega

/-- For every `N`, `d` and `r` there are `N + 1` points in `ℝ^d` whose affine map separates
every `r` pairwise disjoint faces with fewer than `(r - 1) d + r` vertices in total. -/
theorem exists_affMap_not_imagesMeet (N d r : ℕ) :
    ∃ p : Fin (N + 1) → Fin d → ℝ, ∀ σ : Fin r → Finset (Fin (N + 1)),
      (∀ i j, i ≠ j → Disjoint (σ i) (σ j)) → ∑ i, #(σ i) < (r - 1) * d + r →
        ¬ ImagesMeet (affMap p) σ := by
  obtain ⟨p, hp⟩ := exists_strongGenPos d (N + 1)
  exact ⟨p, fun _ hdisj hcard => hp.not_imagesMeet_affMap hdisj hcard⟩

end TopComb

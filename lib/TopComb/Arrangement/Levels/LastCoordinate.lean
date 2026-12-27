module

public import TopComb.Arrangement.Levels.FaceCounts
public import TopComb.Convex.DualArrangements

/-!
# Levels with respect to the last coordinate

In `E × ℝ` and in `ℝ^(d+1)` the upward direction is the last coordinate axis. The level of a point
`x` in an arrangement of nonvertical hyperplanes is the number of the hyperplanes `h` for which `x`
lies above `h`. For the hyperplanes that are dual to points `p i`, the level of the point `q` is the
number of the points `p i` that lie above the dual hyperplane of `q`. So levels in arrangements
correspond to the numbers of points on one side of a hyperplane.

## Main results

* `TopComb.level_heightForm`, `TopComb.level_heightForm_eq_card_points`: levels in `E × ℝ`, for the
  dual hyperplanes of points.
* `TopComb.Vertical.level_eq_card`: levels in `ℝ^(d+1)`.
* `TopComb.Vertical.verticalForm p`: the affine form of the dual hyperplane of `p`;
  `TopComb.Vertical.level_verticalForm_eq_card_points`.
* `TopComb.Vertical.ncard_vertices_level_le`: **Clarkson's theorem on levels** for a finite set of
  nonvertical hyperplanes of `ℝ^(d+1)`.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Sections 5.1 and 6.3.
-/

@[expose] public section

noncomputable section

open Module TopComb.AffineArrangement

namespace TopComb

/-! ### Points and dual hyperplanes in `E × ℝ` -/

section Product

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {p : ι → E × ℝ} {q : E × ℝ}

/-- The dual hyperplanes of points are nonvertical. -/
theorem isNonvertical_heightForm (p : ι → E × ℝ) :
    AffineArrangement.IsNonvertical (fun i => heightForm (p i)) (0, 1) := fun i => by
  rw [linear_heightForm_apply]
  simp

variable [Fintype ι]

theorem mem_below_heightForm {i : ι} :
    i ∈ below (fun i => heightForm (p i)) (0, 1) q ↔ IsAbove q (graphDual (p i)) := by
  rw [mem_below, linear_heightForm_apply, heightForm_apply, isAbove_graphDual_iff_heightOver]
  simp

open scoped Classical in
/-- **The level of `q`** in the arrangement of the dual hyperplanes of the points `p i` is the
number of the dual hyperplanes that lie below `q`. -/
theorem level_heightForm : level (fun i => heightForm (p i)) (0, 1) q =
    (Finset.univ.filter fun i => IsAbove q (graphDual (p i))).card := by
  rw [level]
  congr 1
  ext i
  rw [mem_below_heightForm, Finset.mem_filter_univ]

open scoped Classical in
/-- **The level of `q`** in the arrangement of the dual hyperplanes of the points `p i` is the
number of the points `p i` that lie above the dual hyperplane of `q`. -/
theorem level_heightForm_eq_card_points : level (fun i => heightForm (p i)) (0, 1) q =
    (Finset.univ.filter fun i => IsAbove (p i) (graphDual q)).card := by
  rw [level_heightForm]
  simp only [isAbove_graphDual_comm]

end Product

/-! ### The space `ℝ^(d+1)` -/

namespace Vertical

variable {d : ℕ} {ι : Type*} {x p q : EuclideanSpace ℝ (Fin (d + 1))}

/-- The upward direction of `ℝ^(d+1)`: the last unit vector. -/
abbrev up (d : ℕ) : EuclideanSpace ℝ (Fin (d + 1)) := EuclideanSpace.single (Fin.last d) (1 : ℝ)

/-- The points on the vertical line through `x`. -/
private theorem eq_add_smul_up {y : EuclideanSpace ℝ (Fin (d + 1))}
    (h : ∀ i : Fin d, y i.castSucc = x i.castSucc) :
    y = x + (y (Fin.last d) - x (Fin.last d)) • up d := by
  ext i
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simp
  · simp [h, Fin.castSucc_ne_last]

/-- A point lies above the nonvertical hyperplane `g = 0` if and only if the value of `g` at the
point and the slope of `g` have the same sign. -/
theorem isAbove_hyperplane {g : EuclideanSpace ℝ (Fin (d + 1)) →ᵃ[ℝ] ℝ}
    (hg : g.linear (up d) ≠ 0) :
    IsAbove x (hyperplane g) ↔ 0 < g x * g.linear (up d) := by
  have h1 := mem_below_iff_exists (f := fun _ : Unit => g) (u := up d) (x := x) (i := ()) hg
  rw [mem_below] at h1
  rw [h1]
  constructor
  · rintro ⟨y, hy, h2, h3⟩
    refine ⟨x (Fin.last d) - y (Fin.last d), sub_pos.2 h3, ?_⟩
    rw [mem_hyperplane, eq_add_smul_up h2] at hy
    rw [← hy]
    congr 1
    rw [sub_eq_add_neg, ← neg_smul, neg_sub]
  · rintro ⟨t, ht, h2⟩
    refine ⟨x - t • up d, mem_hyperplane.2 h2, fun i => ?_, ?_⟩
    · simp [Fin.castSucc_ne_last]
    · simpa using ht

open scoped Classical in
/-- **The level of a point `x` of `ℝ^(d+1)`** in an arrangement of nonvertical hyperplanes is the
number of the hyperplanes such that `x` lies above the hyperplane. -/
theorem level_eq_card [Fintype ι] {f : ι → EuclideanSpace ℝ (Fin (d + 1)) →ᵃ[ℝ] ℝ}
    (hf : AffineArrangement.IsNonvertical f (up d)) (x : EuclideanSpace ℝ (Fin (d + 1))) :
    level f (up d) x = (Finset.univ.filter fun i => IsAbove x (hyperplane (f i))).card := by
  rw [level]
  congr 1
  ext i
  rw [mem_below, Finset.mem_filter_univ, isAbove_hyperplane (hf i)]

/-- The affine form `x ↦ x_d - (p_0 x_0 + ⋯ + p_(d-1) x_(d-1) - p_d)` of the dual hyperplane of the
point `p` of `ℝ^(d+1)`. -/
def verticalForm (p : EuclideanSpace ℝ (Fin (d + 1))) :
    EuclideanSpace ℝ (Fin (d + 1)) →ᵃ[ℝ] ℝ :=
  (heightForm (splitLast d p)).comp (splitLast d).toLinearMap.toAffineMap

theorem verticalForm_apply : verticalForm p x = heightOver (splitLast d p) (splitLast d x) := by
  simp [verticalForm]

theorem hyperplane_verticalForm (p : EuclideanSpace ℝ (Fin (d + 1))) :
    hyperplane (verticalForm p) = dual p := by
  ext x
  rw [mem_hyperplane, verticalForm_apply, ← splitLast_mem_graphDual, mem_graphDual_iff_heightOver]

theorem isNonvertical_verticalForm (p : ι → EuclideanSpace ℝ (Fin (d + 1))) :
    AffineArrangement.IsNonvertical (fun i => verticalForm (p i)) (up d) := fun i => by
  change (heightForm (splitLast d (p i))).linear (splitLast d (up d)) ≠ 0
  have h : splitLast d (up d) = (0, 1) := by
    refine Prod.ext ?_ (by simp [splitLast_apply])
    ext i
    simp [splitLast_apply, Fin.castSucc_ne_last]
  rw [h, linear_heightForm_apply]
  simp

open scoped Classical in
/-- **The level of `q`** in the arrangement of the dual hyperplanes of the points `p i` of `ℝ^(d+1)`
is the number of the points `p i` that lie above the dual hyperplane of `q`. -/
theorem level_verticalForm_eq_card_points [Fintype ι] (p : ι → EuclideanSpace ℝ (Fin (d + 1)))
    (q : EuclideanSpace ℝ (Fin (d + 1))) : level (fun i => verticalForm (p i)) (up d) q =
      (Finset.univ.filter fun i => IsAbove (p i) (dual q)).card := by
  rw [level_eq_card (isNonvertical_verticalForm p)]
  simp only [hyperplane_verticalForm, isAbove_dual_comm]

/-! ### Clarkson's theorem for sets of hyperplanes -/

section Sets

variable {H : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin (d + 1))))}

/-- The forms of the hyperplanes of a finite set. -/
private abbrev formsOf (H : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin (d + 1))))) :
    H → EuclideanSpace ℝ (Fin (d + 1)) →ᵃ[ℝ] ℝ := fun h => verticalForm (dualPoint h.1)

private theorem hyperplane_formsOf (hH : ∀ h ∈ H, IsNonvertical h) (h : H) :
    hyperplane (formsOf H h) = h.1 := by
  rw [hyperplane_verticalForm, dual_dualPoint (hH h.1 h.2)]

private theorem level_formsOf (hH : ∀ h ∈ H, IsNonvertical h)
    (x : EuclideanSpace ℝ (Fin (d + 1))) :
    level (formsOf H) (up d) x = {h | h ∈ H ∧ IsAbove x h}.ncard := by
  classical
  rw [level_eq_card (isNonvertical_verticalForm _), ← Set.ncard_coe_finset,
    ← Set.InjOn.ncard_image (f := Subtype.val) Subtype.val_injective.injOn]
  congr 1
  ext h
  simp only [hyperplane_verticalForm, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_image,
    Set.mem_ofPred_eq, Subtype.exists, exists_and_left, exists_prop, exists_eq_right_right]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h2, by rwa [dual_dualPoint (hH h h2)] at h1⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by rwa [dual_dualPoint (hH h h1)], h1⟩

private theorem faceDim_eq_zero_of_iInter (hH : ∀ h ∈ H, IsNonvertical h)
    {T : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin (d + 1))))} (hT : T ⊆ H)
    (hx : ⋂ h ∈ T, (h : Set (EuclideanSpace ℝ (Fin (d + 1)))) = {x}) :
    faceDim (formsOf H) (signVector (formsOf H) x) = 0 := by
  have hx0 : x ∈ faceSpan (formsOf H) (signVector (formsOf H) x) := faceSet_subset_faceSpan rfl
  rw [faceDim, Submodule.finrank_eq_zero, Submodule.eq_bot_iff]
  intro v hv
  have h1 : v +ᵥ x ∈ ⋂ h ∈ T, (h : Set (EuclideanSpace ℝ (Fin (d + 1)))) := by
    refine Set.mem_iInter₂.2 fun h hh => ?_
    have h2 := mem_faceSpan.1 (AffineSubspace.vadd_mem_of_mem_direction hv hx0) ⟨h, hT hh⟩
      (signVector_eq_zero_iff.2 (mem_hyperplane.1 ?_))
    · rw [← mem_hyperplane, hyperplane_formsOf hH] at h2
      exact h2
    · rw [hyperplane_formsOf hH]
      exact Set.mem_iInter₂.1 (hx.symm ▸ Set.mem_singleton x) h hh
  rw [hx, Set.mem_singleton_iff, vadd_eq_add] at h1
  simpa using h1

/-- **Clarkson's theorem on levels** for a set `H` of `n` nonvertical hyperplanes of `ℝ^(d+1)`. The
vertices are the points that are the intersection of some of the hyperplanes, and the level of `x`
is the number of the hyperplanes `h ∈ H` such that `x` lies above `h`. There are at most
`6 C(n, ⌊D/2⌋) (k + 1) ^ ⌈D/2⌉` vertices of level at most `k`, where `D = d + 1`. -/
theorem ncard_vertices_level_le (hH : ∀ h ∈ H, IsNonvertical h) (k : ℕ) :
    {x | (∃ T ⊆ H, ⋂ h ∈ T, (h : Set (EuclideanSpace ℝ (Fin (d + 1)))) = {x}) ∧
      {h | h ∈ H ∧ IsAbove x h}.ncard ≤ k}.ncard ≤
        6 * H.card.choose ((d + 1) / 2) * (k + 1) ^ (d + 1 - (d + 1) / 2) := by
  have h1 := (isNonvertical_verticalForm fun h : H => dualPoint h.1).ncard_vertex_points_level_le k
  rw [finrank_euclideanSpace_fin, Fintype.card_coe] at h1
  refine (Set.ncard_le_ncard ?_ ?_).trans h1
  · rintro x ⟨⟨T, hT, hx⟩, h2⟩
    exact ⟨faceDim_eq_zero_of_iInter hH hT hx, (level_formsOf hH x).trans_le h2⟩
  · exact Set.Finite.of_injOn (t := Set.univ) (fun _ _ => Set.mem_univ _)
      (injOn_signVector.mono fun x hx => hx.1) Set.finite_univ

/-- **Vertices of small level in the plane**: for `n` nonvertical lines of `ℝ^2` there are at most
`3 (k + 1) n` vertices of level at most `k`. -/
theorem ncard_vertices_level_le_plane {H : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))}
    (hH : ∀ h ∈ H, IsNonvertical h) (k : ℕ) :
    {x | (∃ T ⊆ H, ⋂ h ∈ T, (h : Set (EuclideanSpace ℝ (Fin 2))) = {x}) ∧
      {h | h ∈ H ∧ IsAbove x h}.ncard ≤ k}.ncard ≤ 3 * (k + 1) * H.card := by
  have h1 := (isNonvertical_verticalForm fun h : H => dualPoint h.1).ncard_vertices_level_le_plane
    finrank_euclideanSpace_fin k
  rw [← ncard_vertex_points fun m => m ≤ k, Fintype.card_coe] at h1
  refine (Set.ncard_le_ncard ?_ ?_).trans h1
  · rintro x ⟨⟨T, hT, hx⟩, h2⟩
    exact ⟨faceDim_eq_zero_of_iInter hH hT hx, (level_formsOf hH x).trans_le h2⟩
  · exact Set.Finite.of_injOn (t := Set.univ) (fun _ _ => Set.mem_univ _)
      (injOn_signVector.mono fun x hx => hx.1) Set.finite_univ

end Sets

end Vertical

end TopComb

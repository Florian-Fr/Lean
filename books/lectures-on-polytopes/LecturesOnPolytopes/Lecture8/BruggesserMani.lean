module

public import TopComb.CellShelling.Polytopes
public import TopComb.Polytopes.Graph

/-!
# Lecture 8: the theorem of Bruggesser and Mani

G. M. Ziegler, *Lectures on Polytopes*, Section 8.2, pp. 240–241.
-/

@[expose] public section

open Set Convex TopComb.CellShelling TopComb.Polytopes

namespace LecturesOnPolytopes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Theorem 8.11** (p. 240), the theorem of Bruggesser and Mani. The boundary complex of a
polytope is shellable. -/
theorem theorem_8_11 {P : Set E} (hP : IsPolytope P) : IsShellable (Iio (⊤ : FaceLattice P)) :=
  isShellable_boundary_polytope hP

/-- A face `F` of `P` is visible from the point `x` if every segment from `x` to a point `y` of `F`
meets `P` only in `y` (p. 241). -/
def IsVisibleFrom (P F : Set E) (x : E) : Prop := ∀ y ∈ F, segment ℝ x y ∩ P = {y}

/-- **Visible faces** (p. 241). Let `x` be a point outside the polytope `P`. A nonempty face `F` of
`P` is visible from `x` if and only if some affine function is not positive on `P`, zero on `F` and
positive at `x`. -/
theorem page_241_visible {P F : Set E} (hP : IsPolytope P) (hF : IsFace P F) (hne : F.Nonempty)
    {x : E} (hx : x ∉ P) :
    IsVisibleFrom P F x ↔
      ∃ f : E →ᵃ[ℝ] ℝ, (∀ y ∈ P, f y ≤ 0) ∧ (∀ y ∈ F, f y = 0) ∧ 0 < f x := by
  have hFP : F ⊆ P := IsExposed.subset hF
  constructor
  · intro h
    by_contra! hcon
    have hc := isCompactPolyhedron_iff_nonempty_and_isPolytope.2 ⟨hne.mono hFP, hP⟩
    obtain ⟨m, g, hg⟩ := TauCeti.isConvexPolyhedron_iff.mp hc.isConvexPolyhedron
    have hle : ∀ y ∈ P, ∀ i, g i y ≤ 0 := fun y hy => by rwa [hg] at hy
    obtain ⟨p, hp, hzero⟩ := exists_forall_eq_zero (IsExposed.convex hF hP.convex) hne
      fun y hy => hle y (hFP hy)
    obtain ⟨t, ht0, ht1, ht⟩ := exists_forall_pos (fun i => -g i p) fun i => -g i x
    have hmem : AffineMap.lineMap p x t ∈ P := by
      rw [hg]
      intro i
      have hmap : g i (AffineMap.lineMap p x t) = (1 - t) * g i p + t * g i x :=
        map_lineMap_eq (g i).toAffineMap p x t
      rw [hmap]
      rcases (hle p (hFP hp) i).lt_or_eq with h0 | h0
      · have := ht i (neg_pos.2 h0)
        linarith
      · have hxi : g i x ≤ 0 := hcon (g i).toAffineMap (fun y hy => hle y hy i) (hzero i h0)
        rw [h0, mul_zero, zero_add]
        exact mul_nonpos_of_nonneg_of_nonpos ht0.le hxi
    have hseg : AffineMap.lineMap p x t ∈ segment ℝ x p := by
      rw [segment_symm, segment_eq_image_lineMap]
      exact ⟨t, ⟨ht0.le, ht1.le⟩, rfl⟩
    have heq : AffineMap.lineMap p x t = p := by
      have : AffineMap.lineMap p x t ∈ segment ℝ x p ∩ P := ⟨hseg, hmem⟩
      rw [h p hp] at this
      exact this
    have hxp : p = x ∨ t = 0 := (AffineMap.lineMap_eq_left_iff (k := ℝ)).1 heq
    rcases hxp with rfl | h0
    · exact hx (hFP hp)
    · exact ht0.ne' h0
  · rintro ⟨f, hfP, hfF, hfx⟩ y hy
    refine Subset.antisymm ?_ (singleton_subset_iff.2 ⟨right_mem_segment ℝ x y, hFP hy⟩)
    rintro z ⟨hz, hzP⟩
    rw [segment_eq_image_lineMap] at hz
    obtain ⟨t, ht, rfl⟩ := hz
    have h1 := hfP _ hzP
    rw [map_lineMap_eq, hfF y hy, mul_zero, add_zero] at h1
    have h2 : t = 1 := by
      by_contra h
      have : 0 < 1 - t := sub_pos.2 (lt_of_le_of_ne ht.2 h)
      exact (mul_pos this hfx).not_ge h1
    rw [h2, AffineMap.lineMap_apply_one, mem_singleton_iff]

/-- **Theorem 8.12** (p. 240). Let `x` be a point outside a polytope `P` of the same dimension as
the space. The boundary complex of `P` has a shelling that begins with the facets visible from `x`.
It is not necessary that `x` is in general position. -/
theorem theorem_8_12 {P : Set E} (hP : IsPolytope P) (hdim : affineSpan ℝ P = ⊤) {x : E}
    (hx : x ∉ P) :
    ∃ m₁ m₂ : List (FaceLattice P), IsShelling (Iio (⊤ : FaceLattice P)) (m₁ ++ m₂) ∧
      ∀ F, F ∈ m₁ ↔ F ⋖ ⊤ ∧ IsVisibleFrom P F.1 x := by
  have hne : P.Nonempty := (affineSpan_nonempty ℝ).1 (hdim ▸ ⟨x, AffineSubspace.mem_top ℝ E x⟩)
  obtain ⟨m₁, m₂, hm, h⟩ := exists_isShelling_visible hP (q := x)
    (hdim ▸ AffineSubspace.mem_top _ _ _)
  refine ⟨m₁, m₂, hm, fun F => (h F).trans (and_congr_right fun hF => ?_)⟩
  rcases F.1.eq_empty_or_nonempty with hF0 | hF0
  · obtain ⟨v, hv, -⟩ := exists_vertex_max hP hne 0
    have hvF : IsFace P {v} := (hP.isFace_iff_isExtreme (convex_singleton v)).2
      (isExtreme_singleton.2 hv)
    have hlt : F < (⟨{v}, hvF⟩ : FaceLattice P) := by
      refine lt_of_le_of_ne (fun y hy => ?_) fun h' => ?_
      · rw [hF0] at hy
        exact hy.elim
      · exact singleton_ne_empty v ((congrArg Subtype.val h').symm.trans hF0)
    have hPv : ({v} : Set E) = P := by
      by_contra h'
      exact hF.2 hlt (lt_top_iff_ne_top.2 fun h'' => h' (congrArg Subtype.val h''))
    have hxv : x ∈ affineSpan ℝ ({v} : Set E) := by
      rw [hPv, hdim]
      exact AffineSubspace.mem_top ℝ E x
    rw [AffineSubspace.mem_affineSpan_singleton] at hxv
    exact (hx (hxv ▸ extremePoints_subset hv)).elim
  · exact (page_241_visible hP F.2 hF0 hx).symm

end LecturesOnPolytopes

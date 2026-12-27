module

public import TopComb.Polytopes.LineShellingExistence

/-!
# Lecture 8: reversed shellings and line shellings

G. M. Ziegler, *Lectures on Polytopes*, Section 8.2, pp. 240–243.

A line through a relative interior point `x₀` of a polytope `P` in the direction `c` meets the
affine hull of a facet `F` in a point `x₀ + t • c`. A point that moves along the line, from `t = 0`
through infinity and back from the other side, meets the facets with `t > 0` first, with increasing
`t`, and then those with `t < 0`, again with increasing `t`.
-/

@[expose] public section

open Set Convex TopComb.CellShelling TopComb.Polytopes

namespace LecturesOnPolytopes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {P : Set E}

/-- **Lemma 8.10** (p. 240). The reverse of a shelling of the boundary complex of a polytope is a
shelling. -/
theorem lemma_8_10 (hP : IsPolytope P) {l : List (FaceLattice P)}
    (h : IsShelling (Iio ⊤) l) : IsShelling (Iio ⊤) l.reverse :=
  (isShelling_boundary_reverse_iff hP).2 h

/-- **Line shellings** (p. 242), by the parameters of the points where the line meets the affine
hulls of the facets. Let `l` be a list of all facets of `P`, and let the line through the relative
interior point `x₀` in the direction `c` meet the affine hull of every facet `F` in the point with
the parameter `t F`. If the facets with `t F > 0` come first and the parameters increase in both
parts of the list, then `l` is a shelling of the boundary complex. -/
theorem page_242_line_shelling (hP : IsPolytope P) {x₀ c : E} (hx₀ : x₀ ∈ intrinsicInterior ℝ P)
    (hc : c ∈ (affineSpan ℝ P).direction) {l : List (FaceLattice P)} (hnd : l.Nodup)
    (hmem : ∀ F, F ∈ l ↔ F ⋖ ⊤) {t : FaceLattice P → ℝ}
    (ht : ∀ F ∈ l, x₀ + t F • c ∈ affineSpan ℝ F.1)
    (hord : l.Pairwise fun F G => (0 < t F ∧ (t G < 0 ∨ t F < t G)) ∨ (t F < t G ∧ t G < 0)) :
    IsShelling (Iio ⊤) l := by
  have hxP := intrinsicInterior_subset hx₀
  have hinv : ∀ F ∈ l, ∀ f, IsNormalizedAt P x₀ F.1 f → t F * f c = 1 := fun F hF f hf => by
    have hne : F.1.Nonempty := (affineSpan_nonempty ℝ).1 ⟨_, ht F hF⟩
    have hFf := ((isCoatom_iff hP ⟨x₀, hxP⟩).1 (covBy_top_iff.1 ((hmem F).1 hF))).resolve_right
      fun h => hne.ne_empty h.2
    exact (hf.add_smul_mem_affineSpan_iff hFf (subset_affineSpan ℝ P hxP) hc inferInstance).1
      (ht F hF)
  refine IsLineShelling.isShelling hP hx₀ hc
    ⟨hnd, hmem, hord.imp_of_mem fun hF hG h f g hf hg => ?_⟩
  rw [eq_inv_of_mul_eq_one_right (hinv _ hF f hf), eq_inv_of_mul_eq_one_right (hinv _ hG g hg)]
  rcases h with ⟨h1, h2 | h2⟩ | ⟨h1, h2⟩
  · exact (inv_lt_zero.2 h2).trans (inv_pos.2 h1)
  · exact (inv_lt_inv₀ (h1.trans h2) h1).2 h2
  · exact (inv_lt_inv_of_neg h2 (h1.trans h2)).2 h1

/-- **Line shellings** (p. 242), including lines that are parallel to a facet: the facets are
ordered by decreasing inverse parameters, that is, by the values at `c` of their normalized
functionals. -/
theorem page_242_line_shelling_general (hP : IsPolytope P) {x₀ c : E}
    (hx₀ : x₀ ∈ intrinsicInterior ℝ P) (hc : c ∈ (affineSpan ℝ P).direction)
    {l : List (FaceLattice P)} (hl : IsLineShelling P x₀ c l) : IsShelling (Iio ⊤) l :=
  hl.isShelling hP hx₀ hc

/-- **The visible facets in a line shelling** (pp. 240–242). For a point `x` of the affine hull of
`P` and a relative interior point `x₀` there is a line shelling that begins with the facets whose
inequality is violated by `x`. The line passes through `x₀`, and its direction is as close to
`x - x₀` as desired. -/
theorem page_242_visible_first (hP : IsPolytope P) {x₀ x : E} (hx₀ : x₀ ∈ intrinsicInterior ℝ P)
    (hx : x ∈ affineSpan ℝ P) {U : Set E} (hU : U ∈ nhds (x - x₀)) :
    ∃ c ∈ U, c ∈ (affineSpan ℝ P).direction ∧ ∃ u v, IsLineShelling P x₀ c (u ++ v) ∧
      ∀ F, F ∈ u ↔ F ⋖ ⊤ ∧ ∃ f, IsNormalizedAt P x₀ F.1 f ∧ 1 < f (x - x₀) :=
  exists_isLineShelling_beyond hP hx₀ hx hU

omit [FiniteDimensional ℝ E] in
/-- **Reversed lines** (pp. 242–243). If the orientation of the line is reversed, the line shelling
is reversed. In particular, the reverse of a line shelling is a line shelling. -/
theorem page_242_reversed {x₀ c : E} {l : List (FaceLattice P)} :
    IsLineShelling P x₀ (-c) l.reverse ↔ IsLineShelling P x₀ c l :=
  isLineShelling_neg_reverse_iff

/-- **Corollary 8.13** (p. 243), the first part. For two different facets `F` and `F'` of a polytope
there is a line shelling of the boundary complex in which `F` is the first and `F'` the last
facet. -/
theorem corollary_8_13_facets (hP : IsPolytope P) {F F' : FaceLattice P} (hF : F ⋖ ⊤)
    (hF' : F' ⋖ ⊤) (hne : F ≠ F') :
    ∃ x₀ ∈ intrinsicInterior ℝ P, ∃ c ∈ (affineSpan ℝ P).direction, ∃ m : List (FaceLattice P),
      IsLineShelling P x₀ c (F :: m ++ [F']) ∧ IsShelling (Iio ⊤) (F :: m ++ [F']) := by
  obtain ⟨x₀, hx₀, c, hc, m, h⟩ := exists_isLineShelling_first_last hP hF hF' hne
  exact ⟨x₀, hx₀, c, hc, m, h, h.isShelling hP hx₀ hc⟩

/-- **Corollary 8.13** (p. 243), the lines of the first part. Let `y` and `y'` be relative interior
points of two different facets `F` and `F'`. The line can be chosen through the midpoint of `y` and
`y'`, with a direction as close to the one from `y'` to `y` as desired. -/
theorem corollary_8_13_line (hP : IsPolytope P) {F F' : FaceLattice P} (hF : F ⋖ ⊤)
    (hF' : F' ⋖ ⊤) (hne : F ≠ F') {y y' : E} (hy : y ∈ intrinsicInterior ℝ F.1)
    (hy' : y' ∈ intrinsicInterior ℝ F'.1) {U : Set E} (hU : U ∈ nhds (y - midpoint ℝ y y')) :
    ∃ c ∈ U, ∃ u m v, IsLineShelling P (midpoint ℝ y y') c (u ++ m ++ v) ∧
      (∀ G, G ∈ u ↔ G = F) ∧ ∀ G, G ∈ v ↔ G = F' := by
  have huniq : ∀ {H G : FaceLattice P}, H ⋖ ⊤ → (G ⋖ ⊤ ∧ H ≤ G ↔ G = H) := fun {H G} hH =>
    ⟨fun h => (hH.eq_or_eq h.2 h.1.le).resolve_right h.1.ne, by rintro rfl; exact ⟨hH, le_rfl⟩⟩
  obtain ⟨c, hcU, -, u, m, v, hl, hu, hv⟩ := exists_isLineShelling_faces hP (fun G hG h h' =>
    hne (((huniq hF).1 ⟨hG, h⟩).symm.trans ((huniq hF').1 ⟨hG, h'⟩))) hy hy' hU
  exact ⟨c, hcU, u, m, v, hl, fun G => (hu G).trans (huniq hF), fun G => (hv G).trans (huniq hF')⟩

/-- **Corollary 8.13** (p. 243), the second part. For every vertex `v` of a polytope there is a
shelling of the boundary complex that begins with the facets that contain `v`. -/
theorem corollary_8_13_vertex (hP : IsPolytope P) {v : E} (hv : v ∈ P.extremePoints ℝ) :
    ∃ u w : List (FaceLattice P), IsShelling (Iio ⊤) (u ++ w) ∧
      ∀ F, F ∈ u ↔ F ⋖ ⊤ ∧ v ∈ F.1 := by
  obtain ⟨u, w, h, hu⟩ := exists_isShelling_face_first hP
    (⟨{v}, (isFace_singleton_iff hP).2 hv⟩ : FaceLattice P)
  exact ⟨u, w, h, fun F => (hu F).trans (and_congr_right fun _ => singleton_subset_iff)⟩

end LecturesOnPolytopes

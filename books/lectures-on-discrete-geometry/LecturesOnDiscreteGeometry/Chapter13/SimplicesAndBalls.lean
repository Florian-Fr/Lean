module

public import TopComb.ConvexVolume.NearbyFaces
public import PaperLib.Geometry.Convex.Zonotope
import PaperLib.Analysis.PolyhedralBanach.Polytope
import Mathlib.MeasureTheory.Measure.Real

/-!
# Chapter 13: Simplices and balls

J. Matoušek, *Lectures on Discrete Geometry*, Section 13.2, pp. 317–319.

* `page_317_largest_simplex`, `page_317_largest_simplex_iff`: the regular inscribed simplex is the
  only simplex of largest volume in the unit ball.
* `page_318_smallest_simplex`, `page_318_smallest_simplex_iff`, `page_318_touching_points`: the
  regular circumscribed simplex is the only simplex of smallest volume that contains the unit ball,
  and its facets touch the ball in their centres of gravity.
* `lemma_13_2_2`: the circumradius of an `n`-dimensional simplex is at least `n` times its inradius.
* `page_318_orthogonal_neighborhood`: the volume of the orthogonal neighbourhood of a simplex.
* `lemma_13_2_3`: the points of a simplex lie in small orthogonal neighbourhoods of its faces.
* `page_319_regular_simplex`, `formula_13_2`: the volume of the regular simplex and the covering
  bound for the volume of a polytope in the unit ball.
* `exercise_13_2_1_a`, `exercise_13_2_1_b`, `exercise_13_2_2`, `exercise_13_2_3`: the exercises that
  the text uses.

The unit ball `Bⁿ` is `closedBall 0 1` in `EuclideanSpace ℝ (Fin n)`. An `n`-dimensional simplex `S`
is an `Affine.Simplex`, given by its vertices `S.points 0, …, S.points n`, and the set `S` is
`S.closedInterior`, the convex hull of the vertices. A simplex is regular if its edges have equal
lengths, `S.Equilateral`.
-/

public section

open MeasureTheory Metric Module Set
open scoped RealInnerProductSpace Nat
open TopComb TopComb.FinslerVolume

namespace LecturesOnDiscreteGeometry

variable {n : ℕ}

private theorem norm_points_le {m : ℕ} {S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) m} {R : ℝ}
    (hS : S.closedInterior ⊆ closedBall 0 R) (i : Fin (m + 1)) : ‖S.points i - 0‖ ≤ R := by
  rw [← dist_eq_norm]
  refine hS ?_
  rw [← S.convexHull_eq_closedInterior]
  exact subset_convexHull ℝ _ (mem_range_self i)

private theorem volume_eq (S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n) :
    volume.real S.closedInterior = S.volume :=
  (S.volume_eq_volume_real_closedInterior (by simp)).symm

/-! ### The largest simplex in the ball -/

/-- **The largest simplex in the ball** (p. 317). An `n`-dimensional simplex in the unit ball `Bⁿ`
has at most the volume `M(n) = ((n + 1) / n) ^ (n / 2) √(n + 1) / n!` of the regular inscribed
simplex. -/
theorem page_317_largest_simplex (S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n)
    (hS : S.closedInterior ⊆ closedBall 0 1) :
    volume.real S.closedInterior ≤ regularSimplexVolume n := by
  have h := volume_simplex_le_regularSimplexVolume S (norm_points_le hS)
  rwa [one_pow, mul_one, ← volume_eq] at h

/-- **The regular inscribed simplex is the only maximum** (p. 317). For `n ≥ 1` an `n`-dimensional
simplex in the unit ball has the largest volume if and only if it is regular and its vertices lie on
the unit sphere. -/
theorem page_317_largest_simplex_iff (hn : n ≠ 0)
    (S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n) (hS : S.closedInterior ⊆ closedBall 0 1) :
    volume.real S.closedInterior = regularSimplexVolume n ↔
      (∀ i, ‖S.points i‖ = 1) ∧ S.Equilateral := by
  have h := volume_simplex_eq_regularSimplexVolume_iff hn (by simp) S (norm_points_le hS)
  simpa only [one_pow, mul_one, ← volume_eq, sub_zero] using h

/-- **The volume of the regular simplex** (Exercise 13.2.1(b)). For `n ≥ 1` there are regular
`n`-dimensional simplices inscribed in the unit ball, and each of them has the volume
`((n + 1) / n) ^ (n / 2) √(n + 1) / n!`. -/
theorem exercise_13_2_1_b (hn : n ≠ 0) :
    (∃ S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n,
      (∀ i, ‖S.points i‖ = 1) ∧ S.Equilateral) ∧
    ∀ S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n, (∀ i, ‖S.points i‖ = 1) → S.Equilateral →
      volume.real S.closedInterior = ((n + 1 : ℝ) / n) ^ (n / 2 : ℝ) * √(n + 1) / n ! := by
  refine ⟨?_, fun S h1 h2 ↦ ?_⟩
  · obtain ⟨S, h1, h2⟩ := exists_equilateral_simplex hn
      (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)) 0 one_pos
    exact ⟨S, by simpa using h1, h2⟩
  · have h := volume_simplex_eq_of_equilateral hn (by simp) S (c := 0) (R := 1)
      (by simpa using h1) h2
    rwa [one_pow, mul_one, ← volume_eq] at h

/-- **A characterization of the regular simplex** (Exercise 13.2.2). If the vertices of an
`n`-dimensional simplex lie on the unit sphere and the tangent hyperplane at each vertex is parallel
to the opposite facet, that is, each vertex vector is orthogonal to the edges of the opposite facet,
then the simplex is regular. -/
theorem exercise_13_2_2 (S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n)
    (h1 : ∀ i, ‖S.points i‖ = 1)
    (h2 : ∀ i j k, j ≠ i → k ≠ i → ⟪S.points i, S.points j - S.points k⟫ = 0) : S.Equilateral := by
  have h3 (i j k) (hj : j ≠ i) (hk : k ≠ i) :
      ⟪S.points i, S.points j⟫ = ⟪S.points i, S.points k⟫ := by
    rw [← sub_eq_zero, ← inner_sub_right]
    exact h2 i j k hj hk
  refine ⟨dist (S.points 0) (S.points (Fin.last n)), fun i j hij ↦ ?_⟩
  have hn : (Fin.last n) ≠ 0 := by
    rintro h
    have : n = 0 := by simpa using congrArg Fin.val h
    subst this
    exact hij (Subsingleton.elim (α := Fin 1) i j)
  have h4 : ⟪S.points i, S.points j⟫ = ⟪S.points 0, S.points (Fin.last n)⟫ := by
    rcases eq_or_ne i 0 with rfl | hi
    · exact h3 0 j _ hij.symm hn
    · rw [h3 i j 0 hij.symm hi.symm, real_inner_comm]
      exact h3 0 i _ hi hn
  rw [dist_eq_norm, dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sub_sq_real,
    norm_sub_sq_real, h1, h1, h1, h1, h4]

/-! ### The smallest simplex about the ball -/

/-- **The smallest simplex about the ball** (p. 318). An `n`-dimensional simplex that contains the
unit ball `Bⁿ` has at least the volume `nⁿ M(n)` of the regular circumscribed simplex. -/
theorem page_318_smallest_simplex (S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n)
    (hS : closedBall 0 1 ⊆ S.closedInterior) :
    n ^ n * regularSimplexVolume n ≤ volume.real S.closedInterior := by
  have h := regularSimplexVolume_mul_le_volume_simplex (by simp) S zero_le_one hS
  rwa [mul_one, mul_comm, ← volume_eq] at h

/-- **The regular circumscribed simplex is the only minimum** (p. 318). For `n ≥ 1` an
`n`-dimensional simplex that contains the unit ball has the smallest volume if and only if it is
regular and its vertices have the distance `n` from the origin. -/
theorem page_318_smallest_simplex_iff (hn : n ≠ 0)
    (S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n) (hS : closedBall 0 1 ⊆ S.closedInterior) :
    volume.real S.closedInterior = n ^ n * regularSimplexVolume n ↔
      (∀ i, ‖S.points i‖ = n) ∧ S.Equilateral := by
  have h := volume_simplex_eq_regularSimplexVolume_mul_iff hn (by simp) S one_pos hS
  simpa only [mul_one, ← volume_eq, sub_zero, mul_comm (regularSimplexVolume n)] using h

/-- **The minimum is attained** (p. 318). For `n ≥ 1` there are regular `n`-dimensional simplices
whose vertices have the distance `n` from the origin, and each of them contains the unit ball. -/
theorem page_318_regular_circumscribed (hn : n ≠ 0) :
    (∃ S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n,
      (∀ i, ‖S.points i‖ = n) ∧ S.Equilateral) ∧
    ∀ S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n, (∀ i, ‖S.points i‖ = n) → S.Equilateral →
      closedBall 0 1 ⊆ S.closedInterior := by
  refine ⟨?_, fun S h1 h2 ↦ ?_⟩
  · obtain ⟨S, h1, h2⟩ := exists_equilateral_simplex hn
      (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)) 0 (R := n) (by positivity)
    exact ⟨S, by simpa using h1, h2⟩
  · exact closedBall_subset_closedInterior_of_equilateral hn (by simp) S (by simpa using h1) h2

/-- In the regular circumscribed simplex the centre of gravity of the facet opposite to the vertex
`Sᵢ` is `-Sᵢ / n`. -/
private theorem centroid_facet (hn : n ≠ 0) {S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n}
    (h1 : ∀ i, ‖S.points i‖ = n) (h2 : S.Equilateral) (i : Fin (n + 1)) :
    (1 / n : ℝ) • ∑ j ∈ {i}ᶜ, S.points j = -((1 / n : ℝ) • S.points i) ∧
      ∀ j, j ≠ i → ⟪S.points i, S.points j⟫ = -n := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have h3 := (forall_inner_vertex_iff_equilateral hn (by simp) S (c := 0) (R := n)
    (by positivity)).2 ⟨by simpa using h1, h2⟩
  simp only [sub_zero] at h3
  have h4 (k) : ⟪∑ j, S.points j, S.points k⟫ = 0 := by
    rw [sum_inner, ← Finset.add_sum_erase _ _ (Finset.mem_univ k), h3, ite_eq_left rfl,
      Finset.sum_congr rfl fun j hj ↦ by rw [h3, ite_eq_right (Finset.ne_of_mem_erase hj)]]
    simp only [Finset.sum_const, Finset.mem_univ, Finset.card_erase_of_mem, Finset.card_univ,
      Fintype.card_fin, Nat.add_sub_cancel_right, nsmul_eq_mul]
    field_simp
    ring
  have h5 : ∑ j, S.points j = 0 := by
    rw [← inner_self_eq_zero (𝕜 := ℝ), inner_sum]
    exact Finset.sum_eq_zero fun k _ ↦ h4 k
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.compl_singleton] at h5
  refine ⟨by rw [eq_neg_of_add_eq_zero_right h5, smul_neg], fun j hj ↦ ?_⟩
  rw [h3, ite_eq_right hj.symm]
  field_simp

/-- **The touching points** (p. 318). If an `n`-dimensional simplex, `n ≥ 1`, has the smallest
volume among the simplices that contain the unit ball, then each facet touches the ball exactly in
its centre of gravity. -/
theorem page_318_touching_points (hn : n ≠ 0) (S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n)
    (hS : closedBall 0 1 ⊆ S.closedInterior)
    (hmin : ∀ S' : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n,
      closedBall 0 1 ⊆ S'.closedInterior →
        volume.real S.closedInterior ≤ volume.real S'.closedInterior) (i : Fin (n + 1)) :
    closedBall 0 1 ∩ convexHull ℝ (S.points '' {i}ᶜ) =
      {(1 / n : ℝ) • ∑ j ∈ {i}ᶜ, S.points j} := by
  have hn0 : (0 : ℝ) < n := by positivity
  obtain ⟨⟨S', h1, h2⟩, h3⟩ := page_318_regular_circumscribed hn
  have h4 := hmin S' (h3 S' h1 h2)
  rw [(page_318_smallest_simplex_iff hn S' (h3 S' h1 h2)).2 ⟨h1, h2⟩] at h4
  obtain ⟨h5, h6⟩ := (page_318_smallest_simplex_iff hn S hS).1
    (h4.antisymm (page_318_smallest_simplex S hS))
  obtain ⟨h7, h8⟩ := centroid_facet hn h5 h6 i
  have hcard : (({i}ᶜ : Finset (Fin (n + 1))).card : ℝ) = n := by
    rw [Finset.card_compl, Finset.card_singleton, Fintype.card_fin, Nat.add_sub_cancel]
  refine Subset.antisymm ?_ (singleton_subset_iff.2 ⟨?_, ?_⟩)
  · rintro c ⟨hc, hcF⟩
    have h9 : ⟪S.points i, c⟫ = -n := by
      have h10 : Convex ℝ {x : EuclideanSpace ℝ (Fin n) | ⟪S.points i, x⟫ = -n} :=
        convex_hyperplane (f := fun x ↦ ⟪S.points i, x⟫) (innerₗ _ (S.points i)).isLinear _
      refine convexHull_min ?_ h10 hcF
      rintro _ ⟨j, hj, rfl⟩
      exact h8 j hj
    have hc1 : ‖c‖ ≤ 1 := by simpa using hc
    have h10 : ‖c + (1 / n : ℝ) • S.points i‖ ^ 2 = ‖c‖ ^ 2 - 1 := by
      rw [norm_add_sq_real, real_inner_smul_right, real_inner_comm, h9, norm_smul, h5,
        Real.norm_eq_abs, abs_of_nonneg (by positivity), one_div_mul_cancel hn0.ne']
      field_simp
      ring
    have h11 : ‖c + (1 / n : ℝ) • S.points i‖ = 0 := by
      nlinarith [norm_nonneg (c + (1 / n : ℝ) • S.points i), norm_nonneg c]
    rw [mem_singleton_iff, h7]
    exact eq_neg_of_add_eq_zero_left (norm_eq_zero.1 h11)
  · rw [h7, mem_closedBall_zero_iff, norm_neg, norm_smul, h5, Real.norm_eq_abs,
      abs_of_nonneg (by positivity), one_div_mul_cancel hn0.ne']
  · rw [Finset.smul_sum]
    refine (convex_convexHull ℝ _).sum_mem (fun _ _ ↦ by positivity) ?_ fun j hj ↦
      subset_convexHull ℝ _ (mem_image_of_mem _ (by simpa using hj))
    rw [Finset.sum_const, nsmul_eq_mul, hcard, mul_one_div_cancel hn0.ne']

/-- **A facet that does not touch the ball in its centre of gravity** (Exercise 13.2.3). Let `S` be
an `n`-dimensional simplex that contains the unit ball and let a facet of `S` touch the ball at a
point `c`. If `c` is not the centre of gravity of the facet, then there is a simplex of smaller
volume that contains the unit ball. The statement does not say that it arises by moving the
hyperplane of the facet. -/
theorem exercise_13_2_3 (hn : n ≠ 0) (S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n)
    (hS : closedBall 0 1 ⊆ S.closedInterior) (i : Fin (n + 1)) {c : EuclideanSpace ℝ (Fin n)}
    (hc : c ∈ closedBall 0 1 ∩ convexHull ℝ (S.points '' {i}ᶜ))
    (hne : c ≠ (1 / n : ℝ) • ∑ j ∈ {i}ᶜ, S.points j) :
    ∃ S' : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n, closedBall 0 1 ⊆ S'.closedInterior ∧
      volume.real S'.closedInterior < volume.real S.closedInterior := by
  by_contra! h
  rw [page_318_touching_points hn S hS h i] at hc
  exact hne hc

/-! ### Circumradius and inradius -/

/-- The circumradius `R(S)` in the sense of Section 13.2: the radius of the smallest ball that
contains `S`. -/
noncomputable def enclosingRadius {E : Type*} [PseudoMetricSpace E] (S : Set E) : ℝ :=
  sInf {R | ∃ c, S ⊆ closedBall c R}

/-- The inradius `ρ(S)` in the sense of Section 13.2: the radius of the largest ball that is
contained in `S`. -/
noncomputable def inscribedRadius {E : Type*} [PseudoMetricSpace E] (S : Set E) : ℝ :=
  sSup {r | ∃ c, closedBall c r ⊆ S}

/-- **Lemma 13.2.2 for any two balls** (p. 317). If an `n`-dimensional simplex contains a ball of
radius `r` and lies in a ball of radius `R`, then `n r ≤ R`. -/
theorem lemma_13_2_2_balls (S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n)
    {y c : EuclideanSpace ℝ (Fin n)} {r R : ℝ} (h1 : closedBall y r ⊆ S.closedInterior)
    (h2 : S.closedInterior ⊆ closedBall c R) : n * r ≤ R := by
  rw [← S.convexHull_eq_closedInterior] at h1 h2
  exact mul_le_of_closedBall_subset_simplex_subset S.independent h1 h2

private theorem radii (hn : n ≠ 0) (S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n) :
    0 < inscribedRadius S.closedInterior ∧
      n * inscribedRadius S.closedInterior ≤ enclosingRadius S.closedInterior := by
  have hn0 : (0 : ℝ) < n := by positivity
  have hcpt : IsCompact S.closedInterior := by
    rw [← S.convexHull_eq_closedInterior]
    exact (finite_range _).isCompact_convexHull ℝ
  obtain ⟨R, c, hR⟩ : {R | ∃ c, S.closedInterior ⊆ closedBall c R}.Nonempty := by
    obtain ⟨R, hR⟩ := hcpt.isBounded.subset_closedBall 0
    exact ⟨R, 0, hR⟩
  have hbdd : BddAbove {r | ∃ y, closedBall y r ⊆ S.closedInterior} :=
    ⟨R / n, fun r ⟨y, hy⟩ ↦ (le_div_iff₀' hn0).2 (lemma_13_2_2_balls S hy hR)⟩
  obtain ⟨y, hy⟩ : (interior S.closedInterior).Nonempty := by
    rw [← S.convexHull_eq_closedInterior, interior_convexHull_nonempty_iff_affineSpan_eq_top]
    exact S.independent.affineSpan_eq_top_iff_card_eq_finrank_add_one.2 (by simp)
  obtain ⟨r, hr, hyr⟩ := nhds_basis_closedBall.mem_iff.1 (mem_interior_iff_mem_nhds.1 hy)
  refine ⟨hr.trans_le (le_csSup hbdd ⟨y, hyr⟩), le_csInf ⟨R, c, hR⟩ ?_⟩
  rintro R' ⟨c', hR'⟩
  rw [← le_div_iff₀' hn0]
  exact csSup_le ⟨r, y, hyr⟩ fun r' ⟨y', hy'⟩ ↦
    (le_div_iff₀' hn0).2 (lemma_13_2_2_balls S hy' hR')

/-- **Lemma 13.2.2** (p. 317). The circumradius of an `n`-dimensional simplex `S`, `n ≥ 1`, is at
least `n` times its inradius: `R(S) / ρ(S) ≥ n`. -/
theorem lemma_13_2_2 (hn : n ≠ 0) (S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n) :
    n ≤ enclosingRadius S.closedInterior / inscribedRadius S.closedInterior :=
  (le_div_iff₀ (radii hn S).1).2 (radii hn S).2

/-- **The radii of the regular simplex** (Exercise 13.2.1(a)). The regular `n`-dimensional simplex
inscribed in the unit ball, `n ≥ 1`, has the circumradius `1` and the inradius `1 / n`. -/
theorem exercise_13_2_1_a (hn : n ≠ 0) (S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n)
    (h1 : ∀ i, ‖S.points i‖ = 1) (h2 : S.Equilateral) :
    enclosingRadius S.closedInterior = 1 ∧ inscribedRadius S.closedInterior = 1 / n := by
  have hn0 : (0 : ℝ) < n := by positivity
  have h3 : closedBall 0 (1 / n : ℝ) ⊆ S.closedInterior :=
    closedBall_subset_closedInterior_of_equilateral hn (by simp) S
      (by simpa [mul_inv_cancel₀ hn0.ne'] using h1) h2
  have h4 : S.closedInterior ⊆ closedBall 0 1 := by
    rw [← S.convexHull_eq_closedInterior]
    refine convexHull_min ?_ (convex_closedBall _ _)
    rintro _ ⟨i, rfl⟩
    simp [h1]
  constructor
  · refine IsLeast.csInf_eq ⟨⟨0, h4⟩, fun R ⟨c, hR⟩ ↦ ?_⟩
    simpa [mul_inv_cancel₀ hn0.ne'] using lemma_13_2_2_balls S h3 hR
  · exact IsGreatest.csSup_eq ⟨⟨0, h3⟩, fun r ⟨y, hy⟩ ↦
      (le_div_iff₀' hn0).2 (lemma_13_2_2_balls S hy h4)⟩

/-! ### Orthogonal neighbourhoods -/

/-- **The volume of the orthogonal neighbourhood** (p. 318). The orthogonal `ρ`-neighbourhood `F_ρ`
of a `j`-dimensional simplex `F` in `ℝⁿ` consists of the points `x` with a point `y ∈ F` such that
`xy` is orthogonal to `F` and `‖x - y‖ ≤ ρ`. Its volume is `vol_j(F) ρ^(n - j) vol_{n-j}(B^{n-j})`.
The `j`-dimensional volume is the Hausdorff measure `μHE[j]`, normalized as the Lebesgue measure. -/
theorem page_318_orthogonal_neighborhood {j : ℕ}
    (F : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) j) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    volume.real (orthogonalNeighborhood F.closedInterior ρ) =
      μHE[j].real F.closedInterior * ρ ^ (n - j) *
        volume.real (closedBall (0 : EuclideanSpace ℝ (Fin (n - j))) 1) := by
  rw [volume_real_orthogonalNeighborhood_simplex F hρ,
    volume_real_closedBall_eq_euclideanBallVolume,
    F.volume_eq_euclideanHausdorffMeasure_real_closedInterior, finrank_euclideanSpace_fin,
    finrank_euclideanSpace_fin, mul_assoc]

/-- **Lemma 13.2.3** (p. 318). Let `S` be an `n`-dimensional simplex in the unit ball `Bⁿ`, let
`x ∈ S` and `1 ≤ k ≤ n`. Then there are `k` vertices of `S`, with the index set `J`, such that `x`
lies in the orthogonal `ρ`-neighbourhood of their convex hull, where `ρ² = ∑ i = k, …, n, 1 / i²`.
-/
theorem lemma_13_2_3 (S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n)
    (hS : S.closedInterior ⊆ closedBall 0 1) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ S.closedInterior) {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    ∃ J : Finset (Fin (n + 1)), J.card = k ∧
      x ∈ orthogonalNeighborhood (convexHull ℝ (S.points '' J))
        √(∑ i ∈ Finset.Icc k n, 1 / (i : ℝ) ^ 2) := by
  classical
  let T : Finset (EuclideanSpace ℝ (Fin n)) := Finset.univ.image S.points
  have hT : (T : Set (EuclideanSpace ℝ (Fin n))) = range S.points := by simp [T]
  have hai : AffineIndependent ℝ ((↑) : T → EuclideanSpace ℝ (Fin n)) := by
    have h := S.independent.range
    rwa [← hT] at h
  rw [← S.convexHull_eq_closedInterior, ← hT] at hx
  obtain ⟨J, hJT, hJk, hxJ⟩ := exists_subset_mem_orthogonalNeighborhood (c := 0) (R := 1)
    (by omega : k ≠ 0) (by omega : k ≤ n + 1) hai
    (by rw [Finset.card_image_of_injective _ S.independent.injective, Finset.card_univ,
      Fintype.card_fin])
    (fun p hp ↦ by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hp
      exact norm_points_le hS i) hx
  obtain ⟨I, -, rfl⟩ := Finset.subset_image_iff.1 hJT
  refine ⟨I, by rwa [Finset.card_image_of_injective _ S.independent.injective] at hJk, ?_⟩
  rwa [one_mul, Finset.coe_image, Nat.add_sub_cancel] at hxJ

/-- **A bound for the radius** (p. 319). `ρ(n, k)² = ∑ i = k, …, n, 1 / i² ≤ 1 / (k - 1)` for
`k ≥ 2`. -/
theorem page_319_radius (n : ℕ) {k : ℕ} (hk : 2 ≤ k) :
    ∑ i ∈ Finset.Icc k n, 1 / (i : ℝ) ^ 2 ≤ 1 / ((k : ℝ) - 1) := by
  rw [← nearbyFaceRadius_sq]
  exact nearbyFaceRadius_sq_le hk

/-! ### The covering bound -/

/-- **The largest `(k - 1)`-dimensional simplex in the ball** (p. 319). A simplex with `k ≥ 1`
vertices in the unit ball of `ℝⁿ` has at most the `(k - 1)`-dimensional volume
`M(k - 1) = (k / (k - 1)) ^ ((k - 1) / 2) √k / (k - 1)!` of the regular simplex inscribed in the
unit ball `B^(k - 1)`. For `k = 1` the factor with the exponent `0` is `1`. -/
theorem page_319_regular_simplex {k : ℕ} (hk : 1 ≤ k)
    (F : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) (k - 1))
    (hF : F.closedInterior ⊆ closedBall 0 1) :
    μHE[k - 1].real F.closedInterior ≤
      ((k : ℝ) / (k - 1)) ^ ((k - 1) / 2 : ℝ) * √k / (k - 1)! := by
  have h := volume_simplex_le_regularSimplexVolume F (norm_points_le hF)
  rw [one_pow, mul_one, F.volume_eq_euclideanHausdorffMeasure_real_closedInterior,
    regularSimplexVolume, Nat.cast_sub hk, Nat.cast_one, sub_add_cancel] at h
  exact h

/-- **Formula (13.2)** (p. 319). Let `P` be a convex polytope in the unit ball `Bⁿ` with at most `N`
vertices and `1 ≤ k ≤ n`. Then `vol(P) / vol(Bⁿ)` is at most
`C(N, k) M(k - 1) ρ(n, k)^(n - k + 1) vol(B^(n - k + 1)) / vol(Bⁿ)`, where
`M(k - 1) = (k / (k - 1)) ^ ((k - 1) / 2) √k / (k - 1)!` and `ρ(n, k)² = ∑ i = k, …, n, 1 / i²`. -/
theorem formula_13_2 {N : ℕ} {P : Set (EuclideanSpace ℝ (Fin n))} (hP : Convex.IsPolytope P)
    (hPB : P ⊆ closedBall 0 1) (hN : (P.extremePoints ℝ).ncard ≤ N) {k : ℕ} (hk : 1 ≤ k)
    (hkn : k ≤ n) :
    volume.real P / volume.real (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) ≤
      N.choose k * (((k : ℝ) / (k - 1)) ^ ((k - 1) / 2 : ℝ) * √k / (k - 1)!) *
        √(∑ i ∈ Finset.Icc k n, 1 / (i : ℝ) ^ 2) ^ (n - k + 1) *
        volume.real (closedBall (0 : EuclideanSpace ℝ (Fin (n - k + 1))) 1) /
          volume.real (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  classical
  set V : Finset (EuclideanSpace ℝ (Fin n)) := hP.extremePoints_finite.toFinset with hV
  have h := volume_real_convexHull_le_choose_mul (V := V) (c := 0) (R := 1) (k := k) zero_le_one
    (fun p hp ↦ by
      have h1 := hPB (extremePoints_subset (hP.extremePoints_finite.mem_toFinset.1 hp))
      simpa using h1) (by omega) (by simpa using hkn)
  rw [hV, Set.Finite.coe_toFinset, ← hP.convexHull_extremePoints, one_pow, mul_one, one_mul,
    finrank_euclideanSpace_fin, show n - (k - 1) = n - k + 1 by omega, regularSimplexVolume,
    Nat.cast_sub hk, Nat.cast_one, sub_add_cancel,
    ← ncard_eq_toFinset_card _ hP.extremePoints_finite] at h
  rw [volume_real_closedBall_eq_euclideanBallVolume (V := EuclideanSpace ℝ (Fin (n - k + 1))),
    finrank_euclideanSpace_fin]
  refine div_le_div_of_nonneg_right (h.trans ?_) measureReal_nonneg
  have h2 := (euclideanBallVolume_pos (n - k + 1)).le
  have h3 : (0 : ℝ) ≤ k - 1 := sub_nonneg.2 (by exact_mod_cast hk)
  rw [mul_assoc (_ * _ : ℝ), mul_assoc (N.choose k : ℝ)]
  unfold nearbyFaceRadius
  gcongr

end LecturesOnDiscreteGeometry

module

public import LecturesOnDiscreteGeometry.Chapter5.DualPolytopes
public import LecturesOnDiscreteGeometry.Chapter5.Faces
public import TopComb.Polytopes.Crosspolytopes
public import TopComb.Polytopes.Joins

/-!
# Chapter 5: Crosspolytopes

J. Matoušek, *Lectures on Discrete Geometry*, Sections 5.2 and 5.3, pp. 83–84, 88 and 90.

`crosspolytope d` is the set of the points `x` of `ℝ^d` with `∑ |x_i| ≤ 1`, and `cube d` is the cube
`[-1, 1]^d`. The vector `e_i` of the standard basis is `Pi.single i 1`.
-/

public section

open Set Convex TopComb.Polytope TopComb.Polytopes Matrix

namespace LecturesOnDiscreteGeometry

private theorem dotProduct_le_sum_abs {d : ℕ} {s x : Fin d → ℝ} (hs : ∀ i, |s i| ≤ 1) :
    s ⬝ᵥ x ≤ ∑ i, |x i| := by
  refine Finset.sum_le_sum fun i _ => (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (hs i)

/-- **The crosspolytope** (pp. 83–84). For `d ≥ 1` the convex hull of the points `e_i` and `-e_i` is
the unit ball of the norm `∑ |x_i|`. It is the intersection of the `2 ^ d` half-spaces `⟨σ, x⟩ ≤ 1`
with `σ ∈ {-1, 1}^d`, and it is a polytope of dimension `d`. -/
theorem page_83_crosspolytope {d : ℕ} (hd : 1 ≤ d) :
    crosspolytope d = convexHull ℝ
        (range (fun i : Fin d => (Pi.single i 1 : Fin d → ℝ)) ∪ range fun i => -Pi.single i 1) ∧
      crosspolytope d = {x | ∑ i, |x i| ≤ 1} ∧
      crosspolytope d = {x | ∀ σ : Fin d → ℝ, (∀ i, σ i = 1 ∨ σ i = -1) → σ ⬝ᵥ x ≤ 1} ∧
      IsPolytope (crosspolytope d) ∧ affineDim (crosspolytope d) = d := by
  refine ⟨crosspolytope_eq_convexHull hd, Set.ext fun _ => mem_crosspolytope, ?_,
    isPolytope_crosspolytope d, affineDim_crosspolytope d⟩
  ext x
  rw [mem_crosspolytope, mem_ofPred_eq]
  refine ⟨fun h σ hσ => (dotProduct_le_sum_abs fun i => ?_).trans h, fun h => ?_⟩
  · rcases hσ i with h | h <;> simp [h]
  · refine le_of_eq_of_le (Finset.sum_congr rfl fun i _ => ?_)
      (h (fun i => if 0 ≤ x i then 1 else -1) fun i => by by_cases h : 0 ≤ x i <;> simp [h])
    by_cases h : 0 ≤ x i
    · simp [h, abs_of_nonneg h]
    · simp [h, abs_of_neg (not_le.1 h)]

/-- **The faces of the crosspolytope** (p. 88). Let `V = {e_1, -e_1, …, e_d, -e_d}` with `d ≥ 1`. A
set `A ⊆ V` is the vertex set of a face other than the crosspolytope itself if and only if there is
no `i` with `e_i ∈ A` and `-e_i ∈ A`, and every such face is the convex hull of a set of this kind.
So the crosspolytope has `3 ^ d + 1` faces. -/
theorem page_88_crosspolytope_faces {d : ℕ} (hd : 1 ≤ d) :
    (∀ A ⊆ range (fun i : Fin d => (Pi.single i 1 : Fin d → ℝ)) ∪ range fun i => -Pi.single i 1,
      (IsFace (crosspolytope d) (convexHull ℝ A) ∧ convexHull ℝ A ≠ crosspolytope d) ↔
        ∀ i, ¬(Pi.single i 1 ∈ A ∧ -Pi.single i 1 ∈ A)) ∧
    (∀ F, IsFace (crosspolytope d) F → ∃ A ⊆ range (fun i : Fin d => (Pi.single i 1 : Fin d → ℝ)) ∪
      range fun i => -Pi.single i 1, F = convexHull ℝ A) ∧
    {F | IsFace (crosspolytope d) F}.ncard = 3 ^ d + 1 := by
  refine ⟨fun A hA => ⟨fun ⟨hF, hne⟩ i ⟨h1, h2⟩ => hne ?_, fun h => ?_⟩, fun F hF => ?_, ?_⟩
  · have h0 : (0 : Fin d → ℝ) ∈ convexHull ℝ A := by
      have h := convex_convexHull ℝ A (subset_convexHull ℝ A h1) (subset_convexHull ℝ A h2)
        (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
      rwa [smul_neg, add_neg_cancel] at h
    refine hF.subset.antisymm fun x hx => ?_
    obtain ⟨l, hl⟩ := hF ⟨0, h0⟩
    rw [hl] at h0 ⊢
    have h3 := h0.2 _ (neg_mem_crosspolytope hx)
    rw [map_neg, map_zero] at h3
    refine ⟨hx, fun y hy => (h0.2 y hy).trans ?_⟩
    rw [map_zero]
    linarith
  · classical
    let σ : Fin d → ℝ := fun i =>
      if Pi.single i 1 ∈ A then 1 else if -Pi.single i 1 ∈ A then -1 else 0
    have hσ : ∀ i, |σ i| ≤ 1 := fun i => by
      dsimp only [σ]
      split_ifs <;> simp
    let l : StrongDual ℝ (Fin d → ℝ) := LinearMap.toContinuousLinearMap (dotProductBilin ℝ ℝ σ)
    have hl : ∀ x, l x = σ ⬝ᵥ x := fun x => rfl
    have h1 : ∀ x ∈ crosspolytope d, l x ≤ 1 := fun x hx =>
      (dotProduct_le_sum_abs hσ).trans (mem_crosspolytope.1 hx)
    have h2 : convexHull ℝ A = {x ∈ crosspolytope d | l x = 1} := by
      rw [crosspolytope_eq_convexHull hd] at h1 ⊢
      rw [sep_convexHull_eq fun x hx => h1 x (subset_convexHull ℝ _ hx)]
      congr 1
      ext x
      refine ⟨fun hx => ⟨hA hx, ?_⟩, ?_⟩
      · rcases hA hx with ⟨i, rfl⟩ | ⟨i, rfl⟩
        · simp [hl, σ, hx]
        · have h3 : Pi.single i 1 ∉ A := fun h' => h i ⟨h', hx⟩
          simp [hl, σ, hx, h3]
      · rintro ⟨⟨i, rfl⟩ | ⟨i, rfl⟩, h3⟩
        · by_contra h4
          by_cases h5 : -Pi.single i 1 ∈ A
          · norm_num [hl, σ, h4, h5] at h3
          · norm_num [hl, σ, h4, h5] at h3
        · by_contra h4
          by_cases h5 : Pi.single i 1 ∈ A
          · norm_num [hl, σ, h4, h5] at h3
          · norm_num [hl, σ, h4, h5] at h3
    refine ⟨isFace_iff_exists_functional.2 ⟨l, 1, h1, h2⟩, fun h3 => ?_⟩
    have h4 : (0 : Fin d → ℝ) ∈ crosspolytope d :=
      interior_subset (zero_mem_interior_crosspolytope d)
    rw [← h3, h2] at h4
    exact zero_ne_one ((map_zero l).symm.trans h4.2)
  · refine ⟨_, ?_, (page_89_atomic_coatomic (isPolytope_crosspolytope d)).1 F hF⟩
    rw [crosspolytope_eq_convexHull hd]
    exact inter_subset_left.trans extremePoints_convexHull_subset
  · obtain ⟨e⟩ := isCombinatoriallyPolar_cube d
    rw [← (page_88_cube_faces d).2.2, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    exact (Nat.card_congr (e.toEquiv.trans OrderDual.ofDual)).symm

/-- **The cube is simple and the crosspolytope is simplicial** (pp. 88–90). -/
theorem page_90_cube_simple (d : ℕ) : IsSimple (cube d) ∧ IsSimplicial (crosspolytope d) :=
  ⟨isSimple_cube d, isSimplicial_crosspolytope d⟩

/-- **The cube and the crosspolytope are dual to each other** (p. 90): the dual set of each of them
is the other one. -/
theorem page_90_dual_cube (d : ℕ) :
    crosspolytope d = {y | ∀ x ∈ cube d, x ⬝ᵥ y ≤ 1} ∧
      cube d = {y | ∀ x ∈ crosspolytope d, x ⬝ᵥ y ≤ 1} := by
  constructor
  · exact (polar_cube d).symm.trans (LinearMap.oneSidedPolar_def _ _)
  · exact (polar_crosspolytope d).symm.trans (LinearMap.oneSidedPolar_def _ _)

end LecturesOnDiscreteGeometry

module

public import TopComb.FiberPolytopes.InducedFamilies
public import TopComb.Polytopes.Bipyramids
public import TopComb.Polytopes.ProjectiveEquivalence

/-!
# A tight regular subdivision that is not coherent

Let `P` be the convex hull of the five points `(0, -1, 1)`, `(1, 0, 0)`, `(2, 0, 2)`, `(3, 0, 0)`,
`(4, 1, 1)` in `ℝ³`, a bipyramid over the triangle of the three middle points. The projection to the
first coordinate maps `P` to the interval `[0, 4]`. The five vertices and the four segments between
consecutive vertices are faces of `P`, and they give a subdivision of the interval that is induced,
tight and regular. **It is not coherent**: a linear functional would have strictly convex values at
the five points, but the segment between the first and the last point meets the triangle of the
others.

* `TopComb.FiberPolytopes.bipyramidPoints`, `TopComb.FiberPolytopes.pathSubdivision`.
* `TopComb.FiberPolytopes.isBipyramidPair_bipyramidPoints`,
  `TopComb.FiberPolytopes.convexHull_range_bipyramidPoints`: `P` is a bipyramid.
* `TopComb.FiberPolytopes.isInduced_pathSubdivision`, `isTight_pathSubdivision`,
  `not_isCoherent_pathSubdivision`.

## References

* G. M. Ziegler, *Lectures on Polytopes*, Example 9.3.
-/

@[expose] public section

open Module Set Convex TopComb.Subdivisions

namespace TopComb.FiberPolytopes

/-- The five vertices of a bipyramid over a triangle. -/
def bipyramidPoints : Fin 5 → Fin 3 → ℝ :=
  ![![0, -1, 1], ![1, 0, 0], ![2, 0, 2], ![3, 0, 0], ![4, 1, 1]]

/-- The first coordinate. -/
def firstCoordinate (n : ℕ) : (Fin (n + 1) → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj 0

@[simp] theorem firstCoordinate_apply {n : ℕ} (x : Fin (n + 1) → ℝ) :
    firstCoordinate n x = x 0 := rfl

/-- The points are projected to the numbers `0, 1, 2, 3, 4`. -/
theorem firstCoordinate_bipyramidPoints (i : Fin 5) :
    firstCoordinate 2 (bipyramidPoints i) = (i : ℕ) := by
  fin_cases i <;> simp [bipyramidPoints]

/-- An affine functional on `ℝ³`, given by its coefficients. -/
def affineOfCoefficients {n : ℕ} (c : Fin n → ℝ) (b : ℝ) : (Fin n → ℝ) →ᵃ[ℝ] ℝ :=
  (∑ k, c k • (LinearMap.proj k : (Fin n → ℝ) →ₗ[ℝ] ℝ)).toAffineMap + AffineMap.const ℝ _ b

theorem affineOfCoefficients_apply {n : ℕ} (c : Fin n → ℝ) (b : ℝ) (x : Fin n → ℝ) :
    affineOfCoefficients c b x = ∑ k, c k * x k + b := by
  simp [affineOfCoefficients]

/-- An affine functional on the line, given by its coefficients. -/
def affineOfSlope (m b : ℝ) : ℝ →ᵃ[ℝ] ℝ :=
  (m • (LinearMap.id : ℝ →ₗ[ℝ] ℝ)).toAffineMap + AffineMap.const ℝ _ b

@[simp] theorem affineOfSlope_apply (m b x : ℝ) : affineOfSlope m b x = m * x + b := by
  simp [affineOfSlope]

theorem affineMap_real_apply (ℓ : ℝ →ᵃ[ℝ] ℝ) (x : ℝ) : ℓ x = ℓ.linear 1 * x + ℓ 0 := by
  have h1 := ℓ.map_vadd 0 x
  have h2 : ℓ.linear x = x * ℓ.linear 1 := by
    rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  rw [vadd_eq_add, add_zero, vadd_eq_add, h2] at h1
  rw [h1, mul_comm]

/-- The nine label sets: five points and four pairs of consecutive points. -/
def pathCells : Finset (Finset (Fin 5)) :=
  {{0}, {1}, {2}, {3}, {4}, {0, 1}, {1, 2}, {2, 3}, {3, 4}}

theorem mem_pathCells_iff (C : Finset (Fin 5)) :
    C ∈ pathCells ↔ C.Nonempty ∧ ∀ i ∈ C, ∀ j ∈ C, (j : ℕ) ≤ i + 1 := by
  revert C
  decide +kernel

/-- The subdivision of the interval `[0, 4]` into the segments between consecutive integers, given
by the heights `i²`. -/
noncomputable def pathSubdivision :
    Subdivision fun i => firstCoordinate 2 (bipyramidPoints i) :=
  regularSubdivision _ fun i => ((i : ℕ) : ℝ) ^ 2

theorem isRegular_pathSubdivision : pathSubdivision.IsRegular := ⟨_, rfl⟩

/-- **The cells** are the five points and the four segments. -/
theorem mem_cells_pathSubdivision {C : Finset (Fin 5)} :
    C ∈ pathSubdivision.cells ↔ C ∈ pathCells := by
  rw [pathSubdivision, mem_regularSubdivision_iff]
  simp only [firstCoordinate_bipyramidPoints]
  constructor
  · rintro ⟨hne, ℓ, hℓ, hC⟩
    refine (mem_pathCells_iff C).2 ⟨hne, fun i hi j hj => ?_⟩
    by_contra! hij
    have h1 := (hC i).1 hi
    have h2 := (hC j).1 hj
    have h3 := hℓ ⟨i + 1, by omega⟩
    rw [affineMap_real_apply] at h1 h2 h3
    push_cast at h3
    have h4 : ((i : ℕ) : ℝ) + 2 ≤ (j : ℕ) := by exact_mod_cast hij
    nlinarith
  · intro h
    have hpt : ∀ i : Fin 5, ∃ ℓ : ℝ →ᵃ[ℝ] ℝ, (∀ j : Fin 5, ℓ ((j : ℕ) : ℝ) ≤ ((j : ℕ) : ℝ) ^ 2) ∧
        ∀ j : Fin 5, j ∈ ({i} : Finset (Fin 5)) ↔ ℓ ((j : ℕ) : ℝ) = ((j : ℕ) : ℝ) ^ 2 := by
      intro i
      refine ⟨affineOfSlope (2 * (i : ℕ)) (-((i : ℕ) : ℝ) ^ 2), fun j => ?_, fun j => ?_⟩
      · rw [affineOfSlope_apply]
        nlinarith [sq_nonneg (((j : ℕ) : ℝ) - (i : ℕ))]
      · rw [affineOfSlope_apply, Finset.mem_singleton]
        constructor
        · rintro rfl
          ring
        · intro h
          have h1 : (((j : ℕ) : ℝ) - (i : ℕ)) ^ 2 = 0 := by linarith
          have h2 := sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h1)
          exact Fin.ext (by exact_mod_cast h2)
    have hed : ∀ i : Fin 4, ∃ ℓ : ℝ →ᵃ[ℝ] ℝ, (∀ j : Fin 5, ℓ ((j : ℕ) : ℝ) ≤ ((j : ℕ) : ℝ) ^ 2) ∧
        ∀ j : Fin 5, j ∈ ({i.castSucc, i.succ} : Finset (Fin 5)) ↔
          ℓ ((j : ℕ) : ℝ) = ((j : ℕ) : ℝ) ^ 2 := by
      intro i
      refine ⟨affineOfSlope (2 * (i : ℕ) + 1) (-(((i : ℕ) : ℝ) * ((i : ℕ) + 1))),
        fun j => ?_, fun j => ?_⟩
      · rw [affineOfSlope_apply]
        fin_cases i <;> fin_cases j <;> norm_num
      · rw [affineOfSlope_apply]
        fin_cases i <;> fin_cases j <;> norm_num
    refine ⟨((mem_pathCells_iff C).1 h).1, ?_⟩
    simp only [pathCells, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hpt 0
    · exact hpt 1
    · exact hpt 2
    · exact hpt 3
    · exact hpt 4
    · exact hed 0
    · exact hed 1
    · exact hed 2
    · exact hed 3

/-- **The subdivision is induced**: the five points and the four segments are faces of the
bipyramid. -/
theorem isInduced_pathSubdivision : pathSubdivision.IsInduced bipyramidPoints := by
  have hed : ∀ i : Fin 4, IsCellFace bipyramidPoints Finset.univ {i.castSucc, i.succ} := by
    intro i
    refine ⟨affineOfCoefficients (![![1, -1, 0], ![2, -4, -1], ![-2, 4, -1], ![-1, 1, 0]] i)
      (![-1, -2, 6, 3] i), fun j _ => ?_, fun j => ?_⟩
    · rw [affineOfCoefficients_apply, Fin.sum_univ_three]
      fin_cases i <;> fin_cases j <;> norm_num [bipyramidPoints]
    · rw [affineOfCoefficients_apply, Fin.sum_univ_three]
      fin_cases i <;> fin_cases j <;> norm_num [bipyramidPoints]
  have hl : ∀ i : Fin 4, IsCellFace bipyramidPoints Finset.univ {i.castSucc} := fun i =>
    (hed i).trans ⟨affineOfCoefficients ![1, 0, 0] (-((i : ℕ) : ℝ)), fun j hj => by
      rw [affineOfCoefficients_apply, Fin.sum_univ_three]
      fin_cases i <;> fin_cases j <;> simp_all [bipyramidPoints] <;> norm_num, fun j => by
      rw [affineOfCoefficients_apply, Fin.sum_univ_three]
      fin_cases i <;> fin_cases j <;> norm_num [bipyramidPoints]⟩
  have h4 : IsCellFace bipyramidPoints Finset.univ {4} :=
    (hed 3).trans ⟨affineOfCoefficients ![-1, 0, 0] 4, fun j hj => by
      rw [affineOfCoefficients_apply, Fin.sum_univ_three]
      fin_cases j <;> norm_num [bipyramidPoints], fun j => by
      rw [affineOfCoefficients_apply, Fin.sum_univ_three]
      fin_cases j <;> norm_num [bipyramidPoints]⟩
  intro C hC
  have h := mem_cells_pathSubdivision.1 hC
  simp only [pathCells, Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hl 0
  · exact hl 1
  · exact hl 2
  · exact hl 3
  · exact h4
  · exact hed 0
  · exact hed 1
  · exact hed 2
  · exact hed 3

/-- **The subdivision is tight.** -/
theorem isTight_pathSubdivision : pathSubdivision.IsTight bipyramidPoints := by
  have hpt : ∀ i : Fin 5, affineDim (convexHull ℝ (bipyramidPoints ''
      (({i} : Finset (Fin 5)) : Set (Fin 5)))) = affineDim (convexHull ℝ
        ((fun i => firstCoordinate 2 (bipyramidPoints i)) ''
          (({i} : Finset (Fin 5)) : Set (Fin 5)))) := by
    intro i
    rw [Finset.coe_singleton, image_singleton, image_singleton, convexHull_singleton,
      convexHull_singleton, affineDim_eq_zero_iff_subsingleton.2 subsingleton_singleton,
      affineDim_eq_zero_iff_subsingleton.2 subsingleton_singleton]
  have hed : ∀ i j : Fin 5, i ≠ j → affineDim (convexHull ℝ (bipyramidPoints ''
      (({i, j} : Finset (Fin 5)) : Set (Fin 5)))) = affineDim (convexHull ℝ
        ((fun i => firstCoordinate 2 (bipyramidPoints i)) ''
          (({i, j} : Finset (Fin 5)) : Set (Fin 5)))) := by
    intro i j hij
    have h1 : firstCoordinate 2 (bipyramidPoints i) ≠ firstCoordinate 2 (bipyramidPoints j) := by
      rw [firstCoordinate_bipyramidPoints, firstCoordinate_bipyramidPoints]
      exact fun h => hij (Fin.ext (by exact_mod_cast h))
    rw [Finset.coe_pair, image_pair, image_pair, convexHull_pair, convexHull_pair,
      Polytopes.affineDim_segment h1, Polytopes.affineDim_segment fun h => h1 (congrArg _ h)]
  intro C hC
  have h := mem_cells_pathSubdivision.1 hC
  simp only [pathCells, Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hpt 0
  · exact hpt 1
  · exact hpt 2
  · exact hpt 3
  · exact hpt 4
  · exact hed 0 1 (by decide)
  · exact hed 1 2 (by decide)
  · exact hed 2 3 (by decide)
  · exact hed 3 4 (by decide)

/-- The segment between the first and the last point meets the triangle of the other points. -/
theorem bipyramidPoints_relation :
    (1 / 2 : ℝ) • bipyramidPoints 0 + (1 / 2 : ℝ) • bipyramidPoints 4 =
      (1 / 4 : ℝ) • bipyramidPoints 1 + (1 / 2 : ℝ) • bipyramidPoints 2 +
        (1 / 4 : ℝ) • bipyramidPoints 3 := by
  ext k
  fin_cases k <;> norm_num [bipyramidPoints]

/-- The first and the last point are the apexes of a bipyramid over the triangle of the others. -/
theorem isBipyramidPair_bipyramidPoints :
    Polytopes.IsBipyramidPair (convexHull ℝ
      {bipyramidPoints 1, bipyramidPoints 2, bipyramidPoints 3})
        (bipyramidPoints 0) (bipyramidPoints 4) := by
  set T : Set (Fin 3 → ℝ) := {bipyramidPoints 1, bipyramidPoints 2, bipyramidPoints 3} with hT
  -- the affine hull of the triangle lies in the plane where the second coordinate is zero
  have hplane : ∀ x ∈ affineSpan ℝ (convexHull ℝ T), x 1 = 0 := by
    rw [affineSpan_convexHull]
    have h1 : affineSpan ℝ T ≤ (LinearMap.ker (LinearMap.proj 1 :
        (Fin 3 → ℝ) →ₗ[ℝ] ℝ)).toAffineSubspace := by
      refine affineSpan_le.2 ?_
      rintro _ (rfl | rfl | rfl) <;> simp [bipyramidPoints]
    exact fun x hx => h1 hx
  refine ⟨fun h => ?_, fun h => ?_, (1 / 2 : ℝ) • bipyramidPoints 0 +
    (1 / 2 : ℝ) • bipyramidPoints 4, ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩, ?_⟩
  · have := hplane _ h
    norm_num [bipyramidPoints] at this
  · have := hplane _ h
    norm_num [bipyramidPoints] at this
  rw [bipyramidPoints_relation]
  have hpol : IsPolytope (convexHull ℝ T) := by
    rw [show T = ((T.toFinite.toFinset : Finset _) : Set (Fin 3 → ℝ)) by simp]
    exact isPolytope_convexHull_finset _
  have h1 : bipyramidPoints 1 ∈ convexHull ℝ T := subset_convexHull ℝ _ (by simp [hT])
  have h2 : bipyramidPoints 2 ∈ convexHull ℝ T := subset_convexHull ℝ _ (by simp [hT])
  have h3 : bipyramidPoints 3 ∈ convexHull ℝ T := subset_convexHull ℝ _ (by simp [hT])
  have hz : (1 / 4 : ℝ) • bipyramidPoints 1 + (1 / 2 : ℝ) • bipyramidPoints 2 +
      (1 / 4 : ℝ) • bipyramidPoints 3 ∈ convexHull ℝ T := by
    have h4 := (convex_convexHull ℝ T).sum_mem (t := Finset.univ)
      (w := ![(1 / 4 : ℝ), 1 / 2, 1 / 4])
      (z := ![bipyramidPoints 1, bipyramidPoints 2, bipyramidPoints 3])
      (fun i _ => by fin_cases i <;> norm_num) (by rw [Fin.sum_univ_three]; norm_num)
      (fun i _ => by fin_cases i <;> [exact h1; exact h2; exact h3])
    rwa [Fin.sum_univ_three] at h4
  refine (TopComb.mem_intrinsicInterior_iff hpol hz).2 fun F hF hzF => ?_
  obtain ⟨g, hg, hFg⟩ := Polytopes.exists_affineMap_of_isFace hF
  have h4 : ∀ x, g x = g.linear x + g 0 := fun x => by simpa using g.map_vadd 0 x
  have h5 := (hFg.subset hzF).2
  rw [h4] at h5
  simp only [map_add, map_smul, smul_eq_mul] at h5
  have g1 := hg _ h1
  have g2 := hg _ h2
  have g3 := hg _ h3
  have e1 := h4 (bipyramidPoints 1)
  have e2 := h4 (bipyramidPoints 2)
  have e3 := h4 (bipyramidPoints 3)
  refine hF.subset.antisymm (convexHull_min ?_ (hpol.of_isFace hF).convex)
  rintro _ (rfl | rfl | rfl)
  · exact hFg.superset ⟨h1, by linarith⟩
  · exact hFg.superset ⟨h2, by linarith⟩
  · exact hFg.superset ⟨h3, by linarith⟩

/-- **The convex hull of the five points is a bipyramid over a triangle.** -/
theorem convexHull_range_bipyramidPoints :
    convexHull ℝ (range bipyramidPoints) = Polytopes.bipyramid
      (convexHull ℝ {bipyramidPoints 1, bipyramidPoints 2, bipyramidPoints 3})
        (bipyramidPoints 0) (bipyramidPoints 4) := by
  rw [Polytopes.bipyramid, convexHull_convexHull_union_left]
  congr 1
  ext x
  simp only [mem_range, Fin.exists_fin_succ, mem_union, mem_insert_iff, mem_singleton_iff]
  simp [bipyramidPoints, eq_comm]
  tauto

/-- **The subdivision is not coherent.** -/
theorem not_isCoherent_pathSubdivision : ¬pathSubdivision.IsCoherent bipyramidPoints := by
  rintro ⟨f, hf⟩
  -- the values of `f` are strictly convex at the inner points
  have hconv : ∀ i j k : Fin 5, {j} ∈ pathCells → i ≠ j → k ≠ j →
      ((i : ℕ) : ℝ) + (k : ℕ) = 2 * (j : ℕ) →
        2 * f (bipyramidPoints j) < f (bipyramidPoints i) + f (bipyramidPoints k) := by
    intro i j k hj hij hkj hijk
    have h1 := mem_cells_pathSubdivision.2 hj
    rw [← hf, mem_regularSubdivision_iff] at h1
    simp only [firstCoordinate_bipyramidPoints] at h1
    obtain ⟨-, ℓ, hℓ, hC⟩ := h1
    have h2 := (hC j).1 (Finset.mem_singleton_self j)
    have h3 : ℓ (i : ℕ) < f (bipyramidPoints i) :=
      lt_of_le_of_ne (hℓ i) fun h => hij (Finset.mem_singleton.1 ((hC i).2 h))
    have h4 : ℓ (k : ℕ) < f (bipyramidPoints k) :=
      lt_of_le_of_ne (hℓ k) fun h => hkj (Finset.mem_singleton.1 ((hC k).2 h))
    rw [affineMap_real_apply] at h2 h3 h4
    have h5 : ℓ.linear 1 * (i : ℕ) + ℓ.linear 1 * (k : ℕ) = 2 * (ℓ.linear 1 * (j : ℕ)) := by
      rw [← mul_add, hijk]
      ring
    linarith
  have h1 := hconv 0 1 2 (by decide) (by decide) (by decide) (by norm_num)
  have h2 := hconv 1 2 3 (by decide) (by decide) (by decide) (by norm_num)
  have h3 := hconv 2 3 4 (by decide) (by decide) (by decide) (by norm_num)
  have h4 := congrArg f bipyramidPoints_relation
  simp only [map_add, map_smul, smul_eq_mul] at h4
  linarith

/-- The five points and the four segments. -/
theorem faceFamily_pathSubdivision :
    faceFamily pathSubdivision bipyramidPoints =
      (range fun i : Fin 5 => {bipyramidPoints i}) ∪
        range fun i : Fin 4 => segment ℝ (bipyramidPoints i.castSucc) (bipyramidPoints i.succ) := by
  have hpt : ∀ i : Fin 5, convexHull ℝ (bipyramidPoints '' (({i} : Finset (Fin 5)) : Set (Fin 5))) =
      {bipyramidPoints i} := fun i => by
    rw [Finset.coe_singleton, image_singleton, convexHull_singleton]
  have hed : ∀ i j : Fin 5, convexHull ℝ (bipyramidPoints ''
      (({i, j} : Finset (Fin 5)) : Set (Fin 5))) =
        segment ℝ (bipyramidPoints i) (bipyramidPoints j) := fun i j => by
    rw [Finset.coe_pair, image_pair, convexHull_pair]
  have hcell1 : ∀ i : Fin 5, ({i} : Finset (Fin 5)) ∈ pathCells := by decide
  have hcell2 : ∀ i : Fin 4, ({i.castSucc, i.succ} : Finset (Fin 5)) ∈ pathCells := by decide
  have hcases : ∀ C ∈ pathCells, (∃ i : Fin 5, C = {i}) ∨
      ∃ i : Fin 4, C = {i.castSucc, i.succ} := by decide +kernel
  ext F
  constructor
  · rintro ⟨C, hC, rfl⟩
    rcases hcases C (mem_cells_pathSubdivision.1 hC) with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact Or.inl ⟨i, (hpt i).symm⟩
    · exact Or.inr ⟨i, (hed _ _).symm⟩
  · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact ⟨_, mem_cells_pathSubdivision.2 (hcell1 i), hpt i⟩
    · exact ⟨_, mem_cells_pathSubdivision.2 (hcell2 i), hed _ _⟩

end TopComb.FiberPolytopes

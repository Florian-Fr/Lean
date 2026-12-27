module

public import TopComb.Polytopes.IntegralPointFaces
public import TopComb.Polytopes.PrismLines

/-!
# A cube without four edge lines in a pencil

* `TopComb.Polytopes.regularCube`, `TopComb.Polytopes.skewCube`: the cube with the vertices
  `(±1, ±1, ±1)`, and the polytope of the points with nonnegative coordinates and
  `3x + y ≤ 36`, `3y + z ≤ 36`, `3z + x ≤ 36`.
* `TopComb.Polytopes.nonempty_orderIso_regularCube_skewCube`: **they have isomorphic face
  lattices.**
* `TopComb.Polytopes.not_isPencil_skewCube`: **four facets of the skew cube, the first disjoint from
  the third and the second disjoint from the fourth, contain no four edges whose lines form a
  pencil.** For the regular cube the lines of four parallel edges form a pencil.

The four planes of such facets are linearly independent as vectors in `ℝ⁴`, for each of the choices
(`TopComb.Polytopes.planeDet`).

## References

* G. M. Ziegler, *Lectures on Polytopes*, Example 5.11.
-/

@[expose] public section

open Set Convex

namespace TopComb.Polytopes

/-! ### Four planes -/

/-- The determinant of the coefficients of four affine functions. -/
def planeDet (σ₀ σ₁ σ₂ σ₃ : ℤ × ℤ × ℤ × ℤ) : ℤ :=
  let m (u v : ℤ × ℤ × ℤ × ℤ) : ℤ := u.1 * v.2.1 - u.2.1 * v.1
  let m₁ (u v : ℤ × ℤ × ℤ × ℤ) : ℤ := u.1 * v.2.2.1 - u.2.2.1 * v.1
  let m₂ (u v : ℤ × ℤ × ℤ × ℤ) : ℤ := u.1 * v.2.2.2 - u.2.2.2 * v.1
  let m₃ (u v : ℤ × ℤ × ℤ × ℤ) : ℤ := u.2.1 * v.2.2.1 - u.2.2.1 * v.2.1
  let m₄ (u v : ℤ × ℤ × ℤ × ℤ) : ℤ := u.2.1 * v.2.2.2 - u.2.2.2 * v.2.1
  let m₅ (u v : ℤ × ℤ × ℤ × ℤ) : ℤ := u.2.2.1 * v.2.2.2 - u.2.2.2 * v.2.2.1
  m σ₀ σ₁ * m₅ σ₂ σ₃ - m₁ σ₀ σ₁ * m₄ σ₂ σ₃ + m₂ σ₀ σ₁ * m₃ σ₂ σ₃ + m₃ σ₀ σ₁ * m₂ σ₂ σ₃ -
    m₄ σ₀ σ₁ * m₁ σ₂ σ₃ + m₅ σ₀ σ₁ * m σ₂ σ₃

/-- The linear map on `ℝ⁴` with the coefficients of an integral affine function. -/
def coeffValue (σ : ℤ × ℤ × ℤ × ℤ) (v : Fin 4 → ℝ) : ℝ :=
  σ.1 * v 0 + σ.2.1 * v 1 + σ.2.2.1 * v 2 + σ.2.2.2 * v 3

/-- Four linear functions with nonzero determinant have the only common zero `0`. -/
theorem eq_zero_of_planeDet_ne_zero {σ : Fin 4 → ℤ × ℤ × ℤ × ℤ}
    (h : planeDet (σ 0) (σ 1) (σ 2) (σ 3) ≠ 0) {v : Fin 4 → ℝ} (hv : ∀ i, coeffValue (σ i) v = 0) :
    v = 0 := by
  let M : Matrix (Fin 4) (Fin 4) ℝ :=
    Matrix.of fun i => ![((σ i).1 : ℝ), (σ i).2.1, (σ i).2.2.1, (σ i).2.2.2]
  have hM : M.det = (planeDet (σ 0) (σ 1) (σ 2) (σ 3) : ℝ) := by
    simp only [M, planeDet, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.det_unique]
    simp [Fin.succAbove, Fin.lt_def]
    ring
  refine Matrix.eq_zero_of_mulVec_eq_zero (M := M) ?_ ?_
  · rw [hM]
    exact Int.cast_ne_zero.2 h
  · ext i
    have := hv i
    simp only [coeffValue] at this
    simpa [M, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, add_assoc] using this

/-- **Four planes with nonzero determinant contain no four lines that form a pencil.** -/
theorem not_isPencil_of_planeDet_ne_zero {σ : Fin 4 → ℤ × ℤ × ℤ × ℤ}
    (h : planeDet (σ 0) (σ 1) (σ 2) (σ 3) ≠ 0)
    {L : Fin 4 → AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))}
    (hL : ∀ i, ∀ p ∈ L i, spaceAffineMap (σ i).1 (σ i).2.1 (σ i).2.2.1 (σ i).2.2.2 p = 0)
    (h1 : (L 0).direction ≠ ⊥) : ¬ IsPencil L := by
  rintro (⟨p, hp⟩ | hpar)
  · have h2 := eq_zero_of_planeDet_ne_zero h (v := ![p 0, p 1, p 2, 1]) fun i => by
      have := hL i p (hp i)
      simpa [coeffValue] using this
    simpa using congrFun h2 3
  · obtain ⟨v, hv, hv0⟩ := (L 0).direction.ne_bot_iff.1 h1
    have h2 := eq_zero_of_planeDet_ne_zero h (v := ![v 0, v 1, v 2, 0]) fun i => by
      have hvi : v ∈ (L i).direction := (hpar 0 i).direction_eq ▸ hv
      have hne : (L i : Set (EuclideanSpace ℝ (Fin 3))).Nonempty := by
        rw [AffineSubspace.nonempty_iff_ne_bot]
        intro h'
        rw [h', AffineSubspace.direction_bot] at hvi
        exact hv0 hvi
      obtain ⟨p, hp⟩ := hne
      have h3 := hL i p hp
      have h4 := hL i _ (AffineSubspace.vadd_mem_of_mem_direction hvi hp)
      simp only [spaceAffineMap_apply, vadd_eq_add, PiLp.add_apply] at h3 h4
      simp only [coeffValue, Matrix.cons_val]
      linarith
    refine hv0 ?_
    ext i
    fin_cases i
    · simpa using congrFun h2 0
    · simpa using congrFun h2 1
    · simpa using congrFun h2 2

/-! ### The two cubes -/

/-- The vertices of the regular cube. The binary digits of the index give the signs. -/
def regularCubeCoords : Fin 8 → ℤ × ℤ × ℤ :=
  ![(-1, -1, -1), (1, -1, -1), (-1, 1, -1), (1, 1, -1), (-1, -1, 1), (1, -1, 1), (-1, 1, 1),
    (1, 1, 1)]

/-- The vertices of the skew cube. -/
def skewCubeCoords : Fin 8 → ℤ × ℤ × ℤ :=
  ![(0, 0, 0), (12, 0, 0), (0, 12, 0), (8, 12, 0), (0, 0, 12), (12, 0, 8), (0, 8, 12), (9, 9, 9)]

/-- The vertex sets of the facets of a cube: the first, second, third coordinate minimal, and the
first, second, third coordinate maximal. -/
def cubeFacetIndices : Fin 6 → Finset (Fin 8) :=
  ![{0, 2, 4, 6}, {0, 1, 4, 5}, {0, 1, 2, 3}, {1, 3, 5, 7}, {2, 3, 6, 7}, {4, 5, 6, 7}]

/-- **The regular cube** with the vertices `(±1, ±1, ±1)`. -/
noncomputable def regularCube : Set (EuclideanSpace ℝ (Fin 3)) :=
  latticeHull regularCubeCoords Finset.univ

/-- **The skew cube**: the points with nonnegative coordinates and `3x + y ≤ 36`, `3y + z ≤ 36`,
`3z + x ≤ 36`, as the convex hull of its vertices. -/
noncomputable def skewCube : Set (EuclideanSpace ℝ (Fin 3)) :=
  latticeHull skewCubeCoords Finset.univ

/-- The affine functions of the six facets of the skew cube, nonnegative on the skew cube. -/
def skewCubePlane : Fin 6 → ℤ × ℤ × ℤ × ℤ :=
  ![(1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (-3, -1, 0, 36), (0, -3, -1, 36), (-1, 0, -3, 36)]

theorem isPolytope_regularCube : IsPolytope regularCube := isPolytope_latticeHull _

theorem isPolytope_skewCube : IsPolytope skewCube := isPolytope_latticeHull _

theorem isFacetList_regularCube :
    IsFacetList regularCubeCoords Finset.univ (Finset.univ.image cubeFacetIndices) := by
  decide +kernel

theorem isFacetList_skewCube :
    IsFacetList skewCubeCoords Finset.univ (Finset.univ.image cubeFacetIndices) := by
  decide +kernel

theorem affineDim_regularCube : affineDim regularCube = 3 := isFacetList_regularCube.affineDim_eq

theorem affineDim_skewCube : affineDim skewCube = 3 := isFacetList_skewCube.affineDim_eq

/-- The facets of the skew cube. -/
theorem isFacet_skewCube_iff {F : Set (EuclideanSpace ℝ (Fin 3))} :
    IsFacet skewCube F ↔ ∃ a, F = latticeHull skewCubeCoords (cubeFacetIndices a) := by
  rw [skewCube, isFacetList_skewCube.isFacet_iff]
  simp

/-- The sum of the functions of the three facets in a vertex of the regular cube. -/
def regularCubeSupport : Fin 8 → ℤ × ℤ × ℤ × ℤ :=
  ![(1, 1, 1, 3), (-1, 1, 1, 3), (1, -1, 1, 3), (-1, -1, 1, 3), (1, 1, -1, 3), (-1, 1, -1, 3),
    (1, -1, -1, 3), (-1, -1, -1, 3)]

/-- The sum of the functions of the three facets in a vertex of the skew cube. -/
def skewCubeSupport : Fin 8 → ℤ × ℤ × ℤ × ℤ :=
  ![(1, 1, 1, 0), (-3, 0, 1, 36), (1, -3, 0, 36), (-3, -4, 0, 72), (0, 1, -3, 36),
    (-4, 0, -3, 72), (0, -3, -4, 72), (-4, -4, -4, 108)]

theorem extremePoints_regularCube :
    regularCube.extremePoints ℝ = range (latticePoint regularCubeCoords) := by
  rw [regularCube, extremePoints_latticeHull regularCubeSupport (by decide +kernel)
    (by decide +kernel), Finset.coe_univ, image_univ]

theorem extremePoints_skewCube :
    skewCube.extremePoints ℝ = range (latticePoint skewCubeCoords) := by
  rw [skewCube, extremePoints_latticeHull skewCubeSupport (by decide +kernel)
    (by decide +kernel), Finset.coe_univ, image_univ]

theorem ncard_extremePoints_skewCube : (skewCube.extremePoints ℝ).ncard = 8 := by
  rw [skewCube, ncard_extremePoints_latticeHull (by decide +kernel) skewCubeSupport
    (by decide +kernel) (by decide +kernel), Finset.card_univ, Fintype.card_fin]

/-- **The skew cube is combinatorially a cube.** -/
theorem nonempty_orderIso_regularCube_skewCube :
    Nonempty (FaceLattice regularCube ≃o FaceLattice skewCube) :=
  let ⟨e, _⟩ := exists_orderIso_latticeHull isFacetList_regularCube isFacetList_skewCube
    (by decide +kernel) (by decide +kernel) extremePoints_regularCube extremePoints_skewCube
  ⟨e⟩

/-- Four facets of the skew cube, the first disjoint from the third and the second disjoint from the
fourth, have planes with nonzero determinant. -/
theorem planeDet_skewCubePlane_ne_zero : ∀ a b c d : Fin 6, a ≠ b → b ≠ c →
    Disjoint (cubeFacetIndices a) (cubeFacetIndices c) →
    Disjoint (cubeFacetIndices b) (cubeFacetIndices d) →
    planeDet (skewCubePlane a) (skewCubePlane b) (skewCubePlane c) (skewCubePlane d) ≠ 0 := by
  decide +kernel

theorem latticeValue_skewCubePlane : ∀ a : Fin 6, ∀ i ∈ cubeFacetIndices a,
    latticeValue skewCubeCoords (skewCubePlane a) i = 0 := by
  decide +kernel

/-- **The skew cube has no pencil of parallel edges.** Let `B 0, B 1, B 2, B 3` be facets of the
skew cube such that `B 0` and `B 2` are disjoint, `B 1` and `B 3` are disjoint, and `B 1` differs
from `B 0` and `B 2`. If `G i` is a set of positive dimension in `B i`, then the affine hulls of the
sets `G i` do not form a pencil. -/
theorem not_isPencil_skewCube {B G : Fin 4 → Set (EuclideanSpace ℝ (Fin 3))}
    (hB : ∀ i, IsFacet skewCube (B i)) (h01 : B 0 ≠ B 1) (h12 : B 1 ≠ B 2)
    (h02 : Disjoint (B 0) (B 2)) (h13 : Disjoint (B 1) (B 3)) (hG : ∀ i, G i ⊆ B i)
    (hd : affineDim (G 0) ≠ 0) : ¬ IsPencil fun i => affineSpan ℝ (G i) := by
  choose a ha using fun i => isFacet_skewCube_iff.1 (hB i)
  have hdisj : ∀ {i j}, Disjoint (B i) (B j) →
      Disjoint (cubeFacetIndices (a i)) (cubeFacetIndices (a j)) := by
    intro i j h
    rw [Finset.disjoint_left]
    intro l hl hl'
    rw [ha i, ha j] at h
    exact disjoint_left.1 h (latticePoint_mem hl) (latticePoint_mem hl')
  have hdet := planeDet_skewCubePlane_ne_zero (a 0) (a 1) (a 2) (a 3)
    (fun h => h01 (by rw [ha 0, ha 1, h])) (fun h => h12 (by rw [ha 1, ha 2, h])) (hdisj h02)
    (hdisj h13)
  refine not_isPencil_of_planeDet_ne_zero (σ := fun i => skewCubePlane (a i)) hdet ?_ ?_
  · intro i p hp
    let σ := skewCubePlane (a i)
    let f := spaceAffineMap (σ.1 : ℝ) σ.2.1 σ.2.2.1 σ.2.2.2
    let A : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3)) :=
      (AffineSubspace.mk' (0 : ℝ) ⊥).comap f
    have hA : ∀ x, x ∈ A ↔ f x = 0 := fun x => by simp [A, AffineSubspace.mem_mk']
    have h1 : G i ⊆ A := by
      refine (hG i).trans ((ha i).subset.trans (convexHull_min ?_ A.convex))
      rintro _ ⟨l, hl, rfl⟩
      refine (hA _).2 ((spaceAffineMap_latticePoint skewCubeCoords σ l).trans ?_)
      rw [latticeValue_skewCubePlane (a i) l hl, Int.cast_zero]
    exact (hA p).1 (affineSpan_le.2 h1 hp)
  · intro h
    refine hd ?_
    rw [affineDim_eq_finrank_direction_affineSpan, h, finrank_bot]

end TopComb.Polytopes

module

public import FewVertices.SevenVertexDefs

@[expose] public section

/-! # A straight realization of the seven-vertex ball

The two triangles of a twisted prism have heights `1` and `−1`, with the
seventh vertex at the origin. Integer affine functionals separate every two
tetrahedra away from their common face. A second set of functionals reads off
the barycentric coordinates within each tetrahedron.
-/

noncomputable section
namespace FewVertices
open Finset TopComb

namespace SevenVertexEmbedding

/-- The coordinates in the paper's order, starting with its central vertex. -/
def coordinates : Fin 7 → Fin 3 → ℤ :=
  ![![0, 0, 0], ![3, 0, 1], ![1, -1, -1], ![0, 3, 1], ![1, 2, -1], ![-3, -3, 1], ![-2, -1, -1]]

private def tetrahedra : Fin 11 → Finset (Fin 7) :=
  ![{1,2,3,4}, {3,4,5,6}, {5,6,1,2}, {0,1,2,3}, {0,2,3,4}, {0,3,4,5}, {0,4,5,6}, {0,5,6,1},
    {0,6,1,2}, {0,1,3,5}, {0,2,4,6}]

private theorem tetrahedra_image : univ.image tetrahedra = remark11Facets := by decide +kernel

private abbrev Plane := Fin 4 → ℤ

private def height (w : Plane) (v : Fin 7) : ℤ :=
  w 0 + w 1 * coordinates v 0 + w 2 * coordinates v 1 + w 3 * coordinates v 2

/-- The entry in row i and column j−i−1 separates tetrahedra i and j for i<j.
Each affine functional is given in constant, x, y, z order. -/
private def pairPlanes : Array (Array Plane) :=
  #[#[![0, 5, -1, 3], ![0, 1, 4, -3], ![-3, 2, 2, -3], ![-1, 2, 0, 1], ![-3, 11, -1, 6],
      ![-3, 14, -1, 9], ![-9, 10, 13, -21], ![-9, 7, 10, -12], ![-1, 1, 1, -2], ![-1, 3, 0, 2]],
    #[![0, -4, 5, 3], ![-9, -23, 10, -21], ![-9, -17, 7, -12], ![-3, -4, 2, -3], ![-1, -2, 2, 1],
      ![-3, -10, 11, 6], ![-3, -13, 14, 9], ![-1, -2, 1, -2], ![-1, -3, 3, 2]],
    #[![-3, -1, -10, 6], ![-3, -1, -13, 9], ![-9, 13, -23, -21], ![-9, 10, -17, -12],
      ![-3, 2, -4, -3], ![-1, 0, -2, 1], ![-1, 1, -2, -2], ![-1, 0, -3, 2]],
    #[![0, 2, -1, 3], ![0, 7, -2, 6], ![0, 10, -2, 9], ![0, 2, 5, -6], ![0, 1, 4, -3],
      ![0, 1, 1, -3], ![0, 5, -1, 6]],
    #[![0, 5, -1, 3], ![0, 8, -1, 6], ![0, 2, 8, -9], ![0, 1, 7, -6], ![0, 0, 1, -3],
      ![0, 1, 0, 1]],
    #[![0, -1, 2, 3], ![0, -5, 7, 6], ![0, -8, 10, 9], ![0, -2, 1, -3], ![0, -4, 5, 6]],
    #[![0, -4, 5, 3], ![0, -7, 8, 6], ![0, -1, 0, -3], ![0, -1, 1, 1]],
    #[![0, -1, -1, 3], ![0, 1, -2, -3], ![0, -1, -4, 6]],
    #[![0, 1, 0, -3], ![0, 0, -1, 1]],
    #[![0, 0, 0, 1]],
    #[]]

private def separator (i j : Fin 11) : Plane :=
  if i < j then (pairPlanes[i.val]?.getD #[])[j.val - i.val - 1]?.getD 0
  else if j < i then -(pairPlanes[j.val]?.getD #[])[i.val - j.val - 1]?.getD 0
  else 0

/-- On tetrahedron i the functional in column v vanishes at all other
vertices and is positive at v. Unused columns have the zero functional. -/
private def vertexPlanes : Fin 11 → Fin 7 → Plane :=
  ![![0, ![-1, 2, 0, 1], ![3, -1, -1, 0], ![2, -1, 0, 1], ![-3, 2, 2, -3], 0, 0],
    ![0, 0, 0, ![-1, -2, 2, 1], ![3, 2, -1, 0], ![2, 1, -1, 1], ![-3, -4, 2, -3]],
    ![0, ![2, 0, 1, 1], ![-3, 2, -4, -3], 0, 0, ![-1, 0, -2, 1], ![3, -1, 2, 0]],
    ![![3, -2, -2, 3], ![0, 2, -1, 3], ![0, 1, 1, -3], ![0, 1, 4, -3], 0, 0, 0],
    ![![1, -2, 0, -1], 0, ![0, 5, -1, 3], ![0, 1, 0, 1], ![0, -2, 1, -3], 0, 0],
    ![![3, 4, -2, 3], 0, 0, ![0, -1, 2, 3], ![0, -2, 1, -3], ![0, -5, 1, -3], 0],
    ![![1, 2, -2, -1], 0, 0, 0, ![0, -4, 5, 3], ![0, -1, 1, 1], ![0, 1, -2, -3]],
    ![![3, -2, 4, 3], ![0, 4, -5, -3], 0, 0, 0, ![0, -1, -1, 3], ![0, 1, -2, -3]],
    ![![1, 0, 2, -1], ![0, 0, -1, 1], ![0, 1, 1, -3], 0, 0, 0, ![0, -1, -4, 3]],
    ![![1, 0, 0, -1], ![0, 2, -1, 3], 0, ![0, -1, 2, 3], 0, ![0, -1, -1, 3], 0],
    ![![1, 0, 0, 1], 0, ![0, 1, -1, -1], 0, ![0, 0, 1, -1], 0, ![0, -1, 0, -1]]]

set_option maxRecDepth 8192 in
private theorem separator_signs : ∀ (i j : Fin 11) (v : Fin 7),
    (v ∈ tetrahedra i → 0 ≤ height (separator i j) v) ∧
    (v ∈ tetrahedra j → height (separator i j) v ≤ 0) ∧
    (v ∈ tetrahedra j → v ∉ tetrahedra i → height (separator i j) v < 0) := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem vertexSigns : ∀ (i : Fin 11) (v : Fin 7), v ∈ tetrahedra i →
    0 < height (vertexPlanes i v) v ∧
      ∀ u ∈ tetrahedra i, u ≠ v → height (vertexPlanes i v) u = 0 := by
  decide +kernel

/-- Positions in ordinary Euclidean three-space. -/
def position (v : Fin 7) : Point 3 :=
  WithLp.toLp 2 (fun j => (coordinates v j : ℝ))

private theorem common_weights {x y : Fin 7 → ℝ} (hx : ∑ v, x v = 1) (hy : ∑ v, y v = 1)
    (equal : ∑ v, x v • position v = ∑ v, y v • position v) (w : Plane) :
    ∑ v, x v * (height w v : ℝ) = ∑ v, y v * (height w v : ℝ) := by
  have coordinate (j : Fin 3) :
      ∑ v, x v * (coordinates v j : ℝ) = ∑ v, y v * (coordinates v j : ℝ) := by
    have h := congrArg (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 3 => ℝ) j) equal
    simpa only [map_sum, map_smul, smul_eq_mul, PiLp.proj_apply, position, WithLp.ofLp_toLp] using h
  have evaluate (z : Fin 7 → ℝ) :
      ∑ v, z v * (height w v : ℝ) =
        (w 0 : ℝ) * ∑ v, z v +
        (w 1 : ℝ) * (∑ v, z v * (coordinates v 0 : ℝ)) +
        (w 2 : ℝ) * (∑ v, z v * (coordinates v 1 : ℝ)) +
        (w 3 : ℝ) * (∑ v, z v * (coordinates v 2 : ℝ)) := by
    simp only [mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro v _
    simp only [height, Int.cast_mul, Int.cast_add]
    ring
  rw [evaluate, evaluate, hx, hy, coordinate, coordinate, coordinate]

private theorem supporting_tetrahedron {x : Fin 7 → ℝ} (hx : x ∈ sevenVertexComplex.space) :
    ∃ i, supp x ⊆ tetrahedra i := by
  obtain ⟨_, A, hA, hs⟩ := hx.2.2
  rw [← tetrahedra_image] at hA
  obtain ⟨i, _, rfl⟩ := mem_image.mp hA
  exact ⟨i, hs⟩

/-- A common image of two supporting tetrahedra lies in their common face. -/
private theorem common_support {x y : Fin 7 → ℝ} (hx : x ∈ sevenVertexComplex.space)
    (hy : y ∈ sevenVertexComplex.space)
    (equal : ∑ v, x v • position v = ∑ v, y v • position v)
    {i j : Fin 11} (sx : supp x ⊆ tetrahedra i) (sy : supp y ⊆ tetrahedra j) :
    supp y ⊆ tetrahedra i := by
  let w := separator i j
  have nonneg (v : Fin 7) : 0 ≤ x v * (height w v : ℝ) := by
    by_cases zero : x v = 0
    · simp [zero]
    · exact mul_nonneg (hx.1 v)
        (Int.cast_nonneg ((separator_signs i j v).1 (sx (mem_supp.mpr zero))))
  have nonpos (v : Fin 7) : y v * (height w v : ℝ) ≤ 0 := by
    by_cases zero : y v = 0
    · simp [zero]
    · apply mul_nonpos_of_nonneg_of_nonpos (hy.1 v)
      exact_mod_cast (separator_signs i j v).2.1 (sy (mem_supp.mpr zero))
  have eq := common_weights hx.2.1 hy.2.1 equal w
  have total : ∑ v, y v * (height w v : ℝ) = 0 :=
    le_antisymm (sum_nonpos fun v _ => nonpos v) (eq ▸ sum_nonneg fun v _ => nonneg v)
  have zero := (sum_eq_zero_iff_of_nonpos (fun v _ => nonpos v)).mp total
  intro v hv
  by_contra h
  have negative : (height w v : ℝ) < 0 := by exact_mod_cast (separator_signs i j v).2.2 (sy hv) h
  exact (mul_neg_of_pos_of_neg (lt_of_le_of_ne (hy.1 v) (mem_supp.mp hv).symm) negative).ne
    (zero v (mem_univ v))

private theorem vertex_weight {i : Fin 11} {v : Fin 7} (hv : v ∈ tetrahedra i)
    (z : Fin 7 → ℝ) (hz : supp z ⊆ tetrahedra i) :
    ∑ u, z u * (height (vertexPlanes i v) u : ℝ) = z v * (height (vertexPlanes i v) v : ℝ) := by
  apply sum_eq_single v _ (fun h => (h (mem_univ v)).elim)
  intro u _ hne
  by_cases hu : u ∈ tetrahedra i
  · rw [(vertexSigns i v hv).2 u hu hne, Int.cast_zero, mul_zero]
  · rw [notMem_supp.mp (fun hs => hu (hz hs)), zero_mul]

/-- The given coordinates embed the eleven tetrahedra affinely in Euclidean three-space. -/
theorem injective_on :
    Set.InjOn (fun x : Fin 7 → ℝ => ∑ v, x v • position v) sevenVertexComplex.space := by
  intro x hx y hy equal
  obtain ⟨i, si⟩ := supporting_tetrahedron hx
  obtain ⟨j, sj⟩ := supporting_tetrahedron hy
  have sy := common_support hx hy equal si sj
  funext v
  by_cases hv : v ∈ tetrahedra i
  · have h := common_weights hx.2.1 hy.2.1 equal (vertexPlanes i v)
    rw [vertex_weight hv x si, vertex_weight hv y sy] at h
    apply mul_right_cancel₀ _ h
    exact_mod_cast (vertexSigns i v hv).1.ne'
  · exact (notMem_supp.mp (fun h => hv (si h))).trans (notMem_supp.mp (fun h => hv (sy h))).symm

end SevenVertexEmbedding

/-- **Remark 11, Euclidean embedding.** The ball on seven vertices has an explicit
straight realization in three dimensions. -/
theorem remark11_embedsLinearly : EmbedsLinearly sevenVertexComplex 3 :=
  ⟨SevenVertexEmbedding.position, SevenVertexEmbedding.injective_on⟩

end FewVertices

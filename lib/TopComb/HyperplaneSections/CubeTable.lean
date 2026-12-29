module

public import TopComb.HyperplaneSections.CubeGaps

/-!
# The sections of the cubes of dimension at most seven

The numbers of vertices of the hyperplane sections of the cube `[0, 1]^d` for `2 ≤ d ≤ 7` are all
numbers up to the maximum, except for the gaps in the following table.

| `d` | maximum | gaps |
|---|---|---|
| 2 | 2 | |
| 3 | 6 | |
| 4 | 12 | 3, 5 |
| 5 | 30 | 3, 6, 7, 9 |
| 6 | 60 | 3, 5, 7, 9, 11, 12, 59 |
| 7 | 140 | 3, 5, 6, 9, 10, 11, 13, 14, 15, 18 |

The gaps are consequences of the theorems on the first gaps, on the maximum and on the gap below
the maximum. For each of the other numbers there is a list of nonnegative integral coefficients and
an integral level; the cut numbers are computed by the recursion of
`TopComb.HyperplaneSections.cubeCut` in natural numbers.

* `TopComb.HyperplaneSections.sectionVertexNumbers_cube_two`, `…_three`, `…_four`, `…_five`,
  `…_six`, `…_seven`: **the numbers of vertices of the sections**.
* `TopComb.HyperplaneSections.exists_cubeCut_dimension_four`,
  `TopComb.HyperplaneSections.exists_cubeCut_dimension_five`: in dimension 4 and 5 there are
  sections with fewer than `4 d - 9` vertices and at least four vertices of the cube on each side.

## References

* J. A. De Loera, G. Lopez-Campos, A. J. Torres, *On the number of vertices in hyperplane
  cross-sections of convex polytopes*, arXiv:2412.12419v3, Corollary 1.5.1.
-/

@[expose] public section

open Set

namespace TopComb.HyperplaneSections

/-- The cut number for a list of coefficients and a level in the natural numbers. -/
def natCubeCut (L : List ℕ) (t : ℕ) : ℕ :=
  sumCount L (fun s => decide (s = t)) + edgeCount L (fun s => decide (s < t)) fun s =>
    decide (t < s)

theorem cubeCut_natCast (L : List ℕ) (t : ℕ) :
    cubeCut (L.map (Nat.cast : ℕ → ℝ)) t = natCubeCut L t := by
  rw [cubeCut_eq (by simp)]
  have h : (Nat.cast : ℕ → ℝ) = Nat.castAddMonoidHom ℝ := rfl
  rw [h, sumCount_map, edgeCount_map]
  simp [natCubeCut]

/-- A list of coefficients and levels gives numbers of vertices of sections. -/
private theorem subset_of_table {d : ℕ} (W : List (List ℕ × ℕ)) (V : List ℕ)
    (h1 : W.map (fun w => natCubeCut w.1 w.2) = V)
    (h2 : ∀ w ∈ W, w.1.length = d ∧ w.1.any (· != 0) = true) (h3 : ∀ m ∈ V, 0 < m) {m : ℕ}
    (hm : m ∈ V) : m ∈ sectionVertexNumbers (Icc (0 : Fin d → ℝ) 1) := by
  have hm0 := h3 m hm
  rw [← h1] at hm
  obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hm
  obtain ⟨h4, h5⟩ := h2 w hw
  obtain ⟨a, ha, ha0⟩ := List.any_eq_true.1 h5
  refine mem_sectionVertexNumbers_cube_of_eq (L := w.1.map Nat.cast) (t := w.2)
    (by rw [List.length_map, h4]) ⟨a, List.mem_map_of_mem ha, ?_⟩ hm0 (cubeCut_natCast _ _)
  exact_mod_cast (by simpa using ha0 : a ≠ 0)

private theorem le_max {d m : ℕ} (hd : 0 < d)
    (h : m ∈ sectionVertexNumbers (Icc (0 : Fin d → ℝ) 1)) :
    0 < m ∧ m ≤ (d + 1) / 2 * d.choose (d / 2) :=
  ⟨(mem_sectionVertexNumbers_cube_iff.1 h).1, (isGreatest_sectionVertexNumbers_cube hd).2 h⟩

private theorem not_small {d m : ℕ} (hd : 4 ≤ d) (hm : m ≤ 4 * d - 10)
    (h : m ∈ sectionVertexNumbers (Icc (0 : Fin d → ℝ) 1)) :
    m ∈ (List.range d).map (2 ^ ·) ++ [d, 2 * d - 2, 3 * d - 5, 3 * d - 4] := by
  rcases (mem_sectionVertexNumbers_cube_iff_of_le hd hm).1 h with ⟨i, hi, rfl⟩ | h
  · exact List.mem_append_left _ (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩)
  · exact List.mem_append_right _ (by simpa using h)

/-- Coefficients and levels for the sections of the cube of dimension 2. -/
private def table2 : List (List ℕ × ℕ) :=
  [([1, 1], 0), ([0, 1], 0)]

/-- **The numbers of vertices of the sections of the cube of dimension 2** (arXiv:2412.12419,
Corollary 1.5.1). -/
theorem sectionVertexNumbers_cube_two :
    sectionVertexNumbers (Icc (0 : Fin 2 → ℝ) 1) = Icc 1 2 := by
  ext m
  constructor
  · intro h
    have h1 := le_max (by norm_num) h
    rw [show (2 + 1) / 2 * Nat.choose 2 (2 / 2) = 2 by decide] at h1
    exact h1
  · intro h
    refine subset_of_table table2
      ((List.range' 1 2))
      (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    simp only [List.mem_range'_1, Set.mem_Icc] at h ⊢
    omega

/-- Coefficients and levels for the sections of the cube of dimension 3. -/
private def table3 : List (List ℕ × ℕ) :=
  [([1, 1, 1], 0), ([0, 1, 1], 0), ([1, 1, 1], 1), ([0, 0, 1], 0), ([2, 2, 3], 3),
    ([2, 2, 2], 3)]

/-- **The numbers of vertices of the sections of the cube of dimension 3** (arXiv:2412.12419,
Corollary 1.5.1). -/
theorem sectionVertexNumbers_cube_three :
    sectionVertexNumbers (Icc (0 : Fin 3 → ℝ) 1) = Icc 1 6 := by
  ext m
  constructor
  · intro h
    have h1 := le_max (by norm_num) h
    rw [show (3 + 1) / 2 * Nat.choose 3 (3 / 2) = 6 by decide] at h1
    exact h1
  · intro h
    refine subset_of_table table3
      ((List.range' 1 6))
      (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    simp only [List.mem_range'_1, Set.mem_Icc] at h ⊢
    omega

/-- Coefficients and levels for the sections of the cube of dimension 4. -/
private def table4 : List (List ℕ × ℕ) :=
  [([1, 1, 1, 1], 0), ([0, 1, 1, 1], 0), ([0, 0, 1, 1], 0), ([0, 1, 1, 1], 1), ([1, 1, 1, 2], 2),
    ([0, 0, 0, 1], 0), ([1, 2, 2, 2], 3), ([0, 2, 2, 3], 3), ([2, 2, 3, 3], 4),
    ([0, 2, 2, 2], 3)]

/-- **The numbers of vertices of the sections of the cube of dimension 4** (arXiv:2412.12419,
Corollary 1.5.1). -/
theorem sectionVertexNumbers_cube_four :
    sectionVertexNumbers (Icc (0 : Fin 4 → ℝ) 1) = Icc 1 12 \ {3, 5} := by
  ext m
  constructor
  · intro h
    have h1 := le_max (by norm_num) h
    rw [show (4 + 1) / 2 * Nat.choose 4 (4 / 2) = 12 by decide] at h1
    refine ⟨h1, fun hm => ?_⟩
    simp only [mem_insert_iff, mem_singleton_iff] at hm
    rcases hm with rfl | rfl <;>
      exact absurd (not_small (by norm_num) (by norm_num) h) (by decide)
  · intro h
    refine subset_of_table table4
      ((List.range' 1 12).filter fun m => m ∉ ([3, 5] : List ℕ))
      (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    simp only [List.mem_filter, List.mem_range'_1, mem_sdiff, Set.mem_Icc,
      mem_insert_iff, mem_singleton_iff, List.mem_cons, List.not_mem_nil, or_false,
      decide_eq_true_eq] at h ⊢
    omega

/-- Coefficients and levels for the sections of the cube of dimension 5. -/
private def table5 : List (List ℕ × ℕ) :=
  [([1, 1, 1, 1, 1], 0), ([0, 1, 1, 1, 1], 0), ([0, 0, 1, 1, 1], 0), ([1, 1, 1, 1, 1], 1),
    ([0, 0, 0, 1, 1], 0), ([1, 1, 1, 1, 1], 2), ([1, 1, 1, 1, 2], 2), ([0, 0, 1, 1, 1], 1),
    ([1, 1, 2, 3, 3], 3), ([0, 1, 1, 1, 2], 2), ([1, 1, 1, 2, 2], 3), ([0, 0, 0, 0, 1], 0),
    ([1, 1, 2, 3, 3], 4), ([0, 1, 2, 2, 2], 3), ([1, 2, 2, 2, 3], 4), ([0, 0, 2, 2, 3], 3),
    ([1, 1, 3, 3, 3], 5), ([0, 2, 2, 3, 3], 4), ([2, 2, 2, 2, 5], 5), ([0, 0, 2, 2, 2], 3),
    ([2, 3, 3, 3, 5], 7), ([2, 2, 2, 2, 4], 5), ([2, 2, 4, 4, 4], 7), ([2, 2, 2, 4, 4], 7),
    ([4, 4, 4, 6, 6], 11), ([2, 2, 2, 2, 2], 5)]

/-- **The numbers of vertices of the sections of the cube of dimension 5** (arXiv:2412.12419,
Corollary 1.5.1). -/
theorem sectionVertexNumbers_cube_five :
    sectionVertexNumbers (Icc (0 : Fin 5 → ℝ) 1) = Icc 1 30 \ {3, 6, 7, 9} := by
  ext m
  constructor
  · intro h
    have h1 := le_max (by norm_num) h
    rw [show (5 + 1) / 2 * Nat.choose 5 (5 / 2) = 30 by decide] at h1
    refine ⟨h1, fun hm => ?_⟩
    simp only [mem_insert_iff, mem_singleton_iff] at hm
    rcases hm with rfl | rfl | rfl | rfl <;>
      exact absurd (not_small (by norm_num) (by norm_num) h) (by decide)
  · intro h
    refine subset_of_table table5
      ((List.range' 1 30).filter fun m => m ∉ ([3, 6, 7, 9] : List ℕ))
      (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    simp only [List.mem_filter, List.mem_range'_1, mem_sdiff, Set.mem_Icc,
      mem_insert_iff, mem_singleton_iff, List.mem_cons, List.not_mem_nil, or_false,
      decide_eq_true_eq] at h ⊢
    omega

/-- Coefficients and levels for the sections of the cube of dimension 6. -/
private def table6 : List (List ℕ × ℕ) :=
  [([1, 1, 1, 1, 1, 1], 0), ([0, 1, 1, 1, 1, 1], 0), ([0, 0, 1, 1, 1, 1], 0),
    ([1, 1, 1, 1, 1, 1], 1), ([0, 0, 0, 1, 1, 1], 0), ([0, 1, 1, 1, 1, 1], 1),
    ([1, 1, 2, 2, 2, 2], 2), ([2, 2, 3, 3, 3, 3], 3), ([1, 1, 1, 1, 1, 1], 2),
    ([0, 0, 0, 0, 1, 1], 0), ([2, 2, 3, 4, 4, 4], 4), ([1, 1, 2, 3, 3, 3], 3),
    ([1, 2, 2, 2, 3, 3], 3), ([0, 1, 1, 1, 1, 1], 2), ([1, 2, 2, 4, 4, 4], 4),
    ([0, 1, 1, 1, 1, 2], 2), ([1, 1, 1, 2, 3, 3], 3), ([0, 0, 0, 1, 1, 1], 1),
    ([1, 1, 1, 1, 1, 2], 3), ([1, 1, 1, 1, 2, 2], 3), ([1, 1, 1, 3, 3, 3], 4),
    ([0, 0, 1, 1, 1, 2], 2), ([1, 1, 1, 2, 3, 4], 4), ([0, 1, 1, 1, 2, 2], 3),
    ([1, 1, 1, 1, 2, 3], 4), ([0, 0, 0, 0, 0, 1], 0), ([1, 1, 1, 2, 2, 2], 4),
    ([0, 1, 1, 2, 3, 3], 4), ([1, 1, 1, 2, 2, 4], 5), ([0, 0, 1, 2, 2, 2], 3),
    ([1, 1, 2, 2, 2, 3], 5), ([0, 1, 2, 2, 2, 3], 4), ([1, 1, 2, 3, 3, 3], 5),
    ([0, 0, 0, 2, 2, 3], 3), ([1, 1, 1, 3, 3, 4], 6), ([0, 1, 1, 3, 3, 3], 5),
    ([1, 2, 2, 2, 3, 3], 6), ([0, 0, 2, 2, 3, 3], 4), ([2, 2, 2, 2, 2, 3], 5),
    ([0, 2, 2, 2, 2, 5], 5), ([1, 2, 3, 3, 4, 4], 8), ([0, 0, 0, 2, 2, 2], 3),
    ([2, 2, 2, 2, 3, 3], 6), ([2, 2, 2, 2, 2, 4], 5), ([2, 3, 3, 3, 4, 4], 8),
    ([0, 2, 2, 2, 2, 4], 5), ([2, 2, 4, 4, 5, 5], 10), ([0, 2, 2, 4, 4, 4], 7),
    ([2, 2, 2, 2, 5, 5], 8), ([0, 2, 2, 2, 4, 4], 7), ([3, 3, 3, 3, 4, 4], 8),
    ([2, 2, 2, 2, 4, 4], 7), ([0, 2, 2, 2, 2, 2], 5)]

/-- **The numbers of vertices of the sections of the cube of dimension 6** (arXiv:2412.12419,
Corollary 1.5.1). -/
theorem sectionVertexNumbers_cube_six :
    sectionVertexNumbers (Icc (0 : Fin 6 → ℝ) 1) = Icc 1 60 \ {3, 5, 7, 9, 11, 12, 59} := by
  ext m
  constructor
  · intro h
    have h1 := le_max (by norm_num) h
    rw [show (6 + 1) / 2 * Nat.choose 6 (6 / 2) = 60 by decide] at h1
    refine ⟨h1, fun hm => ?_⟩
    simp only [mem_insert_iff, mem_singleton_iff] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    case inr.inr.inr.inr.inr.inr =>
      exact (mem_sectionGaps_cube_of_even (d := 6) (by norm_num) (by decide)).2.2 h
    all_goals exact absurd (not_small (by norm_num) (by norm_num) h) (by decide)
  · intro h
    refine subset_of_table table6
      ((List.range' 1 60).filter fun m => m ∉ ([3, 5, 7, 9, 11, 12, 59] : List ℕ))
      (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    simp only [List.mem_filter, List.mem_range'_1, mem_sdiff, Set.mem_Icc,
      mem_insert_iff, mem_singleton_iff, List.mem_cons, List.not_mem_nil, or_false,
      decide_eq_true_eq] at h ⊢
    omega

/-- Coefficients and levels for the sections of the cube of dimension 7. -/
private def table7 : List (List ℕ × ℕ) :=
  [([1, 1, 1, 1, 1, 1, 1], 0), ([0, 1, 1, 1, 1, 1, 1], 0), ([0, 0, 1, 1, 1, 1, 1], 0),
    ([1, 1, 1, 1, 1, 1, 1], 1), ([0, 0, 0, 1, 1, 1, 1], 0), ([0, 1, 1, 1, 1, 1, 1], 1),
    ([0, 0, 0, 0, 1, 1, 1], 0), ([2, 2, 3, 3, 3, 3, 3], 3), ([1, 1, 1, 2, 2, 2, 2], 2),
    ([0, 0, 1, 1, 1, 1, 1], 1), ([1, 1, 1, 1, 1, 1, 1], 2), ([1, 1, 1, 1, 1, 1, 2], 2),
    ([1, 1, 2, 3, 3, 3, 3], 3), ([1, 2, 2, 2, 3, 3, 3], 3), ([2, 3, 3, 4, 5, 5, 5], 5),
    ([0, 1, 1, 2, 2, 2, 2], 2), ([2, 2, 2, 2, 2, 2, 3], 4), ([1, 2, 2, 2, 2, 3, 3], 3),
    ([1, 1, 2, 2, 2, 3, 3], 3), ([0, 1, 1, 1, 1, 1, 1], 2), ([1, 1, 1, 2, 3, 3, 3], 3),
    ([0, 0, 0, 0, 0, 1, 1], 0), ([1, 1, 1, 2, 2, 3, 3], 3), ([1, 1, 1, 3, 4, 4, 4], 4),
    ([1, 1, 1, 1, 1, 1, 1], 3), ([0, 1, 1, 2, 3, 3, 3], 3), ([1, 1, 1, 2, 2, 2, 2], 3),
    ([1, 1, 1, 1, 2, 3, 3], 3), ([1, 1, 1, 1, 2, 2, 3], 3), ([0, 0, 1, 1, 1, 1, 1], 2),
    ([1, 1, 1, 1, 1, 1, 2], 3), ([1, 1, 1, 1, 1, 2, 2], 3), ([1, 1, 2, 2, 3, 3, 4], 4),
    ([0, 0, 1, 1, 1, 1, 2], 2), ([1, 2, 2, 2, 2, 2, 2], 4), ([0, 1, 1, 1, 2, 3, 3], 3),
    ([1, 1, 2, 2, 2, 3, 4], 4), ([0, 0, 0, 0, 1, 1, 1], 1), ([1, 1, 1, 1, 3, 3, 3], 4),
    ([0, 1, 1, 1, 1, 1, 2], 3), ([1, 1, 1, 2, 2, 3, 3], 4), ([0, 1, 1, 1, 1, 2, 2], 3),
    ([1, 1, 1, 1, 2, 3, 3], 4), ([0, 1, 1, 1, 3, 3, 3], 4), ([1, 1, 2, 2, 2, 2, 2], 4),
    ([0, 0, 0, 1, 1, 1, 2], 2), ([1, 1, 1, 1, 1, 2, 3], 4), ([1, 1, 1, 1, 2, 2, 2], 4),
    ([1, 1, 1, 1, 3, 3, 4], 5), ([0, 0, 1, 1, 1, 2, 2], 3), ([1, 1, 1, 1, 2, 4, 4], 5),
    ([0, 1, 1, 1, 1, 2, 3], 4), ([1, 1, 1, 1, 1, 3, 3], 5), ([0, 0, 0, 0, 0, 0, 1], 0),
    ([1, 1, 1, 1, 2, 2, 5], 5), ([0, 1, 1, 1, 2, 2, 2], 4), ([1, 1, 1, 1, 2, 3, 3], 5),
    ([0, 1, 1, 2, 2, 2, 2], 4), ([1, 1, 1, 2, 2, 3, 3], 5), ([1, 1, 1, 2, 2, 2, 2], 5),
    ([1, 1, 1, 1, 2, 4, 4], 6), ([0, 0, 0, 1, 2, 2, 2], 3), ([1, 1, 1, 1, 2, 3, 4], 6),
    ([0, 1, 1, 2, 2, 2, 3], 5), ([1, 2, 2, 2, 2, 2, 2], 5), ([0, 0, 1, 2, 2, 2, 3], 4),
    ([1, 1, 2, 2, 2, 3, 3], 6), ([0, 1, 1, 2, 3, 3, 3], 5), ([1, 1, 1, 2, 2, 4, 4], 7),
    ([0, 0, 0, 0, 2, 2, 3], 3), ([2, 2, 2, 2, 2, 2, 3], 5), ([0, 1, 1, 1, 3, 3, 4], 6),
    ([1, 2, 2, 2, 2, 3, 3], 6), ([0, 0, 1, 1, 3, 3, 3], 5), ([1, 2, 2, 2, 2, 2, 3], 6),
    ([0, 1, 2, 2, 2, 3, 3], 6), ([2, 2, 2, 2, 2, 2, 4], 5), ([0, 0, 0, 2, 2, 3, 3], 4),
    ([1, 2, 2, 2, 2, 4, 5], 8), ([0, 2, 2, 2, 2, 2, 3], 5), ([1, 2, 2, 2, 3, 3, 3], 7),
    ([0, 0, 2, 2, 2, 2, 5], 5), ([1, 1, 2, 3, 4, 4, 4], 9), ([1, 2, 2, 3, 3, 3, 3], 7),
    ([2, 2, 2, 2, 2, 2, 3], 7), ([0, 0, 0, 0, 2, 2, 2], 3), ([2, 2, 2, 2, 2, 4, 6], 7),
    ([0, 2, 2, 2, 2, 3, 3], 6), ([2, 2, 2, 3, 3, 4, 5], 10), ([0, 2, 2, 2, 2, 2, 4], 5),
    ([2, 2, 2, 2, 2, 2, 5], 7), ([2, 2, 2, 2, 2, 2, 7], 7), ([2, 2, 3, 3, 4, 4, 4], 10),
    ([0, 0, 2, 2, 2, 2, 4], 5), ([2, 2, 2, 2, 2, 2, 2], 5), ([2, 2, 2, 2, 2, 3, 5], 8),
    ([2, 2, 2, 3, 3, 3, 5], 9), ([0, 0, 2, 2, 4, 4, 4], 7), ([1, 3, 3, 3, 3, 4, 4], 9),
    ([2, 2, 2, 2, 2, 3, 3], 8), ([2, 2, 3, 3, 3, 3, 5], 9), ([0, 0, 2, 2, 2, 4, 4], 7),
    ([2, 2, 2, 2, 2, 5, 7], 10), ([0, 3, 3, 3, 3, 4, 4], 8), ([2, 3, 3, 3, 3, 3, 5], 10),
    ([0, 2, 2, 2, 2, 4, 4], 7), ([2, 2, 2, 2, 2, 4, 6], 9), ([2, 2, 2, 4, 4, 4, 4], 9),
    ([2, 2, 2, 2, 4, 6, 6], 11), ([0, 0, 2, 2, 2, 2, 2], 5), ([3, 3, 3, 3, 3, 4, 7], 11),
    ([2, 2, 2, 2, 2, 5, 5], 10), ([2, 2, 2, 4, 6, 6, 6], 13), ([2, 2, 2, 2, 2, 6, 6], 11),
    ([2, 2, 2, 2, 2, 2, 4], 7), ([2, 2, 2, 2, 4, 4, 4], 9), ([4, 4, 4, 4, 6, 6, 6], 15),
    ([3, 3, 3, 4, 4, 4, 4], 12), ([2, 4, 4, 4, 6, 6, 6], 15), ([2, 2, 2, 2, 2, 4, 4], 9),
    ([4, 4, 4, 5, 5, 5, 6], 16), ([2, 2, 2, 4, 4, 4, 4], 11), ([4, 5, 5, 5, 5, 7, 7], 18),
    ([3, 3, 3, 3, 4, 4, 4], 12), ([4, 4, 4, 4, 4, 6, 6], 15), ([4, 4, 4, 6, 6, 6, 6], 17),
    ([4, 4, 4, 4, 5, 5, 5], 15), ([4, 4, 4, 4, 6, 6, 6], 17), ([6, 6, 6, 6, 8, 8, 8], 23),
    ([2, 2, 2, 2, 2, 2, 2], 7)]

/-- **The numbers of vertices of the sections of the cube of dimension 7** (arXiv:2412.12419,
Corollary 1.5.1). -/
theorem sectionVertexNumbers_cube_seven :
    sectionVertexNumbers (Icc (0 : Fin 7 → ℝ) 1) =
      Icc 1 140 \ {3, 5, 6, 9, 10, 11, 13, 14, 15, 18} := by
  ext m
  constructor
  · intro h
    have h1 := le_max (by norm_num) h
    rw [show (7 + 1) / 2 * Nat.choose 7 (7 / 2) = 140 by decide] at h1
    refine ⟨h1, fun hm => ?_⟩
    simp only [mem_insert_iff, mem_singleton_iff] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact absurd (not_small (by norm_num) (by norm_num) h) (by decide)
  · intro h
    refine subset_of_table table7
      ((List.range' 1 140).filter fun m => m ∉ ([3, 5, 6, 9, 10, 11, 13, 14, 15, 18] : List ℕ))
      (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    simp only [List.mem_filter, List.mem_range'_1, mem_sdiff, Set.mem_Icc,
      mem_insert_iff, mem_singleton_iff, List.mem_cons, List.not_mem_nil, or_false,
      decide_eq_true_eq] at h ⊢
    omega

/-! ### Cuts with at least four vertices on each side in dimension 4 and 5 -/

/-- In dimension 4 the hyperplane `x_1 + x_2 + x_3 + x_4 = 2` has five vertices of the cube on each
side, and its section has six vertices, which is less than `4 d - 9 = 7`. -/
theorem exists_cubeCut_dimension_four :
    natCubeCut [1, 1, 1, 1] 2 = 6 ∧ sumCount [1, 1, 1, 1] (fun s => decide (s < 2)) = 5 ∧
      sumCount [1, 1, 1, 1] (fun s => decide (2 < s)) = 5 := by decide

/-- In dimension 5 the hyperplane `x_1 + ⋯ + x_5 = 2` has 6 and 16 vertices of the cube on its
sides, and its section has 10 vertices, which is less than `4 d - 9 = 11`. -/
theorem exists_cubeCut_dimension_five :
    natCubeCut [1, 1, 1, 1, 1] 2 = 10 ∧
      sumCount [1, 1, 1, 1, 1] (fun s => decide (s < 2)) = 6 ∧
        sumCount [1, 1, 1, 1, 1] (fun s => decide (2 < s)) = 16 := by decide

end TopComb.HyperplaneSections

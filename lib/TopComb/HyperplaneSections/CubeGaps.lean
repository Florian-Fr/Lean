module

public import TopComb.HyperplaneSections.CubeGraph
public import TopComb.HyperplaneSections.CubeLevels
public import TopComb.HyperplaneSections.CubeSmallCuts

/-!
# The gaps of the cube

The numbers of vertices of the hyperplane sections of the cube `[0, 1]^d`.

* `TopComb.HyperplaneSections.isGreatest_sectionVertexNumbers_cube`: **the largest number of
  vertices is `⌈d / 2⌉ binom d ⌊d / 2⌋`** (O'Neil).
* `TopComb.HyperplaneSections.mem_sectionVertexNumbers_cube_iff_of_le`: **the numbers up to
  `4 d - 10`** for `d ≥ 4` are the powers `2 ^ i` with `i < d` and the numbers `d`, `2 d - 2`,
  `3 d - 5` and `3 d - 4`.
* `TopComb.HyperplaneSections.sectionGaps_cube_inter_Iic`: **the first gaps of the cube**.
* `TopComb.HyperplaneSections.mem_sectionGaps_cube_of_even`: **for even `d > 4` the number
  `(d / 2) binom d (d / 2) - 1` is a gap**.

## References

* J. A. De Loera, G. Lopez-Campos, A. J. Torres, *On the number of vertices in hyperplane
  cross-sections of convex polytopes*, arXiv:2412.12419v3, Theorems 1.4 and 1.5.
* P. E. O'Neil, *Hyperplane cuts of an n-cube*, Discrete Math. 1 (1971), 193–195.
-/

@[expose] public section

open Set Convex TopComb.Polytopes

namespace TopComb.HyperplaneSections

variable {d : ℕ}

/-! ### The largest number of vertices -/

private theorem sumCount_replicate (n k : ℕ) :
    (sumCount (List.replicate n (1 : ℝ)) fun s => decide (s < k + 1 / 2) &&
      decide (k + 1 / 2 < s + 1)) = n.choose k := by
  have h0 (n : ℕ) : ∀ a ∈ List.replicate n (1 : ℝ), 0 ≤ a := fun a ha => by
    rw [List.eq_of_mem_replicate ha]; exact zero_le_one
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => norm_num [sumCount]
    | succ k =>
      have h : ¬ ((k : ℝ) + 1 + 1 / 2 < 1) := by
        have : (0 : ℝ) ≤ k := k.cast_nonneg
        linarith
      simp [sumCount, h, -one_div]
  | succ n ih =>
    rw [List.replicate_succ, sumCount, ih]
    cases k with
    | zero =>
      rw [sumCount_eq_zero (h0 n) fun s h _ => ?_]
      · simp
      · simp only [Nat.cast_zero, Bool.and_eq_false_iff, decide_eq_false_iff_not]
        left; linarith
    | succ k =>
      rw [Nat.choose_succ_succ, add_comm, ← ih k]
      congr 2
      funext s
      rw [Bool.eq_iff_iff]
      push_cast
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- The section of the cube of dimension `n` by the hyperplane `∑ x_i = k + 1 / 2` has
`(k + 1) binom n (k + 1)` vertices. -/
theorem cubeCut_replicate (n k : ℕ) :
    cubeCut (List.replicate n (1 : ℝ)) (k + 1 / 2) = (k + 1) * n.choose (k + 1) := by
  have h0 (n : ℕ) : ∀ a ∈ List.replicate n (1 : ℝ), 0 ≤ a := fun a ha => by
    rw [List.eq_of_mem_replicate ha]; exact zero_le_one
  induction n generalizing k with
  | zero =>
    have h : (0 : ℝ) ≠ k + 1 / 2 := by positivity
    simp [cubeCut, sumCount, edgeCount, h, -one_div]
  | succ n ih =>
    rw [List.replicate_succ, cubeCut_cons zero_le_one (h0 n), sumCount_replicate, ih]
    cases k with
    | zero =>
      rw [cubeCut_eq_zero (h0 n) (by norm_num)]
      simp
    | succ k =>
      have h : ((k + 1 : ℕ) : ℝ) + 1 / 2 - 1 = k + 1 / 2 := by push_cast; ring
      rw [h, ih, Nat.choose_succ_succ n (k + 1)]
      ring

/-- **The largest number of vertices of a section of the cube** (O'Neil; used in arXiv:2412.12419,
Section 5): it is `⌈d / 2⌉ binom d ⌊d / 2⌋`. -/
theorem isGreatest_sectionVertexNumbers_cube (hd : 0 < d) :
    IsGreatest (sectionVertexNumbers (Icc (0 : Fin d → ℝ) 1)) ((d + 1) / 2 * d.choose (d / 2)) := by
  constructor
  · obtain ⟨k, hk⟩ : ∃ k, (d + 1) / 2 = k + 1 := ⟨(d + 1) / 2 - 1, by omega⟩
    have h1 : d.choose (d / 2) = d.choose (k + 1) := by
      rcases Nat.even_or_odd' d with ⟨m, rfl | rfl⟩
      · rw [show 2 * m / 2 = k + 1 by omega]
      · rw [show (2 * m + 1) / 2 = m by omega, show k + 1 = m + 1 by omega,
          Nat.choose_symm_half]
    rw [h1, hk]
    refine mem_sectionVertexNumbers_cube_of_eq (List.length_replicate (n := d) (a := (1 : ℝ)))
      ⟨1, List.mem_replicate.2 ⟨hd.ne', rfl⟩, one_ne_zero⟩ ?_ (cubeCut_replicate d k)
    exact Nat.mul_pos k.succ_pos (Nat.choose_pos (by omega))
  · intro m hm
    obtain ⟨-, L, t, rfl, hL, hne, -, -, rfl⟩ := mem_sectionVertexNumbers_cube_iff.1 hm
    exact cubeCut_le_maxCubeCut hL hne t

theorem maxSectionVertices_cube (hd : 0 < d) :
    maxSectionVertices (Icc (0 : Fin d → ℝ) 1) = (d + 1) / 2 * d.choose (d / 2) :=
  maxSectionVertices_eq (isGreatest_sectionVertexNumbers_cube hd)

/-! ### The first gaps -/

/-- The small numbers of vertices of the sections of the cube of dimension `d`. -/
def smallCubeNumbers (d : ℕ) : Set ℕ :=
  {m | ∃ i < d, m = 2 ^ i} ∪ {d, 2 * d - 2, 3 * d - 5, 3 * d - 4}

/-- The members of `smallCubeNumbers d` are numbers of vertices of sections. -/
theorem smallCubeNumbers_subset (hd : 4 ≤ d) :
    smallCubeNumbers d ⊆ sectionVertexNumbers (Icc (0 : Fin d → ℝ) 1) := by
  have hrep {n : ℕ} {t : ℝ} : ∀ a ∈ List.replicate n t, t ≤ a := fun a ha =>
    (List.eq_of_mem_replicate ha).ge
  rintro m (⟨i, hi, rfl⟩ | hm)
  · -- a face of dimension `i`
    refine mem_sectionVertexNumbers_cube_of_eq (t := 0)
      (L := List.replicate i 0 ++ List.replicate (d - i) 1) (by simp; omega)
      ⟨1, by simp; omega, one_ne_zero⟩ (by positivity) ?_
    rw [cubeCut_zero fun a ha => ?_, List.count_append, List.count_replicate_self,
      List.count_eq_zero.2 fun h => ?_, add_zero]
    · exact zero_ne_one (List.eq_of_mem_replicate h)
    · rcases List.mem_append.1 ha with h | h
      · rw [List.eq_of_mem_replicate h]
      · rw [List.eq_of_mem_replicate h]; exact zero_le_one
  · simp only [mem_insert_iff, mem_singleton_iff] at hm
    rcases hm with rfl | rfl | rfl | rfl
    · refine mem_sectionVertexNumbers_cube_of_eq (t := 1) (L := List.replicate m 1) (by simp)
        ⟨1, by simp; omega, one_ne_zero⟩ (by omega) ?_
      rw [cubeCut_eq_length one_pos hrep, List.length_replicate]
    · refine mem_sectionVertexNumbers_cube_of_eq (t := 1) (L := 0 :: List.replicate (d - 1) 1)
        (by simp; omega) ⟨1, by simp; omega, one_ne_zero⟩ (by omega) ?_
      rw [cubeCut_two le_rfl one_pos hrep, List.length_replicate]
      omega
    · refine mem_sectionVertexNumbers_cube_of_eq (t := 2)
        (L := 1 :: 1 :: List.replicate (d - 2) 2) (by simp; omega) ⟨1, by simp, one_ne_zero⟩
        (by omega) ?_
      rw [cubeCut_three zero_le_one le_rfl (by norm_num) (by norm_num) hrep,
        ite_eq_right (by norm_num), List.length_replicate]
      omega
    · refine mem_sectionVertexNumbers_cube_of_eq (t := 3)
        (L := 2 :: 2 :: List.replicate (d - 2) 3) (by simp; omega) ⟨2, by simp, two_ne_zero⟩
        (by omega) ?_
      rw [cubeCut_three zero_le_two le_rfl (by norm_num) (by norm_num) hrep,
        ite_eq_left (by norm_num), List.length_replicate]
      omega

/-- **The small numbers of vertices of sections of the cube** (arXiv:2412.12419, Theorem 1.4): for
`d ≥ 4` a number `m ≤ 4 d - 10` is the number of vertices of a section of the cube `[0, 1]^d` by a
hyperplane if and only if it is a power `2 ^ i` with `i < d` or one of the numbers `d`, `2 d - 2`,
`3 d - 5`, `3 d - 4`. -/
theorem mem_sectionVertexNumbers_cube_iff_of_le (hd : 4 ≤ d) {m : ℕ} (hm : m ≤ 4 * d - 10) :
    m ∈ sectionVertexNumbers (Icc (0 : Fin d → ℝ) 1) ↔ m ∈ smallCubeNumbers d := by
  refine ⟨fun h => ?_, fun h => smallCubeNumbers_subset hd h⟩
  obtain ⟨hm0, L, t, rfl, hL, hne, hs, ht, rfl⟩ := mem_sectionVertexNumbers_cube_iff.1 h
  rcases cubeCut_mem_or_le hL hs hd ht with h1 | h1
  · simp only [mem_insert_iff, mem_singleton_iff] at h1
    rcases h1 with h1 | h1 | h1 | h1 | h1 | h1
    · omega
    · refine Or.inl ⟨_, ?_, h1⟩
      obtain ⟨a, ha, ha0⟩ := hne
      exact lt_of_le_of_ne List.count_le_length fun h => ha0 (List.count_eq_length.1 h a ha).symm
    all_goals exact Or.inr (by simp only [mem_insert_iff, mem_singleton_iff]; omega)
  · omega

/-- **The first gaps of the cube** (arXiv:2412.12419, Theorem 1.4): for `d ≥ 4` the gaps up to
`4 d - 10` are the numbers from `1` to `4 d - 10` that are neither a power `2 ^ i` with `i < d` nor
one of the numbers `d`, `2 d - 2`, `3 d - 5`, `3 d - 4`. -/
theorem sectionGaps_cube_inter_Iic (hd : 4 ≤ d) :
    sectionGaps (Icc (0 : Fin d → ℝ) 1) ∩ Iic (4 * d - 10) =
      Icc 1 (4 * d - 10) \ smallCubeNumbers d := by
  have hmax : 4 * d - 10 ≤ maxSectionVertices (Icc (0 : Fin d → ℝ) 1) := by
    have h2 := (cubeCut_replicate d 1).symm.trans_le (cubeCut_le_maxCubeCut (t := (1 : ℕ) + 1 / 2)
      (L := List.replicate d 1) (fun a ha => by rw [List.eq_of_mem_replicate ha]; exact zero_le_one)
        ⟨1, by simp; omega, one_ne_zero⟩)
    rw [List.length_replicate] at h2
    rw [maxSectionVertices_cube (by omega)]
    refine le_trans ?_ h2
    have h3 : (1 + 1) * d.choose (1 + 1) = d * (d - 1) := by
      rw [Nat.choose_two_right, one_add_one_eq_two,
        Nat.mul_div_cancel' (Nat.even_mul_pred_self d).two_dvd]
    rw [h3]
    rcases (show d = 4 ∨ 5 ≤ d by omega) with rfl | h4
    · decide
    · exact (Nat.sub_le _ _).trans ((mul_comm 4 d).trans_le (Nat.mul_le_mul_left _ (by omega)))
  ext m
  constructor
  · rintro ⟨⟨h1, -, h3⟩, h4⟩
    exact ⟨⟨h1, h4⟩, fun h => h3 (smallCubeNumbers_subset hd h)⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨⟨h1, h2.trans hmax, fun h => h3 ((mem_sectionVertexNumbers_cube_iff_of_le hd h2).1 h)⟩,
      h2⟩

/-! ### The gap below the maximum -/

/-- **The gap below the maximum** (arXiv:2412.12419, Theorem 1.5): for even `d > 4` the number
`(d / 2) binom d (d / 2) - 1` is a gap of the cube `[0, 1]^d`. -/
theorem mem_sectionGaps_cube_of_even (hd : 4 < d) (heven : Even d) :
    d / 2 * d.choose (d / 2) - 1 ∈ sectionGaps (Icc (0 : Fin d → ℝ) 1) := by
  obtain ⟨m, hm⟩ := heven.two_dvd
  have h1 : maxCubeCut d = d / 2 * d.choose (d / 2) := by
    rw [maxCubeCut, show (d + 1) / 2 = d / 2 by omega]
  have h2 : 3 ≤ d / 2 * d.choose (d / 2) :=
    (show 3 ≤ d / 2 by omega).trans (Nat.le_mul_of_pos_right _ (Nat.choose_pos (by omega)))
  refine ⟨by omega, ?_, fun h => ?_⟩
  · rw [maxSectionVertices_cube (by omega), show (d + 1) / 2 = d / 2 by omega]
    exact Nat.sub_le _ _
  · obtain ⟨-, L, t, hL, h0, hne, -, -, ht⟩ := mem_sectionVertexNumbers_cube_iff.1 h
    refine cubeCut_add_one_ne_maxCubeCut (m := m) (by omega) (hL.trans hm) h0 hne t ?_
    rw [ht, hL, h1]
    omega

end TopComb.HyperplaneSections

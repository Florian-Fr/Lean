module

public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Matrix.Defs
public import TopComb.TropicalConvexity.Hull

/-!
# Tropical colorful linear programs

Let `A` be a matrix with entries in `ℝ ∪ {-∞}` whose columns are partitioned into color classes. A
solution of the tropical colorful linear program is a vector `x` with entries in `ℝ ∪ {-∞}` such
that `A ⊙ x = 0` and the support of `x` has exactly one element in each color class
(`IsColorfulSolution`). The partition is given by a map `color`, whose nonempty fibers are the
classes.

* `exists_tropicalMulVec_eq_zero_iff`: there is a solution of `A ⊙ x = 0` with support `S` if and
  only if for every row `i` there is a column `j ∈ S` where `A i j` is finite and the largest entry
  of the column.
* `exists_isColorfulSolution_iff`: the corresponding description of the solvable programs.
* `exists_isColorfulSolution_homogenize_iff`: if the columns are points with the additional
  coordinate `0`, then the program is solvable if and only if there is a set of points with one
  point of each color that has `0` in its tropical convex hull.

## References

* G. Loho, R. Sanyal, *Tropical Carathéodory with Matroids*, arXiv:1912.11262, Section 3.
-/

@[expose] public section

open Set

namespace TopComb.TropicalConvexity

variable {m n κ ι : Type*} [Fintype n] {A : Matrix m n (WithBot ℝ)} {color : n → κ}
  {x : n → WithBot ℝ} {S : Set n}

/-- The tropical product `A ⊙ x` of a matrix and a vector: the entries are `max j, A i j + x j`. -/
def tropicalMulVec (A : Matrix m n (WithBot ℝ)) (x : n → WithBot ℝ) : m → WithBot ℝ :=
  fun i => Finset.univ.sup fun j => A i j + x j

omit [Fintype n] in
/-- The support of a vector with entries in `ℝ ∪ {-∞}`: the indices of the finite entries. -/
def tropicalSupport (x : n → WithBot ℝ) : Set n := {j | x j ≠ ⊥}

/-- **The solutions of a tropical colorful linear program** (equation (7) of arXiv:1912.11262): the
vectors `x` with `A ⊙ x = 0` whose support has exactly one element in each color class. The color
classes are the nonempty fibers of `color`. -/
structure IsColorfulSolution (A : Matrix m n (WithBot ℝ)) (color : n → κ) (x : n → WithBot ℝ) :
    Prop where
  tropicalMulVec_eq : tropicalMulVec A x = 0
  encard_inter_eq_one : ∀ c ∈ range color, (tropicalSupport x ∩ color ⁻¹' {c}).encard = 1

/-- **Solutions with a given support.** There is a solution of `A ⊙ x = 0` with support `S` if and
only if for every row `i` there is a column `j ∈ S` such that `A i j` is finite and the largest
entry of the column `j`. -/
theorem exists_tropicalMulVec_eq_zero_iff [Finite m] :
    (∃ x, tropicalMulVec A x = 0 ∧ tropicalSupport x = S) ↔
      ∀ i, ∃ j ∈ S, A i j ≠ ⊥ ∧ ∀ i', A i' j ≤ A i j := by
  classical
  constructor
  · rintro ⟨x, hx, rfl⟩ i
    have h1 : ∀ i, (Finset.univ.sup fun j => A i j + x j) = 0 := congrFun hx
    have hne : (Finset.univ : Finset n).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro h0
      simpa [h0] using h1 i
    obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup _ hne fun j => A i j + x j
    rw [h1 i] at hj
    have hxj : x j ≠ ⊥ := fun h0 => by simp [h0] at hj
    refine ⟨j, hxj, fun h0 => by simp [h0] at hj, fun i' => ?_⟩
    have h2 : A i' j + x j ≤ A i j + x j := by
      rw [← hj, ← h1 i']
      exact Finset.le_sup (f := fun j => A i' j + x j) (Finset.mem_univ j)
    exact (WithBot.add_le_add_iff_right hxj).1 h2
  · intro h
    -- the largest admissible entries
    have h1 : ∀ j, ∃ r : ℝ, (∀ i, A i j + r ≤ 0) ∧
        ∀ i, A i j ≠ ⊥ → (∀ i', A i' j ≤ A i j) → A i j + r = 0 := fun j => by
      by_cases h0 : ∃ i, A i j ≠ ⊥
      · obtain ⟨i₀, hi₀⟩ := h0
        have : Nonempty m := ⟨i₀⟩
        obtain ⟨i, hi⟩ := Finite.exists_max fun i => A i j
        obtain ⟨a, ha⟩ := WithBot.ne_bot_iff_exists.1 (ne_bot_of_le_ne_bot hi₀ (hi i₀))
        have h2 : (a : WithBot ℝ) + ((-a : ℝ) : WithBot ℝ) = 0 := by
          rw [← WithBot.coe_add, add_neg_cancel, WithBot.coe_zero]
        refine ⟨-a, fun i' => ?_, fun i' _ hi' => ?_⟩
        · exact (add_le_add_left (hi i') _).trans_eq (by rw [← ha, h2])
        · rw [(hi i').antisymm (hi' i), ← ha, h2]
      · push Not at h0
        exact ⟨0, fun i => by simp [h0 i], fun i hi => absurd (h0 i) hi⟩
    choose r hr hr' using h1
    refine ⟨fun j => if j ∈ S then (r j : WithBot ℝ) else ⊥, ?_, ?_⟩
    · ext i : 1
      refine le_antisymm (Finset.sup_le fun j _ => ?_) ?_
      · beta_reduce
        split_ifs
        · exact hr j i
        · simp
      · obtain ⟨j, hj, hj0, hjm⟩ := h i
        refine le_trans (le_of_eq ?_) (Finset.le_sup (Finset.mem_univ j))
        simp [hj, hr' j i hj0 hjm]
    · ext j
      by_cases hj : j ∈ S <;> simp [tropicalSupport, hj]

/-- A tropical colorful linear program is solvable if and only if there is a set `S` of columns with
one column of each color such that for every row `i` there is a column `j ∈ S` where `A i j` is
finite and the largest entry of the column. -/
theorem exists_isColorfulSolution_iff [Finite m] :
    (∃ x, IsColorfulSolution A color x) ↔
      ∃ S : Set n, (∀ c ∈ range color, (S ∩ color ⁻¹' {c}).encard = 1) ∧
        ∀ i, ∃ j ∈ S, A i j ≠ ⊥ ∧ ∀ i', A i' j ≤ A i j := by
  constructor
  · rintro ⟨x, hx, hS⟩
    exact ⟨tropicalSupport x, hS, exists_tropicalMulVec_eq_zero_iff.1 ⟨x, hx, rfl⟩⟩
  · rintro ⟨S, hS, h⟩
    obtain ⟨x, hx, rfl⟩ := exists_tropicalMulVec_eq_zero_iff.2 h
    exact ⟨x, hx, hS⟩

/-- **Tropical colorful linear programs and tropical convex hulls.** Let the columns of the matrix
be points `V j`, with the additional coordinate `0`. The program is solvable if and only if there is
a set `S` of indices, one of each color, such that `0` is in the tropical convex hull of the points
`V j`, `j ∈ S`. -/
theorem exists_isColorfulSolution_homogenize_iff [Finite ι] {V : n → ι → WithBot ℝ} :
    (∃ x, IsColorfulSolution (Matrix.of fun i j => homogenize (V j) i) color x) ↔
      ∃ S : Set n, (∀ c ∈ range color, (S ∩ color ⁻¹' {c}).encard = 1) ∧
        0 ∈ tropicalConvexHull (V '' S) := by
  rw [exists_isColorfulSolution_iff]
  refine exists_congr fun S => and_congr_right fun _ => ?_
  rw [zero_mem_tropicalConvexHull_iff]
  refine forall_congr' fun i => ?_
  simp only [exists_mem_image, mem_sectorIndices_zero, Matrix.of_apply]
  refine exists_congr fun j => and_congr_right fun _ => and_iff_right_of_imp fun h => ?_
  exact ne_bot_of_le_ne_bot (WithBot.coe_ne_bot (a := (0 : ℝ))) (h none)

end TopComb.TropicalConvexity

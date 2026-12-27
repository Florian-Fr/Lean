module

public import TopComb.Polytopes.ParabolicAssociahedra

/-!
# Two associahedra with explicit inequalities

Two realizations of the associahedron in `ℝ ^ n` as secondary polytopes of the polygon with the
vertices `(i, i ^ 2)`, `0 ≤ i ≤ n`. In both cases the dimension is `n - 2`, the vertices correspond
to the binary trees with `n - 1` nodes, and the facets to the diagonals of the polygon.

* `TopComb.Polytopes.parabolaAssociahedron n`: the vertices of the simplex are `0, e_1, …, e_n`.
  The inequalities are in `mem_parabolaAssociahedron_iff`.
* `TopComb.Polytopes.sphericalAssociahedron n`: the vertices of the simplex are the points
  `e_1 + ⋯ + e_i` for `0 ≤ i ≤ n`. The inequalities are in `mem_sphericalAssociahedron_iff`.
  **All vertices lie on a sphere around the origin**
  (`sum_sq_eq_of_mem_extremePoints_sphericalAssociahedron`), their coordinates are integers, and the
  coordinates decrease by at least one (`add_one_le_of_mem_sphericalAssociahedron`).

## References

* G. M. Ziegler, *Lectures on Polytopes*, Example 9.11 and Proposition 9.12.
* V. Reiner, G. M. Ziegler, *Coxeter-associahedra*.
-/

@[expose] public section

namespace TopComb.Polytopes

open Finset MeasureTheory Convex TopComb.Subdivisions
open Set (range)
open scoped Pointwise

variable {n : ℕ}

/-- The unit vector `e_i` of `ℝ ^ n` for `1 ≤ i ≤ n`, and `0` for `i = 0`. -/
def unitPoint (n i : ℕ) : Fin n → ℝ := fun k => if (k : ℕ) + 1 = i then 1 else 0

/-- **The associahedron** as the secondary polytope of the polygon with the vertices `(i, i ^ 2)`,
in the coordinates `x_1, …, x_n`. -/
noncomputable def parabolaAssociahedron (n : ℕ) : Set (Fin n → ℝ) := parabolaImage n (unitPoint n)

/-- **The associahedron with vertices on a sphere**: the image of the secondary polytope of the
polygon with the vertices `(i, i ^ 2)` under the linear map that sends `e_i` to `e_1 + ⋯ + e_i`. -/
noncomputable def sphericalAssociahedron (n : ℕ) : Set (Fin n → ℝ) :=
  parabolaImage n (staircasePoint n)

/-! ### Functionals -/

/-- The functional with the value `H i` at `e_i`. -/
noncomputable def unitFunctional (n : ℕ) (H : ℕ → ℝ) : (Fin n → ℝ) →ₗ[ℝ] ℝ :=
  ∑ k : Fin n, H (k + 1) • LinearMap.proj k

/-- The functional with the value `H i - H 0` at `e_1 + ⋯ + e_i`. -/
noncomputable def staircaseFunctional (n : ℕ) (H : ℕ → ℝ) : (Fin n → ℝ) →ₗ[ℝ] ℝ :=
  ∑ k : Fin n, (H (k + 1) - H k) • LinearMap.proj k

theorem unitFunctional_apply (H : ℕ → ℝ) (x : Fin n → ℝ) :
    unitFunctional n H x = ∑ k : Fin n, H (k + 1) * x k := by simp [unitFunctional]

theorem staircaseFunctional_apply (H : ℕ → ℝ) (x : Fin n → ℝ) :
    staircaseFunctional n H x = ∑ k : Fin n, (H (k + 1) - H k) * x k := by
  simp [staircaseFunctional]

theorem unitFunctional_unitPoint {H : ℕ → ℝ} (h0 : H 0 = 0) {i : ℕ} (hi : i ≤ n) :
    unitFunctional n H (unitPoint n i) = H i := by
  rw [unitFunctional_apply]
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · simp [unitPoint, h0]
  · rw [sum_eq_single ⟨i - 1, by omega⟩]
    · have : i - 1 + 1 = i := by omega
      simp [unitPoint, this]
    · intro k _ hk
      have : (k : ℕ) + 1 ≠ i := fun h => hk (Fin.ext (by simp only; omega))
      simp [unitPoint, this]
    · simp

theorem staircaseFunctional_staircasePoint (H : ℕ → ℝ) {i : ℕ} (hi : i ≤ n) :
    staircaseFunctional n H (staircasePoint n i) = H i - H 0 := by
  rw [staircaseFunctional_apply]
  refine (Fin.sum_univ_eq_sum_range
    (fun k => (H (k + 1) - H k) * if k < i then 1 else 0) n).trans ?_
  rw [← sum_range_sub H i]
  simp_rw [mul_ite, mul_one, mul_zero]
  rw [← sum_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext k
  simp only [mem_filter, mem_range]
  omega

private theorem affineIndependent_of_functionals {p : ℕ → Fin n → ℝ}
    (h : ∀ H : ℕ → ℝ, H 0 = 0 → ∃ f : (Fin n → ℝ) →ₗ[ℝ] ℝ, ∀ i ≤ n, f (p i) = H i) :
    AffineIndependent ℝ fun i : Fin (n + 1) => p i := by
  rw [affineIndependent_iff_of_fintype]
  intro w hw hw2
  rw [univ.weightedVSub_eq_linear_combination hw] at hw2
  have h1 (H : ℕ → ℝ) (h0 : H 0 = 0) : ∑ i, w i * H i = 0 := by
    obtain ⟨f, hf⟩ := h H h0
    have := congrArg f hw2
    rw [map_sum, map_zero] at this
    rw [← this]
    refine sum_congr rfl fun i _ => ?_
    rw [map_smul, hf i (Nat.lt_succ_iff.1 i.2), smul_eq_mul]
  have h2 (i : Fin (n + 1)) (hi : (i : ℕ) ≠ 0) : w i = 0 := by
    have := h1 (fun k => if k = i then 1 else 0) (by simp [hi.symm])
    simpa [Fin.val_inj] using this
  intro i
  by_cases hi : (i : ℕ) = 0
  · rw [← hw, sum_eq_single i (fun j _ hj => h2 j fun h0 => hj (Fin.ext (h0.trans hi.symm)))
      (by simp)]
  · exact h2 i hi

theorem affineIndependent_unitPoint (n : ℕ) :
    AffineIndependent ℝ fun i : Fin (n + 1) => unitPoint n i :=
  affineIndependent_of_functionals fun H h0 =>
    ⟨unitFunctional n H, fun _ hi => unitFunctional_unitPoint h0 hi⟩

theorem affineIndependent_staircasePoint (n : ℕ) :
    AffineIndependent ℝ fun i : Fin (n + 1) => staircasePoint n i :=
  affineIndependent_of_functionals fun H h0 =>
    ⟨staircaseFunctional n H, fun _ hi => by
      rw [staircaseFunctional_staircasePoint H hi, h0, sub_zero]⟩

theorem diagonalForm_zero {i j : ℕ} (hij : i ≤ j) : diagonalForm i j 0 = 0 :=
  diagonalForm_of_outside hij (.inl (Nat.zero_le i))

/-! ### Coefficients -/

/-- Every point is a combination of `0, e_1, …, e_n` with a given sum of the coefficients. -/
private theorem exists_unit_coefficients (s : ℝ) (x : Fin n → ℝ) : ∃ y : Fin (n + 1) → ℝ,
    ∑ i, y i • unitPoint n i = x ∧
      ∀ H : ℕ → ℝ, ∑ i, y i * H i = s * H 0 + ∑ k : Fin n, (H (k + 1) - H 0) * x k := by
  refine ⟨Fin.cons (s - ∑ k, x k) x, ?_, fun H => ?_⟩
  · ext l
    rw [Fin.sum_univ_succ]
    simp [unitPoint, Finset.sum_apply, Fin.val_inj]
  · rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, Fin.val_zero, Fin.val_succ, sub_mul, sum_sub_distrib,
      ← mul_sum]
    have : ∑ k : Fin n, x k * H (k + 1) = ∑ k : Fin n, H (k + 1) * x k :=
      sum_congr rfl fun k _ => mul_comm _ _
    rw [this]
    ring

/-- Every point is a combination of the points `e_1 + ⋯ + e_i` with a given sum of the
coefficients. -/
private theorem exists_staircase_coefficients (s : ℝ) (x : Fin n → ℝ) : ∃ y : Fin (n + 1) → ℝ,
    ∑ i, y i • staircasePoint n i = x ∧
      ∀ H : ℕ → ℝ, ∑ i, y i * H i = s * H 0 + ∑ k : Fin n, (H (k + 1) - H k) * x k := by
  let z : ℕ → ℝ := fun i => if i = 0 then s else if h : i - 1 < n then x ⟨i - 1, h⟩ else 0
  have hz (k : Fin n) : z (k + 1) = x k := by simp [z]
  have hzn : z (n + 1) = 0 := by simp [z]
  have habel (H : ℕ → ℝ) (N : ℕ) : ∑ i ∈ range (N + 1), (z i - z (i + 1)) * H i =
      z 0 * H 0 - z (N + 1) * H N + ∑ i ∈ range N, (H (i + 1) - H i) * z (i + 1) := by
    induction N with
    | zero => simp; ring
    | succ N ih => rw [sum_range_succ, ih, sum_range_succ]; ring
  have key (H : ℕ → ℝ) : ∑ i : Fin (n + 1), (z i - z (i + 1)) * H i =
      s * H 0 + ∑ k : Fin n, (H (k + 1) - H k) * x k := by
    rw [Fin.sum_univ_eq_sum_range (fun i => (z i - z (i + 1)) * H i) (n + 1), habel, hzn,
      zero_mul, sub_zero, ← Fin.sum_univ_eq_sum_range (fun i => (H (i + 1) - H i) * z (i + 1)) n]
    simp_rw [hz]
    rfl
  refine ⟨fun i => z i - z (i + 1), ?_, key⟩
  ext l
  have h1 := key fun i => if (l : ℕ) < i then 1 else 0
  rw [Finset.sum_apply]
  refine Eq.trans ?_ (h1.trans ?_)
  · exact sum_congr rfl fun i _ => rfl
  · rw [ite_eq_right (Nat.not_lt_zero _), mul_zero, zero_add, sum_eq_single l]
    · simp
    · intro k _ hk
      have hk' : (k : ℕ) ≠ l := fun h => hk (Fin.ext h)
      have : ((l : ℕ) < k + 1 ↔ (l : ℕ) < k) := by omega
      simp [this]
    · simp

/-! ### The description by inequalities -/

section Membership

variable (hn : 2 ≤ n)
include hn

private theorem mem_iff_of_coefficients {p : ℕ → Fin n → ℝ} (φ : (ℕ → ℝ) → (Fin n → ℝ) →ₗ[ℝ] ℝ)
    (hφ : ∀ H : ℕ → ℝ, H 0 = 0 → ∀ i ≤ n, φ H (p i) = H i)
    (hy : ∀ (s : ℝ) (x : Fin n → ℝ), ∃ y : Fin (n + 1) → ℝ, ∑ i, y i • p i = x ∧ ∑ i, y i = s ∧
      ∀ H : ℕ → ℝ, H 0 = 0 → ∑ i, y i * H i = φ H x) (x : Fin n → ℝ) :
    (x ∈ parabolaImage n p ↔ φ (fun i => (i : ℝ)) x = ((n : ℝ) ^ 4 - n ^ 2) / 4 ∧
      φ (fun i => (i : ℝ) ^ 2) x = (6 * (n : ℝ) ^ 5 - 5 * n ^ 3 - n) / 30 ∧
        ∀ i j : ℕ, i + 2 ≤ j → j ≤ n → j - i < n →
          diagonalMinimum (j - i) ≤ φ (diagonalForm i j) x) ∧
    (x ∈ affineSpan ℝ (parabolaImage n p) ↔ φ (fun i => (i : ℝ)) x = ((n : ℝ) ^ 4 - n ^ 2) / 4 ∧
      φ (fun i => (i : ℝ) ^ 2) x = (6 * (n : ℝ) ^ 5 - 5 * n ^ 3 - n) / 30) := by
  have e1 {x} (hx : x ∈ parabolaImage n p) : φ (fun i => (i : ℝ)) x = ((n : ℝ) ^ 4 - n ^ 2) / 4 :=
    apply_eq_of_mem_parabolaImage hn _ (hφ _ (by simp)) (fun t ht => treeVector_id_zero ht) hx
  have e2 {x} (hx : x ∈ parabolaImage n p) :
      φ (fun i => (i : ℝ) ^ 2) x = (6 * (n : ℝ) ^ 5 - 5 * n ^ 3 - n) / 30 :=
    apply_eq_of_mem_parabolaImage hn _ (hφ _ (by simp)) (fun t ht => treeVector_sq_zero ht) hx
  refine ⟨⟨fun hx => ⟨e1 hx, e2 hx, fun i j h1 h2 _ => ?_⟩, ?_⟩, fun hx => ?_, ?_⟩
  · exact le_apply_of_mem_parabolaImage hn _ (hφ _ (diagonalForm_zero (by omega)))
      (fun t ht => diagonalMinimum_le_treeVector h1 (by omega)) hx
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨y, rfl, h0, hH⟩ := hy (3 * (n + 1).choose 3) x
    refine sum_smul_mem_parabolaImage hn p y h0 ((hH (fun i => (i : ℝ)) (by simp)).trans h1)
      ((hH (fun i => (i : ℝ) ^ 2) (by simp)).trans h2) fun i j hij hj h => ?_
    rw [hH _ (diagonalForm_zero (by omega))]
    exact h3 i j hij hj (by
      by_contra H
      exact h (Prod.ext (by simp only; omega) (by simp only; omega)))
  · have hle (g : (Fin n → ℝ) →ₗ[ℝ] ℝ) (c : ℝ) (h : ∀ x ∈ parabolaImage n p, g x = c) :
        g x = c := by
      have : affineSpan ℝ (parabolaImage n p) ≤
          (AffineSubspace.mk' (0 : ℝ) ⊥ : AffineSubspace ℝ ℝ).comap
            (g.toAffineMap - AffineMap.const ℝ _ c) :=
        affineSpan_le.2 fun x hx => by simp [h x hx]
      have := this hx
      simpa [sub_eq_zero] using this
    exact ⟨hle _ _ fun x hx => e1 hx, hle _ _ fun x hx => e2 hx⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨y, rfl, h0, hH⟩ := hy (3 * (n + 1).choose 3) x
    exact sum_smul_mem_affineSpan_parabolaImage hn p y h0
      ((hH (fun i => (i : ℝ)) (by simp)).trans h1)
      ((hH (fun i => (i : ℝ) ^ 2) (by simp)).trans h2)

private theorem parabola_mem_iff (x : Fin n → ℝ) :
    (x ∈ parabolaImage n (unitPoint n) ↔
      unitFunctional n (fun i => (i : ℝ)) x = ((n : ℝ) ^ 4 - n ^ 2) / 4 ∧
      unitFunctional n (fun i => (i : ℝ) ^ 2) x = (6 * (n : ℝ) ^ 5 - 5 * n ^ 3 - n) / 30 ∧
        ∀ i j : ℕ, i + 2 ≤ j → j ≤ n → j - i < n →
          diagonalMinimum (j - i) ≤ unitFunctional n (diagonalForm i j) x) ∧
    (x ∈ affineSpan ℝ (parabolaImage n (unitPoint n)) ↔
      unitFunctional n (fun i => (i : ℝ)) x = ((n : ℝ) ^ 4 - n ^ 2) / 4 ∧
        unitFunctional n (fun i => (i : ℝ) ^ 2) x = (6 * (n : ℝ) ^ 5 - 5 * n ^ 3 - n) / 30) :=
  mem_iff_of_coefficients hn (unitFunctional n)
    (fun H h0 i hi => unitFunctional_unitPoint (H := H) h0 hi) (fun s x => by
    obtain ⟨y, h1, h2⟩ := exists_unit_coefficients s x
    exact ⟨y, h1, by simpa using h2 fun _ => 1, fun H h0 => by
      rw [h2, h0, unitFunctional_apply]; simp⟩) x

private theorem spherical_mem_iff (x : Fin n → ℝ) :
    (x ∈ parabolaImage n (staircasePoint n) ↔
      staircaseFunctional n (fun i => (i : ℝ)) x = ((n : ℝ) ^ 4 - n ^ 2) / 4 ∧
      staircaseFunctional n (fun i => (i : ℝ) ^ 2) x = (6 * (n : ℝ) ^ 5 - 5 * n ^ 3 - n) / 30 ∧
        ∀ i j : ℕ, i + 2 ≤ j → j ≤ n → j - i < n →
          diagonalMinimum (j - i) ≤ staircaseFunctional n (diagonalForm i j) x) ∧
    (x ∈ affineSpan ℝ (parabolaImage n (staircasePoint n)) ↔
      staircaseFunctional n (fun i => (i : ℝ)) x = ((n : ℝ) ^ 4 - n ^ 2) / 4 ∧
        staircaseFunctional n (fun i => (i : ℝ) ^ 2) x = (6 * (n : ℝ) ^ 5 - 5 * n ^ 3 - n) / 30) :=
  mem_iff_of_coefficients hn (staircaseFunctional n) (fun H h0 i hi => by
    rw [staircaseFunctional_staircasePoint H hi, h0, sub_zero]) (fun s x => by
    obtain ⟨y, h1, h2⟩ := exists_staircase_coefficients s x
    exact ⟨y, h1, by simpa using h2 fun _ => 1, fun H h0 => by
      rw [h2, h0, staircaseFunctional_apply]; simp⟩) x

/-- **The equations and inequalities of `parabolaAssociahedron n`.** The coordinate `x k` belongs to
the vertex `(k + 1, (k + 1) ^ 2)` of the polygon. -/
theorem mem_parabolaAssociahedron_iff {x : Fin n → ℝ} : x ∈ parabolaAssociahedron n ↔
    ∑ k : Fin n, ((k : ℝ) + 1) * x k = ((n : ℝ) ^ 4 - n ^ 2) / 4 ∧
      ∑ k : Fin n, ((k : ℝ) + 1) ^ 2 * x k = (6 * (n : ℝ) ^ 5 - 5 * n ^ 3 - n) / 30 ∧
        ∀ i j : ℕ, i + 2 ≤ j → j ≤ n → j - i < n →
          diagonalMinimum (j - i) ≤ ∑ k : Fin n, diagonalForm i j (k + 1) * x k := by
  have := (parabola_mem_iff hn x).1
  simp only [unitFunctional_apply, Nat.cast_add, Nat.cast_one] at this
  exact this

/-- The affine hull of `parabolaAssociahedron n` is given by the two equations. -/
theorem mem_affineSpan_parabolaAssociahedron_iff {x : Fin n → ℝ} :
    x ∈ affineSpan ℝ (parabolaAssociahedron n) ↔
      ∑ k : Fin n, ((k : ℝ) + 1) * x k = ((n : ℝ) ^ 4 - n ^ 2) / 4 ∧
        ∑ k : Fin n, ((k : ℝ) + 1) ^ 2 * x k = (6 * (n : ℝ) ^ 5 - 5 * n ^ 3 - n) / 30 := by
  have := (parabola_mem_iff hn x).2
  simp only [unitFunctional_apply, Nat.cast_add, Nat.cast_one] at this
  exact this

omit hn in
/-- The functional of the diagonal `(i, j)` in the coordinates of `sphericalAssociahedron n`. -/
theorem staircaseFunctional_diagonalForm {i j : ℕ} (hij : i ≤ j) (x : Fin n → ℝ) :
    staircaseFunctional n (diagonalForm i j) x =
      ∑ k ∈ {k : Fin n | i ≤ (k : ℕ) ∧ (k : ℕ) < j}, ((i : ℝ) + j - 2 * k - 1) * x k := by
  rw [staircaseFunctional_apply, sum_filter]
  refine sum_congr rfl fun k _ => ?_
  split_ifs with h
  · rw [diagonalForm_of_le (by omega) (by omega), diagonalForm_of_le h.1 h.2.le]
    push_cast
    ring
  · rw [diagonalForm_of_outside hij (by omega), diagonalForm_of_outside hij (by omega), sub_zero,
      zero_mul]

omit hn in
private theorem staircaseFunctional_moments (x : Fin n → ℝ) :
    staircaseFunctional n (fun i => (i : ℝ)) x = ∑ k, x k ∧
      staircaseFunctional n (fun i => (i : ℝ) ^ 2) x = ∑ k : Fin n, (2 * (k : ℝ) + 1) * x k := by
  rw [staircaseFunctional_apply, staircaseFunctional_apply]
  constructor <;> refine sum_congr rfl fun k _ => ?_ <;> push_cast <;> ring

/-- **The equations and inequalities of `sphericalAssociahedron n`.** The coordinate `x k` is the
coordinate with the number `k + 1` in the usual numbering. -/
theorem mem_sphericalAssociahedron_iff {x : Fin n → ℝ} : x ∈ sphericalAssociahedron n ↔
    ∑ k, x k = ((n : ℝ) ^ 4 - n ^ 2) / 4 ∧
      ∑ k : Fin n, (2 * (k : ℝ) + 1) * x k = (6 * (n : ℝ) ^ 5 - 5 * n ^ 3 - n) / 30 ∧
        ∀ i j : ℕ, i + 2 ≤ j → j ≤ n → j - i < n → diagonalMinimum (j - i) ≤
          ∑ k ∈ {k : Fin n | i ≤ (k : ℕ) ∧ (k : ℕ) < j}, ((i : ℝ) + j - 2 * k - 1) * x k := by
  rw [← (staircaseFunctional_moments x).1, ← (staircaseFunctional_moments x).2]
  refine (spherical_mem_iff hn x).1.trans (and_congr_right fun _ => and_congr_right fun _ =>
    forall₃_congr fun i j h => ?_)
  rw [staircaseFunctional_diagonalForm (by omega)]

/-- The affine hull of `sphericalAssociahedron n` is given by the two equations. -/
theorem mem_affineSpan_sphericalAssociahedron_iff {x : Fin n → ℝ} :
    x ∈ affineSpan ℝ (sphericalAssociahedron n) ↔ ∑ k, x k = ((n : ℝ) ^ 4 - n ^ 2) / 4 ∧
      ∑ k : Fin n, (2 * (k : ℝ) + 1) * x k = (6 * (n : ℝ) ^ 5 - 5 * n ^ 3 - n) / 30 := by
  rw [← (staircaseFunctional_moments x).1, ← (staircaseFunctional_moments x).2]
  exact (spherical_mem_iff hn x).2

/-- **The facets of `parabolaAssociahedron n`** belong to the diagonals of the polygon. -/
theorem isFacet_parabolaAssociahedron_iff {F : Set (Fin n → ℝ)} :
    IsFacet (parabolaAssociahedron n) F ↔ ∃ i j, i + 2 ≤ j ∧ j ≤ n ∧ (i, j) ≠ (0, n) ∧
      F = {x ∈ parabolaAssociahedron n |
        ∑ k : Fin n, diagonalForm i j (k + 1) * x k = diagonalMinimum (j - i)} := by
  have h := isFacet_parabolaImage_iff hn (affineIndependent_unitPoint n)
    (fun i j => unitFunctional n (diagonalForm i j))
    (fun i j k h1 h2 h3 => unitFunctional_unitPoint (diagonalForm_zero (by omega)) h3) (F := F)
  simp only [unitFunctional_apply] at h
  exact h

/-- **The facets of `sphericalAssociahedron n`** belong to the diagonals of the polygon. -/
theorem isFacet_sphericalAssociahedron_iff {F : Set (Fin n → ℝ)} :
    IsFacet (sphericalAssociahedron n) F ↔ ∃ i j, i + 2 ≤ j ∧ j ≤ n ∧ (i, j) ≠ (0, n) ∧
      F = {x ∈ sphericalAssociahedron n | ∑ k ∈ {k : Fin n | i ≤ (k : ℕ) ∧ (k : ℕ) < j},
        ((i : ℝ) + j - 2 * k - 1) * x k = diagonalMinimum (j - i)} := by
  refine (isFacet_parabolaImage_iff hn (affineIndependent_staircasePoint n)
    (fun i j => staircaseFunctional n (diagonalForm i j)) (fun i j k h1 h2 h3 => by
      rw [staircaseFunctional_staircasePoint _ h3, diagonalForm_zero (by omega), sub_zero])
    (F := F)).trans (exists₂_congr fun i j => and_congr_right fun h => ?_)
  simp only [staircaseFunctional_diagonalForm (show i ≤ j by omega)]
  rfl

end Membership

/-! ### Values at the vertices -/

theorem unitFunctional_treeVector {H : ℕ → ℝ} (h0 : H 0 = 0) {t : BinaryTree Unit}
    (ht : t.numNodes + 1 = n) :
    unitFunctional n H (treeVector (unitPoint n) t 0) = treeVector H t 0 :=
  (map_treeVector _ _ _ _).trans
    (treeVector_congr fun _ _ h => unitFunctional_unitPoint h0 (by omega))

theorem staircaseFunctional_treeVector {H : ℕ → ℝ} (h0 : H 0 = 0) {t : BinaryTree Unit}
    (ht : t.numNodes + 1 = n) :
    staircaseFunctional n H (treeVector (staircasePoint n) t 0) = treeVector H t 0 :=
  (map_treeVector _ _ _ _).trans (treeVector_congr fun _ _ h => by
    rw [staircaseFunctional_staircasePoint _ (by omega), h0, sub_zero])

/-- The functional of the diagonal `(i, j)` is minimal at the vertices of `parabolaAssociahedron n`
whose triangulation contains the diagonal. -/
theorem sum_diagonalForm_mul_treeVector_eq_iff {i j : ℕ} (hij : i + 2 ≤ j) (hj : j ≤ n)
    {t : BinaryTree Unit} (ht : t.numNodes + 1 = n) :
    diagonalMinimum (j - i) ≤
        ∑ k : Fin n, diagonalForm i j (k + 1) * treeVector (unitPoint n) t 0 k ∧
      (∑ k : Fin n, diagonalForm i j (k + 1) * treeVector (unitPoint n) t 0 k =
        diagonalMinimum (j - i) ↔ (i, j) ∈ chords t 0) := by
  rw [← unitFunctional_apply, unitFunctional_treeVector (diagonalForm_zero (by omega)) ht]
  exact ⟨diagonalMinimum_le_treeVector hij (by omega),
    treeVector_diagonalForm_eq_iff hij (by omega)⟩

/-- The functional of the diagonal `(i, j)` is minimal at the vertices of `sphericalAssociahedron n`
whose triangulation contains the diagonal. -/
theorem sum_mul_treeVector_staircasePoint_eq_iff {i j : ℕ} (hij : i + 2 ≤ j) (hj : j ≤ n)
    {t : BinaryTree Unit} (ht : t.numNodes + 1 = n) :
    diagonalMinimum (j - i) ≤ ∑ k ∈ {k : Fin n | i ≤ (k : ℕ) ∧ (k : ℕ) < j},
        ((i : ℝ) + j - 2 * k - 1) * treeVector (staircasePoint n) t 0 k ∧
      (∑ k ∈ {k : Fin n | i ≤ (k : ℕ) ∧ (k : ℕ) < j},
        ((i : ℝ) + j - 2 * k - 1) * treeVector (staircasePoint n) t 0 k =
          diagonalMinimum (j - i) ↔ (i, j) ∈ chords t 0) := by
  rw [← staircaseFunctional_diagonalForm (by omega),
    staircaseFunctional_treeVector (diagonalForm_zero (by omega)) ht]
  exact ⟨diagonalMinimum_le_treeVector hij (by omega),
    treeVector_diagonalForm_eq_iff hij (by omega)⟩

/-! ### Properties of `sphericalAssociahedron` -/

theorem diagonalMinimum_two : diagonalMinimum 2 = 1 := by norm_num [diagonalMinimum, Nat.choose]

/-- The coordinates of the points of `sphericalAssociahedron n` decrease by at least one. -/
theorem add_one_le_of_mem_sphericalAssociahedron {x : Fin n → ℝ} (hx : x ∈ sphericalAssociahedron n)
    {k l : Fin n} (hkl : (l : ℕ) = k + 1) : x l + 1 ≤ x k := by
  have hn : 2 ≤ n := by have := l.2; omega
  have h := le_apply_of_mem_parabolaImage hn (staircaseFunctional n (diagonalForm k (k + 2)))
    (H := diagonalForm k (k + 2)) (fun i hi => by
      rw [staircaseFunctional_staircasePoint _ hi, diagonalForm_zero (by omega), sub_zero])
    (fun t ht => diagonalMinimum_le_treeVector (i := k) (j := k + 2) le_rfl
      (by have := l.2; omega)) hx
  rw [staircaseFunctional_diagonalForm (by omega), show (k : ℕ) + 2 - k = 2 by omega,
    diagonalMinimum_two] at h
  have hs : (univ.filter fun c : Fin n => (k : ℕ) ≤ c ∧ (c : ℕ) < k + 2) = {k, l} := by
    ext c
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, Fin.ext_iff]
    omega
  have hkl' : k ≠ l := fun h => by rw [h] at hkl; omega
  rw [hs, sum_pair hkl', hkl] at h
  push_cast at h
  linarith

theorem parabolaArea_ge_one {x : ℕ × ℕ × ℕ} (h1 : x.1 < x.2.1) (h2 : x.2.1 < x.2.2) :
    1 ≤ parabolaArea x := by
  obtain ⟨z, hz⟩ := exists_parabolaArea_eq x
  have h := parabolaArea_pos h1 h2
  rw [hz] at h ⊢
  have h3 : (0 : ℤ) < z := by exact_mod_cast h
  exact_mod_cast h3

/-- The coordinates of the points of `sphericalAssociahedron n` are at least one. -/
theorem one_le_of_mem_sphericalAssociahedron (hn : 2 ≤ n) {x : Fin n → ℝ}
    (hx : x ∈ sphericalAssociahedron n) (k : Fin n) : 1 ≤ x k := by
  refine le_apply_of_mem_parabolaImage hn (LinearMap.proj k : (Fin n → ℝ) →ₗ[ℝ] ℝ)
    (H := fun i => if (k : ℕ) < i then 1 else 0) (fun i _ => rfl) (fun t ht => ?_) hx
  cases t with
  | nil =>
    rw [BinaryTree.numNodes] at ht
    omega
  | node _ l r =>
    have hnn (i : ℕ) : (0 : ℝ) ≤ if (k : ℕ) < i then 1 else 0 := by split_ifs <;> simp
    have hpos (s : BinaryTree Unit) (a : ℕ) :
        0 ≤ treeVector (fun i => if (k : ℕ) < i then (1 : ℝ) else 0) s a :=
      sum_nonneg fun x hx => by
      have := le_of_mem_triangles hx
      exact mul_nonneg (parabolaArea_pos this.2.1 this.2.2.1).le
        (add_nonneg (add_nonneg (hnn _) (hnn _)) (hnn _))
    rw [BinaryTree.numNodes] at ht
    have h1 := parabolaArea_ge_one (x := (0, 0 + l.numNodes + 1, 0 + l.numNodes + r.numNodes + 2))
      (by simp only; omega) (by simp only; omega)
    have h2 : (k : ℕ) < 0 + l.numNodes + r.numNodes + 2 := by have := k.2; omega
    rw [treeVector_node]
    simp only [h2, ite_true, smul_eq_mul]
    nlinarith [hpos l 0, hpos r (0 + l.numNodes + 1), hnn 0, hnn (0 + l.numNodes + 1)]

/-- The vectors of the trees have integral coordinates. -/
theorem exists_treeVector_eq_intCast (t : BinaryTree Unit) (a : ℕ) (k : Fin n) :
    ∃ z : ℤ, treeVector (staircasePoint n) t a k = z := by
  choose z hz using exists_parabolaArea_eq
  refine ⟨∑ x ∈ triangles t a, z x * ((if (k : ℕ) < x.1 then 1 else 0) +
    (if (k : ℕ) < x.2.1 then 1 else 0) + if (k : ℕ) < x.2.2 then 1 else 0), ?_⟩
  rw [treeVector, Finset.sum_apply]
  push_cast
  exact sum_congr rfl fun x _ => by rw [← hz]; rfl

/-- **The vertices lie on a sphere around the origin.** -/
theorem sum_sq_treeVector_staircasePoint {t : BinaryTree Unit} (ht : t.numNodes + 1 = n) :
    ∑ k, treeVector (staircasePoint n) t 0 k ^ 2 =
      (n + 1).choose 3 * (30 * (n : ℝ) ^ 4 - 33 * n ^ 2 + 2) / 70 := by
  have h := treeVector_staircase_dotProduct (n := n) t 0 (by omega)
  have h1 : (t.numNodes : ℝ) + 1 = n := by exact_mod_cast ht
  rw [h1, Nat.cast_zero, zero_mul, zero_div, add_zero, ← cast_choose_three] at h
  rw [← h, dotProduct]
  exact sum_congr rfl fun k _ => sq _

theorem sum_sq_eq_of_mem_extremePoints_sphericalAssociahedron (hn : 2 ≤ n) {v : Fin n → ℝ}
    (hv : v ∈ (sphericalAssociahedron n).extremePoints ℝ) :
    ∑ k, v k ^ 2 = (n + 1).choose 3 * (30 * (n : ℝ) ^ 4 - 33 * n ^ 2 + 2) / 70 := by
  obtain ⟨t, ht, rfl⟩ :=
    (bijOn_treeVector_extremePoints hn (affineIndependent_staircasePoint n)).surjOn hv
  exact sum_sq_treeVector_staircasePoint ht

/-! ### Fiber polytopes -/

/-- The image of the secondary polytope of the polygon is a multiple of the fiber polytope. -/
theorem parabolaImage_eq_smul_fiberPolytope {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (hn : 2 ≤ n) {p : ℕ → V} (π : V →ₗ[ℝ] Plane)
    (hπ : ∀ i ≤ n, π (p i) = parabola i) : parabolaImage n p = (3 * ((n + 1).choose 3 : ℝ)) •
      FiberPolytopes.fiberPolytope volume (convexHull ℝ (range fun i : Fin (n + 1) => p i)) π := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [parabolaImage, secondaryImage_eq_smul_fiberPolytope
    (a := parabolaPoints (m + 1)) (π := π) volume
    (fun i : Fin (m + 1 + 1) => hπ i (Nat.lt_succ_iff.1 i.2))
    ((isConvexPolygon_parabolaPoints m).affineSpan_eq_top (by omega)),
    volume_real_convexHull_parabolaPoints hn, finrank_euclideanSpace_fin]
  norm_num

end TopComb.Polytopes

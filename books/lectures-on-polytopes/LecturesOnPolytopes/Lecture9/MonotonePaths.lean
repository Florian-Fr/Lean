module

public import LecturesOnPolytopes.Lecture0.Permutahedra
public import TopComb.FiberPolytopes.Cube

/-!
# Lecture 9: the permutahedron as a monotone path polytope

G. M. Ziegler, *Lectures on Polytopes*, Example 9.8, pp. 301–304.

The monotone path polytope of the unit cube for the sum of the coordinates is the fiber polytope of
the projection `coordSum n : ℝ^n → ℝ`, which maps the cube to the interval `[0, n]`. The
permutahedron `permutahedron n` with the coordinates `1, …, n` is introduced in Example 0.10.
-/

public section

open MeasureTheory Set TopComb.Polytopes TopComb.FiberPolytopes

namespace LecturesOnPolytopes

variable {n : ℕ}

theorem mem_fiberPolytope_cube (hn : 1 ≤ n) {x : Fin n → ℝ} :
    x ∈ fiberPolytope volume (Icc 0 1) (coordSum n) ↔
      (fun i => n * x i - 1 / 2) ∈ permutohedron n := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.1 hn)
  rw [fiberPolytope_cube]
  constructor
  · rintro ⟨y, hy, rfl⟩
    convert hy using 1
    funext i
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    field_simp
    ring
  · intro h
    refine ⟨_, h, ?_⟩
    funext i
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    field_simp
    ring

private theorem sum_val_eq (n : ℕ) : ∑ i : Fin n, ((i : ℕ) : ℝ) = n * (n - 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, ih]
    push_cast
    ring

/-- **Example 9.8** (pp. 301–303). For `n ≥ 1` the monotone path polytope of the cube `[0, 1]^n` for
the sum of the coordinates is the image of the permutahedron under the map
`x ↦ (1 + 1 / (2 n)) (1, …, 1) - (1 / n) x`. -/
theorem example_9_8 (hn : 1 ≤ n) :
    fiberPolytope volume (Icc 0 1) (coordSum n) =
      (fun x => fun i => (1 + 1 / (2 * n) : ℝ) - 1 / n * x i) '' permutahedron n := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.1 hn)
  -- the central symmetry of the permutohedron
  let L : (Fin n → ℝ) →ᵃ[ℝ] (Fin n → ℝ) :=
    AffineMap.const ℝ _ (fun _ => (n : ℝ)) - AffineMap.id ℝ _
  have hL : ∀ x, L x = fun i => n - x i := fun x => rfl
  have hsymm : L '' permutahedron n = permutohedron n := by
    rw [permutahedron, permutohedron, AffineMap.image_convexHull, ← range_comp]
    congr 1
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨σ, rfl⟩
      refine ⟨σ.trans Fin.revPerm, funext fun i => ?_⟩
      have := (σ i).2
      simp only [Function.comp_apply, hL, permutahedronVertex, permPoint, Equiv.trans_apply,
        Fin.revPerm_apply, Fin.val_rev]
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    · rintro _ ⟨σ, rfl⟩
      refine ⟨σ.trans Fin.revPerm, funext fun i => ?_⟩
      have := (σ i).2
      simp only [Function.comp_apply, hL, permutahedronVertex, permPoint, Equiv.trans_apply,
        Fin.revPerm_apply, Fin.val_rev]
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
  rw [fiberPolytope_cube, ← hsymm, image_image]
  refine image_congr fun x _ => funext fun i => ?_
  rw [hL]
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  field_simp
  ring

/-- **Example 9.8, inequalities** (p. 304). For `n ≥ 1` the monotone path polytope of the cube
`[0, 1]^n` for the sum of the coordinates is the set of the vectors `x` with `∑ x_i = n / 2` and
`∑_{i ∈ A} x_i ≤ |A| (2 n - |A|) / (2 n)` for all proper nonempty sets `A` of coordinates. -/
theorem example_9_8_inequalities (hn : 1 ≤ n) :
    fiberPolytope volume (Icc 0 1) (coordSum n) =
      {x : Fin n → ℝ | ∑ i, x i = n / 2 ∧ ∀ A : Finset (Fin n), A.Nonempty → A ≠ Finset.univ →
        ∑ i ∈ A, x i ≤ (A.card : ℝ) * (2 * n - A.card) / (2 * n)} := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hbound : ∀ A : Finset (Fin n), permBound A = (A.card : ℝ) * (A.card - 1) / 2 := by
    intro A
    rw [permBound, ← sum_val_eq, Nat.cast_sum, Finset.sum_range]
  ext x
  rw [mem_fiberPolytope_cube hn, mem_permutohedron_iff, sum_val_eq]
  have hsum : ∀ A : Finset (Fin n), ∑ i ∈ A, (n * x i - 1 / 2) = n * ∑ i ∈ A, x i - A.card / 2 := by
    intro A
    rw [Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    ring
  simp_rw [hsum, hbound]
  rw [Finset.card_univ, Fintype.card_fin]
  have h1 : (n * ∑ i, x i - n / 2 = n * ((n : ℝ) - 1) / 2) ↔ ∑ i, x i = n / 2 := by
    constructor
    · intro h
      have h2 : (n : ℝ) * ∑ i, x i = n * (n / 2) := by linarith
      exact mul_left_cancel₀ hn0.ne' h2
    · intro h
      rw [h]
      ring
  rw [h1, mem_ofPred_eq]
  refine and_congr_right fun hx => ?_
  have hcompl : ∀ A : Finset (Fin n), ((Aᶜ).card : ℝ) = n - A.card := by
    intro A
    rw [Finset.card_compl, Fintype.card_fin, Nat.cast_sub (by
      simpa using Finset.card_le_univ A)]
  have key : ∀ A : Finset (Fin n),
      ((Aᶜ).card : ℝ) * ((Aᶜ).card - 1) / 2 ≤ n * ∑ i ∈ Aᶜ, x i - (Aᶜ).card / 2 ↔
        ∑ i ∈ A, x i ≤ (A.card : ℝ) * (2 * n - A.card) / (2 * n) := by
    intro A
    have h2 : ∑ i ∈ Aᶜ, x i = n / 2 - ∑ i ∈ A, x i := by
      rw [← hx, ← Finset.sum_add_sum_compl A]
      ring
    rw [h2, hcompl, le_div_iff₀ (by positivity)]
    constructor <;> intro h <;> nlinarith
  constructor
  · intro h A _ _
    exact (key A).1 (h Aᶜ)
  · intro h A
    have h3 := key Aᶜ
    rw [compl_compl] at h3
    refine h3.2 ?_
    rcases Aᶜ.eq_empty_or_nonempty with he | hne
    · rw [he]
      simp
    · by_cases hu : Aᶜ = Finset.univ
      · rw [hu, hx, Finset.card_univ, Fintype.card_fin]
        refine le_of_eq ?_
        field_simp
        ring
      · exact h _ hne hu

end LecturesOnPolytopes

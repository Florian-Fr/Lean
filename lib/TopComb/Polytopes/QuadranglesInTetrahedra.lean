module

public import Mathlib.Analysis.Convex.Combination
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.Analysis.Normed.Module.Basic

/-!
# Two quadrangles in a tetrahedron

* `TopComb.Polytopes.mem_convexHull_of_coplanar`: let `a, b, c, d` be the vertices of a tetrahedron
  and let `p, q` be two points in its interior such that `b, c, p, q` lie in a plane and `a, d, p,
  q` lie in a plane. **Then one of the points `p`, `q` lies in the triangle of `b`, `c` and the
  other point.** So `b, c, q, p` and `d, a, p, q` cannot both be the vertices of convex quadrangles.

## References

* D. W. Barnette, *Two "simple" 3-spheres*, Discrete Math. 67 (1987), 97–99.
* G. M. Ziegler, *Lectures on Polytopes*, Example 5.12.
-/

@[expose] public section

open Set

namespace TopComb.Polytopes

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Coefficients of a vanishing affine combination of affinely independent points. -/
private theorem coeff_eq_zero {v : Fin 4 → E} (hv : AffineIndependent ℝ v) {w : Fin 4 → ℝ}
    (h0 : w 0 + w 1 + w 2 + w 3 = 0) (h : w 0 • v 0 + w 1 • v 1 + w 2 • v 2 + w 3 • v 3 = 0) :
    ∀ i, w i = 0 := fun i =>
  affineIndependent_iff.1 hv Finset.univ w (by rw [Fin.sum_univ_four]; exact h0)
    (by rw [Fin.sum_univ_four]; exact h) i (Finset.mem_univ i)

/-- Four affinely dependent points have a vanishing affine combination. -/
private theorem exists_coeff {v : Fin 4 → E} (hv : ¬ AffineIndependent ℝ v) :
    ∃ w : Fin 4 → ℝ, w 0 + w 1 + w 2 + w 3 = 0 ∧
      w 0 • v 0 + w 1 • v 1 + w 2 • v 2 + w 3 • v 3 = 0 ∧ ∃ i, w i ≠ 0 := by
  rw [affineIndependent_iff_of_fintype] at hv
  push Not at hv
  obtain ⟨w, h1, h2, h3⟩ := hv
  rw [Finset.weightedVSub_eq_linear_combination _ h1, Fin.sum_univ_four] at h2
  rw [Fin.sum_univ_four] at h1
  exact ⟨w, h1, h2, h3⟩

/-- If `v 0`, `v 1`, `p`, `q` lie in a plane, then the coefficients of `p` and `q` at `v 2` and
`v 3` are proportional. -/
private theorem exists_ratio {v : Fin 4 → E} (hv : AffineIndependent ℝ v) {w u : Fin 4 → ℝ}
    (hw : ∀ i, 0 < w i) (hu : ∀ i, 0 < u i) (hw1 : w 0 + w 1 + w 2 + w 3 = 1)
    (hu1 : u 0 + u 1 + u 2 + u 3 = 1) {p q : E}
    (hp : p = w 0 • v 0 + w 1 • v 1 + w 2 • v 2 + w 3 • v 3)
    (hq : q = u 0 • v 0 + u 1 • v 1 + u 2 • v 2 + u 3 • v 3)
    (h : ¬ AffineIndependent ℝ ![v 0, v 1, p, q]) :
    ∃ s > 0, u 2 = s * w 2 ∧ u 3 = s * w 3 := by
  obtain ⟨z, h1, h2, i, hi⟩ := exists_coeff h
  simp only [Matrix.cons_val] at h2
  have h3 := coeff_eq_zero hv (w := ![z 0 + z 2 * w 0 + z 3 * u 0, z 1 + z 2 * w 1 + z 3 * u 1,
    z 2 * w 2 + z 3 * u 2, z 2 * w 3 + z 3 * u 3]) (by
      simp only [Matrix.cons_val]
      linear_combination h1 + z 2 * hw1 + z 3 * hu1) (by
      simp only [Matrix.cons_val]
      rw [← h2, hp, hq]
      module)
  have e0 := h3 0
  have e1 := h3 1
  have e2 := h3 2
  have e3 := h3 3
  simp only [Matrix.cons_val] at e0 e1 e2 e3
  have hz3 : z 3 ≠ 0 := by
    intro h0
    have h4 : z 2 = 0 := by
      rw [h0, zero_mul, add_zero] at e2
      exact (mul_eq_zero.1 e2).resolve_right (hw 2).ne'
    rw [h0, h4] at e0 e1
    refine hi ?_
    fin_cases i
    · simpa using e0
    · simpa using e1
    · exact h4
    · exact h0
  refine ⟨-z 2 / z 3, ?_, ?_, ?_⟩
  · have h4 : u 2 = -z 2 / z 3 * w 2 := by
      field_simp
      linarith
    exact pos_of_mul_pos_left (h4 ▸ hu 2) (hw 2).le
  · field_simp
    linarith
  · field_simp
    linarith

/-- A point of a triangle, given by its barycentric coordinates. -/
private theorem mem_triangle {x y z : E} {α β γ : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    (h : α + β + γ = 1) : α • x + β • y + γ • z ∈ convexHull ℝ {x, y, z} := by
  have hx : x ∈ convexHull ℝ {x, y, z} := subset_convexHull ℝ _ (by simp)
  have hy : y ∈ convexHull ℝ {x, y, z} := subset_convexHull ℝ _ (by simp)
  have hz : z ∈ convexHull ℝ {x, y, z} := subset_convexHull ℝ _ (by simp)
  have h1 := (convex_convexHull ℝ {x, y, z}).sum_mem (t := Finset.univ) (w := ![α, β, γ])
    (z := ![x, y, z]) (by intro i _; fin_cases i <;> simpa) (by simp [Fin.sum_univ_three, h])
    (by intro i _; fin_cases i <;> simpa)
  simpa [Fin.sum_univ_three] using h1

/-- **Two quadrangles in a tetrahedron.** Let `a, b, c, d` be affinely independent, let `p` and `q`
be combinations of them with positive coefficients of sum `1`. If `b, c, p, q` lie in a plane and
`a, d, p, q` lie in a plane, then `q` lies in the triangle `b, c, p` or `p` lies in the triangle
`b, c, q`. -/
theorem mem_convexHull_of_coplanar {a b c d p q : E} (hv : AffineIndependent ℝ ![b, c, a, d])
    {w u : Fin 4 → ℝ} (hw : ∀ i, 0 < w i) (hu : ∀ i, 0 < u i) (hw1 : w 0 + w 1 + w 2 + w 3 = 1)
    (hu1 : u 0 + u 1 + u 2 + u 3 = 1) (hp : p = w 0 • b + w 1 • c + w 2 • a + w 3 • d)
    (hq : q = u 0 • b + u 1 • c + u 2 • a + u 3 • d) (h₁ : ¬ AffineIndependent ℝ ![b, c, p, q])
    (h₂ : ¬ AffineIndependent ℝ ![a, d, p, q]) :
    q ∈ convexHull ℝ {b, c, p} ∨ p ∈ convexHull ℝ {b, c, q} := by
  obtain ⟨s, hs, hs2, hs3⟩ := exists_ratio hv hw hu hw1 hu1 hp hq h₁
  have hv' : AffineIndependent ℝ ![a, d, b, c] := by
    have := (affineIndependent_equiv (finRotate 4 * finRotate 4)).2 hv
    convert this using 1
    ext i
    fin_cases i <;> rfl
  obtain ⟨t, ht, ht2, ht3⟩ := exists_ratio hv' (w := ![w 2, w 3, w 0, w 1])
    (u := ![u 2, u 3, u 0, u 1]) (by intro i; fin_cases i <;> simp [hw])
    (by intro i; fin_cases i <;> simp [hu]) (by simp only [Matrix.cons_val]; linarith)
    (by simp only [Matrix.cons_val]; linarith) (p := p) (q := q)
    (by simp only [Matrix.cons_val]; rw [hp]; abel) (by simp only [Matrix.cons_val]; rw [hq]; abel)
    h₂
  simp only [Matrix.cons_val] at ht2 ht3
  rcases le_total s t with h | h
  · left
    have h3 : q = ((t - s) * w 0) • b + ((t - s) * w 1) • c + s • p := by
      rw [hq, hp, hs2, hs3, ht2, ht3]
      module
    rw [h3]
    exact mem_triangle (mul_nonneg (sub_nonneg.2 h) (hw 0).le)
      (mul_nonneg (sub_nonneg.2 h) (hw 1).le) hs.le (by
        rw [hs2, hs3, ht2, ht3] at hu1
        linear_combination hu1 - s * hw1)
  · right
    have h3 : p = ((s - t) / s * w 0) • b + ((s - t) / s * w 1) • c + s⁻¹ • q := by
      rw [hq, hp, hs2, hs3, ht2, ht3]
      match_scalars <;> field_simp <;> ring
    rw [h3]
    refine mem_triangle (mul_nonneg (div_nonneg (sub_nonneg.2 h) hs.le) (hw 0).le)
      (mul_nonneg (div_nonneg (sub_nonneg.2 h) hs.le) (hw 1).le) (inv_nonneg.2 hs.le) ?_
    rw [hs2, hs3, ht2, ht3] at hu1
    field_simp
    linear_combination s * hw1 - hu1

end TopComb.Polytopes

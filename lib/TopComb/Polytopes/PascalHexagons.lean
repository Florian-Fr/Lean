module

public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import TopComb.Convex.ProjectiveMap
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# Pascal's theorem as a determinant identity

A set `S` of points of a plane lies on a conic if there is a quadratic form `q` on the vectors
`(x, t)`, not zero on the span of the vectors `(x, 1)`, `x ∈ S`, with `q (x, 1) = 0` for all
`x ∈ S`. This does not change under projective transformations.

Let `u₁, …, u₆` be vectors of a three-dimensional space, and let the lines of opposite sides of the
hexagon meet in `p₁`, `p₂` and `p₃`. In the coordinates of the basis `u₁, u₃, u₅` the determinant of
the points `p₁, p₂, p₃` is the negative of the determinant of the values of the three monomials
`y z`, `z x`, `x y` at `u₂, u₄, u₆`. So the three points are on a line if and only if the six points
are on a conic. The direction that is used for polytopes is stated: if the points are on a line,
then there is a conic (the theorem of Braikenridge and Maclaurin, the converse of Pascal's theorem).

## Main definitions

* `LiesOnConic S`: the points of `S` are on a conic.

## Main results

* `pascal_det`: the identity of the two determinants.
* `exists_quadraticForm_of_collinear`: six vectors whose opposite sides meet in a plane different
  from the span of the vectors are zeros of a quadratic form.
* `LiesOnConic.of_projectiveMap`: invariance under projective maps.

## References

* G. M. Ziegler, *Lectures on Polytopes*, Springer, 1995, Example 6.23 and Exercise 6.27.
-/

@[expose] public section

open Submodule

namespace TopComb.Polytopes

variable {V E F : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup E] [Module ℝ E]
  [AddCommGroup F] [Module ℝ F]

/-! ### Conics -/

/-- The points of the set `S` lie on a conic: there is a quadratic form `q` on `E × ℝ` with
`q (x, 1) = 0` for all `x ∈ S` that does not vanish on the span of the vectors `(x, 1)`. For sets
that span a plane this is the usual notion; pairs of lines are included. -/
def LiesOnConic (S : Set E) : Prop :=
  ∃ q : QuadraticForm ℝ (E × ℝ), (∀ x ∈ S, q (x, 1) = 0) ∧
    ∃ w ∈ span ℝ ((fun x => (x, (1 : ℝ))) '' S), q w ≠ 0

/-- **Projective invariance**: if the images of the points of `S` under an admissible projective map
lie on a conic, then the points of `S` lie on a conic. -/
theorem LiesOnConic.of_projectiveMap {S : Set E} {T : E × ℝ →ₗ[ℝ] F × ℝ}
    (h : LiesOnConic (projectiveMap T '' S)) (hT : S ⊆ projectiveDomain T) : LiesOnConic S := by
  obtain ⟨q, h0, w, hw, hqw⟩ := h
  have h1 : span ℝ ((fun x => (x, (1 : ℝ))) '' (projectiveMap T '' S)) ≤
      (span ℝ ((fun x => (x, (1 : ℝ))) '' S)).map T := by
    rw [span_le]
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    refine ⟨(projectiveDenom T x)⁻¹ • (x, 1), smul_mem _ _ (subset_span ⟨x, hx, rfl⟩), ?_⟩
    rw [map_smul, map_prod_one (ne_of_gt (hT hx)), inv_smul_smul₀ (ne_of_gt (hT hx))]
  obtain ⟨z, hz, rfl⟩ := h1 hw
  refine ⟨q.comp T, fun x hx => ?_, z, hz, hqw⟩
  rw [QuadraticMap.comp_apply, map_prod_one (ne_of_gt (hT hx)), QuadraticMap.map_smul,
    h0 _ ⟨x, hx, rfl⟩, smul_zero]

/-! ### The determinant identity -/

/-- **Pascal's theorem as a determinant identity.** The rows of the first matrix are the points
where opposite sides of the hexagon `e₁, (x₂, y₂, z₂), e₂, (x₄, y₄, z₄), e₃, (x₆, y₆, z₆)` meet; the
rows of the second matrix are the values of the monomials `y z`, `z x`, `x y`. -/
theorem pascal_det (x₂ y₂ z₂ x₄ y₄ z₄ x₆ y₆ z₆ : ℝ) :
    (!![y₂ * x₄, y₂ * y₄, z₂ * y₄; x₂ * x₆, x₂ * y₆, z₂ * x₆; x₄ * z₆, z₄ * y₆, z₄ * z₆]).det =
      -(!![y₂ * z₂, z₂ * x₂, x₂ * y₂; y₄ * z₄, z₄ * x₄, x₄ * y₄;
        y₆ * z₆, z₆ * x₆, x₆ * y₆]).det := by
  simp [Matrix.det_fin_three]
  ring

/-- **Six vectors on a conic** (the converse of Pascal's theorem). Let `u₁, u₃, u₅` be a basis of
the span of the vectors `u₁, …, u₆`, and let `α` be a functional that is not zero on it. If `α` is
zero at the vectors that are in the spans of two opposite sides, then the six vectors are zeros of a
quadratic form that is not zero on their span. -/
theorem exists_quadraticForm_of_collinear {u : Fin 6 → V}
    (hu : LinearIndependent ℝ ![u 0, u 2, u 4])
    (hspan : ∀ i, u i ∈ span ℝ {u 0, u 2, u 4}) (α : V →ₗ[ℝ] ℝ) (hα : ∃ i, α (u i) ≠ 0)
    (h1 : ∀ x ∈ span ℝ {u 0, u 1}, x ∈ span ℝ {u 3, u 4} → α x = 0)
    (h2 : ∀ x ∈ span ℝ {u 1, u 2}, x ∈ span ℝ {u 4, u 5} → α x = 0)
    (h3 : ∀ x ∈ span ℝ {u 2, u 3}, x ∈ span ℝ {u 5, u 0} → α x = 0) :
    ∃ q : QuadraticForm ℝ V, (∀ i, q (u i) = 0) ∧ ∃ w ∈ span ℝ {u 0, u 2, u 4}, q w ≠ 0 := by
  -- the coordinate functionals
  obtain ⟨φ, hφ⟩ : ∃ φ : V →ₗ[ℝ] (Fin 3 → ℝ), ∀ i, φ (![u 0, u 2, u 4] i) = Pi.single i 1 := by
    obtain ⟨φ, hφ⟩ := (LinearMap.exists_extend
      ((Module.Basis.span hu).constr ℝ fun i => (Pi.single i 1 : Fin 3 → ℝ)))
    refine ⟨φ, fun i => ?_⟩
    have h := LinearMap.congr_fun hφ (Module.Basis.span hu i)
    rw [Module.Basis.constr_basis] at h
    rw [← h, LinearMap.comp_apply, Submodule.subtype_apply, Module.Basis.span_apply]
  have hφ0 : φ (u 0) = Pi.single 0 1 := hφ 0
  have hφ2 : φ (u 2) = Pi.single 1 1 := hφ 1
  have hφ4 : φ (u 4) = Pi.single 2 1 := hφ 2
  have key : ∀ x ∈ span ℝ {u 0, u 2, u 4}, x = φ x 0 • u 0 + φ x 1 • u 2 + φ x 2 • u 4 := by
    intro x hx
    obtain ⟨a, b, c, rfl⟩ := mem_span_triple.1 hx
    simp [hφ0, hφ2, hφ4]
  have k1 := key _ (hspan 1)
  have k3 := key _ (hspan 3)
  have k5 := key _ (hspan 5)
  set x₂ := φ (u 1) 0
  set y₂ := φ (u 1) 1
  set z₂ := φ (u 1) 2
  set x₄ := φ (u 3) 0
  set y₄ := φ (u 3) 1
  set z₄ := φ (u 3) 2
  set x₆ := φ (u 5) 0
  set y₆ := φ (u 5) 1
  set z₆ := φ (u 5) 2
  -- the three points of intersection
  have a1 : α ((y₂ * x₄) • u 0 + (y₂ * y₄) • u 2 + (z₂ * y₄) • u 4) = 0 := by
    refine h1 _ (mem_span_pair.2 ⟨y₂ * x₄ - y₄ * x₂, y₄, ?_⟩)
      (mem_span_pair.2 ⟨y₂, z₂ * y₄ - y₂ * z₄, ?_⟩)
    · rw [k1]; module
    · rw [k3]; module
  have a2 : α ((x₂ * x₆) • u 0 + (x₂ * y₆) • u 2 + (z₂ * x₆) • u 4) = 0 := by
    refine h2 _ (mem_span_pair.2 ⟨x₆, x₂ * y₆ - x₆ * y₂, ?_⟩)
      (mem_span_pair.2 ⟨z₂ * x₆ - x₂ * z₆, x₂, ?_⟩)
    · rw [k1]; module
    · rw [k5]; module
  have a3 : α ((x₄ * z₆) • u 0 + (z₄ * y₆) • u 2 + (z₄ * z₆) • u 4) = 0 := by
    refine h3 _ (mem_span_pair.2 ⟨z₄ * y₆ - z₆ * y₄, z₆, ?_⟩)
      (mem_span_pair.2 ⟨z₄, x₄ * z₆ - z₄ * x₆, ?_⟩)
    · rw [k3]; module
    · rw [k5]; module
  simp only [map_add, map_smul, smul_eq_mul] at a1 a2 a3
  -- the determinant is zero
  have hdet : (!![y₂ * x₄, y₂ * y₄, z₂ * y₄; x₂ * x₆, x₂ * y₆, z₂ * x₆;
      x₄ * z₆, z₄ * y₆, z₄ * z₆]).det = 0 := by
    refine Matrix.exists_mulVec_eq_zero_iff.1 ⟨![α (u 0), α (u 2), α (u 4)], fun h0 => ?_, ?_⟩
    · obtain ⟨i, hi⟩ := hα
      apply hi
      have e0 : α (u 0) = 0 := congrFun h0 0
      have e2 : α (u 2) = 0 := congrFun h0 1
      have e4 : α (u 4) = 0 := congrFun h0 2
      rw [key _ (hspan i)]
      simp [e0, e2, e4]
    · funext i
      fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> linarith
  rw [pascal_det, neg_eq_zero] at hdet
  obtain ⟨c, hc0, hc⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  have c1 : y₂ * z₂ * c 0 + z₂ * x₂ * c 1 + x₂ * y₂ * c 2 = 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun hc 0
  have c2 : y₄ * z₄ * c 0 + z₄ * x₄ * c 1 + x₄ * y₄ * c 2 = 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun hc 1
  have c3 : y₆ * z₆ * c 0 + z₆ * x₆ * c 1 + x₆ * y₆ * c 2 = 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun hc 2
  -- the quadratic form
  let f : Fin 3 → V →ₗ[ℝ] ℝ := fun i => LinearMap.proj i ∘ₗ φ
  let q : QuadraticForm ℝ V := c 0 • QuadraticMap.linMulLin (f 1) (f 2) +
    c 1 • QuadraticMap.linMulLin (f 2) (f 0) + c 2 • QuadraticMap.linMulLin (f 0) (f 1)
  have hq : ∀ x, q x = c 0 * (φ x 1 * φ x 2) + c 1 * (φ x 2 * φ x 0) + c 2 * (φ x 0 * φ x 1) :=
    fun _ => rfl
  refine ⟨q, fun i => ?_, ?_⟩
  · rw [hq]
    fin_cases i
    · simp [hφ0]
    · change c 0 * (y₂ * z₂) + c 1 * (z₂ * x₂) + c 2 * (x₂ * y₂) = 0
      linarith
    · simp [hφ2]
    · change c 0 * (y₄ * z₄) + c 1 * (z₄ * x₄) + c 2 * (x₄ * y₄) = 0
      linarith
    · simp [hφ4]
    · change c 0 * (y₆ * z₆) + c 1 * (z₆ * x₆) + c 2 * (x₆ * y₆) = 0
      linarith
  · obtain ⟨i, hi⟩ : ∃ i, c i ≠ 0 := by
      by_contra! h
      exact hc0 (funext h)
    fin_cases i
    · exact ⟨u 2 + u 4, mem_span_triple.2 ⟨0, 1, 1, by module⟩, by simpa [hq, hφ2, hφ4] using hi⟩
    · exact ⟨u 0 + u 4, mem_span_triple.2 ⟨1, 0, 1, by module⟩, by simpa [hq, hφ0, hφ4] using hi⟩
    · exact ⟨u 0 + u 2, mem_span_triple.2 ⟨1, 1, 0, by module⟩, by simpa [hq, hφ0, hφ2] using hi⟩

/-- The values of a quadratic form at the linear combinations of three vectors. -/
theorem quadraticForm_combination (q : QuadraticForm ℝ V) (e₁ e₂ e₃ : V) (a b c : ℝ) :
    q (a • e₁ + b • e₂ + c • e₃) = a ^ 2 * q e₁ + b ^ 2 * q e₂ + c ^ 2 * q e₃ +
      a * b * QuadraticMap.polar q e₁ e₂ + a * c * QuadraticMap.polar q e₁ e₃ +
        b * c * QuadraticMap.polar q e₂ e₃ := by
  have h : ∀ x y, q (x + y) = q x + q y + QuadraticMap.polar q x y := QuadraticMap.map_add q
  rw [h, h, QuadraticMap.polar_add_left]
  simp only [QuadraticMap.map_smul, QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_right,
    smul_eq_mul]
  ring

end TopComb.Polytopes

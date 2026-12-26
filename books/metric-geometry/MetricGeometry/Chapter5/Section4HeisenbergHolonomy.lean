module

public import TopComb.HeisenbergGroup.Holonomy
public import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# Chapter 5, Section 4: lifts, holonomy groups and the curvature form

D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, Section 5.4.3, pp. 188–191:
Exercises 5.4.12–5.4.16.

The base is a normed space `E` and the fibre is `ℝ`. The distribution on `E × ℝ` is given by linear
forms `α x : E → ℝ`: the horizontal vectors at `(x, z)` are the vectors `(v, α x v)`. It is
invariant under the translations of the fibre. The example of the book, with the planes spanned by
`(1, 0, 0)` and `(0, 1, x)`, has the base `ℂ` and the form `x dy`
(`TopComb.HeisenbergGroup.areaConnection`). Paths are piecewise continuously differentiable, and an
admissible path is horizontal at almost all times (`TopComb.HeisenbergGroup.IsHorizontalLift`).
-/

@[expose] public section

open Set TauCeti TopComb.HeisenbergGroup TopComb.CarnotCaratheodory TopComb.LengthStructures
open MeasureTheory TopologicalSpace
open scoped Manifold

namespace MetricGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {α : E → E →L[ℝ] ℝ}

/-! ### Lifts -/

/-- **The example** (p. 188): a vector `(x', y', z')` at a point over `(x, y)` is in the plane
spanned by `(1, 0, 0)` and `(0, 1, x)` if and only if `z' = x y'`. -/
theorem mem_span_iff_horizontal (w v : ℂ) (s : ℝ) :
    (v.re, v.im, s) ∈ Submodule.span ℝ {((1, 0, 0) : ℝ × ℝ × ℝ), (0, 1, w.re)} ↔
      s = areaConnection w v := by
  rw [Submodule.mem_span_pair, areaConnection_apply]
  constructor
  · rintro ⟨a, b, h⟩
    simp only [Prod.smul_mk, smul_eq_mul, mul_one, mul_zero, Prod.mk_add_mk, add_zero, zero_add,
      Prod.mk.injEq] at h
    rw [← h.2.1, ← h.2.2, mul_comm]
  · rintro rfl
    exact ⟨v.re, v.im, by simp [mul_comm]⟩

/-- **Lifts of paths** (p. 189): for a path `γ` in the base and a point over `γ a` there is a lift
that starts at this point, and it is unique. -/
theorem existence_uniqueness_lift (hα : Continuous α) {γ : ℝ → E} {a b : ℝ}
    (hγ : IsPiecewiseC1 γ a b) (z : ℝ) :
    ∃ Γ, IsHorizontalLift α Γ γ a b ∧ Γ a = (γ a, z) ∧
      ∀ Γ', IsHorizontalLift α Γ' γ a b → Γ' a = (γ a, z) → EqOn Γ' Γ (Icc a b) := by
  have h : horizontalLift α γ a z a = (γ a, z) := by simp [horizontalLift]
  exact ⟨_, isHorizontalLift_horizontalLift hα hγ z, h,
    fun Γ' h1 h2 => h1.eqOn (isHorizontalLift_horizontalLift hα hγ z) (h2.trans h.symm)⟩

/-- **Lifts of smooth paths** (p. 189) are smooth if the distribution is smooth. -/
theorem smooth_lift (hα : ContDiff ℝ (⊤ : ℕ∞) α) {γ : ℝ → E} (hγ : ContDiff ℝ (⊤ : ℕ∞) γ)
    {a b : ℝ} {Γ : ℝ → E × ℝ} (h : IsHorizontalLift α Γ γ a b) :
    ContDiffOn ℝ (⊤ : ℕ∞) Γ (Icc a b) :=
  (contDiff_horizontalLift hα hγ a (Γ a).2).contDiffOn.congr h.eq_horizontalLift

/-! ### Holonomy groups -/

/-- **Exercise 5.4.12** (p. 189): for each path `γ` the map `G_γ`, that sends `z` to `z'` if the
lift of `γ` from `(γ a, z)` ends at `(γ b, z')`, is a diffeomorphism of the fibre. As a permutation
of the fibre it is `TopComb.HeisenbergGroup.holonomy α γ a b`. -/
theorem exercise_5_4_12 (hα : Continuous α) {γ : ℝ → E} {a b : ℝ} (hγ : IsPiecewiseC1 γ a b) :
    ∃ G : Diffeomorph 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ℝ ℝ (⊤ : ℕ∞), ∀ z z', G z = z' ↔
      ∃ Γ, IsHorizontalLift α Γ γ a b ∧ Γ a = (γ a, z) ∧ Γ b = (γ b, z') :=
  ⟨⟨holonomy α γ a b, (contDiff_holonomy α γ a b).1.contMDiff,
    (contDiff_holonomy α γ a b).2.contMDiff⟩, fun _ _ => holonomy_eq_iff hα hγ⟩

/-- **Exercise 5.4.13** (p. 189): the maps `G_γ` of the loops `γ : [0, 1] → B` at a point `p` form a
group of diffeomorphisms of the fibre. -/
theorem exercise_5_4_13 (hα : Continuous α) (p : E) :
    ∃ H : Subgroup (Equiv.Perm ℝ),
      (∀ G, G ∈ H ↔ ∃ γ, IsPiecewiseC1 γ 0 1 ∧ γ 0 = p ∧ γ 1 = p ∧ G = holonomy α γ 0 1) ∧
      ∀ G ∈ H, ContDiff ℝ (⊤ : ℕ∞) G ∧ ContDiff ℝ (⊤ : ℕ∞) G.symm := by
  refine ⟨holonomyGroup α hα p, fun G => mem_holonomyGroup_iff_unitInterval, ?_⟩
  rintro G ⟨γ, a, b, -, -, -, rfl⟩
  exact contDiff_holonomy α γ a b

/-- **Exercise 5.4.13** (p. 189), concatenation: if `ρ` runs through `γ` on `[a, b]` and through `σ`
on `[b, b + d - c]`, then `G_ρ` is the composition of `G_γ` and `G_σ`. -/
theorem exercise_5_4_13_concatenation (hα : Continuous α) {γ σ ρ : ℝ → E} {a b c d : ℝ}
    (hγ : IsPiecewiseC1 γ a b) (hσ : IsPiecewiseC1 σ c d) (h : γ b = σ c)
    (h1 : ∀ t ∈ Icc a b, ρ t = γ t) (h2 : ∀ t ∈ Icc b (b + d - c), ρ t = σ (t - b + c)) (z : ℝ) :
    holonomy α ρ a (b + d - c) z = holonomy α σ c d (holonomy α γ a b z) := by
  have h3 : EqOn ρ (concat γ σ b c) (Icc a (b + d - c)) := by
    intro t ht
    rcases le_or_gt t b with h4 | h4
    · rw [h1 t ⟨ht.1, h4⟩, concat, ite_eq_left h4]
    · rw [h2 t ⟨h4.le, ht.2⟩, concat, ite_eq_right h4.not_ge]
      exact congrArg σ (by ring)
  have h4 := DFunLike.congr_fun (holonomy_concat hα hγ hσ h) z
  rw [Equiv.Perm.mul_apply] at h4
  rw [← h4, holonomy_apply, holonomy_apply,
    transport_congr (by have := hγ.le; have := hσ.le; linarith) h3]

/-- **Exercise 5.4.14** (p. 189): for the example every map `G_γ` is a translation, by the integral
of `x dy` along `γ`. -/
theorem exercise_5_4_14 {γ : ℝ → ℂ} {a b : ℝ} (hγ : IsPiecewiseC1 γ a b) (z z' : ℝ) :
    (∃ Γ, IsHorizontalLift areaConnection Γ γ a b ∧ Γ a = (γ a, z) ∧ Γ b = (γ b, z')) ↔
      z' = z + ∫ t in a..b, (γ t).re * (deriv γ t).im := by
  rw [← holonomy_eq_iff (contDiff_areaConnection (n := 0)).continuous hγ, holonomy_apply, eq_comm]
  rfl

/-- **Holonomy groups at different points** (p. 189): a path `γ` from `p` to `q` gives an
isomorphism of the holonomy groups, the conjugation by `G_γ`. -/
theorem holonomyGroup_conjugation (hα : Continuous α) {γ : ℝ → E} {a b : ℝ}
    (hγ : IsPiecewiseC1 γ a b) : holonomyGroup α hα (γ b) =
      (holonomyGroup α hα (γ a)).map (MulAut.conj (holonomy α γ a b)).toMonoidHom := by
  ext G
  rw [Subgroup.mem_map]
  constructor
  · intro h
    refine ⟨(holonomy α γ a b)⁻¹ * G * holonomy α γ a b, ?_, by simp [mul_assoc]⟩
    rw [← conj_mem_holonomyGroup_iff hγ]
    simpa [mul_assoc] using h
  · rintro ⟨G, h, rfl⟩
    exact (conj_mem_holonomyGroup_iff hγ).2 h

/-- **Admissible paths and holonomy** (pp. 189–190): any two points can be connected by an
admissible path if and only if the holonomy group at a point `p` acts transitively on the fibre. -/
theorem joined_iff_holonomyGroup_transitive (hα : Continuous α) (p : E) :
    (∀ x y : E × ℝ, ∃ (Γ : ℝ → E × ℝ) (γ : ℝ → E) (a b : ℝ), IsHorizontalLift α Γ γ a b ∧
      Γ a = x ∧ Γ b = y) ↔ ∀ z z' : ℝ, ∃ G ∈ holonomyGroup α hα p, G z = z' :=
  forall_joined_iff hα p

/-! ### The curvature form -/

/-- **Exercise 5.4.15** (p. 190): there is a two-form `ω` on the base such that for all vector
fields `X`, `Y` on the base with the lifts `X̃`, `Ỹ` the vertical component of the bracket `[X̃, Ỹ]`
at a point over `x` is `ω(X(x), Y(x))`. The vertical component of `(v, s)` is `s - α x v`. -/
theorem exercise_5_4_15 (hα : Differentiable ℝ α) :
    ∃ ω : E → E [⋀^Fin 2]→L[ℝ] ℝ, ∀ X Y : E → E, Differentiable ℝ X → Differentiable ℝ Y →
      ∀ p : E × ℝ, vertical α p.1 (VectorField.lieBracket ℝ (fun q => (X q.1, α q.1 (X q.1)))
        (fun q => (Y q.1, α q.1 (Y q.1))) p) = ω p.1 ![X p.1, Y p.1] :=
  ⟨curvature α, fun _ _ hX hY p =>
    vertical_lieBracket_horizontalField (hα p.1) (hX p.1) (hY p.1)⟩

/-- **The curvature form of the example** (p. 191) is the standard area form. -/
theorem curvature_example (w u v : ℂ) :
    curvature areaConnection w ![u, v] = u.re * v.im - u.im * v.re :=
  curvature_areaConnection w u v

/-- **Exercise 5.4.16** (p. 190): let `γ` be a simple closed curve in the plane that is positively
oriented. Then `G_γ` is the translation by the integral of the curvature form over the region
bounded by `γ`. -/
theorem exercise_5_4_16 {α : ℂ → ℂ →L[ℝ] ℝ} (hα : ContDiff ℝ 1 α) {γ : ℝ → ℂ} {a b : ℝ}
    (hγ : IsPiecewiseC1 γ a b) (hab : a < b) (hclosed : γ a = γ b) (hinj : InjOn γ (Ico a b))
    (horient : Contour.jordanSign γ a b = 1) (z : ℝ) :
    holonomy α γ a b z = z + ∫ w in filledHull (γ '' Icc a b) \ γ '' Icc a b,
      curvature α w ![1, Complex.I] := by
  rw [holonomy_apply, transport_eq_integral_curvature hα hγ hab hclosed hinj, horient]
  simp

/-- **Exercise 5.4.16** (p. 190) for the example (p. 191): `G_γ` is the translation by the area of
the region bounded by `γ`. -/
theorem exercise_5_4_16_example {γ : ℝ → ℂ} {a b : ℝ} (hγ : IsPiecewiseC1 γ a b) (hab : a < b)
    (hclosed : γ a = γ b) (hinj : InjOn γ (Ico a b)) (horient : Contour.jordanSign γ a b = 1)
    (z : ℝ) : holonomy areaConnection γ a b z =
      z + volume.real (filledHull (γ '' Icc a b) \ γ '' Icc a b) := by
  rw [exercise_5_4_16 contDiff_areaConnection hγ hab hclosed hinj horient]
  simp [curvature_areaConnection]

end MetricGeometry

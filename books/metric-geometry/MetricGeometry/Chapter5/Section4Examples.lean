module

public import MetricGeometry.Chapter5.Section4ChowRashevsky
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Chapter 5, Section 4: examples of bracket generating fields

D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, Section 5.4, pp. 180 and 184:
Exercise 5.4.2 and the first three examples of Exercise 5.4.8.

Points of `ℝⁿ` are elements of `EuclideanSpace ℝ (Fin n)` with the coordinates `p 0`, `p 1`, ….
-/

@[expose] public section

open Set VectorField TopComb.CarnotCaratheodory TopComb.LengthStructures
open scoped ENNReal

namespace MetricGeometry

/-- The coordinates of the derivative of a map into `ℝⁿ`. -/
theorem fderiv_euclideanSpace_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    {V : E → EuclideanSpace ℝ (Fin n)} {p : E} (hV : DifferentiableAt ℝ V p) (w : E) (i : Fin n) :
    fderiv ℝ V p w i = fderiv ℝ (fun q => V q i) p w := by
  have h := ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt (x := V p)).comp p hV.hasFDerivAt
  exact (DFunLike.congr_fun h.fderiv w).symm

/-- The coordinate functions are smooth. -/
theorem contDiff_coordinate {n : ℕ} (i : Fin n) :
    ContDiff ℝ (⊤ : ℕ∞) fun q : EuclideanSpace ℝ (Fin n) => q i :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff

/-- The derivative of a coordinate function. -/
theorem fderiv_coordinate {n : ℕ} (i : Fin n) (p w : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fun q : EuclideanSpace ℝ (Fin n) => q i) p w = w i := by
  rw [show (fun q : EuclideanSpace ℝ (Fin n) => q i) = EuclideanSpace.proj (𝕜 := ℝ) i from rfl,
    ContinuousLinearMap.fderiv]
  rfl

/-! ### Exercise 5.4.8 (1) -/

/-- The fields `V₁ = (1, 0)` and `V₂ = (y, x)` on `ℝ²`. -/
noncomputable def fields_5_4_8_1 :
    Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
  ![fun _ => !₂[1, 0], fun p => !₂[p 1, p 0]]

theorem contDiff_fields_5_4_8_1 (i : Fin 2) : ContDiff ℝ (⊤ : ℕ∞) (fields_5_4_8_1 i) := by
  refine contDiff_euclidean.2 fun j => ?_
  fin_cases i <;> fin_cases j <;> simp [fields_5_4_8_1, contDiff_coordinate, contDiff_const]

/-- **Exercise 5.4.8** (1) (p. 184): the fields `V₁ = (1, 0)` and `V₂ = (y, x)` on `ℝ²` satisfy the
hypotheses of the theorem of Chow and Rashevsky, and their Carnot–Carathéodory distances are
finite. -/
theorem exercise_5_4_8_1 : IsBracketGenerating fields_5_4_8_1 univ ∧
    ∀ p q, controlDistance fields_5_4_8_1 univ p q ≠ ∞ := by
  have hd (i : Fin 2) : Differentiable ℝ (fields_5_4_8_1 i) :=
    (contDiff_fields_5_4_8_1 i).differentiable (by simp)
  have h : IsBracketGenerating fields_5_4_8_1 univ := by
    intro p _
    have hb : lieBracket ℝ (fields_5_4_8_1 0) (fields_5_4_8_1 1) p = !₂[0, 1] := by
      ext j
      rw [lieBracket, PiLp.sub_apply, fderiv_euclideanSpace_apply (hd 1 p),
        fderiv_euclideanSpace_apply (hd 0 p)]
      fin_cases j <;> simp [fields_5_4_8_1, fderiv_coordinate]
    refine eq_top_iff.2 fun w _ => ?_
    have hw : w = w 0 • fields_5_4_8_1 0 p +
        w 1 • lieBracket ℝ (fields_5_4_8_1 0) (fields_5_4_8_1 1) p := by
      rw [hb]
      ext j
      fin_cases j <;> simp [fields_5_4_8_1]
    rw [hw]
    exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, .of 0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, .bracket (.of 0) (.of 1)
        (hd 0).differentiableOn (hd 1).differentiableOn, rfl⟩))
  exact ⟨h, controlDistance_ne_top isOpen_univ isPreconnected_univ
    (fun i => ((contDiff_fields_5_4_8_1 i).of_le (by simp)).contDiffOn) h⟩

/-! ### Exercises 5.4.2 and 5.4.8 (2) -/

/-- The fields `V₁ = (1, 0, 0)` and `V₂ = (0, 1, x)` on `ℝ³`. -/
noncomputable def fields_5_4_2 :
    Fin 2 → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
  ![fun _ => !₂[1, 0, 0], fun p => !₂[0, 1, p 0]]

theorem contDiff_fields_5_4_2 (i : Fin 2) : ContDiff ℝ (⊤ : ℕ∞) (fields_5_4_2 i) := by
  refine contDiff_euclidean.2 fun j => ?_
  fin_cases i <;> fin_cases j <;> simp [fields_5_4_2, contDiff_coordinate, contDiff_const]

/-- **Exercise 5.4.8** (2) (p. 184): the fields `V₁ = (1, 0, 0)` and `V₂ = (0, 1, x)` on `ℝ³`
satisfy the hypotheses of the theorem of Chow and Rashevsky, and their Carnot–Carathéodory distances
are finite. -/
theorem exercise_5_4_8_2 : IsBracketGenerating fields_5_4_2 univ ∧
    ∀ p q, controlDistance fields_5_4_2 univ p q ≠ ∞ := by
  have hd (i : Fin 2) : Differentiable ℝ (fields_5_4_2 i) :=
    (contDiff_fields_5_4_2 i).differentiable (by simp)
  have h : IsBracketGenerating fields_5_4_2 univ := by
    intro p _
    have hb : lieBracket ℝ (fields_5_4_2 0) (fields_5_4_2 1) p = !₂[0, 0, 1] := by
      ext j
      rw [lieBracket, PiLp.sub_apply, fderiv_euclideanSpace_apply (hd 1 p),
        fderiv_euclideanSpace_apply (hd 0 p)]
      fin_cases j <;> simp [fields_5_4_2, fderiv_coordinate]
    refine eq_top_iff.2 fun w _ => ?_
    have hw : w = w 0 • fields_5_4_2 0 p + w 1 • fields_5_4_2 1 p +
        (w 2 - w 1 * p 0) • lieBracket ℝ (fields_5_4_2 0) (fields_5_4_2 1) p := by
      rw [hb]
      ext j
      fin_cases j <;> simp [fields_5_4_2]
    rw [hw]
    exact add_mem (add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, .of 0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, .of 1, rfl⟩)))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, .bracket (.of 0) (.of 1)
        (hd 0).differentiableOn (hd 1).differentiableOn, rfl⟩))
  exact ⟨h, controlDistance_ne_top isOpen_univ isPreconnected_univ
    (fun i => ((contDiff_fields_5_4_2 i).of_le (by simp)).contDiffOn) h⟩

/-- **Exercise 5.4.2** (p. 180): any two points of `ℝ³` are joined by an admissible path of the
fields `V₁ = (1, 0, 0)` and `V₂ = (0, 1, x)`, that is, by a smooth path `(x, y, z)` with
`z' = x y'`. -/
theorem exercise_5_4_2 (p q : EuclideanSpace ℝ (Fin 3)) :
    ∃ (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (v₁ v₂ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) γ ∧
      ContDiff ℝ (⊤ : ℕ∞) v₁ ∧ ContDiff ℝ (⊤ : ℕ∞) v₂ ∧ γ 0 = p ∧ γ 1 = q ∧
      ∀ t, HasDerivAt γ (v₁ t • !₂[1, 0, 0] + v₂ t • !₂[0, 1, γ t 0]) t := by
  obtain ⟨γ, J, u, h1, h2, h3, -, h5, η, hη, h6, h7⟩ :=
    joinedByControls_of_isBracketGenerating (n := ⊤) isOpen_univ isPreconnected_univ le_top
      (fun i => (contDiff_fields_5_4_2 i).contDiffOn) exercise_5_4_8_2.1 (mem_univ p) (mem_univ q)
  refine ⟨γ, u 0, u 1, h1, h2 0, h2 1, (h6 0 hη.le).1, (h7 1 (by linarith)).1,
    fun t => (h5 t).congr_deriv ?_⟩
  rw [Finset.sum_subset (Finset.subset_univ J) fun i _ hi => by simp [h3 i hi]]
  simp [Fin.sum_univ_two, fields_5_4_2]

/-! ### Exercise 5.4.8 (3) and the bicycle -/

/-- The fields `V₁ = (0, 0, 1)` and `V₂ = (sin α, -cos α, 0)` in the coordinates `(x, y, α)`, with
real numbers `α`. The fields are periodic in `α` and define fields on `ℝ² × S¹`. -/
noncomputable def fields_5_4_8_3 :
    Fin 2 → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
  ![fun _ => !₂[0, 0, 1], fun p => !₂[Real.sin (p 2), -Real.cos (p 2), 0]]

theorem contDiff_fields_5_4_8_3 (i : Fin 2) : ContDiff ℝ (⊤ : ℕ∞) (fields_5_4_8_3 i) := by
  refine contDiff_euclidean.2 fun j => ?_
  have h := contDiff_coordinate (2 : Fin 3)
  fin_cases i <;> fin_cases j <;> simp [fields_5_4_8_3, contDiff_const, h.sin, h.cos.neg]

/-- **Exercise 5.4.8** (3) (p. 184): the fields `V₁ = (0, 0, 1)` and `V₂ = (sin α, -cos α, 0)`
satisfy the hypotheses of the theorem of Chow and Rashevsky, and their Carnot–Carathéodory distances
are finite. -/
theorem exercise_5_4_8_3 : IsBracketGenerating fields_5_4_8_3 univ ∧
    ∀ p q, controlDistance fields_5_4_8_3 univ p q ≠ ∞ := by
  have hd (i : Fin 2) : Differentiable ℝ (fields_5_4_8_3 i) :=
    (contDiff_fields_5_4_8_3 i).differentiable (by simp)
  have h : IsBracketGenerating fields_5_4_8_3 univ := by
    intro p _
    have hc : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) => q 2)
        (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) p :=
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt
    have hs := hc.sin.fderiv
    have hs' := hc.cos.fderiv
    have hb : lieBracket ℝ (fields_5_4_8_3 0) (fields_5_4_8_3 1) p =
        !₂[Real.cos (p 2), Real.sin (p 2), 0] := by
      ext j
      rw [lieBracket, PiLp.sub_apply, fderiv_euclideanSpace_apply (hd 1 p),
        fderiv_euclideanSpace_apply (hd 0 p)]
      fin_cases j <;> simp [fields_5_4_8_3, hs, hs']
    refine eq_top_iff.2 fun w _ => ?_
    have hw : w = w 2 • fields_5_4_8_3 0 p +
        (w 0 * Real.sin (p 2) - w 1 * Real.cos (p 2)) • fields_5_4_8_3 1 p +
        (w 0 * Real.cos (p 2) + w 1 * Real.sin (p 2)) •
          lieBracket ℝ (fields_5_4_8_3 0) (fields_5_4_8_3 1) p := by
      rw [hb]
      have h1 := Real.sin_sq_add_cos_sq (p 2)
      ext j
      fin_cases j <;> simp [fields_5_4_8_3]
      · linear_combination (-w 0) * h1
      · linear_combination (-w 1) * h1
    rw [hw]
    exact add_mem (add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, .of 0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, .of 1, rfl⟩)))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, .bracket (.of 0) (.of 1)
        (hd 0).differentiableOn (hd 1).differentiableOn, rfl⟩))
  exact ⟨h, controlDistance_ne_top isOpen_univ isPreconnected_univ
    (fun i => ((contDiff_fields_5_4_8_3 i).of_le (by simp)).contDiffOn) h⟩

/-- **Exercise 5.4.8** (3) (p. 184) on the cylinder `ℝ² × S¹`: any two points `(x₀, y₀, z₀)` and
`(x₁, y₁, z₁)`, with `z₀`, `z₁` in the unit circle, are joined by a smooth curve `(x, y, exp(i α))`
whose velocity is a combination of `(0, 0, 1)` and `(sin α, -cos α, 0)`. -/
theorem exercise_5_4_8_3_circle (x₀ y₀ x₁ y₁ : ℝ) (z₀ z₁ : Circle) :
    ∃ x y α v₁ v₂ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) x ∧ ContDiff ℝ (⊤ : ℕ∞) y ∧
      ContDiff ℝ (⊤ : ℕ∞) α ∧ ContDiff ℝ (⊤ : ℕ∞) v₁ ∧ ContDiff ℝ (⊤ : ℕ∞) v₂ ∧
      (x 0 = x₀ ∧ y 0 = y₀ ∧ Circle.exp (α 0) = z₀) ∧
      (x 1 = x₁ ∧ y 1 = y₁ ∧ Circle.exp (α 1) = z₁) ∧
      ∀ t, HasDerivAt x (v₂ t * Real.sin (α t)) t ∧ HasDerivAt y (-(v₂ t * Real.cos (α t))) t ∧
        HasDerivAt α (v₁ t) t := by
  obtain ⟨α₀, rfl⟩ := Circle.exp_surjective z₀
  obtain ⟨α₁, rfl⟩ := Circle.exp_surjective z₁
  obtain ⟨γ, J, u, h1, h2, h3, -, h5, η, hη, h6, h7⟩ :=
    joinedByControls_of_isBracketGenerating (n := ⊤) isOpen_univ isPreconnected_univ le_top
      (fun i => (contDiff_fields_5_4_8_3 i).contDiffOn) exercise_5_4_8_3.1
      (mem_univ !₂[x₀, y₀, α₀]) (mem_univ !₂[x₁, y₁, α₁])
  have h8 (t : ℝ) (j : Fin 3) := ((EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasDerivAt t
    ((h5 t).congr_deriv (Finset.sum_subset (Finset.subset_univ J)
      fun i _ hi => by simp [h3 i hi])))
  refine ⟨fun t => γ t 0, fun t => γ t 1, fun t => γ t 2, u 0, u 1, contDiff_euclidean.1 h1 0,
    contDiff_euclidean.1 h1 1, contDiff_euclidean.1 h1 2, h2 0, h2 1, ?_, ?_,
    fun t => ⟨?_, ?_, ?_⟩⟩
  · simp [(h6 0 hη.le).1]
  · simp [(h7 1 (by linarith)).1]
  · simpa [Fin.sum_univ_two, fields_5_4_8_3, Function.comp_def] using h8 t 0
  · simpa [Fin.sum_univ_two, fields_5_4_8_3, Function.comp_def] using h8 t 1
  · simpa [Fin.sum_univ_two, fields_5_4_8_3, Function.comp_def] using h8 t 2

/-- **The bicycle** (p. 180, and Exercise 5.4.8 (3), p. 184): any two positions `(x₀, y₀, z₀)` and
`(x₁, y₁, z₁)` of a bicycle, with directions `z₀`, `z₁` in the unit circle, are joined by a smooth
motion `(x, y, exp(i α))` with `x' sin α = y' cos α`. The velocity is a combination of `(0, 0, 1)`
and `(cos α, sin α, 0)`. The field `(sin α, -cos α, 0)` of Exercise 5.4.8 (3) is the second of these
fields with the angle `α - π / 2` in place of `α`. -/
theorem exercise_5_4_8_3_bicycle (x₀ y₀ x₁ y₁ : ℝ) (z₀ z₁ : Circle) :
    ∃ x y α v₁ v₂ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) x ∧ ContDiff ℝ (⊤ : ℕ∞) y ∧
      ContDiff ℝ (⊤ : ℕ∞) α ∧ ContDiff ℝ (⊤ : ℕ∞) v₁ ∧ ContDiff ℝ (⊤ : ℕ∞) v₂ ∧
      (x 0 = x₀ ∧ y 0 = y₀ ∧ Circle.exp (α 0) = z₀) ∧
      (x 1 = x₁ ∧ y 1 = y₁ ∧ Circle.exp (α 1) = z₁) ∧
      ∀ t, HasDerivAt x (v₂ t * Real.cos (α t)) t ∧ HasDerivAt y (v₂ t * Real.sin (α t)) t ∧
        HasDerivAt α (v₁ t) t ∧ deriv x t * Real.sin (α t) = deriv y t * Real.cos (α t) := by
  obtain ⟨x, y, α, v₁, v₂, hx, hy, hα, hv₁, hv₂, ⟨h1, h2, h3⟩, ⟨h4, h5, h6⟩, h⟩ :=
    exercise_5_4_8_3_circle x₀ y₀ x₁ y₁ (z₀ * Circle.exp (Real.pi / 2))
      (z₁ * Circle.exp (Real.pi / 2))
  refine ⟨x, y, fun t => α t - Real.pi / 2, v₁, v₂, hx, hy, hα.sub contDiff_const, hv₁, hv₂,
    ⟨h1, h2, by rw [Circle.exp_sub, h3, mul_div_cancel_right]⟩,
    ⟨h4, h5, by rw [Circle.exp_sub, h6, mul_div_cancel_right]⟩, fun t => ?_⟩
  obtain ⟨h7, h8, h9⟩ := h t
  rw [h7.deriv, h8.deriv, Real.cos_sub_pi_div_two, Real.sin_sub_pi_div_two]
  exact ⟨h7, h8.congr_deriv (by ring), h9.sub_const _, by ring⟩

end MetricGeometry

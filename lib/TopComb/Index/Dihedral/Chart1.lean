module

public import TopComb.Index.Dihedral.Cell0
public import TopComb.Index.Dihedral.Strata

@[expose] public section

/-!
# The chart of the cell `θ₁`

The cell `θ₁ = {x₀ = 0, x₁ > 0, y₀ > 0}` of the join `(S^{n+1})^{*2} ⊆ ℝ^{n+2} × ℝ^{n+2}`
(arXiv:1509.02959, Section 4, `ℓ = 1`) is parametrized by spherical coordinates of
`(x₁, y₀, y₁)`:
`(α, β, w) ↦ x = (0, ρ cos β cos α, w₀), y = (ρ cos β sin α, ρ sin β, w₁)`, `ρ = √(1 − |w|²)`,
with `α ∈ (0, π/2)`, `β ∈ (−π/2, π/2)` and `w ∈ (ℝ^n)²` in the open unit ball. The angle `α` runs
between the two walls of `θ₁`: `α = 0` is the wall `y₀ = 0`, `α = π/2` is the wall `x₁ = 0`. The
rest of the boundary, `β = ±π/2` or `|w| = 1`, lands in the corner `x₀ = x₁ = y₀ = 0`.

On the wall `α = 0` the chart is the chart `chart₀` of the join of the great spheres
`{x₀ = 0}` and `{y₀ = 0}`, so the antipodal map of `y` and the swap act on `(β, w)` by the affine
maps `(β, w) ↦ (−β, w₀, −w₁)` and `(β, w) ↦ (π/2 − β, w₁, w₀)`; on the wall `α = π/2` the
antipodal map of `x` acts by `(β, w) ↦ (β, −w₀, w₁)`.

* `chart₁`, `wallDom`, `cellDom₁`;
* `negWAt`, `negXW`, `negYW`, `swapYW` and the equivariance of the chart on the walls.
-/

noncomputable section

open Set Real

namespace TopComb.Dihedral

variable {n : ℕ}

/-- The domain `(−π/2, π/2) × {|w| < 1}` of `(β, w)`. -/
def wallDom (n : ℕ) : Set (Dom n) := Ioo (-(π / 2)) (π / 2) ×ˢ ballW n

/-- **The chart of `θ₁`**: `(α, β, w) ↦ ((0, ρ cos β cos α, w₀), (ρ cos β sin α, ρ sin β, w₁))`. -/
def chart₁ (u : ℝ × Dom n) : Amb (n + 1) :=
  ![col 0 (Fin.cons (rad u.2.2 * cos u.2.1 * cos u.1) (u.2.2 0)),
    col (rad u.2.2 * cos u.2.1 * sin u.1) (Fin.cons (rad u.2.2 * sin u.2.1) (u.2.2 1))]

/-- The chart domain `(0, π/2) × (−π/2, π/2) × {|w| < 1}` of `θ₁`. -/
def cellDom₁ (n : ℕ) : Set (ℝ × Dom n) := Ioo 0 (π / 2) ×ˢ wallDom n

theorem isOpen_wallDom : IsOpen (wallDom n) := isOpen_Ioo.prod isOpen_ballW

theorem isBounded_wallDom : Bornology.IsBounded (wallDom n) :=
  Metric.isBounded_Ioo _ _ |>.prod isBounded_ballW

theorem isOpen_cellDom₁ : IsOpen (cellDom₁ n) := isOpen_Ioo.prod isOpen_wallDom

theorem closure_wallDom_subset :
    closure (wallDom n) ⊆ Icc (-(π / 2)) (π / 2) ×ˢ {w | sqn w ≤ 1} := by
  refine closure_minimal (prod_mono Ioo_subset_Icc_self fun w (hw : sqn w < 1) =>
    (le_of_lt hw : sqn w ≤ 1)) ?_
  exact isClosed_Icc.prod (isClosed_le continuous_sqn continuous_const)

theorem frontier_wallDom_subset (v : Dom n) (hv : v ∈ frontier (wallDom n)) :
    v ∈ Icc (-(π / 2)) (π / 2) ×ˢ {w | sqn w ≤ 1} ∧
      (v.1 = -(π / 2) ∨ v.1 = π / 2 ∨ sqn v.2 = 1) := by
  have hc := closure_wallDom_subset (frontier_subset_closure hv)
  refine ⟨hc, ?_⟩
  have hn : v ∉ wallDom n := by rw [isOpen_wallDom.frontier_eq] at hv; exact hv.2
  by_contra h
  push Not at h
  exact hn ⟨⟨lt_of_le_of_ne hc.1.1 (Ne.symm h.1), lt_of_le_of_ne hc.1.2 h.2.1⟩,
    lt_of_le_of_ne hc.2 h.2.2⟩

theorem continuous_chart₁ : Continuous (chart₁ (n := n)) := by
  have hcons : ∀ {k : ℕ} (a : ℝ × Dom n → ℝ) (v : ℝ × Dom n → Fin k → ℝ), Continuous a →
      Continuous v → Continuous fun u => (Fin.cons (a u) (v u) : Fin (k + 1) → ℝ) := by
    intro k a v ha hv
    refine continuous_pi fun j => ?_
    refine Fin.cases ?_ (fun j => ?_) j
    · simpa using ha
    · simp only [Fin.cons_succ]; exact (continuous_apply j).comp hv
  have hr : Continuous fun u : ℝ × Dom n => rad u.2.2 := continuous_rad.comp
    (continuous_snd.comp continuous_snd)
  have hw : ∀ i : Fin 2, Continuous fun u : ℝ × Dom n => u.2.2 i := fun i =>
    (continuous_apply i).comp (continuous_snd.comp continuous_snd)
  have hβ : Continuous fun u : ℝ × Dom n => u.2.1 := continuous_fst.comp continuous_snd
  refine continuous_pi fun i => ?_
  fin_cases i
  · exact continuous_col.comp (continuous_const.prodMk
      (hcons _ _ ((hr.mul (continuous_cos.comp hβ)).mul (continuous_cos.comp continuous_fst))
        (hw 0)))
  · exact continuous_col.comp (((hr.mul (continuous_cos.comp hβ)).mul
      (continuous_sin.comp continuous_fst)).prodMk
      (hcons _ _ (hr.mul (continuous_sin.comp hβ)) (hw 1)))

/-! ### Coordinates -/

theorem chart₁_zero_zero (u : ℝ × Dom n) : chart₁ u 0 0 = 0 := by simp [chart₁, col_zero]

theorem chart₁_zero_one (u : ℝ × Dom n) :
    chart₁ u 0 1 = rad u.2.2 * cos u.2.1 * cos u.1 := by
  have := col_succ (0 : ℝ) (Fin.cons (rad u.2.2 * cos u.2.1 * cos u.1) (u.2.2 0) :
    Fin (n + 1) → ℝ) 0
  simpa [chart₁] using this

theorem chart₁_one_zero (u : ℝ × Dom n) :
    chart₁ u 1 0 = rad u.2.2 * cos u.2.1 * sin u.1 := by simp [chart₁, col_zero]

theorem chart₁_one_one (u : ℝ × Dom n) : chart₁ u 1 1 = rad u.2.2 * sin u.2.1 := by
  have := col_succ (rad u.2.2 * cos u.2.1 * sin u.1)
    (Fin.cons (rad u.2.2 * sin u.2.1) (u.2.2 1) : Fin (n + 1) → ℝ) 0
  simpa [chart₁] using this

theorem chart₁_succ_succ (u : ℝ × Dom n) (i : Fin 2) (j : Fin n) :
    chart₁ u i j.succ.succ = u.2.2 i j := by
  fin_cases i
  · have := col_succ (0 : ℝ) (Fin.cons (rad u.2.2 * cos u.2.1 * cos u.1) (u.2.2 0) :
      Fin (n + 1) → ℝ) j.succ
    simpa [chart₁] using this
  · have := col_succ (rad u.2.2 * cos u.2.1 * sin u.1)
      (Fin.cons (rad u.2.2 * sin u.2.1) (u.2.2 1) : Fin (n + 1) → ℝ) j.succ
    simpa [chart₁] using this

theorem norm_chart₁_sq (u : ℝ × Dom n) :
    ‖chart₁ u 0‖ ^ 2 + ‖chart₁ u 1‖ ^ 2 = rad u.2.2 ^ 2 + sqn u.2.2 := by
  simp only [chart₁, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [norm_col_sq, norm_col_sq, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, sqn, Fin.sum_univ_two]
  have h1 := sin_sq_add_cos_sq u.1
  have h2 := sin_sq_add_cos_sq u.2.1
  linear_combination (rad u.2.2 ^ 2 * cos u.2.1 ^ 2) * h1 + rad u.2.2 ^ 2 * h2

theorem jn_chart₁ {u : ℝ × Dom n} (hu : sqn u.2.2 ≤ 1) : jn (chart₁ u) = 1 := by
  show ‖chart₁ u 0‖ ^ 2 + ‖chart₁ u 1‖ ^ 2 = 1
  rw [norm_chart₁_sq, rad_sq hu]; ring

/-! ### The symmetries on the walls -/

/-- The antipodal map of the `i`-th factor on `w`. -/
def negWAt (n : ℕ) (i : Fin 2) : (Fin 2 → Fin n → ℝ) ≃L[ℝ] (Fin 2 → Fin n → ℝ) :=
  (LinearEquiv.ofInvolutive
    ({ toFun := fun w => Function.update w i (-w i)
       map_add' := fun v w => by
         ext i' j; by_cases hi : i' = i <;> simp [hi]; ring
       map_smul' := fun c w => by
         ext i' j; by_cases hi : i' = i <;> simp [hi] } :
      (Fin 2 → Fin n → ℝ) →ₗ[ℝ] (Fin 2 → Fin n → ℝ))
    fun w => by
      ext i' j; by_cases hi : i' = i <;> simp [hi]).toContinuousLinearEquiv

theorem negWAt_apply (i : Fin 2) (w : Fin 2 → Fin n → ℝ) :
    negWAt n i w = Function.update w i (-w i) := rfl

theorem sqn_negWAt (i : Fin 2) (w : Fin 2 → Fin n → ℝ) : sqn (negWAt n i w) = sqn w := by
  rw [negWAt_apply]; fin_cases i <;> simp [sqn, Fin.sum_univ_two, Function.update_apply]

theorem rad_negWAt (i : Fin 2) (w : Fin 2 → Fin n → ℝ) : rad (negWAt n i w) = rad w := by
  rw [rad, sqn_negWAt, rad]

theorem rad_swapW (w : Fin 2 → Fin n → ℝ) : rad (swapW n w) = rad w := by
  rw [rad, sqn_swapW, rad]

@[simp] theorem rad_update_neg (i : Fin 2) (w : Fin 2 → Fin n → ℝ) :
    rad (Function.update w i (-w i)) = rad w := rad_negWAt i w

@[simp] theorem rad_comp_swap (w : Fin 2 → Fin n → ℝ) : rad (w ∘ Equiv.swap 0 1) = rad w := by
  rw [rad, sqn_comp_swap, rad]

/-- The antipodal map of `x` on the wall `x₁ = 0`: `(β, w) ↦ (β, −w₀, w₁)`. -/
def negXW (n : ℕ) : Dom n ≃L[ℝ] Dom n :=
  (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (negWAt n 0)

/-- The antipodal map of `y` on the wall `y₀ = 0`: `(β, w) ↦ (−β, w₀, −w₁)`. -/
def negYW (n : ℕ) : Dom n ≃L[ℝ] Dom n :=
  (ContinuousLinearEquiv.neg ℝ).prodCongr (negWAt n 1)

/-- The linear part `(β, w) ↦ (−β, w₁, w₀)` of the swap on the wall `y₀ = 0`. -/
def swapYW (n : ℕ) : Dom n ≃L[ℝ] Dom n :=
  (ContinuousLinearEquiv.neg ℝ).prodCongr (swapW n)

theorem negXW_apply (v : Dom n) : negXW n v = (v.1, negWAt n 0 v.2) := rfl

theorem negYW_apply (v : Dom n) : negYW n v = (-v.1, negWAt n 1 v.2) := rfl

theorem swapYW_apply (v : Dom n) : swapYW n v = (-v.1, swapW n v.2) := rfl

theorem fin_cons_neg {k : ℕ} (a : ℝ) (v : Fin k → ℝ) :
    (Fin.cons (-a) (-v) : Fin (k + 1) → ℝ) = -Fin.cons a v := by
  ext j; refine Fin.cases ?_ (fun j => ?_) j <;> simp

/-- On the wall `α = π/2`, the antipodal map of `x` is `negXW` in the chart. -/
theorem chart₁_negXW (v : Dom n) :
    chart₁ (π / 2, negXW n v) = Function.update (chart₁ (π / 2, v)) 0 (-chart₁ (π / 2, v) 0) := by
  ext i : 1
  fin_cases i
  · simp only [chart₁, negXW_apply, rad_negWAt, cos_pi_div_two, mul_zero]
    simp [negWAt_apply, ← col_neg, ← fin_cons_neg]
  · simp [chart₁, negXW_apply, negWAt_apply]

/-- On the wall `α = 0`, the antipodal map of `y` is `negYW` in the chart. -/
theorem chart₁_negYW (v : Dom n) :
    chart₁ (0, negYW n v) = Function.update (chart₁ (0, v)) 1 (-chart₁ (0, v) 1) := by
  ext i : 1
  fin_cases i
  · simp [chart₁, negYW_apply, negWAt_apply]
  · simp only [chart₁, negYW_apply, rad_negWAt, sin_zero, mul_zero, sin_neg]
    simp [negWAt_apply, ← col_neg, ← fin_cons_neg]

/-- On the wall `α = 0`, the swap is the affine map `(β, w) ↦ (π/2 − β, w₁, w₀)` in the
chart. -/
theorem chart₁_swapYW (v : Dom n) :
    chart₁ (0, swapYW n v + (π / 2, 0)) = chart₁ (0, v) ∘ Equiv.swap 0 1 := by
  ext i : 1
  fin_cases i
  · simp only [chart₁, swapYW_apply]
    simp [swapW_apply, neg_add_eq_sub, cos_pi_div_two_sub]
  · simp only [chart₁, swapYW_apply]
    simp [swapW_apply, neg_add_eq_sub, sin_pi_div_two_sub, cos_pi_div_two_sub]

end TopComb.Dihedral

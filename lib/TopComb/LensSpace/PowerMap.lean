module

public import TopComb.LensSpace.JoinDegree
public import TopComb.Index.EquivHopf.CircleDegree
public import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Power maps on the coordinates of `ℂⁿ`

For an integer `t` let `z ↦ z⁽ᵗ⁾ = |z| (z / |z|)ᵗ`, the radial extension of the power map
`z ↦ zᵗ` of the circle. It preserves the absolute value and satisfies `(cz)⁽ᵗ⁾ = cᵗ z⁽ᵗ⁾` for
`|c| = 1`.

* `TopComb.radialPow`: the map `z ↦ z⁽ᵗ⁾`.
* `TopComb.coordPow`: the norm-preserving map `(z₁, …, zₙ) ↦ (z₁⁽ᵗ¹⁾, …, zₙ⁽ᵗⁿ⁾)`; its restriction
  `TopComb.spherePow` to the unit sphere is the join of the power maps of the circle.
* `TopComb.sphereDegree_spherePow`: its degree on the unit sphere of `ℂⁿ` is `t₁ ⋯ tₙ`
  (T. tom Dieck, *Transformation Groups*, proof of II(4.12)).
-/

@[expose] public section

noncomputable section

open Metric Module TauCeti

namespace TopComb

/-- The radial extension `z ↦ |z| (z / |z|)ᵗ` of the power map of the circle. -/
def radialPow (t : ℤ) (z : ℂ) : ℂ := (‖z‖ : ℂ) * (z / ‖z‖) ^ t

@[simp]
theorem radialPow_zero (t : ℤ) : radialPow t 0 = 0 := by simp [radialPow]

private theorem norm_div_norm {z : ℂ} (hz : z ≠ 0) : ‖z / (‖z‖ : ℂ)‖ = 1 := by
  rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 hz)]

@[simp]
theorem norm_radialPow (t : ℤ) (z : ℂ) : ‖radialPow t z‖ = ‖z‖ := by
  by_cases hz : z = 0
  · simp [hz]
  · rw [radialPow, norm_mul, norm_zpow, norm_div_norm hz, one_zpow, mul_one, Complex.norm_real,
      norm_norm]

theorem continuous_radialPow (t : ℤ) : Continuous (radialPow t) := by
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hz : z = 0
  · subst hz
    rw [ContinuousAt, radialPow_zero, tendsto_zero_iff_norm_tendsto_zero]
    simp only [norm_radialPow]
    simpa using (continuous_norm (E := ℂ)).tendsto 0
  · have hn : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz)
    have hc : ContinuousAt (fun z : ℂ ↦ (‖z‖ : ℂ)) z :=
      (Complex.continuous_ofReal.comp continuous_norm).continuousAt
    exact hc.mul ((continuousAt_id.div hc hn).zpow₀ t (.inl (div_ne_zero hz hn)))

/-- `z ↦ z⁽ᵗ⁾` commutes with multiplication by nonnegative real numbers. -/
theorem radialPow_smul (t : ℤ) {c : ℝ} (hc : 0 ≤ c) (z : ℂ) :
    radialPow t (c • z) = c • radialPow t z := by
  rcases hc.eq_or_lt with rfl | hc'
  · simp
  · have h : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hc'.ne'
    rw [radialPow, radialPow, norm_smul, Real.norm_of_nonneg hc, Complex.real_smul,
      Complex.real_smul, Complex.ofReal_mul, mul_div_mul_left _ _ h, mul_assoc]

/-- `(cz)⁽ᵗ⁾ = cᵗ z⁽ᵗ⁾` for `|c| = 1`. -/
theorem radialPow_mul (t : ℤ) {c : ℂ} (hc : ‖c‖ = 1) (z : ℂ) :
    radialPow t (c * z) = c ^ t * radialPow t z := by
  rw [radialPow, radialPow, norm_mul, hc, one_mul, mul_div_assoc, mul_zpow]
  ring

theorem radialPow_of_norm_eq_one (t : ℤ) {z : ℂ} (hz : ‖z‖ = 1) : radialPow t z = z ^ t := by
  simp [radialPow, hz]

variable {k : ℕ}

/-- The map `(z₁, …, zₙ) ↦ (z₁⁽ᵗ¹⁾, …, zₙ⁽ᵗⁿ⁾)` of `ℂⁿ`. -/
def coordPow (t : Fin k → ℤ) : C(EuclideanSpace ℂ (Fin k), EuclideanSpace ℂ (Fin k)) :=
  ⟨fun x ↦ WithLp.toLp 2 fun i ↦ radialPow (t i) (x i),
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦
      (continuous_radialPow (t i)).comp (by fun_prop))⟩

@[simp]
theorem coordPow_apply (t : Fin k → ℤ) (x : EuclideanSpace ℂ (Fin k)) (i : Fin k) :
    coordPow t x i = radialPow (t i) (x i) := rfl

@[simp]
theorem norm_coordPow (t : Fin k → ℤ) (x : EuclideanSpace ℂ (Fin k)) : ‖coordPow t x‖ = ‖x‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  simp

theorem coordPow_smul (t : Fin k → ℤ) {c : ℝ} (hc : 0 ≤ c) (x : EuclideanSpace ℂ (Fin k)) :
    coordPow t (c • x) = c • coordPow t x := by
  ext i
  exact radialPow_smul (t i) hc (x i)

/-- The map `(z₁, …, zₙ) ↦ (z₁⁽ᵗ¹⁾, …, zₙ⁽ᵗⁿ⁾)` on the unit sphere of `ℂⁿ`. -/
def spherePow (t : Fin k → ℤ) : C(sphere (0 : EuclideanSpace ℂ (Fin k)) 1,
    sphere (0 : EuclideanSpace ℂ (Fin k)) 1) :=
  sphereRestrict (coordPow t) (norm_coordPow t)

@[simp]
theorem spherePow_apply (t : Fin k → ℤ) (x : sphere (0 : EuclideanSpace ℂ (Fin k)) 1) (i : Fin k) :
    (spherePow t x : EuclideanSpace ℂ (Fin k)) i =
      radialPow (t i) ((x : EuclideanSpace ℂ (Fin k)) i) := rfl

/-- The degree of `z ↦ zᵗ` on the unit circle of `ℂ` is `t`. -/
theorem sphereDegree_radialPow (t : ℤ) :
    (sphereRestrict (E := ℂ) (F := ℂ) ⟨radialPow t, continuous_radialPow t⟩
      (norm_radialPow t)).sphereDegree = t := by
  have : Fact (finrank ℝ ℂ = 0 + 1 + 1) := ⟨Complex.finrank_real_complex⟩
  obtain ⟨o⟩ := nonempty_sphere_orientation (V := ℂ) (m := 0)
  rw [sphereDegree_eq_degree o]
  refine Eq.trans ?_ (EquivHopf.degree_circle_zpow o t)
  congr 1
  ext1 z
  refine Subtype.ext ?_
  exact radialPow_of_norm_eq_one t (norm_eq_of_mem_sphere z)

/-- The first coordinate and the other coordinates of a vector in `ℂⁿ⁺¹`. -/
def consIsometry (k : ℕ) :
    EuclideanSpace ℂ (Fin (k + 1)) ≃ₗᵢ[ℝ] WithLp 2 (ℂ × EuclideanSpace ℂ (Fin k)) where
  toFun x := WithLp.toLp 2 (x 0, WithLp.toLp 2 fun i ↦ x i.succ)
  invFun y := WithLp.toLp 2 (Fin.cons y.fst fun i ↦ y.snd i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv x := by
    ext i
    refine Fin.cases ?_ (fun i ↦ ?_) i <;> rfl
  right_inv _ := rfl
  norm_map' x := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    refine (WithLp.prod_norm_sq_eq_of_L2 _).trans ?_
    refine Eq.trans ?_ (EuclideanSpace.norm_sq_eq x).symm
    rw [Fin.sum_univ_succ]
    exact congrArg (‖x 0‖ ^ 2 + ·)
      (EuclideanSpace.norm_sq_eq (WithLp.toLp 2 fun i : Fin k ↦ x i.succ))

/-- `ℂ¹ = ℂ`. -/
def oneIsometry : EuclideanSpace ℂ (Fin 1) ≃ₗᵢ[ℝ] ℂ where
  toFun x := x 0
  invFun z := WithLp.toLp 2 fun _ ↦ z
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv x := by
    ext i
    rw [Subsingleton.elim i 0]
  right_inv _ := rfl
  norm_map' x := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
    rfl

theorem finrank_real_euclideanSpace_complex (k : ℕ) :
    finrank ℝ (EuclideanSpace ℂ (Fin k)) = 2 * k := by
  rw [finrank_real_of_complex, finrank_euclideanSpace_fin]

/-- **The degree of `(z₁, …, zₙ) ↦ (z₁⁽ᵗ¹⁾, …, zₙ⁽ᵗⁿ⁾)`** on the unit sphere of `ℂⁿ`, `n ≥ 1`, is
`t₁ ⋯ tₙ`. -/
theorem sphereDegree_spherePow (t : Fin (k + 1) → ℤ) : (spherePow t).sphereDegree = ∏ i, t i := by
  induction k with
  | zero =>
    rw [Fin.prod_univ_one, ← sphereDegree_radialPow (t 0)]
    refine (sphereDegree_of_isometry oneIsometry (spherePow t) _ fun x y hxy ↦ ?_).symm
    change radialPow (t 0) y = radialPow (t 0) ((x : EuclideanSpace ℂ (Fin 1)) 0)
    rw [hxy]
    rfl
  | succ k ih =>
    rw [Fin.prod_univ_succ, ← ih fun i ↦ t i.succ, ← sphereDegree_radialPow (t 0)]
    refine sphereDegree_sphereRestrict_prod (consIsometry (k + 1))
      Complex.finrank_real_complex.ge (by rw [finrank_real_euclideanSpace_complex]; omega)
      (norm_coordPow t) (norm_radialPow (t 0)) (norm_coordPow fun i ↦ t i.succ)
      (fun c hc x ↦ radialPow_smul (t 0) hc x) (fun c hc x ↦ coordPow_smul _ hc x) fun x ↦ rfl

end TopComb

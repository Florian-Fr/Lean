module

public import SymRestr.Squares

/-!
# Common inscribed regular polygons

Squares are special among the regular polygons: if the vertices of a regular `p`-gon with center
`0`, `p ≥ 3` and `p ≠ 4`, lie on an ellipse `{q = 1}` in a plane, then the ellipse is a circle.

* `SymRestr.polygonVertex`: the vertices of a regular `p`-gon with center `0` in the plane of an
  orthonormal pair;
* `SymRestr.circle_of_regular_polygon`: a quadratic form with the value `1` at the vertices of a
  regular `p`-gon of radius `R` is `|y|²/R²` on the plane;
* `SymRestr.common_regular_polygons_iff`: any `m` ellipsoids in `ℝⁿ` with center `0` have, in a
  common plane, inscribed regular `p`-gons with center `0` if and only if `n ≥ m + 2`, for `p ≥ 3`,
  `p ≠ 4`.
-/

@[expose] public section

noncomputable section

open Set Module Matrix

namespace SymRestr

variable {n m : ℕ}

local notation "ℝ^[" n "]" => EuclideanSpace ℝ (Fin n)

/-- The vertices `R (cos(φ + 2πj/p) u + sin(φ + 2πj/p) v)` of a regular `p`-gon with center `0` and
radius `R` in the plane of an orthonormal pair `u, v`. -/
def polygonVertex {E : Type*} [AddCommGroup E] [Module ℝ E] (u v : E) (p : ℕ) (R φ : ℝ) (j : ℕ) :
    E :=
  (R * Real.cos (φ + 2 * Real.pi * j / p)) • u + (R * Real.sin (φ + 2 * Real.pi * j / p)) • v

/-- A trigonometric function `β cos + γ sin` with the same value at the angles `ψ`, `ψ + δ` and
`ψ + 2δ` vanishes if `δ` is not a multiple of `π`. -/
theorem eq_zero_of_three_values {β γ ψ δ w : ℝ} (hδ : Real.sin δ ≠ 0)
    (h0 : β * Real.cos ψ + γ * Real.sin ψ = w)
    (h1 : β * Real.cos (ψ + δ) + γ * Real.sin (ψ + δ) = w)
    (h2 : β * Real.cos (ψ + 2 * δ) + γ * Real.sin (ψ + 2 * δ) = w) : β = 0 ∧ γ = 0 := by
  have hs := Real.sin_sq_add_cos_sq δ
  have hψ := Real.sin_sq_add_cos_sq ψ
  rw [Real.cos_add, Real.sin_add] at h1 h2
  rw [Real.cos_two_mul, Real.sin_two_mul] at h2
  have hc : Real.cos δ ≠ 1 := fun h => hδ (by
    rw [h] at hs
    exact pow_eq_zero_iff two_ne_zero |>.1 (by linarith))
  -- the sum of the outer values is `2 cos δ` times the middle value
  have h3 : (2 - 2 * Real.cos δ) * w = 0 := by
    linear_combination 2 * Real.cos δ * h1 - h0 - h2
  have hw : w = 0 := (mul_eq_zero.1 h3).resolve_left fun h => hc (by linarith)
  subst hw
  have h4 : Real.sin δ * (γ * Real.cos ψ - β * Real.sin ψ) = 0 := by
    linear_combination h1 - Real.cos δ * h0
  have h5 := (mul_eq_zero.1 h4).resolve_left hδ
  constructor
  · linear_combination Real.cos ψ * h0 - Real.sin ψ * h5 - β * hψ
  · linear_combination Real.sin ψ * h0 + Real.cos ψ * h5 - γ * hψ

theorem sin_four_pi_div_ne_zero {p : ℕ} (hp : 3 ≤ p) (hp4 : p ≠ 4) :
    Real.sin (4 * Real.pi / p) ≠ 0 := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  rw [Ne, Real.sin_eq_zero_iff]
  rintro ⟨k, hk⟩
  rw [eq_div_iff hp0.ne'] at hk
  have h1 : (k : ℝ) * p = 4 :=
    mul_right_cancel₀ Real.pi_ne_zero (by linear_combination hk)
  have h2 : k * (p : ℤ) = 4 := by exact_mod_cast h1
  have h3 : (p : ℤ) ∣ 4 := ⟨k, by linarith⟩
  have h4 : p ∣ 4 := by exact_mod_cast h3
  have h5 := Nat.le_of_dvd (by norm_num) h4
  obtain rfl : p = 3 := by omega
  omega

/-- **Regular polygons in ellipses.** Let `p ≥ 3`, `p ≠ 4`, and let the vertices of a regular
`p`-gon with center `0` and radius `R` in the plane of an orthonormal pair `u, v` lie on `{q = 1}`
for a quadratic form `q`. Then `q(y) = |y|²/R²` for all `y` in the plane, so `{q = 1}` is a circle
in this plane. -/
theorem circle_of_regular_polygon {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) {u v : ℝ^[n]}
    (huv : Orthonormal ℝ ![u, v]) {p : ℕ} (hp : 3 ≤ p) (hp4 : p ≠ 4) {R φ : ℝ} (hR : 0 < R)
    (h : ∀ j < p, matrixForm A (polygonVertex u v p R φ j) = 1) :
    ∀ y ∈ Submodule.span ℝ {u, v}, matrixForm A y = ‖y‖ ^ 2 / R ^ 2 := by
  set α := matrixForm A u with hα
  set β := matrixForm A v with hβ
  set γ := u.ofLp ⬝ᵥ A *ᵥ v.ofLp with hγ
  have hR' := hR.ne'
  -- the values on the circle of radius `R` in terms of the double angle
  have key (θ : ℝ) (hθ : matrixForm A ((R * Real.cos θ) • u + (R * Real.sin θ) • v) = 1) :
      (α - β) / 2 * Real.cos (2 * θ) + γ * Real.sin (2 * θ) = 1 / R ^ 2 - (α + β) / 2 := by
    rw [matrixForm_smul_add_smul hA, ← hα, ← hβ, ← hγ] at hθ
    have h1 : Real.cos θ ^ 2 * α + 2 * Real.cos θ * Real.sin θ * γ + Real.sin θ ^ 2 * β =
        1 / R ^ 2 := by
      field_simp
      linear_combination hθ
    rw [Real.cos_two_mul, Real.sin_two_mul]
    linear_combination h1 - β * Real.sin_sq_add_cos_sq θ
  have hv (j : ℕ) (hj : j < p) := key _ (h j hj)
  have h0 := hv 0 (by omega)
  have h1 := hv 1 (by omega)
  have h2 := hv 2 (by omega)
  have e0 : 2 * (φ + 2 * Real.pi * (0 : ℕ) / p) = 2 * φ := by simp
  have e1 : 2 * (φ + 2 * Real.pi * (1 : ℕ) / p) = 2 * φ + 4 * Real.pi / p := by
    push_cast
    ring
  have e2 : 2 * (φ + 2 * Real.pi * (2 : ℕ) / p) = 2 * φ + 2 * (4 * Real.pi / p) := by
    push_cast
    ring
  rw [e0] at h0
  rw [e1] at h1
  rw [e2] at h2
  obtain ⟨hab, hc⟩ := eq_zero_of_three_values (sin_four_pi_div_ne_zero hp hp4) h0 h1 h2
  rw [hab, hc] at h0
  have ha : α = 1 / R ^ 2 := by linarith
  have hb : β = 1 / R ^ 2 := by linarith
  intro y hy
  obtain ⟨s, t, rfl⟩ := Submodule.mem_span_pair.1 hy
  have hu : ‖u‖ = 1 := huv.1 0
  have hw : ‖v‖ = 1 := huv.1 1
  have huv' : inner ℝ u v = 0 := huv.inner_eq_zero (i := 0) (j := 1) (by decide)
  rw [matrixForm_smul_add_smul hA, ← hα, ← hβ, ← hγ, ha, hb, hc, norm_add_sq_real, norm_smul,
    norm_smul, hu, hw, inner_smul_left, inner_smul_right, huv', mul_one, mul_one,
    Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  ring

/-- If a quadratic form is `c|y|²` on the plane of an orthonormal pair `u, v`, then the compression
of its matrix to this plane is `c` times the identity. -/
theorem compression_eq_smul_one {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) {u v : ℝ^[n]}
    (huv : Orthonormal ℝ ![u, v]) {c : ℝ}
    (h : ∀ y ∈ Submodule.span ℝ {u, v}, matrixForm A y = c * ‖y‖ ^ 2) :
    (Matrix.of fun k => ![u k, v k])ᵀ * A * (Matrix.of fun k => ![u k, v k]) = c • 1 := by
  refine eq_smul_one_of_quadratic ?_ fun a b => ?_
  · rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, hA.eq, Matrix.mul_assoc]
  · have h1 : (Matrix.of fun k => ![u k, v k]) *ᵥ ![a, b] = (a • u + b • v).ofLp := by
      ext k
      simp [mulVec, dotProduct, Fin.sum_univ_two, mul_comm]
    have hu : ‖u‖ = 1 := huv.1 0
    have hw : ‖v‖ = 1 := huv.1 1
    have huv' : inner ℝ u v = 0 := huv.inner_eq_zero (i := 0) (j := 1) (by decide)
    rw [quadratic_compression, h1, ← matrixForm_apply,
      h _ (Submodule.mem_span_pair.2 ⟨a, b, rfl⟩), norm_add_sq_real, norm_smul, norm_smul, hu, hw,
      inner_smul_left, inner_smul_right, huv', mul_one, mul_one, Real.norm_eq_abs,
      Real.norm_eq_abs, sq_abs, sq_abs]
    ring

/-- **Circular sections.** Let `n ≥ m + 2`. Any `m` quadratic forms on `ℝⁿ` are multiples of `|y|²`
on the plane of a common orthonormal pair. -/
theorem exists_circular_plane (hn : m + 2 ≤ n) {A : Fin m → Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i, (A i).IsSymm) : ∃ u v : ℝ^[n], Orthonormal ℝ ![u, v] ∧
      ∀ i, ∃ c : ℝ, ∀ y ∈ Submodule.span ℝ {u, v}, matrixForm (A i) y = c * ‖y‖ ^ 2 := by
  obtain ⟨X, hX, hXA⟩ := compression_iff.2 hn A hA
  let u : ℝ^[n] := WithLp.toLp 2 fun k => X k 0
  let v : ℝ^[n] := WithLp.toLp 2 fun k => X k 1
  have hin (i j : Fin 2) : (fun k => X k i) ⬝ᵥ (fun k => X k j) = if i = j then 1 else 0 := by
    have h : (Xᵀ * X) i j = (1 : Matrix (Fin 2) (Fin 2) ℝ) i j := by rw [hX]
    rwa [Matrix.one_apply] at h
  have hmul (a b : ℝ) : (a • u + b • v).ofLp = X *ᵥ ![a, b] := by
    ext k
    simp [u, v, mulVec, dotProduct, Fin.sum_univ_two, mul_comm]
  have hform (B : Matrix (Fin n) (Fin n) ℝ) (c a b : ℝ) (h : Xᵀ * B * X = c • 1) :
      matrixForm B (a • u + b • v) = c * (a ^ 2 + b ^ 2) := by
    rw [matrixForm_apply, hmul, ← quadratic_compression, h, smul_mulVec, one_mulVec]
    simp [dotProduct, Fin.sum_univ_two]
    ring
  refine ⟨u, v, ?_, fun i => ?_⟩
  · rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;> exact (dotProduct_ofLp _ _).symm.trans (hin _ _)
  · obtain ⟨c, hc⟩ := hXA i
    refine ⟨c, fun y hy => ?_⟩
    obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.1 hy
    have h1 : ‖a • u + b • v‖ ^ 2 = a ^ 2 + b ^ 2 := by
      have h2 := hform 1 1 a b (by rw [Matrix.mul_one, hX, one_smul])
      rwa [matrixForm_apply, one_mulVec, one_mul, dotProduct_ofLp _ _,
        real_inner_self_eq_norm_sq] at h2
    rw [hform _ _ _ _ hc, h1]

theorem norm_polygonVertex {u v : ℝ^[n]} (huv : Orthonormal ℝ ![u, v]) (p : ℕ) {R : ℝ}
    (hR : 0 < R) (φ : ℝ) (j : ℕ) : ‖polygonVertex u v p R φ j‖ = R := by
  have hu : ‖u‖ = 1 := huv.1 0
  have hw : ‖v‖ = 1 := huv.1 1
  have huv' : inner ℝ u v = 0 := huv.inner_eq_zero (i := 0) (j := 1) (by decide)
  refine (sq_eq_sq₀ (norm_nonneg _) hR.le).1 ?_
  rw [polygonVertex, norm_add_sq_real, norm_smul, norm_smul, hu, hw, inner_smul_left,
    inner_smul_right, huv', mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  linear_combination R ^ 2 * Real.sin_sq_add_cos_sq (φ + 2 * Real.pi * j / p)

/-- Let `n ≥ m + 2`. Any `m` ellipsoids `{yᵀQᵢy ≤ 1}` in `ℝⁿ` have a common plane in which all
regular `p`-gons with center `0` and suitable radii `Rᵢ` are inscribed, for all `p`. -/
theorem exists_common_regular_polygons (hn : m + 2 ≤ n) {Q : Fin m → Matrix (Fin n) (Fin n) ℝ}
    (hQ : ∀ i, (Q i).PosDef) : ∃ u v : ℝ^[n], Orthonormal ℝ ![u, v] ∧ ∀ i, ∃ R : ℝ, 0 < R ∧
      ∀ (p : ℕ) (φ : ℝ) (j : ℕ), matrixForm (Q i) (polygonVertex u v p R φ j) = 1 := by
  obtain ⟨u, v, huv, h⟩ := exists_circular_plane hn fun i => isSymm_of_posDef (hQ i)
  refine ⟨u, v, huv, fun i => ?_⟩
  obtain ⟨c, hc⟩ := h i
  have hu : u ≠ 0 := huv.ne_zero 0
  have hu1 : ‖u‖ = 1 := huv.1 0
  have hc0 : 0 < c := by
    have h1 := hc u (Submodule.subset_span (by simp))
    rw [hu1, one_pow, mul_one] at h1
    exact h1 ▸ matrixForm_pos (hQ i) hu
  have hR : 0 < (√c)⁻¹ := by positivity
  refine ⟨(√c)⁻¹, hR, fun p φ j => ?_⟩
  rw [hc (polygonVertex u v p _ φ j) (Submodule.mem_span_pair.2 ⟨_, _, rfl⟩), norm_polygonVertex huv
    p hR, inv_pow, Real.sq_sqrt hc0.le, mul_inv_cancel₀ hc0.ne']

/-- Let `p ≥ 3`, `p ≠ 4`. If any `m` ellipsoids in `ℝⁿ` with center `0` have inscribed regular
`p`-gons with center `0` in a common plane, with individual radii and individual directions, then
`n ≥ m + 2`. -/
theorem le_of_common_regular_polygons {p : ℕ} (hp : 3 ≤ p) (hp4 : p ≠ 4)
    (h : ∀ Q : Fin m → Matrix (Fin n) (Fin n) ℝ, (∀ i, (Q i).PosDef) →
      ∃ u v : ℝ^[n], Orthonormal ℝ ![u, v] ∧ ∀ i, ∃ R φ : ℝ, 0 < R ∧
        ∀ j < p, matrixForm (Q i) (polygonVertex u v p R φ j) = 1) : m + 2 ≤ n := by
  refine compression_iff.1 fun A hA => ?_
  choose c hc using fun i => exists_posDef_add_smul_one (hA i)
  obtain ⟨u, v, huv, h1⟩ := h _ hc
  refine ⟨.of fun k => ![u k, v k], ?_, fun i => ?_⟩
  · have h2 := compression_eq_smul_one (A := 1) isSymm_one huv (c := 1) fun y _ => by
      rw [matrixForm_apply, one_mulVec, one_mul, dotProduct_ofLp y y, real_inner_self_eq_norm_sq]
    rwa [Matrix.mul_one, one_smul] at h2
  · obtain ⟨R, φ, hR, hj⟩ := h1 i
    refine ⟨1 / R ^ 2 - c i, compression_eq_smul_one (hA i) huv fun y hy => ?_⟩
    have h2 := circle_of_regular_polygon (isSymm_of_posDef (hc i)) huv hp hp4 hR hj y hy
    rw [matrixForm_add_smul_one] at h2
    linear_combination h2

/-- **The threshold for regular polygons.** Let `p ≥ 3`, `p ≠ 4`. Any `m` ellipsoids `{yᵀQᵢy ≤ 1}`
in `ℝⁿ` have, in a common plane, inscribed regular `p`-gons with center `0`, common directions and
individual radii, if and only if `n ≥ m + 2`. -/
theorem common_regular_polygons_iff {p : ℕ} (hp : 3 ≤ p) (hp4 : p ≠ 4) :
    (∀ Q : Fin m → Matrix (Fin n) (Fin n) ℝ, (∀ i, (Q i).PosDef) →
      ∃ u v : ℝ^[n], Orthonormal ℝ ![u, v] ∧ ∃ φ : ℝ, ∀ i, ∃ R : ℝ, 0 < R ∧
        ∀ j < p, matrixForm (Q i) (polygonVertex u v p R φ j) = 1) ↔ m + 2 ≤ n := by
  constructor
  · refine fun h => le_of_common_regular_polygons hp hp4 fun Q hQ => ?_
    obtain ⟨u, v, huv, φ, hφ⟩ := h Q hQ
    exact ⟨u, v, huv, fun i => let ⟨R, hR⟩ := hφ i; ⟨R, φ, hR⟩⟩
  · intro hn Q hQ
    obtain ⟨u, v, huv, h⟩ := exists_common_regular_polygons hn hQ
    exact ⟨u, v, huv, 0, fun i => let ⟨R, hR, hj⟩ := h i; ⟨R, hR, fun j _ => hj p 0 j⟩⟩

end SymRestr

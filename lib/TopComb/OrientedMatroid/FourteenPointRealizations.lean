module

public import TopComb.OrientedMatroid.FourteenPoints
public import TopComb.OrientedMatroid.VectorConfigurations
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Order.IntermediateValue

/-!
# The realizations of the oriented matroid of the fourteen points

Every configuration of fourteen vectors in `ℝ ^ 3` with the same linearly dependent triples as
`fourteenVectors s₀`, `s₀ ≠ 0` small, is `fourteenVectors s` for some `s ≠ 0`, up to a linear
isomorphism and factors different from zero. For the same oriented matroid the factors have a common
sign and `|s| < 3 - 2 * √2`. The sign of `s` is the sign of a polynomial in the determinants that is
never zero, so realizations with different signs of `s` cannot be joined by a path of realizations.

## Main definitions

* `parameterSide v`: a polynomial in the determinants of the configuration `v` which has the sign of
  the parameter.

## Main results

* `exists_eq_smul_fourteenVectors`: **the normal form** for the underlying matroid.
* `exists_pos_eq_smul_fourteenVectors`: the normal form for the oriented matroid.
* `parameterSide_ne_zero`, `sign_parameterSide_of_eq`: the sign of the parameter is an invariant.
* `parameterSide_pos_iff`: the sign is constant in continuous families of realizations.

## References

* J. Richter-Gebert, *Two interesting oriented matroids*, Documenta Mathematica 1 (1996), 137–148.
* G. M. Ziegler, *Lectures on Polytopes*, Example 6.24.
-/

@[expose] public section

open Module Set

namespace TopComb.OrientedMatroid

variable {v w : Fin 14 → Fin 3 → ℝ}

/-- **The side of the parameter**: a polynomial in the determinants of a configuration of fourteen
vectors. It is the determinant of the vectors `4`, `13` and the intersection of the lines through
`0, 3` and through `1, 2`. -/
def parameterSide (v : Fin 14 → Fin 3 → ℝ) : ℝ :=
  det₃ (v 0) (v 3) (v 1) * det₃ (v 4) (v 13) (v 2) -
    det₃ (v 0) (v 3) (v 2) * det₃ (v 4) (v 13) (v 1)

theorem parameterSide_fourteenVectors (s : ℝ) : parameterSide (fourteenVectors s) = 4 * s := by
  simp [parameterSide, det₃, fourteenVectors]
  ring

/-- Factors and linear maps change the side by a factor. -/
theorem parameterSide_smul_map (c : Fin 14 → ℝ) (L : (Fin 3 → ℝ) →ₗ[ℝ] Fin 3 → ℝ) :
    parameterSide (fun i => c i • L (v i)) =
      c 0 * c 1 * c 2 * c 3 * c 4 * c 13 * LinearMap.det L ^ 2 * parameterSide v := by
  simp only [parameterSide, det₃_smul, det₃_map]
  ring

private theorem eq_smul {x : Fin 3 → ℝ} {p : Fin 3 → ℝ} {c : ℝ} (h0 : x 0 = c * p 0)
    (h1 : x 1 = c * p 1) (h2 : x 2 = c * p 2) : x = c • p := by
  funext j
  fin_cases j
  exacts [h0, h1, h2]

private theorem eq_half_smul {x : Fin 3 → ℝ} {a b X Y : ℝ} (h0 : x 0 = x 2 * X) (h1 : x 1 = x 2 * Y)
    (ha : a = 2 * X) (hb : b = 2 * Y) : x = (x 2 / 2) • ![a, b, 2] := by
  refine eq_smul ?_ ?_ ?_
  · rw [Matrix.cons_val_zero, h0, ha]
    ring
  · rw [Matrix.cons_val_one, Matrix.cons_val_zero, h1, hb]
    ring
  · exact (div_mul_cancel₀ _ two_ne_zero).symm

/-- Coordinates with respect to a projective basis. -/
private theorem exists_basis (h012 : det₃ (v 0) (v 1) (v 2) ≠ 0) (h013 : det₃ (v 0) (v 1) (v 3) ≠ 0)
    (h023 : det₃ (v 0) (v 2) (v 3) ≠ 0) (h123 : det₃ (v 1) (v 2) (v 3) ≠ 0) :
    ∃ (L : (Fin 3 → ℝ) ≃ₗ[ℝ] Fin 3 → ℝ) (a b c : ℝ), a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧
      v 0 = L ![a, 0, 0] ∧ v 1 = L ![0, b, 0] ∧ v 2 = L ![c, -c, c] ∧ v 3 = L ![-1, 1, 1] := by
  let e := basisOfLinearIndependentOfCardEqFinrank (linearIndependent_of_det₃_ne_zero h012)
    (by simp)
  have he : ⇑e = ![v 0, v 1, v 2] := coe_basisOfLinearIndependentOfCardEqFinrank _ _
  -- the coordinates of the fourth vector
  obtain ⟨α, β, γ, h3⟩ : ∃ α β γ : ℝ, v 3 = α • v 0 + β • v 1 + γ • v 2 := by
    refine ⟨e.repr (v 3) 0, e.repr (v 3) 1, e.repr (v 3) 2, ?_⟩
    have := (e.sum_repr (v 3)).symm
    rwa [Fin.sum_univ_three, he] at this
  have hα : α ≠ 0 := by
    rintro rfl
    apply h123
    rw [h3]
    simp only [det₃, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hβ : β ≠ 0 := by
    rintro rfl
    apply h023
    rw [h3]
    simp only [det₃, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hγ : γ ≠ 0 := by
    rintro rfl
    apply h013
    rw [h3]
    simp only [det₃, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  -- the images of the standard basis
  let F : (Fin 3 → ℝ) →ₗ[ℝ] Fin 3 → ℝ :=
    (LinearMap.toSpanSingleton ℝ _ ((-α / 2) • v 0)) ∘ₗ LinearMap.proj 0 +
      (LinearMap.toSpanSingleton ℝ _ ((β / 2) • v 1)) ∘ₗ LinearMap.proj 1 +
        (LinearMap.toSpanSingleton ℝ _ ((α / 2) • v 0 + (β / 2) • v 1 + γ • v 2)) ∘ₗ
          LinearMap.proj 2
  have hF : ∀ x : Fin 3 → ℝ, F x = x 0 • ((-α / 2) • v 0) + x 1 • ((β / 2) • v 1) +
      x 2 • ((α / 2) • v 0 + (β / 2) • v 1 + γ • v 2) := fun x => rfl
  have hdet : LinearMap.det F ≠ 0 := by
    have h := det₃_map F ![1, 0, 0] ![0, 1, 0] ![0, 0, 1]
    have h1 : det₃ (![1, 0, 0] : Fin 3 → ℝ) ![0, 1, 0] ![0, 0, 1] = 1 := by simp [det₃]
    rw [h1, mul_one] at h
    rw [← h]
    have h2 : det₃ (F ![1, 0, 0]) (F ![0, 1, 0]) (F ![0, 0, 1]) =
        (-α / 2) * (β / 2) * γ * det₃ (v 0) (v 1) (v 2) := by
      simp only [hF, det₃, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      ring
    rw [h2]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (div_ne_zero (neg_ne_zero.2 hα) two_ne_zero)
      (div_ne_zero hβ two_ne_zero)) hγ) h012
  refine ⟨F.equivOfDetNeZero hdet,
    -2 / α, 2 / β, 1 / γ, div_ne_zero (by norm_num) hα, div_ne_zero (by norm_num) hβ,
    div_ne_zero one_ne_zero hγ, ?_, ?_, ?_, ?_⟩
  all_goals
    change _ = F _
    rw [hF]
    funext j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, h3]
    field_simp
    ring

/-- The normal form for the configurations in which the first four vectors have standard
coordinates. -/
private theorem normal_form {x : Fin 14 → Fin 3 → ℝ} {s₀ : ℝ} (h0 : s₀ ≠ 0)
    (hs₀ : |s₀| < 3 - 2 * √2)
    (h : ∀ i j k, det₃ (x i) (x j) (x k) = 0 ↔
      det₃ (fourteenVectors s₀ i) (fourteenVectors s₀ j) (fourteenVectors s₀ k) = 0)
    {a b c : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (x0 : x 0 = ![a, 0, 0])
    (x1 : x 1 = ![0, b, 0]) (x2 : x 2 = ![c, -c, c]) (x3 : x 3 = ![-1, 1, 1]) :
    ∃ (s : ℝ) (d : Fin 14 → ℝ), s ≠ 0 ∧ (∀ i, d i ≠ 0) ∧ ∀ i, x i = d i • fourteenVectors s i := by
  -- the zero determinants
  have hz : ∀ i j k, IntPoly.lowSign (fourteenDet i j k) = 0 → det₃ (x i) (x j) (x k) = 0 :=
    fun i j k hk => (h i j k).2 (sign_eq_zero_iff.1 ((sign_det₃_fourteenVectors h0 hs₀ i j k).trans
      hk))
  have hn : ∀ i j k, IntPoly.lowSign (fourteenDet i j k) ≠ 0 → det₃ (x i) (x j) (x k) ≠ 0 :=
    fun i j k hk h1 => hk ((sign_det₃_fourteenVectors h0 hs₀ i j k).symm.trans
      (sign_eq_zero_iff.2 ((h i j k).1 h1)))
  -- the third coordinates
  have hd : ∀ k, IntPoly.lowSign (fourteenDet 0 1 k) ≠ 0 → x k 2 ≠ 0 := by
    intro k hk h1
    apply hn 0 1 k hk
    simp [det₃, x0, x1, h1]
  have d4 := hd 4 (by decide +kernel)
  have d5 := hd 5 (by decide +kernel)
  have d6 := hd 6 (by decide +kernel)
  have d7 := hd 7 (by decide +kernel)
  have d8 := hd 8 (by decide +kernel)
  have d9 := hd 9 (by decide +kernel)
  have d10 := hd 10 (by decide +kernel)
  have d11 := hd 11 (by decide +kernel)
  have d12 := hd 12 (by decide +kernel)
  have d13 := hd 13 (by decide +kernel)
  -- lines through the points `0` and `1`, and through two points with known coordinates
  have row : ∀ i k Y, x i 2 ≠ 0 → x i 1 = x i 2 * Y → det₃ (x 0) (x i) (x k) = 0 →
      x k 1 = x k 2 * Y := by
    intro i k Y hi hY h1
    have h2 : (a * x i 2) * (x k 1 - x k 2 * Y) = 0 := by
      rw [← neg_eq_zero, ← h1]
      simp only [det₃, x0, hY, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    exact sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_left (mul_ne_zero ha hi))
  have col : ∀ i k X, x i 2 ≠ 0 → x i 0 = x i 2 * X → det₃ (x 1) (x i) (x k) = 0 →
      x k 0 = x k 2 * X := by
    intro i k X hi hX h1
    have h2 : (b * x i 2) * (x k 0 - x k 2 * X) = 0 := by
      rw [← h1]
      simp only [det₃, x1, hX, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    exact sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_left (mul_ne_zero hb hi))
  have line : ∀ i j k X Y X' Y', x i 2 ≠ 0 → x j 2 ≠ 0 → x i 0 = x i 2 * X → x i 1 = x i 2 * Y →
      x j 0 = x j 2 * X' → x j 1 = x j 2 * Y' → det₃ (x i) (x j) (x k) = 0 →
        (Y - Y') * x k 0 + (X' - X) * x k 1 + (X * Y' - Y * X') * x k 2 = 0 := by
    intro i j k X Y X' Y' hi hj h1 h2 h3 h4 h5
    refine (mul_eq_zero.1 (?_ : x i 2 * x j 2 * _ = 0)).resolve_left (mul_ne_zero hi hj)
    rw [← h5]
    simp only [det₃, h1, h2, h3, h4]
    ring
  -- the points `2` to `4`
  have d2 : x 2 2 ≠ 0 := by rw [x2]; simpa using hc
  have d3 : x 3 2 ≠ 0 := by rw [x3]; simp
  have u2 : x 2 0 = x 2 2 * 1 := by simp [x2]
  have v2 : x 2 1 = x 2 2 * -1 := by simp [x2]
  have u3 : x 3 0 = x 3 2 * -1 := by simp [x3]
  have v3 : x 3 1 = x 3 2 * 1 := by simp [x3]
  obtain ⟨s, u4⟩ : ∃ s, x 4 0 = x 4 2 * s := ⟨x 4 0 / x 4 2, (mul_div_cancel₀ _ d4).symm⟩
  have v4 : x 4 1 = x 4 2 * -s := by
    have h1 := line 2 3 4 _ _ _ _ d2 d3 u2 v2 u3 v3 (hz 2 3 4 (by decide +kernel))
    linear_combination -(1 / 2 : ℝ) * h1 - u4
  -- the parameter is different from `1` and `-1`
  have hs1 : s - 1 ≠ 0 := by
    intro h1
    apply hn 1 2 4 (by decide +kernel)
    simp only [det₃, x1, x2, u4, v4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination (b * c * x 4 2) * h1
  have hs2 : s + 1 ≠ 0 := by
    intro h1
    apply hn 0 3 4 (by decide +kernel)
    simp only [det₃, x0, x3, u4, v4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination (a * x 4 2) * h1
  -- each of the other points is the intersection of two lines
  have v5 := row 3 5 _ d3 v3 (hz 0 3 5 (by decide +kernel))
  have u5 := col 4 5 _ d4 u4 (hz 1 4 5 (by decide +kernel))
  have v6 := row 4 6 _ d4 v4 (hz 0 4 6 (by decide +kernel))
  have u6 := col 2 6 _ d2 u2 (hz 1 2 6 (by decide +kernel))
  have v7 := row 4 7 _ d4 v4 (hz 0 4 7 (by decide +kernel))
  have u7 : x 7 0 = x 7 2 * ((-s ^ 2 + 2 * s + 1) / 2) := by
    have h1 := line 2 5 7 _ _ _ _ d2 d5 u2 v2 u5 v5 (hz 2 5 7 (by decide +kernel))
    linear_combination -(1 / 2 : ℝ) * h1 + (s - 1) / 2 * v7
  have u8 := col 4 8 _ d4 u4 (hz 1 4 8 (by decide +kernel))
  have v8 : x 8 1 = x 8 2 * ((-s ^ 2 - 2 * s + 1) / 2) := by
    have h1 := line 3 6 8 _ _ _ _ d3 d6 u3 v3 u6 v6 (hz 3 6 8 (by decide +kernel))
    linear_combination (1 / 2 : ℝ) * h1 - (1 + s) / 2 * u8
  have u9 := col 7 9 _ d7 u7 (hz 1 7 9 (by decide +kernel))
  have v9 : x 9 1 = x 9 2 * -((-s ^ 2 + 2 * s + 1) / 2) := by
    have h1 := line 2 3 9 _ _ _ _ d2 d3 u2 v2 u3 v3 (hz 2 3 9 (by decide +kernel))
    linear_combination -(1 / 2 : ℝ) * h1 - u9
  have v10 := row 8 10 _ d8 v8 (hz 0 8 10 (by decide +kernel))
  have u10 : x 10 0 = x 10 2 * -((-s ^ 2 - 2 * s + 1) / 2) := by
    have h1 := line 2 3 10 _ _ _ _ d2 d3 u2 v2 u3 v3 (hz 2 3 10 (by decide +kernel))
    linear_combination -(1 / 2 : ℝ) * h1 - v10
  have u11 := col 10 11 _ d10 u10 (hz 1 10 11 (by decide +kernel))
  have v11 : x 11 1 = x 11 2 * ((-s ^ 2 - 6 * s - 3) / 2) := by
    have h1 := line 6 9 11 _ _ _ _ d6 d9 u6 v6 u9 v9 (hz 6 9 11 (by decide +kernel))
    rw [u11] at h1
    refine sub_eq_zero.1 ((mul_eq_zero.1 (?_ : (s - 1) ^ 2 * _ = 0)).resolve_left
      (pow_ne_zero 2 hs1))
    linear_combination -2 * h1
  have v12 := row 9 12 _ d9 v9 (hz 0 9 12 (by decide +kernel))
  have u12 : x 12 0 = x 12 2 * ((-s ^ 2 + 6 * s - 3) / 2) := by
    have h1 := line 5 10 12 _ _ _ _ d5 d10 u5 v5 u10 v10 (hz 5 10 12 (by decide +kernel))
    rw [v12] at h1
    refine sub_eq_zero.1 ((mul_eq_zero.1 (?_ : (s + 1) ^ 2 * _ = 0)).resolve_left
      (pow_ne_zero 2 hs2))
    linear_combination 2 * h1
  have v13 := row 2 13 _ d2 v2 (hz 0 2 13 (by decide +kernel))
  have u13 := col 3 13 _ d3 u3 (hz 1 3 13 (by decide +kernel))
  let d : Fin 14 → ℝ := ![a, b, c, 1, x 4 2, x 5 2, x 6 2, x 7 2 / 2, x 8 2 / 2, x 9 2 / 2,
    x 10 2 / 2, x 11 2 / 2, x 12 2 / 2, x 13 2]
  have hx : ∀ i, x i = d i • fourteenVectors s i := by
    intro i
    fin_cases i
    · simp [d, x0, fourteenVectors]
    · simp [d, x1, fourteenVectors]
    · simp [d, x2, fourteenVectors]
    · simp [d, x3, fourteenVectors]
    · exact eq_smul u4 v4 (mul_one _).symm
    · exact eq_smul u5 v5 (mul_one _).symm
    · exact eq_smul u6 v6 (mul_one _).symm
    · exact eq_half_smul u7 v7 (by ring) (by ring)
    · exact eq_half_smul u8 v8 (by ring) (by ring)
    · exact eq_half_smul u9 v9 (by ring) (by ring)
    · exact eq_half_smul u10 v10 (by ring) (by ring)
    · exact eq_half_smul u11 v11 (by ring) (by ring)
    · exact eq_half_smul u12 v12 (by ring) (by ring)
    · exact eq_smul u13 v13 (mul_one _).symm
  refine ⟨s, d, ?_, ?_, hx⟩
  · rintro rfl
    apply hn 11 12 13 (by decide +kernel)
    rw [hx, hx, hx, det₃_smul, det₃_fourteenVectors_last]
    simp
  · intro i
    fin_cases i
    exacts [ha, hb, hc, one_ne_zero, d4, d5, d6, div_ne_zero d7 two_ne_zero,
      div_ne_zero d8 two_ne_zero, div_ne_zero d9 two_ne_zero, div_ne_zero d10 two_ne_zero,
      div_ne_zero d11 two_ne_zero, div_ne_zero d12 two_ne_zero, d13]

/-- **The normal form**: a configuration with the same linearly dependent triples as
`fourteenVectors s₀`, where `0 < |s₀| < 3 - 2 * √2`, is `fourteenVectors s` for some `s ≠ 0` up to
a linear isomorphism and factors different from zero. -/
theorem exists_eq_smul_fourteenVectors {s₀ : ℝ} (h0 : s₀ ≠ 0) (hs₀ : |s₀| < 3 - 2 * √2)
    (h : ∀ i j k, det₃ (v i) (v j) (v k) = 0 ↔
      det₃ (fourteenVectors s₀ i) (fourteenVectors s₀ j) (fourteenVectors s₀ k) = 0) :
    ∃ (s : ℝ) (L : (Fin 3 → ℝ) ≃ₗ[ℝ] Fin 3 → ℝ) (c : Fin 14 → ℝ), s ≠ 0 ∧ (∀ i, c i ≠ 0) ∧
      ∀ i, v i = c i • L (fourteenVectors s i) := by
  have hn : ∀ i j k, IntPoly.lowSign (fourteenDet i j k) ≠ 0 → det₃ (v i) (v j) (v k) ≠ 0 :=
    fun i j k hk h1 => hk ((sign_det₃_fourteenVectors h0 hs₀ i j k).symm.trans
      (sign_eq_zero_iff.2 ((h i j k).1 h1)))
  obtain ⟨L, a, b, c, ha, hb, hc, h1, h2, h3, h4⟩ := exists_basis (hn 0 1 2 (by decide +kernel))
    (hn 0 1 3 (by decide +kernel)) (hn 0 2 3 (by decide +kernel)) (hn 1 2 3 (by decide +kernel))
  have hL : LinearMap.det (L.symm : (Fin 3 → ℝ) →ₗ[ℝ] Fin 3 → ℝ) ≠ 0 :=
    (LinearEquiv.isUnit_det' L.symm).ne_zero
  obtain ⟨s, d, hs, hd, hx⟩ := normal_form (x := fun i => L.symm (v i)) h0 hs₀ (fun i j k => by
      rw [← h]
      have := det₃_map (L.symm : (Fin 3 → ℝ) →ₗ[ℝ] Fin 3 → ℝ) (v i) (v j) (v k)
      simp only [LinearEquiv.coe_coe] at this
      rw [this, mul_eq_zero, or_iff_right hL]) ha hb hc
    (L.symm_apply_eq.2 h1) (L.symm_apply_eq.2 h2) (L.symm_apply_eq.2 h3) (L.symm_apply_eq.2 h4)
  refine ⟨s, L, d, hs, hd, fun i => ?_⟩
  rw [← map_smul, ← hx, L.apply_symm_apply]

/-- **The side is never zero** for a configuration with the oriented matroid of the fourteen
vectors. -/
theorem parameterSide_ne_zero {s₀ : ℝ} (h0 : s₀ ≠ 0) (hs₀ : |s₀| < 3 - 2 * √2)
    (h : ofVectors ℝ v = ofVectors ℝ (fourteenVectors s₀)) : parameterSide v ≠ 0 := by
  obtain ⟨s, L, c, hs, hc, hv⟩ := exists_eq_smul_fourteenVectors h0 hs₀
    (det₃_eq_zero_iff_of_ofVectors_eq h)
  have h1 := parameterSide_smul_map (v := fourteenVectors s) c L
  simp only [LinearEquiv.coe_coe, ← hv] at h1
  rw [show (fun i => v i) = v from rfl] at h1
  rw [h1, parameterSide_fourteenVectors]
  have hL : LinearMap.det (L : (Fin 3 → ℝ) →ₗ[ℝ] Fin 3 → ℝ) ≠ 0 :=
    (LinearEquiv.isUnit_det' L).ne_zero
  have := hc 0
  have := hc 1
  have := hc 2
  have := hc 3
  have := hc 4
  have := hc 13
  positivity

/-- **The side is an invariant**: linear isomorphisms, also those that reverse the orientation, and
positive factors do not change its sign. -/
theorem sign_parameterSide_of_eq (L : (Fin 3 → ℝ) ≃ₗ[ℝ] Fin 3 → ℝ) {c : Fin 14 → ℝ}
    (hc : ∀ i, 0 < c i) (h : ∀ i, w i = c i • L (v i)) :
    SignType.sign (parameterSide w) = SignType.sign (parameterSide v) := by
  have h1 := parameterSide_smul_map (v := v) c L
  simp only [LinearEquiv.coe_coe, ← h] at h1
  rw [show (fun i => w i) = w from rfl] at h1
  have hL : LinearMap.det (L : (Fin 3 → ℝ) →ₗ[ℝ] Fin 3 → ℝ) ≠ 0 :=
    (LinearEquiv.isUnit_det' L).ne_zero
  rw [h1, sign_mul, sign_pos, one_mul]
  have := hc 0
  have := hc 1
  have := hc 2
  have := hc 3
  have := hc 4
  have := hc 13
  positivity

theorem continuous_parameterSide : Continuous parameterSide := by
  unfold parameterSide det₃
  fun_prop

/-- **Continuous families of realizations** of the oriented matroid of the fourteen vectors are on
one side. -/
theorem parameterSide_pos_iff {T : Type*} [TopologicalSpace T] [PreconnectedSpace T] {s₀ : ℝ}
    (h0 : s₀ ≠ 0) (hs₀ : |s₀| < 3 - 2 * √2) {g : T → Fin 14 → Fin 3 → ℝ}
    (hg : ∀ i, Continuous fun t => g t i)
    (h : ∀ t, ofVectors ℝ (g t) = ofVectors ℝ (fourteenVectors s₀)) (t t' : T) :
    0 < parameterSide (g t) ↔ 0 < parameterSide (g t') := by
  have hc : Continuous fun t => parameterSide (g t) :=
    continuous_parameterSide.comp (continuous_pi hg)
  have h1 : ∀ t t', 0 < parameterSide (g t) → 0 < parameterSide (g t') := by
    intro t t' ht
    by_contra h2
    obtain ⟨u, hu⟩ := mem_range_of_exists_le_of_exists_ge hc ⟨t', not_lt.1 h2⟩ ⟨t, ht.le⟩
    exact parameterSide_ne_zero h0 hs₀ (h u) hu
  exact ⟨h1 t t', h1 t' t⟩

/-- Linear isomorphisms and positive factors do not change the oriented matroid. -/
theorem ofVectors_eq_of_eq_smul (L : (Fin 3 → ℝ) ≃ₗ[ℝ] Fin 3 → ℝ) {c : Fin 14 → ℝ}
    (hc : ∀ i, 0 < c i) (h : ∀ i, w i = c i • L (v i)) : ofVectors ℝ w = ofVectors ℝ v := by
  rw [show w = fun i => c i • (L ∘ v) i from funext h, ofVectors_smul _ hc]
  exact ofVectors_congr (VectorConfiguration.values_comp v (L := L.toLinearMap) L.injective)

private theorem sign_aux₁ : ∀ a b c ε : SignType, a * b * c = ε → a ≠ 0 → b ≠ 0 → c ≠ 0 →
    c = ε * (a * b) := by decide

private theorem sign_aux₂ : ∀ a b c d : SignType, a * b * c * -1 = d * -1 → a ≠ 0 → b ≠ 0 →
    c ≠ 0 → c = d * (a * b) := by decide

private theorem det₃_zero_one (r : ℝ) (i : Fin 14) : det₃ (fourteenVectors r 0)
    (fourteenVectors r 1) (fourteenVectors r i) = fourteenVectors r i 2 := by
  simp [det₃, fourteenVectors]

private theorem third_pos (r : ℝ) : ∀ i : Fin 14, i ≠ 0 → i ≠ 1 → 0 < fourteenVectors r i 2 := by
  intro i hi hi'
  fin_cases i
  · exact absurd rfl hi
  · exact absurd rfl hi'
  all_goals first | exact one_pos | exact two_pos

/-- The factors in the normal form of the oriented matroid have a common sign. -/
private theorem exists_sign_eq {s₀ s : ℝ} {c : Fin 14 → ℝ} (hc : ∀ i, c i ≠ 0)
    (h : ofVectors ℝ (fun i => c i • fourteenVectors s i) = ofVectors ℝ (fourteenVectors s₀)) :
    ∀ i, SignType.sign (c i) = SignType.sign (c 13) := by
  have hc' : ∀ i, SignType.sign (c i) ≠ 0 := fun i => sign_ne_zero.2 (hc i)
  obtain ⟨ε, hε⟩ := exists_sign_det₃ (i := 0) (j := 1) (k := 2) h (by simp [det₃, fourteenVectors])
  obtain ⟨δ, hδ⟩ := exists_sign_det₃ (i := 2) (j := 3) (k := 0) h
    (by simp [det₃, fourteenVectors])
  simp only [det₃_smul, sign_mul] at hε hδ
  -- the determinants with the first two vectors are positive
  have h1 : ∀ r : ℝ, ∀ i : Fin 14, i ≠ 0 → i ≠ 1 → SignType.sign (det₃ (fourteenVectors r 0)
      (fourteenVectors r 1) (fourteenVectors r i)) = 1 := fun r i hi hi' =>
    sign_pos (by rw [det₃_zero_one]; exact third_pos r i hi hi')
  have h2 : ∀ i : Fin 14, i ≠ 0 → i ≠ 1 →
      SignType.sign (c i) = ε * (SignType.sign (c 0) * SignType.sign (c 1)) := by
    intro i hi hi'
    have h3 := hε i
    rw [h1 s i hi hi', h1 s₀ i hi hi', mul_one, mul_one] at h3
    exact sign_aux₁ _ _ _ _ h3 (hc' _) (hc' _) (hc' _)
  -- the determinants with the third and the fourth vector
  have h3 : ∀ r : ℝ, SignType.sign (det₃ (fourteenVectors r 2) (fourteenVectors r 3)
      (fourteenVectors r 0)) = -1 := fun r => sign_neg (by simp [det₃, fourteenVectors])
  have h4 : ∀ r : ℝ, SignType.sign (det₃ (fourteenVectors r 2) (fourteenVectors r 3)
      (fourteenVectors r 1)) = -1 := fun r => sign_neg (by simp [det₃, fourteenVectors])
  have h5 : ∀ r : ℝ, SignType.sign (det₃ (fourteenVectors r 2) (fourteenVectors r 3)
      (fourteenVectors r 13)) = 1 := fun r => sign_pos (by simp [det₃, fourteenVectors])
  have e0 := hδ 0
  have e1 := hδ 1
  have e13 := hδ 13
  rw [h3, h3] at e0
  rw [h4, h4] at e1
  rw [h5, h5, mul_one, mul_one] at e13
  have e0' := sign_aux₂ _ _ _ _ e0 (hc' _) (hc' _) (hc' _)
  have e1' := sign_aux₂ _ _ _ _ e1 (hc' _) (hc' _) (hc' _)
  have e13' := sign_aux₁ _ _ _ _ e13 (hc' _) (hc' _) (hc' _)
  intro i
  by_cases hi : i = 0
  · rw [hi, e0', e13']
  by_cases hi' : i = 1
  · rw [hi', e1', e13']
  rw [h2 i hi hi', h2 13 (by decide) (by decide)]

/-- The range of the parameter. -/
private theorem abs_lt_of_ofVectors_eq {s₀ s : ℝ} (hs₀ : |s₀| < 3 - 2 * √2)
    (h : ofVectors ℝ (fourteenVectors s) = ofVectors ℝ (fourteenVectors s₀)) :
    |s| < 3 - 2 * √2 := by
  -- signs of two determinants, one of which is constant
  have key : ∀ i j k l : Fin 14, det₃ (fourteenVectors s₀ i) (fourteenVectors s₀ j)
      (fourteenVectors s₀ k) ≠ 0 → det₃ (fourteenVectors s i) (fourteenVectors s j)
        (fourteenVectors s k) = det₃ (fourteenVectors s₀ i) (fourteenVectors s₀ j)
          (fourteenVectors s₀ k) → SignType.sign (det₃ (fourteenVectors s i) (fourteenVectors s j)
            (fourteenVectors s l)) = SignType.sign (det₃ (fourteenVectors s₀ i)
              (fourteenVectors s₀ j) (fourteenVectors s₀ l)) := by
    intro i j k l h0 h1
    obtain ⟨ε, hε⟩ := exists_sign_det₃ h h0
    have h2 := hε k
    rw [h1] at h2
    have h3 : ε = 1 := by
      have aux : ∀ a ε : SignType, a ≠ 0 → a = ε * a → ε = 1 := by decide
      exact aux _ _ (sign_ne_zero.2 h0) h2
    rw [hε, h3, one_mul]
  obtain ⟨p1, p2, p3⟩ := quadratics_pos hs₀
  obtain ⟨p4, p5⟩ := abs_lt.1 p3
  have k1 := key 2 1 0 4 (by simp [det₃, fourteenVectors]) (by simp [det₃, fourteenVectors])
  have k2 := key 0 3 1 4 (by simp [det₃, fourteenVectors]) (by simp [det₃, fourteenVectors])
  have k3 := key 0 2 1 11 (by simp [det₃, fourteenVectors]) (by simp [det₃, fourteenVectors])
  have k4 := key 1 3 0 12 (by simp [det₃, fourteenVectors]) (by simp [det₃, fourteenVectors])
  have q1 : ∀ r : ℝ, det₃ (fourteenVectors r 2) (fourteenVectors r 1) (fourteenVectors r 4) =
      1 - r := fun r => by
    simp [det₃, fourteenVectors]
    ring
  have q2 : ∀ r : ℝ, det₃ (fourteenVectors r 0) (fourteenVectors r 3) (fourteenVectors r 4) =
      1 + r := fun r => by
    simp [det₃, fourteenVectors]
  have q3 : ∀ r : ℝ, det₃ (fourteenVectors r 0) (fourteenVectors r 2) (fourteenVectors r 11) =
      r ^ 2 + 6 * r + 1 := fun r => by
    simp [det₃, fourteenVectors]
    ring
  have q4 : ∀ r : ℝ, det₃ (fourteenVectors r 1) (fourteenVectors r 3) (fourteenVectors r 12) =
      -(r ^ 2 - 6 * r + 1) := fun r => by
    simp [det₃, fourteenVectors]
    ring
  rw [q1, q1, sign_pos (by linarith : 0 < 1 - s₀), sign_eq_one_iff] at k1
  rw [q2, q2, sign_pos (by linarith : 0 < 1 + s₀), sign_eq_one_iff] at k2
  rw [q3, q3, sign_pos p1, sign_eq_one_iff] at k3
  rw [q4, q4, sign_neg (neg_neg_of_pos p2), sign_eq_neg_one_iff] at k4
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h3 := Real.sqrt_nonneg 2
  rw [abs_lt]
  constructor
  · by_contra! h4
    nlinarith
  · by_contra! h4
    nlinarith

/-- **The normal form for the oriented matroid**: a configuration with the oriented matroid of the
fourteen vectors is `fourteenVectors s` with `0 < |s| < 3 - 2 * √2`, up to a linear isomorphism and
positive factors. -/
theorem exists_pos_eq_smul_fourteenVectors {s₀ : ℝ} (h0 : s₀ ≠ 0) (hs₀ : |s₀| < 3 - 2 * √2)
    (h : ofVectors ℝ v = ofVectors ℝ (fourteenVectors s₀)) :
    ∃ (s : ℝ) (L : (Fin 3 → ℝ) ≃ₗ[ℝ] Fin 3 → ℝ) (c : Fin 14 → ℝ), s ≠ 0 ∧ |s| < 3 - 2 * √2 ∧
      (∀ i, 0 < c i) ∧ ∀ i, v i = c i • L (fourteenVectors s i) := by
  obtain ⟨s, L, c, hs, hc, hv⟩ := exists_eq_smul_fourteenVectors h0 hs₀
    (det₃_eq_zero_iff_of_ofVectors_eq h)
  have h1 : ofVectors ℝ (fun i => c i • fourteenVectors s i) =
      ofVectors ℝ (fourteenVectors s₀) := by
    rw [← h]
    refine (ofVectors_eq_of_eq_smul L (fun _ => one_pos) fun i => ?_).symm
    rw [one_smul, map_smul, hv]
  have h2 := exists_sign_eq hc h1
  -- the common sign goes to the linear map
  obtain ⟨L', c', hc', hv'⟩ : ∃ (L' : (Fin 3 → ℝ) ≃ₗ[ℝ] Fin 3 → ℝ) (c' : Fin 14 → ℝ),
      (∀ i, 0 < c' i) ∧ ∀ i, v i = c' i • L' (fourteenVectors s i) := by
    rcases (hc 13).lt_or_gt with h3 | h3
    · refine ⟨L.trans (LinearEquiv.neg ℝ), fun i => -c i, fun i => ?_, fun i => ?_⟩
      · have h4 := h2 i
        rw [sign_neg h3, sign_eq_neg_one_iff] at h4
        exact neg_pos.2 h4
      · rw [hv, LinearEquiv.trans_apply, LinearEquiv.neg_apply, smul_neg, neg_smul, neg_neg]
    · refine ⟨L, c, fun i => ?_, hv⟩
      have h4 := h2 i
      rwa [sign_pos h3, sign_eq_one_iff] at h4
  exact ⟨s, L', c', hs, abs_lt_of_ofVectors_eq hs₀
    ((ofVectors_eq_of_eq_smul L' hc' hv').symm.trans h), hc', hv'⟩

end TopComb.OrientedMatroid

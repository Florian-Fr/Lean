module

public import TopComb.ConvexSurfaceArea.Basic
public import TopComb.ConvexVolume.ExtremalSimplices
import Mathlib.Geometry.Euclidean.Circumcenter
import TopComb.ConvexSurfaceArea.GaugeFormula

/-!
# The surface area of a regular simplex

All facets of a regular `n`-dimensional simplex with circumradius `R` touch the ball of radius
`R / n` around its centre. The simplex is therefore an intersection of half-spaces
`⟪uᵢ, x - c⟫ ≤ R / n` with unit vectors `uᵢ` (`closedInterior_eq_setOf_inner_le`), and its surface
area is `n² / R` times its volume. If the volume is one, then the surface area is
`n ^ (3 / 2) (n + 1) ^ ((n + 1) / (2 n)) / (n !) ^ (1 / n)`
(`surfaceArea_closedInterior_of_equilateral`).

For `n = 2` this is the perimeter `2 · 3 ^ (3 / 4)` of an equilateral triangle of area one.
-/

@[expose] public section

open Affine Bornology Metric Module MeasureTheory Set
open scoped ENNReal Nat RealInnerProductSpace

namespace TopComb.ConvexSurfaceArea

/-- The surface area `n ^ (3 / 2) (n + 1) ^ ((n + 1) / (2 n)) / (n !) ^ (1 / n)` of the regular
`n`-dimensional simplex of volume one, see `surfaceArea_closedInterior_of_equilateral`. -/
noncomputable def regularSimplexSurfaceArea (n : ℕ) : ℝ :=
  (n : ℝ) ^ (3 / 2 : ℝ) * (n + 1 : ℝ) ^ ((n + 1) / (2 * n) : ℝ) / (n ! : ℝ) ^ (1 / n : ℝ)

/-- The surface area of the regular simplex of volume one in terms of the volume of the regular
simplex circumscribed about the unit ball. -/
theorem regularSimplexSurfaceArea_eq {n : ℕ} (hn : n ≠ 0) :
    regularSimplexSurfaceArea n =
      n * (regularSimplexVolume n * (n : ℝ) ^ n) ^ (1 / n : ℝ) := by
  have hn0 : (0 : ℝ) < n := by positivity
  have hn1 : (0 : ℝ) < n + 1 := by positivity
  have h1 : regularSimplexVolume n * (n : ℝ) ^ n =
      (n : ℝ) ^ (n / 2 : ℝ) * (n + 1 : ℝ) ^ ((n + 1) / 2 : ℝ) / n ! := by
    have h2 : (n : ℝ) ^ n = (n : ℝ) ^ (n / 2 : ℝ) * (n : ℝ) ^ (n / 2 : ℝ) := by
      rw [← Real.rpow_add hn0, add_halves, Real.rpow_natCast]
    have h3 : (n + 1 : ℝ) ^ ((n + 1) / 2 : ℝ) = (n + 1 : ℝ) ^ (n / 2 : ℝ) * √(n + 1) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hn1]
      congr 1
      ring
    have h4 : (n : ℝ) ^ (n / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hn0 _).ne'
    rw [regularSimplexVolume, Real.div_rpow hn1.le hn0.le, h2, h3]
    field_simp
  rw [h1, Real.div_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity)
    (by positivity), ← Real.rpow_mul hn0.le, ← Real.rpow_mul hn1.le, regularSimplexSurfaceArea,
    show (n / 2 * (1 / n) : ℝ) = 1 / 2 by field_simp,
    show ((n + 1) / 2 * (1 / n) : ℝ) = (n + 1) / (2 * n) by field_simp,
    show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hn0, Real.rpow_one]
  ring

theorem regularSimplexSurfaceArea_nonneg (n : ℕ) : 0 ≤ regularSimplexSurfaceArea n := by
  unfold regularSimplexSurfaceArea
  positivity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}

/-- **Barycentric coordinates in a regular simplex** with circumradius `R` and centre `c`: the point
`x` has coordinates `tⱼ` with `⟪sⱼ - c, x - c⟫ = R² / n ((n + 1) tⱼ - 1)`. -/
theorem exists_coord_of_equilateral (hn : n ≠ 0) (hE : finrank ℝ E = n) (s : Simplex ℝ E n)
    {c : E} {R : ℝ} (hR : 0 ≤ R) (h : ∀ i, ‖s.points i - c‖ = R) (hs : s.Equilateral) (x : E) :
    ∃ t : Fin (n + 1) → ℝ, ∑ j, t j = 1 ∧ x - c = ∑ j, t j • (s.points j - c) ∧
      (∀ j, ⟪s.points j - c, x - c⟫ = R ^ 2 / n * ((n + 1) * t j - 1)) ∧
        (x ∈ s.closedInterior ↔ ∀ j, 0 ≤ t j) := by
  have hn0 : (0 : ℝ) < n := by positivity
  have h' := (forall_inner_vertex_iff_equilateral hn hE s hR).2 ⟨h, hs⟩
  have : FiniteDimensional ℝ E := .of_finrank_pos (by omega)
  let b : AffineBasis (Fin (n + 1)) ℝ E :=
    ⟨s.points, s.independent, s.independent.affineSpan_eq_top_iff_card_eq_finrank_add_one.2
      (by rw [hE, Fintype.card_fin])⟩
  have h1 : x - c = ∑ i, b.coord i x • (s.points i - c) := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, b.sum_coord_apply_eq_one,
      one_smul]
    exact congrArg (· - c) (b.linear_combination_coord_eq_self x).symm
  refine ⟨fun j ↦ b.coord j x, b.sum_coord_apply_eq_one x, h1, fun j ↦ ?_, ?_⟩
  · have h3 (i) : b.coord i x * ⟪s.points j - c, s.points i - c⟫ =
        (if j = i then (n + 1) * (R ^ 2 / n) * b.coord i x else 0) - R ^ 2 / n * b.coord i x := by
      rw [h']
      split_ifs
      · field_simp
        ring
      · ring
    simp only [h1, inner_sum, real_inner_smul_right, h3, Finset.sum_sub_distrib,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, ← Finset.mul_sum, b.sum_coord_apply_eq_one]
    ring
  · rw [← s.convexHull_eq_closedInterior]
    change x ∈ convexHull ℝ (range b) ↔ _
    rw [b.convexHull_eq_nonneg_coord, mem_ofPred_eq]

/-- **The half-spaces of a regular simplex.** A regular `n`-dimensional simplex with circumradius
`R` and centre `c` consists of the points `x` with `⟪uⱼ, x - c⟫ ≤ R / n`, where `uⱼ` is the unit
vector opposite to the vertex `j`. -/
theorem closedInterior_eq_setOf_inner_le (hn : n ≠ 0) (hE : finrank ℝ E = n) (s : Simplex ℝ E n)
    {c : E} {R : ℝ} (hR : 0 < R) (h : ∀ i, ‖s.points i - c‖ = R) (hs : s.Equilateral) :
    s.closedInterior = {x | ∀ j, ⟪-(R⁻¹ • (s.points j - c)), x - c⟫ ≤ R / n} := by
  ext x
  obtain ⟨t, -, -, h2, h3⟩ := exists_coord_of_equilateral hn hE s hR.le h hs x
  rw [h3, mem_ofPred_eq]
  refine forall_congr' fun j ↦ ?_
  rw [inner_neg_left, real_inner_smul_left, h2]
  have h4 : -(R⁻¹ * (R ^ 2 / n * ((n + 1) * t j - 1))) = R / n - R / n * ((n + 1) * t j) := by
    field_simp
    ring
  rw [h4, sub_le_self_iff, mul_nonneg_iff_of_pos_left (by positivity),
    mul_nonneg_iff_of_pos_left (by positivity)]

/-- The unit vectors opposite to the vertices of a regular simplex. -/
theorem norm_neg_inv_smul_sub {s : Simplex ℝ E n} {c : E} {R : ℝ} (hR : 0 < R)
    (h : ∀ i, ‖s.points i - c‖ = R) (j : Fin (n + 1)) :
    ‖-(R⁻¹ • (s.points j - c))‖ = 1 := by
  rw [norm_neg, norm_smul, h, norm_inv, Real.norm_eq_abs, abs_of_pos hR, inv_mul_cancel₀ hR.ne']

variable [MeasurableSpace E] [BorelSpace E]

/-- The surface area of a regular `n`-dimensional simplex with circumradius `R` is `n² / R` times
its volume. -/
theorem ofReal_mul_surfaceArea_closedInterior_of_equilateral [FiniteDimensional ℝ E] (hn : n ≠ 0)
    (hE : finrank ℝ E = n) (s : Simplex ℝ E n) {c : E} {R : ℝ} (hR : 0 < R)
    (h : ∀ i, ‖s.points i - c‖ = R) (hs : s.Equilateral) :
    ENNReal.ofReal (R / n) * surfaceArea s.closedInterior = n * volume s.closedInterior := by
  have h1 := closedInterior_eq_setOf_inner_le hn hE s hR h hs
  have hb : IsBounded s.closedInterior := s.isCompact_closedInterior.isBounded
  rw [h1] at hb ⊢
  rw [ofReal_mul_surfaceArea_eq_finrank_mul_volume (by positivity) (norm_neg_inv_smul_sub hR h) hb,
    hE]

/-- **The surface area of the regular simplex of volume one** in dimension `n ≥ 1` is
`n ^ (3 / 2) (n + 1) ^ ((n + 1) / (2 n)) / (n !) ^ (1 / n)`. -/
theorem surfaceArea_closedInterior_of_equilateral [FiniteDimensional ℝ E] (hn : n ≠ 0)
    (hE : finrank ℝ E = n) (s : Simplex ℝ E n) (hs : s.Equilateral)
    (hv : volume s.closedInterior = 1) :
    surfaceArea s.closedInterior = ENNReal.ofReal (regularSimplexSurfaceArea n) := by
  have hn0 : (0 : ℝ) < n := by positivity
  have h (i) : ‖s.points i - s.circumcenter‖ = s.circumradius := by
    rw [← dist_eq_norm, s.dist_circumcenter_eq_circumradius]
  have hR : 0 < s.circumradius := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    exact s.circumradius_pos
  set R := s.circumradius
  have h1 := volume_simplex_eq_of_equilateral hn hE s h hs
  have h2 : s.volume = 1 := by
    rw [s.volume_eq_volume_real_closedInterior hE, measureReal_def, hv, ENNReal.toReal_one]
  have h3 : (regularSimplexVolume n * (n : ℝ) ^ n) ^ (1 / n : ℝ) = n / R := by
    have h4 : regularSimplexVolume n * (n : ℝ) ^ n = (n / R) ^ n := by
      rw [div_pow, eq_div_iff (by positivity), mul_right_comm, ← h1, h2, one_mul]
    rw [h4, one_div, Real.pow_rpow_inv_natCast (by positivity) hn]
  have h4 := ofReal_mul_surfaceArea_closedInterior_of_equilateral hn hE s hR h hs
  have h5 : ENNReal.ofReal (R / n) * ENNReal.ofReal (regularSimplexSurfaceArea n) = n := by
    rw [← ENNReal.ofReal_mul (by positivity), regularSimplexSurfaceArea_eq hn, h3,
      ← ENNReal.ofReal_natCast n]
    congr 1
    field_simp
  rw [hv, mul_one, ← h5] at h4
  exact (ENNReal.mul_right_inj (by simpa using div_pos hR hn0) ENNReal.ofReal_ne_top).1 h4

/-- There is a regular simplex of volume one in every dimension `n ≥ 1`. -/
theorem exists_equilateral_simplex_volume_eq_one [FiniteDimensional ℝ E] (hn : n ≠ 0)
    (hE : finrank ℝ E = n) :
    ∃ s : Simplex ℝ E n, s.Equilateral ∧ volume s.closedInterior = 1 := by
  have h0 := regularSimplexVolume_pos n
  obtain ⟨s, h, hs⟩ := exists_equilateral_simplex hn hE (0 : E)
    (R := (regularSimplexVolume n)⁻¹ ^ (1 / n : ℝ)) (by positivity)
  refine ⟨s, hs, ?_⟩
  have h1 := volume_simplex_eq_of_equilateral hn hE s h hs
  rw [one_div, Real.rpow_inv_natCast_pow (by positivity) hn, mul_inv_cancel₀ h0.ne',
    s.volume_eq_volume_real_closedInterior hE, measureReal_def] at h1
  exact (ENNReal.toReal_eq_one_iff _).1 h1

end TopComb.ConvexSurfaceArea

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Order.Setoid.Partition

/-!
# Three-dimensional space is a union of disjoint circles

A round circle in a Euclidean space is the intersection of a sphere of positive radius with a
plane through its centre (`TopComb.IsRoundCircle`). This file proves that `ℝ³` is the union of
pairwise disjoint round circles, by the construction of A. Szulkin, *`ℝ³` is the union of disjoint
circles*, Amer. Math. Monthly 90 (1983), 640–641.

The circles of radius one around the points `(4k + 1, 0, 0)`, `k ∈ ℤ`, in the plane `x₂ = 0`
are pairwise disjoint, one of them passes through the origin, and every sphere around the origin
meets their union in exactly two points `p ≠ q`. The rest of that sphere is a union of disjoint
circles: these are its sections by the planes `R² - ⟪p, x⟫ = t (R² - ⟪q, x⟫)`, `t > 0`, of the
pencil that is spanned by the tangent planes at `p` and `q`.

## Main results

* `TopComb.IsRoundCircle`: round circles in a Euclidean space.
* `TopComb.isRoundCircle_puncturedSphereCircle`: the sections of a sphere by the pencil of planes
  that belongs to two of its points are circles.
* `TopComb.exists_isPartition_isRoundCircle`: `ℝ³` is partitioned into round circles.
* `TopComb.exists_pairwiseDisjoint_isRoundCircle`: the same with a pairwise disjoint family.
-/

@[expose] public section

open Module Set
open scoped RealInnerProductSpace

namespace TopComb

section Circle

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A **round circle**: the set of points of a plane `P` at distance `r > 0` from a point `c` of
`P`. -/
def IsRoundCircle (C : Set E) : Prop :=
  ∃ (c : E) (r : ℝ) (P : AffineSubspace ℝ E), 0 < r ∧ c ∈ P ∧ finrank ℝ P.direction = 2 ∧
    C = Metric.sphere c r ∩ P

/-- In a three-dimensional space the points of the plane `⟪n, x⟫ = d` at distance `r > 0` from a
point `c` of this plane form a round circle. -/
theorem isRoundCircle_of_inner_eq (hE : finrank ℝ E = 3) {n c : E} (hn : n ≠ 0) {r d : ℝ}
    (hr : 0 < r) (hc : ⟪n, c⟫ = d) : IsRoundCircle {x : E | ⟪n, x⟫ = d ∧ ‖x - c‖ = r} := by
  have : FiniteDimensional ℝ E := .of_finrank_pos (by omega)
  refine ⟨c, r, AffineSubspace.mk' c (ℝ ∙ n)ᗮ, hr, AffineSubspace.self_mem_mk' _ _, ?_, ?_⟩
  · rw [AffineSubspace.direction_mk']
    have h := (ℝ ∙ n).finrank_add_finrank_orthogonal
    rw [finrank_span_singleton hn, hE] at h
    omega
  · ext x
    simp only [mem_ofPred_eq, mem_inter_iff, mem_sphere_iff_norm, SetLike.mem_coe,
      AffineSubspace.mem_mk', vsub_eq_sub, Submodule.mem_orthogonal_singleton_iff_inner_right,
      inner_sub_right, hc, sub_eq_zero]
    exact and_comm

/-- The section of the sphere of radius `R` around the origin by a plane `⟪n, x⟫ = d` at distance
less than `R` from the origin is a round circle. -/
theorem isRoundCircle_norm_eq_inner_eq (hE : finrank ℝ E = 3) {n : E} (hn : n ≠ 0) {R d : ℝ}
    (h : d ^ 2 < R ^ 2 * ‖n‖ ^ 2) : IsRoundCircle {x : E | ‖x‖ ^ 2 = R ^ 2 ∧ ⟪n, x⟫ = d} := by
  have hn' : 0 < ‖n‖ := norm_pos_iff.2 hn
  have hpos : 0 < R ^ 2 - d ^ 2 / ‖n‖ ^ 2 := by
    rw [sub_pos, div_lt_iff₀ (by positivity)]
    exact h
  have hc : ⟪n, (d / ‖n‖ ^ 2) • n⟫ = d := by
    rw [inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
  convert isRoundCircle_of_inner_eq hE hn (Real.sqrt_pos.2 hpos) hc using 1
  ext x
  rw [mem_ofPred_eq, mem_ofPred_eq, and_comm]
  refine and_congr_right fun hx ↦ ?_
  rw [← sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _), Real.sq_sqrt hpos.le, norm_sub_sq_real,
    inner_smul_right, real_inner_comm, hx, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have : (d / ‖n‖ ^ 2) ^ 2 * ‖n‖ ^ 2 = d ^ 2 / ‖n‖ ^ 2 := by field_simp
  rw [this]
  constructor <;> intro h' <;> linear_combination h' + 0 * hx

/-- The circle through `x` in the partition of the sphere around the origin without its points `p`
and `q`: the section by the plane of the pencil of the tangent planes at `p` and `q` that
contains `x`. -/
def puncturedSphereCircle (p q x : E) : Set E :=
  {y | ‖y‖ ^ 2 = ‖x‖ ^ 2 ∧
    (‖x‖ ^ 2 - ⟪p, y⟫) * (‖x‖ ^ 2 - ⟪q, x⟫) = (‖x‖ ^ 2 - ⟪p, x⟫) * (‖x‖ ^ 2 - ⟪q, y⟫)}

theorem mem_puncturedSphereCircle_self (p q x : E) : x ∈ puncturedSphereCircle p q x :=
  ⟨rfl, rfl⟩

/-- Distinct vectors of the same norm have inner product less than the square of the norm. -/
theorem inner_lt_sq_norm_of_ne {x y : E} (h : ‖x‖ = ‖y‖) (hne : x ≠ y) : ⟪x, y⟫ < ‖y‖ ^ 2 := by
  have h1 : 0 < ‖x - y‖ ^ 2 := by
    have := norm_pos_iff.2 (sub_ne_zero.2 hne)
    positivity
  rw [norm_sub_sq_real, h] at h1
  linarith

variable {p q x y : E}

theorem isRoundCircle_puncturedSphereCircle (hE : finrank ℝ E = 3) (hp : ‖p‖ = ‖x‖)
    (hq : ‖q‖ = ‖x‖) (hpq : p ≠ q) (hxp : x ≠ p) (hxq : x ≠ q) :
    IsRoundCircle (puncturedSphereCircle p q x) := by
  have hf := inner_lt_sq_norm_of_ne hp hxp.symm
  have hg := inner_lt_sq_norm_of_ne hq hxq.symm
  have hpq' := inner_lt_sq_norm_of_ne (hp.trans hq.symm) hpq
  rw [hq] at hpq'
  set f := ‖x‖ ^ 2 - ⟪p, x⟫ with hfdef
  set g := ‖x‖ ^ 2 - ⟪q, x⟫ with hgdef
  have hf0 : 0 < f := by linarith
  have hg0 : 0 < g := by linarith
  have hsq : ‖g • p - f • q‖ ^ 2 =
      (g - f) ^ 2 * ‖x‖ ^ 2 + 2 * (g * f) * (‖x‖ ^ 2 - ⟪p, q⟫) := by
    rw [norm_sub_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right, hp, hq,
      mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    simp only [conj_trivial]
    ring
  have hgf : 0 < 2 * (g * f) * (‖x‖ ^ 2 - ⟪p, q⟫) := by
    have := sub_pos.2 hpq'
    positivity
  have hn : g • p - f • q ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hsq
    nlinarith [mul_nonneg (sq_nonneg (g - f)) (sq_nonneg ‖x‖)]
  have hx : 0 < ‖x‖ ^ 2 := by
    rcases (sq_nonneg ‖x‖).eq_or_lt with h | h
    · have h0 : ‖x‖ = 0 := by simpa using h.symm
      exact absurd ((norm_eq_zero.1 h0).trans (norm_eq_zero.1 (hp.trans h0)).symm) hxp
    · exact h
  convert isRoundCircle_norm_eq_inner_eq hE hn (R := ‖x‖) (d := (g - f) * ‖x‖ ^ 2) ?_ using 1
  · ext y
    simp only [puncturedSphereCircle, mem_ofPred_eq, ← hfdef, ← hgdef, inner_sub_left,
      inner_smul_left, conj_trivial]
    refine and_congr_right fun _ ↦ ?_
    constructor <;> intro h <;> linear_combination -h
  · rw [hsq]
    nlinarith [mul_pos hx hgf]

/-- The circles `puncturedSphereCircle p q x` avoid `p` and `q`. -/
theorem ne_of_mem_puncturedSphereCircle (hp : ‖p‖ = ‖x‖) (hq : ‖q‖ = ‖x‖) (hpq : p ≠ q)
    (hxp : x ≠ p) (hxq : x ≠ q) (hy : y ∈ puncturedSphereCircle p q x) : y ≠ p ∧ y ≠ q := by
  have hf := inner_lt_sq_norm_of_ne hp hxp.symm
  have hg := inner_lt_sq_norm_of_ne hq hxq.symm
  have hpq' := inner_lt_sq_norm_of_ne (hp.trans hq.symm) hpq
  rw [hq] at hpq'
  constructor
  · rintro rfl
    have h := hy.2
    rw [real_inner_self_eq_norm_sq, hp, sub_self, zero_mul, real_inner_comm] at h
    rw [real_inner_comm] at hf hpq'
    exact (mul_pos (sub_pos.2 hf) (sub_pos.2 hpq')).ne h
  · rintro rfl
    have h := hy.2
    rw [real_inner_self_eq_norm_sq, hq, sub_self, mul_zero] at h
    exact (mul_pos (sub_pos.2 hpq') (sub_pos.2 hg)).ne' h

/-- Two circles `puncturedSphereCircle p q x` with a common point agree. -/
theorem puncturedSphereCircle_eq_of_mem (hp : ‖p‖ = ‖x‖) (hq : ‖q‖ = ‖x‖) (hpq : p ≠ q)
    (hxp : x ≠ p) (hxq : x ≠ q) (hy : y ∈ puncturedSphereCircle p q x) :
    puncturedSphereCircle p q y = puncturedSphereCircle p q x := by
  obtain ⟨-, hyq⟩ := ne_of_mem_puncturedSphereCircle hp hq hpq hxp hxq hy
  have hn : ‖y‖ = ‖x‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hy.1
  have hg := sub_pos.2 (inner_lt_sq_norm_of_ne hq hxq.symm)
  have hg' := sub_pos.2 (inner_lt_sq_norm_of_ne (hq.trans hn.symm) hyq.symm)
  have h := hy.2
  ext z
  simp only [puncturedSphereCircle, mem_ofPred_eq, hn] at hg' ⊢
  refine and_congr_right fun _ ↦ ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
  · refine mul_right_cancel₀ hg'.ne' ?_
    linear_combination (‖x‖ ^ 2 - ⟪q, x⟫) * hz + (‖x‖ ^ 2 - ⟪q, z⟫) * h
  · refine mul_right_cancel₀ hg.ne' ?_
    linear_combination (‖x‖ ^ 2 - ⟪q, y⟫) * hz - (‖x‖ ^ 2 - ⟪q, z⟫) * h

end Circle

section Space

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

theorem norm_sq_eq_three (x : ℝ³) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]

/-- The circle of radius one around `(4k + 1, 0, 0)` in the plane `x₂ = 0`. -/
def axisCircle (k : ℤ) : Set ℝ³ :=
  {x | x 2 = 0 ∧ (x 0 - (4 * k + 1)) ^ 2 + x 1 ^ 2 = 1}

theorem isRoundCircle_axisCircle (k : ℤ) : IsRoundCircle (axisCircle k) := by
  have hn : (EuclideanSpace.single 2 (1 : ℝ) : ℝ³) ≠ 0 := by
    intro h
    simpa using congrArg (fun v : ℝ³ ↦ v 2) h
  have hc : ⟪(EuclideanSpace.single 2 (1 : ℝ) : ℝ³), EuclideanSpace.single 0 (4 * k + 1 : ℝ)⟫ =
      0 := by simp [EuclideanSpace.inner_single_left]
  convert isRoundCircle_of_inner_eq (by simp) hn (r := 1) one_pos hc using 1
  ext x
  have h1 : ‖x - EuclideanSpace.single 0 (4 * k + 1 : ℝ)‖ = 1 ↔
      (x 0 - (4 * k + 1)) ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, norm_sq_eq_three]
    simp
  simp only [axisCircle, mem_ofPred_eq, h1, EuclideanSpace.inner_single_left, map_one, one_mul]
  refine and_congr_right fun h2 ↦ ?_
  rw [h2]
  simp

/-- The circles `axisCircle k` are pairwise disjoint. -/
theorem axisCircle_injective_of_mem {k l : ℤ} {x : ℝ³} (hk : x ∈ axisCircle k)
    (hl : x ∈ axisCircle l) : k = l := by
  by_contra hne
  have h1 : (x 0 - (4 * k + 1)) ^ 2 ≤ 1 := by nlinarith [hk.2, sq_nonneg (x 1)]
  have h2 : (x 0 - (4 * l + 1)) ^ 2 ≤ 1 := by nlinarith [hl.2, sq_nonneg (x 1)]
  rw [sq_le_one_iff_abs_le_one, abs_le] at h1 h2
  rcases lt_or_gt_of_ne hne with h | h
  · have : (k : ℝ) + 1 ≤ l := by exact_mod_cast h
    linarith [h1.1, h1.2, h2.1, h2.2]
  · have : (l : ℝ) + 1 ≤ k := by exact_mod_cast h
    linarith [h1.1, h1.2, h2.1, h2.2]

/-- A point of `axisCircle k` has distance between `|4k + 1| - 1` and `|4k + 1| + 1` from the
origin. -/
theorem abs_le_norm_of_mem_axisCircle {k : ℤ} {x : ℝ³} (h : x ∈ axisCircle k) :
    |4 * (k : ℝ) + 1| - 1 ≤ ‖x‖ ∧ ‖x‖ ≤ |4 * (k : ℝ) + 1| + 1 := by
  have h1 : ‖x - EuclideanSpace.single 0 (4 * k + 1 : ℝ)‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, norm_sq_eq_three]
    simp [h.1, h.2]
  have h2 : ‖(EuclideanSpace.single 0 (4 * k + 1 : ℝ) : ℝ³)‖ = |4 * (k : ℝ) + 1| := by simp
  have h3 := abs_norm_sub_norm_le x (EuclideanSpace.single 0 (4 * k + 1 : ℝ))
  rw [h1, h2, abs_le] at h3
  constructor <;> linarith [h3.1, h3.2]

/-- On the sphere of radius `R` around the origin the circle `axisCircle k` is cut out by a
linear equation. -/
theorem mem_axisCircle_iff {k : ℤ} {x : ℝ³} :
    x ∈ axisCircle k ↔ x 2 = 0 ∧ 2 * (4 * (k : ℝ) + 1) * x 0 =
      ‖x‖ ^ 2 + (4 * (k : ℝ) + 1) ^ 2 - 1 := by
  rw [norm_sq_eq_three]
  refine and_congr_right fun h2 ↦ ?_
  rw [h2]
  constructor <;> intro h <;> linear_combination -h

theorem four_mul_add_one_ne_zero (k : ℤ) : 4 * (k : ℝ) + 1 ≠ 0 := by
  have : 4 * k + 1 ≠ 0 := by omega
  exact_mod_cast this

/-- Every sphere around the origin meets the union of the circles `axisCircle k` in exactly two
points. -/
theorem exists_sphere_inter_axisCircle {R : ℝ} (hR : 0 < R) :
    ∃ p q : ℝ³, p ≠ q ∧ ‖p‖ = R ∧ ‖q‖ = R ∧
      ∀ x : ℝ³, ‖x‖ = R → ((∃ k, x ∈ axisCircle k) ↔ x = p ∨ x = q) := by
  have hfl := Int.floor_le (R / 2)
  have hlt := Int.lt_floor_add_one (R / 2)
  set j : ℤ := ⌊R / 2⌋
  have hj0 : 0 ≤ j := Int.floor_nonneg.2 (by positivity)
  -- the indices `k` of the circles that meet the sphere
  have hk {k : ℤ} {x : ℝ³} (hx : ‖x‖ = R) (h : x ∈ axisCircle k) :
      |4 * (k : ℝ) + 1| - 1 ≤ R ∧ R ≤ |4 * (k : ℝ) + 1| + 1 :=
    hx ▸ abs_le_norm_of_mem_axisCircle h
  rcases hfl.eq_or_lt with heq | hlt'
  · -- `R = 2j`: two circles touch the sphere
    have hRj : R = 2 * j := by linarith
    have hj : (0 : ℝ) < j := by linarith
    have hj1 : 0 < j := by exact_mod_cast hj
    refine ⟨EuclideanSpace.single 0 R, EuclideanSpace.single 0 (-R), ?_, ?_, ?_, ?_⟩
    · intro h
      have := congrArg (fun v : ℝ³ ↦ v 0) h
      simp at this
      linarith
    · simp [abs_of_pos hR]
    · simp [abs_of_pos hR]
    intro x hx
    constructor
    · rintro ⟨k, hkx⟩
      obtain ⟨h1, h2⟩ := hk hx hkx
      have h20 := hkx.1
      have h0 := (mem_axisCircle_iff.1 hkx).2
      have hn := norm_sq_eq_three x
      rw [hx] at h0 hn
      have hx0 : x 0 = R ∨ x 0 = -R := by
        have ha := four_mul_add_one_ne_zero k
        rcases le_or_gt 0 k with hk0 | hk0
        · have hk0' : (0 : ℝ) ≤ k := by exact_mod_cast hk0
          rw [abs_of_nonneg (by linarith), hRj] at h1 h2
          have h1' : 2 * k ≤ j := by
            have : (2 : ℝ) * k ≤ j := by linarith
            exact_mod_cast this
          have h2' : j ≤ 2 * k + 1 := by
            have : (j : ℝ) ≤ 2 * k + 1 := by linarith
            exact_mod_cast this
          left
          refine mul_left_cancel₀ (mul_ne_zero two_ne_zero ha) (h0.trans ?_)
          rcases (by omega : j = 2 * k ∨ j = 2 * k + 1) with h | h <;> rw [hRj, h] <;>
            push_cast <;> ring
        · have hk0' : (k : ℝ) + 1 ≤ 0 := by exact_mod_cast hk0
          rw [abs_of_nonpos (by linarith), hRj] at h1 h2
          have h1' : -2 * k - 1 ≤ j := by
            have : (-2 : ℝ) * k - 1 ≤ j := by linarith
            exact_mod_cast this
          have h2' : j ≤ -2 * k := by
            have : (j : ℝ) ≤ -2 * k := by linarith
            exact_mod_cast this
          right
          refine mul_left_cancel₀ (mul_ne_zero two_ne_zero ha) (h0.trans ?_)
          rcases (by omega : j = -2 * k - 1 ∨ j = -2 * k) with h | h <;> rw [hRj, h] <;>
            push_cast <;> ring
      have hx1 : x 1 = 0 := by
        rcases hx0 with h | h <;> rw [h, h20] at hn <;> nlinarith
      rcases hx0 with h | h
      · left; ext i; fin_cases i <;> simp [h, hx1, h20]
      · right; ext i; fin_cases i <;> simp [h, hx1, h20]
    · have hx' := hx
      rintro (rfl | rfl)
      · rcases Int.even_or_odd' j with ⟨k, h | h⟩
        · refine ⟨k, mem_axisCircle_iff.2 ⟨by simp, ?_⟩⟩
          rw [hx, hRj, h]; simp; ring
        · refine ⟨k, mem_axisCircle_iff.2 ⟨by simp, ?_⟩⟩
          rw [hx, hRj, h]; simp; ring
      · rcases Int.even_or_odd' j with ⟨k, h | h⟩
        · refine ⟨-k, mem_axisCircle_iff.2 ⟨by simp, ?_⟩⟩
          rw [hx, hRj, h]; simp; ring
        · refine ⟨-k - 1, mem_axisCircle_iff.2 ⟨by simp, ?_⟩⟩
          rw [hx, hRj, h]; simp; ring
  · -- `2j < R < 2j + 2`: one circle meets the sphere in two points
    obtain ⟨k, hkj⟩ : ∃ k : ℤ, |4 * (k : ℝ) + 1| = 2 * j + 1 := by
      have hj0' : (0 : ℝ) ≤ j := by exact_mod_cast hj0
      rcases Int.even_or_odd' j with ⟨k, h | h⟩
      · exact ⟨k, by
          rw [← abs_of_nonneg (by linarith : (0 : ℝ) ≤ 2 * j + 1), h]
          push_cast; ring_nf⟩
      · exact ⟨-k - 1, by
          rw [← abs_of_nonneg (by linarith : (0 : ℝ) ≤ 2 * j + 1), ← abs_neg, h]
          push_cast; ring_nf⟩
    set a : ℝ := 4 * (k : ℝ) + 1 with ha_def
    have ha : a ≠ 0 := four_mul_add_one_ne_zero k
    have huniq {l : ℤ} {x : ℝ³} (hx : ‖x‖ = R) (h : x ∈ axisCircle l) : l = k := by
      obtain ⟨h1, h2⟩ := hk hx h
      have h3 : |4 * (l : ℝ) + 1| < 2 * j + 3 := by linarith
      have h4 : 2 * j - 1 < |4 * (l : ℝ) + 1| := by linarith
      have h3' : |4 * l + 1| < 2 * j + 3 := by exact_mod_cast h3
      have h4' : 2 * j - 1 < |4 * l + 1| := by exact_mod_cast h4
      have h5 : |4 * k + 1| = 2 * j + 1 := by
        have h : |4 * (k : ℝ) + 1| = 2 * j + 1 := hkj
        exact_mod_cast h
      rcases abs_cases (4 * l + 1) with h6 | h6 <;> rcases abs_cases (4 * k + 1) with h7 | h7 <;>
        omega
    set u : ℝ := (R ^ 2 + a ^ 2 - 1) / (2 * a) with hu
    have hua : 2 * a * u = R ^ 2 + a ^ 2 - 1 := by rw [hu]; field_simp
    have hsq : u ^ 2 < R ^ 2 := by
      have h1 : (R - |a|) ^ 2 < 1 := by
        rw [sq_lt_one_iff_abs_lt_one, abs_lt, hkj]
        constructor <;> linarith
      have h2 : 1 < (R + |a|) ^ 2 := by
        have : (0 : ℝ) ≤ j := by exact_mod_cast hj0
        rw [hkj]
        nlinarith
      have h3 : (2 * a) ^ 2 * u ^ 2 - (2 * a) ^ 2 * R ^ 2 < 0 := by
        have : (2 * a) ^ 2 * u ^ 2 - (2 * a) ^ 2 * R ^ 2 =
            ((R - |a|) ^ 2 - 1) * ((R + |a|) ^ 2 - 1) := by
          have h : ((R - |a|) ^ 2 - 1) * ((R + |a|) ^ 2 - 1) =
            (R ^ 2 - |a| ^ 2) ^ 2 - 2 * (R ^ 2 + |a| ^ 2) + 1 := by ring
          rw [h, sq_abs, ← mul_pow, hua]
          ring
        rw [this]
        exact mul_neg_of_neg_of_pos (by linarith) (by linarith)
      have h4 : 0 < (2 * a) ^ 2 := by positivity
      nlinarith
    have hv : 0 < Real.sqrt (R ^ 2 - u ^ 2) := Real.sqrt_pos.2 (by linarith)
    set v := Real.sqrt (R ^ 2 - u ^ 2)
    have hv2 : v ^ 2 = R ^ 2 - u ^ 2 := Real.sq_sqrt (by linarith)
    have hnorm (w : ℝ) (hw : w ^ 2 = v ^ 2) : ‖(!₂[u, w, 0] : ℝ³)‖ = R := by
      rw [← sq_eq_sq₀ (norm_nonneg _) hR.le, norm_sq_eq_three]
      simp [hw, hv2]
    refine ⟨!₂[u, v, 0], !₂[u, -v, 0], ?_, hnorm v rfl, hnorm (-v) (by ring), fun x hx ↦ ⟨?_, ?_⟩⟩
    · intro h
      have := congrArg (fun v : ℝ³ ↦ v 1) h
      simp at this
      linarith
    · rintro ⟨l, hl⟩
      obtain rfl := huniq hx hl
      have h20 := hl.1
      have h0 := (mem_axisCircle_iff.1 hl).2
      have hn := norm_sq_eq_three x
      rw [hx] at h0 hn
      have hx0 : x 0 = u := mul_left_cancel₀ (mul_ne_zero two_ne_zero ha) (h0.trans hua.symm)
      have hx1 : x 1 ^ 2 = v ^ 2 := by rw [hv2, ← hx0, hn, h20]; ring
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 hx1 with h | h
      · left; ext i; fin_cases i <;> simp [h, hx0, h20]
      · right; ext i; fin_cases i <;> simp [h, hx0, h20]
    · intro h
      refine ⟨k, mem_axisCircle_iff.2 ?_⟩
      rw [hx]
      rcases h with rfl | rfl <;> exact ⟨by simp, by simpa using hua⟩

/-- **Szulkin's theorem**: `ℝ³` is partitioned into round circles. -/
theorem exists_isPartition_isRoundCircle :
    ∃ 𝒞 : Set (Set ℝ³), (∀ C ∈ 𝒞, IsRoundCircle C) ∧ Setoid.IsPartition 𝒞 := by
  classical
  choose p q hpq hp hq hpqx using fun R : {R : ℝ // 0 < R} ↦ exists_sphere_inter_axisCircle R.2
  set Z : Set ℝ³ := {x | ∃ k, x ∈ axisCircle k}
  have h0 : (0 : ℝ³) ∈ Z := ⟨0, by simp [axisCircle]⟩
  have hpos {x : ℝ³} (hx : x ∉ Z) : 0 < ‖x‖ := norm_pos_iff.2 fun h ↦ hx (h ▸ h0)
  -- the circles in the punctured spheres
  let D : {x : ℝ³ // x ∉ Z} → Set ℝ³ := fun x ↦
    puncturedSphereCircle (p ⟨‖(x : ℝ³)‖, hpos x.2⟩) (q ⟨‖(x : ℝ³)‖, hpos x.2⟩) x
  have hne (x : {x : ℝ³ // x ∉ Z}) : (x : ℝ³) ≠ p ⟨‖(x : ℝ³)‖, hpos x.2⟩ ∧
      (x : ℝ³) ≠ q ⟨‖(x : ℝ³)‖, hpos x.2⟩ := by
    rw [← not_or, ← hpqx ⟨‖(x : ℝ³)‖, hpos x.2⟩ x rfl]
    exact x.2
  have hD (x : {x : ℝ³ // x ∉ Z}) {y : ℝ³} (hy : y ∈ D x) : ∃ hy' : y ∉ Z, D ⟨y, hy'⟩ = D x := by
    have hn : ‖y‖ = ‖(x : ℝ³)‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hy.1
    have h1 := ne_of_mem_puncturedSphereCircle (hp _) (hq _) (hpq _) (hne x).1 (hne x).2 hy
    have hyZ : y ∉ Z := by
      intro h
      rcases (hpqx ⟨‖(x : ℝ³)‖, hpos x.2⟩ y hn).1 h with h | h
      exacts [h1.1 h, h1.2 h]
    refine ⟨hyZ, ?_⟩
    have h2 := puncturedSphereCircle_eq_of_mem (hp _) (hq _) (hpq _) (hne x).1 (hne x).2 hy
    have h3 : (⟨‖y‖, hpos hyZ⟩ : {R : ℝ // 0 < R}) = ⟨‖(x : ℝ³)‖, hpos x.2⟩ := Subtype.ext hn
    change puncturedSphereCircle (p ⟨‖y‖, hpos hyZ⟩) (q ⟨‖y‖, hpos hyZ⟩) y = _
    rw [h3]
    exact h2
  refine ⟨range axisCircle ∪ range D, ?_, ?_, ?_⟩
  · rintro _ (⟨k, rfl⟩ | ⟨x, rfl⟩)
    · exact isRoundCircle_axisCircle k
    · exact isRoundCircle_puncturedSphereCircle (by simp) (hp _) (hq _) (hpq _) (hne x).1 (hne x).2
  · rintro (⟨k, hk⟩ | ⟨x, hx⟩)
    · have : (!₂[4 * (k : ℝ) + 2, 0, 0] : ℝ³) ∈ axisCircle k := ⟨by simp, by simp; ring⟩
      simp [hk] at this
    · exact (hx ▸ mem_puncturedSphereCircle_self _ _ _ : (x : ℝ³) ∈ (∅ : Set ℝ³))
  · intro x
    by_cases hx : x ∈ Z
    · obtain ⟨k, hk⟩ := hx
      refine ⟨axisCircle k, ⟨.inl ⟨k, rfl⟩, hk⟩, ?_⟩
      rintro _ ⟨⟨l, rfl⟩ | ⟨y, rfl⟩, hxl⟩
      · rw [axisCircle_injective_of_mem hk hxl]
      · exact absurd ⟨k, hk⟩ (hD y hxl).1
    · refine ⟨D ⟨x, hx⟩, ⟨.inr ⟨_, rfl⟩, mem_puncturedSphereCircle_self _ _ _⟩, ?_⟩
      rintro _ ⟨⟨l, rfl⟩ | ⟨y, rfl⟩, hxl⟩
      · exact absurd ⟨l, hxl⟩ hx
      · exact (hD y hxl).2.symm

/-- **Szulkin's theorem**: `ℝ³` is the union of a family of pairwise disjoint round circles. -/
theorem exists_pairwiseDisjoint_isRoundCircle :
    ∃ 𝒞 : Set (Set ℝ³), (∀ C ∈ 𝒞, IsRoundCircle C) ∧ 𝒞.PairwiseDisjoint id ∧ ⋃₀ 𝒞 = univ := by
  obtain ⟨𝒞, h1, h2⟩ := exists_isPartition_isRoundCircle
  exact ⟨𝒞, h1, h2.pairwiseDisjoint, h2.sUnion_eq_univ⟩

end Space

end TopComb

module

public import TopComb.FinslerVolume.CubeVolumes
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import TauCeti.Analysis.InnerProductSpace.Adjoint
import TauCeti.Analysis.InnerProductSpace.Gram.Hadamard

/-!
# The volumes of norms are different

The comass volume and the inscribed Euclidean volume agree on the cube norm. They differ on the
norm `hexagonNorm m` of `ℝ^{m+2}`, whose unit ball is the product of a regular hexagon and a cube:
it is the maximum of `|⟪uᵢ, x⟫|` over the unit vectors
`e₀`, `½ e₀ + (√3/2) e₁`, `-½ e₀ + (√3/2) e₁`, `e₂`, ..., `e_{m+1}`.

* `one_le_inscribedVolume_hexagonNorm`: the inscribed Euclidean volume is at least `1`;
* `comassVolume_hexagonNorm_lt_one`: the comass volume is less than `1`.

Together with the values at the cube norm this shows that in every dimension `n ≥ 2` the five
volumes are pairwise different (`normVolumes_pairwise_ne`). In dimension `n ≤ 1` all volumes of
norms agree (`IsNormVolume.eq_of_le_one`).

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Exercise 5.5.17
-/

@[expose] public section

open Module Set Metric MeasureTheory
open scoped NNReal ENNReal RealInnerProductSpace

namespace TopComb.FinslerVolume

local notation "𝔼" n:max => EuclideanSpace ℝ (Fin n)

variable {m : ℕ}

/-- In dimension at most `1` there is only one volume of norms. -/
theorem IsNormVolume.eq_of_le_one {n : ℕ} (hn : n ≤ 1) {ν ν' : Seminorm ℝ (𝔼 n) → ℝ}
    (hν : IsNormVolume ν) (hν' : IsNormVolume ν') {p : Seminorm ℝ (𝔼 n)} (hp : IsDefinite p) :
    ν p = ν' p := by
  have h : √(n : ℝ) ^ n = 1 := by interval_cases n <;> simp
  have h1 := hν.le_sqrt_pow_mul hν' hp
  have h2 := hν'.le_sqrt_pow_mul hν hp
  rw [h, one_mul] at h1 h2
  exact le_antisymm h1 h2

/-! ### The norm -/

/-- The unit vectors that define `hexagonNorm`. -/
noncomputable def hexagonVector (m : ℕ) : Option (Fin (m + 2)) → 𝔼 (m + 2)
  | none => EuclideanSpace.single 0 1
  | some i =>
    if i = 0 then (1 / 2 : ℝ) • EuclideanSpace.single 0 1 + (√3 / 2) • EuclideanSpace.single 1 1
    else if i = 1 then
      (-(1 / 2) : ℝ) • EuclideanSpace.single 0 1 + (√3 / 2) • EuclideanSpace.single 1 1
    else EuclideanSpace.single i 1

/-- The norm on `ℝ^{m+2}` whose unit ball is the product of a regular hexagon and a cube. -/
noncomputable def hexagonNorm (m : ℕ) : Seminorm ℝ (𝔼 (m + 2)) :=
  (normSeminorm ℝ (Option (Fin (m + 2)) → ℝ)).comp
    (LinearMap.pi fun o ↦ (innerSL ℝ (hexagonVector m o)).toLinearMap)

theorem hexagonNorm_apply (x : 𝔼 (m + 2)) :
    hexagonNorm m x = ‖fun o ↦ ⟪hexagonVector m o, x⟫‖ := rfl

theorem abs_inner_le_hexagonNorm (o : Option (Fin (m + 2))) (x : 𝔼 (m + 2)) :
    |⟪hexagonVector m o, x⟫| ≤ hexagonNorm m x :=
  norm_le_pi_norm (fun o ↦ ⟪hexagonVector m o, x⟫) o

theorem inner_hexagonVector_none (x : 𝔼 (m + 2)) : ⟪hexagonVector m none, x⟫ = x 0 := by
  simp [hexagonVector, EuclideanSpace.inner_single_left]

theorem inner_hexagonVector_zero (x : 𝔼 (m + 2)) :
    ⟪hexagonVector m (some 0), x⟫ = 1 / 2 * x 0 + √3 / 2 * x 1 := by
  simp [hexagonVector, inner_add_left, real_inner_smul_left, EuclideanSpace.inner_single_left]

theorem inner_hexagonVector_one (x : 𝔼 (m + 2)) :
    ⟪hexagonVector m (some 1), x⟫ = -(1 / 2) * x 0 + √3 / 2 * x 1 := by
  simp [hexagonVector, inner_add_left, inner_neg_left, real_inner_smul_left,
    EuclideanSpace.inner_single_left]

theorem inner_hexagonVector_of_ne {i : Fin (m + 2)} (h0 : i ≠ 0) (h1 : i ≠ 1) (x : 𝔼 (m + 2)) :
    ⟪hexagonVector m (some i), x⟫ = x i := by
  simp [hexagonVector, h0, h1, EuclideanSpace.inner_single_left]

theorem norm_hexagonVector (o : Option (Fin (m + 2))) : ‖hexagonVector m o‖ = 1 := by
  have h3 : √(3 : ℝ) * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have key : ⟪hexagonVector m o, hexagonVector m o⟫ = 1 := by
    rcases o with - | i
    · rw [inner_hexagonVector_none]
      simp [hexagonVector]
    · by_cases h0 : i = 0
      · subst h0
        rw [inner_hexagonVector_zero]
        simp [hexagonVector]
        nlinarith
      · by_cases h1 : i = 1
        · subst h1
          rw [inner_hexagonVector_one]
          simp [hexagonVector]
          nlinarith
        · rw [inner_hexagonVector_of_ne h0 h1]
          simp [hexagonVector, h0, h1]
  rw [real_inner_self_eq_norm_mul_norm] at key
  nlinarith [norm_nonneg (hexagonVector m o)]

theorem hexagonNorm_le_norm (x : 𝔼 (m + 2)) : hexagonNorm m x ≤ ‖x‖ := by
  rw [hexagonNorm_apply]
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg x)).2 fun o ↦ ?_
  have h := abs_real_inner_le_norm (hexagonVector m o) x
  rwa [norm_hexagonVector, one_mul] at h

theorem isDefinite_hexagonNorm (m : ℕ) : IsDefinite (hexagonNorm m) := by
  intro x hx
  have h (o : Option (Fin (m + 2))) : ⟪hexagonVector m o, x⟫ = 0 :=
    abs_nonpos_iff.1 ((abs_inner_le_hexagonNorm o x).trans_eq hx)
  have h0 := h none
  have h1 := h (some 0)
  rw [inner_hexagonVector_none] at h0
  rw [inner_hexagonVector_zero, h0, mul_zero, zero_add, mul_eq_zero] at h1
  have h1' : x 1 = 0 := h1.resolve_left (by positivity)
  ext i
  by_cases hi0 : i = 0
  · exact hi0 ▸ h0
  by_cases hi1 : i = 1
  · exact hi1 ▸ h1'
  have h2 := h (some i)
  rwa [inner_hexagonVector_of_ne hi0 hi1] at h2

/-! ### The inscribed Euclidean volume -/

/-- The inscribed Euclidean volume of the hexagon norm is at least `1`. -/
theorem one_le_inscribedVolume_hexagonNorm (m : ℕ) : 1 ≤ inscribedVolume (hexagonNorm m) := by
  have hE := IsDefinite.normSeminorm (𝔼 (m + 2))
  have hp := isDefinite_hexagonNorm m
  rw [inscribedVolume, one_le_inv₀ (maxDet_pos hp hE)]
  refine maxDet_le hp hE fun L hL ↦ ?_
  let r : Fin (m + 2) → 𝔼 (m + 2) := fun i ↦ LinearMap.adjoint L (EuclideanSpace.single i 1)
  have hr (i x) : ⟪r i, x⟫ = L x i := inner_adjoint_single L i x
  have hb (o x) : |⟪hexagonVector m o, L x⟫| ≤ ‖x‖ := (abs_inner_le_hexagonNorm o _).trans (hL x)
  have bound {v : 𝔼 (m + 2)} (h : ∀ x, |⟪v, x⟫| ≤ ‖x‖) : ‖v‖ ≤ 1 := by
    have h1 := (le_abs_self _).trans (h v)
    rw [real_inner_self_eq_norm_mul_norm] at h1
    nlinarith [norm_nonneg v]
  have h0 : ‖r 0‖ ≤ 1 := bound fun x ↦ by
    rw [hr, ← inner_hexagonVector_none]
    exact hb none x
  have h1 : ‖(1 / 2 : ℝ) • r 0 + (√3 / 2) • r 1‖ ≤ 1 := bound fun x ↦ by
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hr, hr,
      ← inner_hexagonVector_zero]
    exact hb _ x
  have h2 : ‖(1 / 2 : ℝ) • r 0 - (√3 / 2) • r 1‖ ≤ 1 := bound fun x ↦ by
    rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left, hr, hr, abs_sub_comm]
    have h := hb (some 1) x
    rw [inner_hexagonVector_one] at h
    convert h using 2
    ring
  have h3 (i : Fin m) : ‖r i.succ.succ‖ ≤ 1 := bound fun x ↦ by
    rw [hr, ← inner_hexagonVector_of_ne (Fin.succ_ne_zero _)
      (by simp [Fin.ext_iff])]
    exact hb _ x
  -- The two vectors `r 0`, `r 1` satisfy `‖r 0‖² + 3 ‖r 1‖² ≤ 4`.
  have h4 : ‖r 0‖ ^ 2 + 3 * ‖r 1‖ ^ 2 ≤ 4 := by
    have h5 := parallelogram_law_with_norm ℝ ((1 / 2 : ℝ) • r 0) ((√3 / 2) • r 1)
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (by positivity)] at h5
    have h6 : √(3 : ℝ) * √3 = 3 := Real.mul_self_sqrt (by norm_num)
    have h7 := pow_le_one₀ (n := 2) (norm_nonneg _) h1
    have h8 := pow_le_one₀ (n := 2) (norm_nonneg _) h2
    have h9 : (√(3 : ℝ) / 2 * ‖r 1‖) ^ 2 = 3 / 4 * ‖r 1‖ ^ 2 := by
      calc _ = (√(3 : ℝ) * √3) / 4 * ‖r 1‖ ^ 2 := by ring
        _ = _ := by rw [h6]
    rw [h9] at h5
    nlinarith
  have h5 : ‖r 0‖ * ‖r 1‖ ≤ 1 := by
    refine le_of_sq_le_sq ?_ zero_le_one
    rw [mul_pow]
    have h6 : ‖r 0‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) h0
    nlinarith [sq_nonneg ‖r 0‖, mul_nonneg (sub_nonneg.2 h6) (by linarith : 0 ≤ 3 - ‖r 0‖ ^ 2)]
  rw [abs_det_eq_det_adjoint]
  refine ((EuclideanSpace.basisFun (Fin (m + 2)) ℝ).norm_det_le_prod_norm _).trans ?_
  change ∏ i, ‖r i‖ ≤ 1
  rw [Fin.prod_univ_succ, Fin.prod_univ_succ, ← mul_assoc]
  exact (mul_le_of_le_one_left (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) h5).trans
    (Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ h3 i)

/-! ### The comass volume -/

/-- The comass volume of the hexagon norm is less than `1`. -/
theorem comassVolume_hexagonNorm_lt_one (m : ℕ) : comassVolume (hexagonNorm m) < 1 := by
  have hC := isDefinite_cubeNorm (m + 2)
  have hp := isDefinite_hexagonNorm m
  obtain ⟨L, hL, h1, -⟩ := exists_maxDet hC hp
  rw [comassVolume, ← h1]
  let b := EuclideanSpace.basisFun (Fin (m + 2)) ℝ
  let r : Fin (m + 2) → 𝔼 (m + 2) := fun i ↦ LinearMap.adjoint L (EuclideanSpace.single i 1)
  have hr (i x) : |⟪r i, x⟫| ≤ hexagonNorm m x := by
    rw [inner_adjoint_single]
    exact (norm_le_pi_norm (WithLp.ofLp (L x)) i).trans (hL x)
  have hr1 (i) : ‖r i‖ ≤ 1 := by
    have h := ((le_abs_self _).trans (hr i (r i))).trans (hexagonNorm_le_norm _)
    rw [real_inner_self_eq_norm_mul_norm] at h
    nlinarith [norm_nonneg (r i)]
  have hle : ‖b.toBasis.det r‖ ≤ 1 := (b.norm_det_le_prod_norm _).trans
    (Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ hr1 i)
  rw [abs_det_eq_det_adjoint]
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have ho : Orthonormal ℝ r := (b.norm_det_eq_one_iff_orthonormal hr1).1 heq
  -- Every `r i` is one of the vectors `± hexagonVector m o`.
  have hrow (i) : ∃ o, r i = hexagonVector m o ∨ r i = -hexagonVector m o := by
    have h2 : 1 ≤ hexagonNorm m (r i) := by
      have h := (le_abs_self _).trans (hr i (r i))
      rwa [real_inner_self_eq_norm_mul_norm, ho.1 i, one_mul] at h
    obtain ⟨o, ho'⟩ : ∃ o, 1 ≤ |⟪hexagonVector m o, r i⟫| := by
      by_contra! hcon
      refine h2.not_gt ?_
      rw [hexagonNorm_apply]
      exact (pi_norm_lt_iff zero_lt_one).2 hcon
    refine ⟨o, ?_⟩
    rcases le_abs.1 ho' with h | h
    · left
      have h4 := norm_sub_sq_real (r i) (hexagonVector m o)
      rw [ho.1 i, norm_hexagonVector, real_inner_comm] at h4
      have h5 : ‖r i - hexagonVector m o‖ ^ 2 ≤ 0 := by linarith
      exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1
        (le_antisymm h5 (by positivity))))
    · right
      have h4 := norm_add_sq_real (r i) (hexagonVector m o)
      rw [ho.1 i, norm_hexagonVector, real_inner_comm] at h4
      have h5 : ‖r i + hexagonVector m o‖ ^ 2 ≤ 0 := by linarith
      exact eq_neg_of_add_eq_zero_left (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1
        (le_antisymm h5 (by positivity))))
  -- Hence the squares of the coordinates with index `1` are `0` or `3 / 4`.
  have hsq (i) : ∃ k : ℕ, ⟪r i, EuclideanSpace.single 1 1⟫ ^ 2 = 3 / 4 * k := by
    have h3 : √(3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    obtain ⟨o, ho'⟩ := hrow i
    have h4 : ⟪r i, EuclideanSpace.single 1 1⟫ ^ 2 =
        ⟪hexagonVector m o, EuclideanSpace.single 1 1⟫ ^ 2 := by
      rcases ho' with h | h <;> rw [h]
      rw [inner_neg_left, neg_sq]
    rw [h4]
    rcases o with - | j
    · exact ⟨0, by rw [inner_hexagonVector_none]; simp⟩
    by_cases hj0 : j = 0
    · subst hj0
      refine ⟨1, ?_⟩
      rw [inner_hexagonVector_zero]
      simp [div_pow, h3]
      norm_num
    by_cases hj1 : j = 1
    · subst hj1
      refine ⟨1, ?_⟩
      rw [inner_hexagonVector_one]
      simp [div_pow, h3]
      norm_num
    · exact ⟨0, by rw [inner_hexagonVector_of_ne hj0 hj1]; simp [hj1]⟩
  choose k hk using hsq
  let b' : OrthonormalBasis (Fin (m + 2)) ℝ (𝔼 (m + 2)) :=
    (basisOfOrthonormalOfCardEqFinrank ho (by simp)).toOrthonormalBasis (by simpa using ho)
  have hb' (i) : b' i = r i := by simp [b']
  have hsum := b'.sum_sq_norm_inner_right (EuclideanSpace.single 1 1)
  simp only [hb', Real.norm_eq_abs, sq_abs, hk, ← Finset.mul_sum] at hsum
  have h5 : 3 * ∑ i, k i = 4 := by
    have h6 : (3 : ℝ) * ((∑ i, k i : ℕ) : ℝ) = 4 := by
      push_cast
      simp at hsum
      linarith
    exact_mod_cast h6
  omega

/-! ### Comparison -/

/-- The five volumes of norms: comass volume, inscribed and circumscribed Euclidean volume,
Holmes–Thompson volume and Busemann volume. -/
noncomputable def normVolumes (n : ℕ) : Fin 5 → Seminorm ℝ (𝔼 n) → ℝ :=
  ![comassVolume, inscribedVolume, circumscribedVolume, holmesThompsonVolume, busemannVolume]

theorem isNormVolume_normVolumes (n : ℕ) (i : Fin 5) : IsNormVolume (normVolumes n i) := by
  fin_cases i
  exacts [isNormVolume_comassVolume, isNormVolume_inscribedVolume,
    isNormVolume_circumscribedVolume, isNormVolume_holmesThompsonVolume,
    isNormVolume_busemannVolume]

/-- **The five volumes are pairwise different** in every dimension `n ≥ 2`: for two of them there is
a norm on which they have different values. -/
theorem normVolumes_pairwise_ne {n : ℕ} (hn : 2 ≤ n) {i j : Fin 5} (hij : i ≠ j) :
    ∃ p : Seminorm ℝ (𝔼 n), IsDefinite p ∧ normVolumes n i p ≠ normVolumes n j p := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  obtain ⟨h1, h2, h3⟩ := cubeNorm_volumes_lt hn
  have h4 : inscribedVolume (cubeNorm (m + 2)) = comassVolume (cubeNorm (m + 2)) := by
    rw [inscribedVolume_cubeNorm, comassVolume_cubeNorm]
  have h5 := (comassVolume_hexagonNorm_lt_one m).trans_le (one_le_inscribedVolume_hexagonNorm m)
  by_cases h : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0)
  · refine ⟨hexagonNorm m, isDefinite_hexagonNorm m, ?_⟩
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [h5.ne, h5.ne']
  · refine ⟨cubeNorm (m + 2), isDefinite_cubeNorm _, ?_⟩
    fin_cases i <;> fin_cases j <;> simp [normVolumes] at hij h ⊢ <;> intro h6 <;> linarith

end TopComb.FinslerVolume

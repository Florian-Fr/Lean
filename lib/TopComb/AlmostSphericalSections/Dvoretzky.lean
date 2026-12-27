module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import TopComb.AlmostSphericalSections.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Probability.Distributions.Gaussian.Norm
import TopComb.AlmostSphericalSections.DvoretzkyRogers
import TopComb.AlmostSphericalSections.GaussianMaps

/-!
# Dvoretzky's theorem

Every symmetric convex body of sufficiently large dimension has an almost spherical section of a
given dimension `k`. In the `n`-dimensional Euclidean space, `n ≥ 2`, there is a
`(1 + ε)`-almost spherical section of dimension `k` for all `k ≤ c ε² log n / log (17 / ε)`, where
`0 < ε ≤ 1` and `c = 1 / 2500000`.

By the lemma of Dvoretzky and Rogers one can assume that the norm `p` of the body is at most the
Euclidean norm on a subspace `Z` of dimension `m = ⌊n / log₂ n⌋ ≥ √n`, and that it is at least
`1 / 2` at the vectors of an orthonormal basis of `Z`. Then the mean of `p` with respect to the
Gaussian measure on `Z` is at least a constant times `√(log m)`, and there are almost ellipsoidal
sections of dimension proportional to `log m`. An ellipsoid of dimension `2 k - 1` has a spherical
section of dimension `k`.

* `TopComb.IsSymmetricBody.exists_isAlmostSpherical_section_of_le_log`: the bound for all `n` and
  `ε`.
* `TopComb.exists_forall_isAlmostSpherical_section`: for all `k` and `ε` there is a dimension from
  which on all symmetric bodies have `(1 + ε)`-almost spherical sections of dimension `k`.

## References

* A. Dvoretzky, *Some results on convex bodies and Banach spaces*, Proc. Internat. Sympos. Linear
  Spaces (Jerusalem, 1960), 123–160.
* V. D. Milman, *New proof of the theorem of A. Dvoretzky on intersections of convex bodies*,
  Funct. Anal. Appl. 5 (1971), 288–295.
* G. Pisier, *Probabilistic methods in the geometry of Banach spaces*, Probability and Analysis,
  Lecture Notes in Math. 1206 (1986), 167–241.
* J. Matoušek, *Lectures on Discrete Geometry*, Theorem 14.6.1.
-/

public section

open MeasureTheory ProbabilityTheory Metric Module

namespace TopComb

/-- For large `n` the number `⌊n / log₂ n⌋` is at least `√n`. -/
private theorem half_log_le_log_floor {n : ℕ} (hn : 48 ≤ Real.log n) :
    Real.log n / 2 ≤ Real.log ⌊(n : ℝ) / Real.logb 2 n⌋₊ := by
  have hn0 : (0 : ℝ) < n := by
    refine lt_of_le_of_ne (Nat.cast_nonneg n) fun h => ?_
    rw [← h, Real.log_zero] at hn
    norm_num at hn
  set y := Real.exp (Real.log n / 4) with hy
  have hy0 : 0 < y := Real.exp_pos _
  have hlogy : Real.log n = 4 * Real.log y := by rw [hy, Real.log_exp]; ring
  have hny : (n : ℝ) = y ^ 4 := by
    rw [hy, ← Real.exp_nat_mul, ← Real.exp_log hn0]
    congr 1
    push_cast
    rw [Real.log_exp]
    ring
  have hy12 : 12 ≤ y := by
    have h1 := Real.add_one_le_exp (Real.log n / 4)
    linarith
  have h1 : Real.logb 2 n ≤ 6 * y := by
    rw [Real.logb, div_le_iff₀ (Real.log_pos one_lt_two), hlogy]
    have h2 := Real.log_le_sub_one_of_pos hy0
    nlinarith [Real.log_two_gt_d9]
  have h2 : 0 < Real.logb 2 n := by
    rw [Real.logb]
    exact div_pos (by linarith) (Real.log_pos one_lt_two)
  have h3 : y ^ 3 / 6 ≤ n / Real.logb 2 n := by
    rw [le_div_iff₀ h2, hny]
    calc y ^ 3 / 6 * Real.logb 2 (y ^ 4) ≤ y ^ 3 / 6 * (6 * y) := by
          rw [← hny]
          exact mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = y ^ 4 := by ring
  have h4 : y ^ 2 ≤ ⌊(n : ℝ) / Real.logb 2 n⌋₊ := by
    have h5 := Nat.lt_floor_add_one ((n : ℝ) / Real.logb 2 n)
    have h6 : 2 * y ^ 2 ≤ y ^ 3 / 6 := by nlinarith [sq_nonneg y]
    nlinarith
  calc Real.log n / 2 = Real.log (y ^ 2) := by rw [Real.log_pow, hlogy]; push_cast; ring
    _ ≤ _ := Real.log_le_log (by positivity) h4

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {K : Set E}

namespace IsSymmetricBody

/-- **Sections in terms of the lemma of Dvoretzky and Rogers.** Let `m = ⌊n / log₂ n⌋`, where
`n ≥ 2` is the dimension of `E`. If `m ≥ 1` and `k log (17 / ε) + log 2 < ε² log m / 524288`, then
every symmetric convex body in `E` has a `(1 + ε)`-almost ellipsoidal section of dimension `k`. -/
theorem exists_isAlmostEllipsoidal_section_of_lt_log (hK : IsSymmetricBody K)
    (hn : 2 ≤ finrank ℝ E) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) {k m : ℕ}
    (hm : m = ⌊(finrank ℝ E : ℝ) / Real.logb 2 (finrank ℝ E)⌋₊) (hm1 : 1 ≤ m)
    (hk : k * Real.log (17 / ε) + Real.log 2 < ε ^ 2 * Real.log m / 524288) :
    ∃ L : Submodule ℝ E, finrank ℝ L = k ∧ IsAlmostEllipsoidal (1 + ε) ((↑) ⁻¹' K : Set L) := by
  obtain ⟨T, u, hu, h1, h2⟩ : ∃ (T : E ≃L[ℝ] E) (u : Fin m → E), Orthonormal ℝ u ∧
      (∀ x ∈ Submodule.span ℝ (Set.range u), gauge (T '' K) x ≤ ‖x‖) ∧
        ∀ j, 1 / 2 ≤ gauge (T '' K) (u j) := by
    subst hm
    exact hK.exists_orthonormal_gauge_image_ge hn
  -- the isometry given by the orthonormal system
  let B := EuclideanSpace.basisFun (Fin m) ℝ
  let J₀ : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] E := B.toBasis.constr ℝ u
  have hJ₀ : ∀ i, J₀ (B i) = u i := fun i => by
    rw [← B.coe_toBasis]
    exact B.toBasis.constr_basis ℝ u i
  let J : EuclideanSpace ℝ (Fin m) →ₗᵢ[ℝ] E :=
    J₀.isometryOfOrthonormal (v := B.toBasis) (by rw [B.coe_toBasis]; exact B.orthonormal) (by
      rw [B.coe_toBasis, show J₀ ∘ B = u from funext hJ₀]
      exact hu)
  have hJ : ∀ x, J x = J₀ x := fun x => rfl
  have hJspan : ∀ x, J x ∈ Submodule.span ℝ (Set.range u) := fun x => by
    rw [hJ, ← B.toBasis.constr_range ℝ]
    exact LinearMap.mem_range_self J₀ x
  let p : Seminorm ℝ (EuclideanSpace ℝ (Fin m)) := (hK.image T).seminorm.comp J.toLinearMap
  have hp : ∀ x, p x = gauge (T '' K) (J x) := fun x => rfl
  have hp1 : ∀ x, p x ≤ 1 * ‖x‖ := fun x => by
    rw [one_mul, hp, ← J.norm_map x]
    exact h1 _ (hJspan x)
  have : Nonempty (Fin m) := ⟨⟨0, hm1⟩⟩
  have hM := p.mul_sqrt_log_finrank_div_le_integral_seminorm_stdGaussian B
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) fun i => by
      rw [hp, hJ, hJ₀]
      exact h2 i
  rw [finrank_euclideanSpace_fin] at hM
  have hlogm : 0 ≤ Real.log m := Real.log_nonneg (by exact_mod_cast hm1)
  obtain ⟨S, hS, a, ha, h3⟩ := exists_linearMap_seminorm_bounds p one_pos hp1 hε hε1 (k := k) (by
    refine hk.trans_le ?_
    have h4 : (1 / 2 * √(Real.log m) / 32) ^ 2 ≤ (∫ x, p x ∂stdGaussian _) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hM 2
    rw [div_pow, mul_pow, Real.sq_sqrt hlogm] at h4
    calc ε ^ 2 * Real.log m / 524288 = ε ^ 2 * ((1 / 2) ^ 2 * Real.log m / 32 ^ 2) / 128 := by ring
      _ ≤ ε ^ 2 * (∫ x, p x ∂stdGaussian _) ^ 2 / (128 * 1 ^ 2) := by
        rw [one_pow, mul_one]
        gcongr)
  let S' : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] E :=
    (T.symm : E →ₗ[ℝ] E) ∘ₗ J.toLinearMap ∘ₗ S
  have hS'a : ∀ x, S' x = T.symm (J (S x)) := fun x => rfl
  have hS' : Function.Injective S' := T.symm.injective.comp (J.injective.comp hS)
  refine ⟨S'.range, ?_, hK.isAlmostEllipsoidal_section_range (by linarith) hS' ha fun x => ?_⟩
  · rw [LinearMap.finrank_range_of_inj hS', finrank_euclideanSpace_fin]
  · have h4 := h3 x
    rwa [hp, show J (S x) = T (S' x) by rw [hS'a, T.apply_symm_apply], gauge_image_apply] at h4

/-- **Dvoretzky's theorem with an explicit bound** (J. Matoušek, *Lectures on Discrete Geometry*,
Theorem 14.6.1). Let `K` be a symmetric convex body in the `n`-dimensional Euclidean space `E`, and
let `0 < ε ≤ 1`. For every `k` with `k log (17 / ε) ≤ ε² log n / 2500000` the body `K` has a
`(1 + ε)`-almost spherical section of dimension `k`. -/
theorem exists_isAlmostSpherical_section_of_le_log (hK : IsSymmetricBody K) {ε : ℝ} (hε : 0 < ε)
    (hε1 : ε ≤ 1) {k : ℕ}
    (hk : k * Real.log (17 / ε) ≤ ε ^ 2 * Real.log (finrank ℝ E) / 2500000) :
    ∃ L : Submodule ℝ E, finrank ℝ L = k ∧ IsAlmostSpherical (1 + ε) ((↑) ⁻¹' K : Set L) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · refine ⟨⊥, finrank_bot ℝ E, 0, 1, one_pos, fun x _ => ?_, fun x _ => ?_⟩
    · rw [Subsingleton.elim x 0]
      exact hK.zero_mem
    · rw [Subsingleton.elim x 0]
      exact mem_closedBall_self (by linarith)
  set n := finrank ℝ E with hn
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk0
  -- the logarithm of `n` is large
  have hl17 : 1 ≤ Real.log (17 / ε) := by
    rw [Real.le_log_iff_exp_le (by positivity), le_div_iff₀ hε]
    nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
  have hl2 : Real.log 2 ≤ Real.log (17 / ε) := by linarith [Real.log_two_lt_d9]
  have hkl : 1 ≤ k * Real.log (17 / ε) := by nlinarith
  have hε2 : ε ^ 2 ≤ 1 := pow_le_one₀ hε.le hε1
  have hlogn : 2500000 ≤ Real.log n := by
    by_contra! hlt
    rcases le_or_gt (Real.log n) 0 with h0 | h0
    · nlinarith [sq_nonneg ε]
    · nlinarith [sq_nonneg ε]
  have hfl := half_log_le_log_floor (n := n) (by linarith)
  have hn2 : 2 ≤ n := by
    by_contra! hlt
    have h1 : Real.log n ≤ 0 :=
      Real.log_nonpos (Nat.cast_nonneg n) (by exact_mod_cast (by omega : n ≤ 1))
    linarith
  have hm1 : 1 ≤ ⌊(n : ℝ) / Real.logb 2 n⌋₊ := by
    refine Nat.one_le_iff_ne_zero.2 fun h => ?_
    rw [h, Nat.cast_zero, Real.log_zero] at hfl
    linarith
  obtain ⟨M, hM, hMK⟩ := hK.exists_isAlmostEllipsoidal_section_of_lt_log hn2 hε hε1
    (k := 2 * k - 1) rfl hm1 (by
      rw [Nat.cast_sub (by omega)]
      push_cast
      have h1 : ε ^ 2 * (Real.log n / 2) ≤
          ε ^ 2 * Real.log ⌊(n : ℝ) / Real.logb 2 n⌋₊ :=
        mul_le_mul_of_nonneg_left hfl (sq_nonneg ε)
      have h2 : 0 < ε ^ 2 * Real.log n := by positivity
      linarith)
  obtain ⟨L, -, hL, h⟩ := hK.exists_isAlmostSpherical_section (by linarith) M hMK (k := k)
    (by omega)
  exact ⟨L, hL, h⟩

end IsSymmetricBody

/-- **Dvoretzky's theorem** (J. Matoušek, *Lectures on Discrete Geometry*, Theorem 14.6.1). For
every `k` and every `ε > 0` there is a number `N` such that every symmetric convex body in a
Euclidean space of dimension at least `N` has a `(1 + ε)`-almost spherical section of
dimension `k`. -/
theorem exists_forall_isAlmostSpherical_section (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      (K : Set E), N ≤ finrank ℝ E → IsSymmetricBody K →
        ∃ L : Submodule ℝ E, finrank ℝ L = k ∧
          IsAlmostSpherical (1 + ε) ((↑) ⁻¹' K : Set L) := by
  set δ := min ε 1 with hδ
  have hδ0 : 0 < δ := lt_min hε one_pos
  set X := 2500000 * (k * Real.log (17 / δ)) / δ ^ 2 with hX
  refine ⟨⌈Real.exp X⌉₊, fun E _ _ _ K hN hK => ?_⟩
  have h1 : Real.exp X ≤ finrank ℝ E := Nat.ceil_le.1 hN
  have h2 : X ≤ Real.log (finrank ℝ E) :=
    (Real.le_log_iff_exp_le ((Real.exp_pos X).trans_le h1)).2 h1
  obtain ⟨L, hL, h⟩ := hK.exists_isAlmostSpherical_section_of_le_log hδ0 (min_le_right _ _)
    (k := k) (by
      rw [hX, div_le_iff₀ (by positivity)] at h2
      rw [le_div_iff₀ (by norm_num)]
      linarith)
  exact ⟨L, hL, h.mono (by linarith [min_le_left ε 1])⟩

end TopComb

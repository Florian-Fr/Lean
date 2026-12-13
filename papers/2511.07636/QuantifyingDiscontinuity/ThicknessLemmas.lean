module

public import QuantifyingDiscontinuity.TverbergDefs
public import TopComb.Convex.WeightedVariance
public import Mathlib.Basic.Real.Pointwise

/-!
# Product moduli and configuration thickness

The Euclidean product estimate and the finite variance identity give Lemmas 4.12 and 4.13
of arXiv:2511.07636. The estimates include empty deleted products, with the real infimum
convention used in the definition of thickness.
-/

@[expose] public section

noncomputable section

open TopComb TopComb.Rips Set Filter Topology Metric
open scoped BigOperators ENNReal

namespace QuantifyingDiscontinuity

/-- Squared distance in the Euclidean tuple is the sum of squared component distances. -/
theorem dist_imageTuple_sq {r N d : ℕ} (f : Simplex N → EuclideanSpace ℝ (Fin d))
    (x y : X r N N) :
    dist (imageTuple f x) (imageTuple f y) ^ 2 =
      ∑ i, dist (f (deletedSimplexPoint x i)) (f (deletedSimplexPoint y i)) ^ 2 := by
  rw [dist_eq_norm, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  simp_rw [dist_eq_norm, EuclideanSpace.norm_sq_eq]
  rfl

/-- Lemma 4.12 of arXiv:2511.07636: the centered configuration map has modulus at most
the square root of the number of points times the original modulus. -/
theorem lemma_4_12 {r N d : ℕ} (f : Simplex N → EuclideanSpace ℝ (Fin d)) :
    modDisc (confMap (r := r) f) ≤ ENNReal.ofReal (Real.sqrt r) * modDisc f := by
  classical
  by_cases hr : r = 0
  · subst r
    have hzero : confMap (r := 0) f = fun _ => 0 := by
      funext x
      exact (confMap_eq_zero_iff f x).mpr fun i => Fin.elim0 i
    rw [hzero, (modDisc_eq_zero_iff_continuous _).mpr continuous_const]
    exact bot_le
  have hsqrt : 0 < Real.sqrt (r : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast Nat.pos_of_ne_zero hr)
  have hc0 : ENNReal.ofReal (Real.sqrt r) ≠ 0 :=
    ENNReal.ofReal_ne_zero_iff.mpr hsqrt
  conv_rhs => rw [modDisc]
  simp_rw [ENNReal.mul_iInf_of_ne hc0 ENNReal.ofReal_ne_top]
  apply le_iInf
  intro b
  apply le_iInf
  intro localBound
  by_cases hb : b = ⊤
  · simp [hb, hc0]
  apply modDisc_le_of_local
  intro x
  choose U hU hdiam using fun i : Fin r => localBound (deletedSimplexPoint x i)
  let V : Set (X r N N) := ⋂ i, (fun y => deletedSimplexPoint y i) ⁻¹' U i
  have hV : V ∈ 𝓝 x := by
    apply Filter.iInter_mem.mpr
    intro i
    exact (continuous_deletedSimplexPoint i).continuousAt.preimage_mem_nhds (hU i)
  refine ⟨V, hV, ediam_image_le_iff.mpr ?_⟩
  intro y hy z hz
  have hd (i : Fin r) :
      dist (f (deletedSimplexPoint y i)) (f (deletedSimplexPoint z i)) ≤ b.toReal := by
    have hle := (edist_le_ediam_of_mem
      (mem_image_of_mem f (mem_iInter.mp hy i))
      (mem_image_of_mem f (mem_iInter.mp hz i))).trans (hdiam i)
    simpa only [edist_dist, ENNReal.toReal_ofReal dist_nonneg] using
      ENNReal.toReal_mono hb hle
  have hsq : dist (imageTuple f y) (imageTuple f z) ^ 2 ≤ (r : ℝ) * b.toReal ^ 2 := by
    rw [dist_imageTuple_sq]
    calc
      _ ≤ ∑ _i : Fin r, b.toReal ^ 2 := Finset.sum_le_sum fun i _ =>
        (sq_le_sq₀ dist_nonneg ENNReal.toReal_nonneg).mpr (hd i)
      _ = _ := by simp
  have hdist : dist (imageTuple f y) (imageTuple f z) ≤ Real.sqrt r * b.toReal := by
    apply (sq_le_sq₀ dist_nonneg
      (mul_nonneg (Real.sqrt_nonneg _) ENNReal.toReal_nonneg)).mp
    simpa only [mul_pow, Real.sq_sqrt (Nat.cast_nonneg r)] using hsq
  rw [edist_dist]
  calc
    _ ≤ ENNReal.ofReal (Real.sqrt r * b.toReal) :=
      ENNReal.ofReal_le_ofReal ((dist_rowCenter_le _ _).trans hdist)
    _ = _ := by
      rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _), ENNReal.ofReal_toReal hb]

/-- The squared norm of the centered tuple is the sum of squared deviations from its mean. -/
theorem norm_confMap_sq {r N d : ℕ} (f : Simplex N → EuclideanSpace ℝ (Fin d))
    (x : X r N N) :
    ‖confMap f x‖ ^ 2 = ∑ i, ‖f (deletedSimplexPoint x i) -
      ∑ a : Fin r, (r : ℝ)⁻¹ • f (deletedSimplexPoint x a)‖ ^ 2 := by
  change ‖(rowCenter (imageTuple f x) : EuclideanSpace ℝ (Fin r × Fin d))‖ ^ 2 = _
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  simp_rw [EuclideanSpace.norm_sq_eq]
  simp only [rowCenter_apply, imageTuple_apply, PiLp.sub_apply, WithLp.ofLp_sum,
    Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]

/-- The pairwise-distance identity underlying Lemma 4.13 of arXiv:2511.07636. -/
theorem pairwise_sq_eq_two_mul_norm_confMap_sq {r N d : ℕ}
    (f : Simplex N → EuclideanSpace ℝ (Fin d)) (x : X r N N) :
    (∑ i, ∑ j, ‖f (deletedSimplexPoint x i) - f (deletedSimplexPoint x j)‖ ^ 2) =
      2 * (r : ℝ) * ‖confMap f x‖ ^ 2 := by
  by_cases hr : r = 0
  · subst r
    simp
  have hrR : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr
  let v : Fin r → EuclideanSpace ℝ (Fin d) := fun i => f (deletedSimplexPoint x i)
  have hw : ∑ _i : Fin r, (r : ℝ)⁻¹ = 1 := by simp [hrR]
  have h := Convex.weighted_pairwise_sq_dist (fun _ : Fin r => (r : ℝ)⁻¹) v hw rfl
  simp only [dist_eq_norm, ← Finset.mul_sum] at h
  have hnorm := norm_confMap_sq f x
  change ‖confMap f x‖ ^ 2 = ∑ i, ‖v i - ∑ a, (r : ℝ)⁻¹ • v a‖ ^ 2 at hnorm
  rw [← hnorm] at h
  field_simp [hrR] at h
  dsimp only [v] at h
  nlinarith only [h]

/-- Pointwise thickness and the norm of the centered tuple differ by the stated constants. -/
theorem sqrt_two_mul_norm_confMap_eq {r N d : ℕ}
    (f : Simplex N → EuclideanSpace ℝ (Fin d)) (x : X r N N) :
    Real.sqrt 2 * ‖confMap f x‖ = Real.sqrt r * tupleThickness f x := by
  by_cases hr : r = 0
  · subst r
    have hzero : confMap f x = 0 :=
      (confMap_eq_zero_iff f x).mpr fun i => Fin.elim0 i
    simp [hzero]
  have hrR : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr
  have hsum : 0 ≤ ∑ i, ∑ j,
      ‖f (deletedSimplexPoint x i) - f (deletedSimplexPoint x j)‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  apply (sq_eq_sq₀ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
    (mul_nonneg (Real.sqrt_nonneg _) (tupleThickness_nonneg f x))).mp
  unfold tupleThickness
  simp only [mul_pow, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num),
    Real.sq_sqrt (Nat.cast_nonneg r), Real.sq_sqrt hsum, one_div]
  rw [pairwise_sq_eq_two_mul_norm_confMap_sq]
  field_simp [hrR]

/-- Lemma 4.13 of arXiv:2511.07636. -/
theorem lemma_4_13 {r N d : ℕ} (f : Simplex N → EuclideanSpace ℝ (Fin d)) :
    Real.sqrt 2 * (⨅ x : X r N N, ‖confMap f x‖) = Real.sqrt r * kappaR r f := by
  rw [Real.mul_iInf_of_nonneg (Real.sqrt_nonneg 2), kappaR,
    Real.mul_iInf_of_nonneg (Real.sqrt_nonneg (r : ℝ))]
  exact iInf_congr (sqrt_two_mul_norm_confMap_eq f)

end QuantifyingDiscontinuity

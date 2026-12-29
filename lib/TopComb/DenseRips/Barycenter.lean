module

public import TopComb.DenseRips.Integers
public import TopComb.DenseRips.Moments
public import TopComb.FairDivision.KKM
import Mathlib.Tactic.Linarith

/-!
# The weighted-center argument for ℓᵖ

The weighted power estimate covers each face of the weight simplex by
the closed balls whose labels are on that face. KKM then supplies a
common center for any list of n+1 sites.
-/

@[expose] public section

noncomputable section

open Finset TopComb.FairDivision
open scoped ENNReal

namespace TopComb.DenseRips

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {n : ℕ}

theorem real_one_le (hp : p ≠ ∞) : 1 ≤ p.toReal := by
  simpa using ENNReal.toReal_mono hp (Fact.out : 1 ≤ p)

theorem dist_power (hp : p ≠ ∞) (x y : Space p n) :
    dist x y ^ p.toReal = ∑ k, |x k - y k| ^ p.toReal := by
  have h := zero_lt_one.trans_le (real_one_le hp)
  rw [PiLp.dist_eq_sum h, one_div, Real.rpow_inv_rpow (by positivity) h.ne']
  simp_rw [Real.dist_eq]

/-- Barycenter of the sites with weights `w`. -/
def centerOf (x : Fin (n+1) → Space p n) (w : Fin (n+1) → ℝ) : Space p n :=
  WithLp.toLp p fun k => ∑ i, w i * x i k

omit [Fact (1 ≤ p)] in
theorem centerOf_continuous (x : Fin (n+1) → Space p n) : Continuous (centerOf x) :=
  (PiLp.continuous_toLp p _).comp (continuous_pi fun _ => by fun_prop)

theorem vector_moment_bound (hp : p ≠ ∞) (x : Fin (n+1) → Space p n)
    {w : Fin (n+1) → ℝ} (hw : w ∈ simplex _) :
    momentFactor p.toReal * ∑ i, w i * dist (x i) (centerOf x w) ^ p.toReal ≤
      ∑ i, ∑ j, w i * w j * dist (x i) (x j) ^ p.toReal := by
  have h := sum_le_sum (s := univ) fun k (_ : k ∈ (univ : Finset (Fin n))) =>
    centered_moment_bound (real_one_le hp) hw.1 hw.2 (fun i => x i k)
  simp_rw [dist_power hp, Finset.mul_sum]
  rw [sum_comm]
  conv_rhs =>
    arg 2
    ext
    rw [sum_comm]
  rw [sum_comm (s := (univ : Finset (Fin (n+1)))) (t := (univ : Finset (Fin n)))]
  simpa only [Finset.mul_sum, centerOf, WithLp.ofLp_toLp] using h

/-- First term of the Jung bound in Lemma 19 of arXiv:2406.08664. -/
def powerBound (p : ℝ) (n : ℕ) : ℝ :=
  ((n / ((n : ℝ) + 1)) / momentFactor p) ^ p⁻¹

theorem powerBound_nonneg (p : ℝ) (n : ℕ) : 0 ≤ powerBound p n := by
  unfold powerBound momentFactor
  positivity

theorem powerBound_pow (hp : p ≠ ∞) (n : ℕ) :
    powerBound p.toReal n ^ p.toReal = (n / ((n : ℝ) + 1)) / momentFactor p.toReal := by
  have h := zero_lt_one.trans_le (real_one_le hp)
  unfold powerBound momentFactor
  rw [Real.rpow_inv_rpow (by positivity) h.ne']

/-- One site with positive weight is close to the barycenter. -/
theorem near_site (hp : p ≠ ∞) (x : Fin (n+1) → Space p n)
    {D : ℝ} (hD : 0 ≤ D) (hd : ∀ i j, dist (x i) (x j) ≤ D)
    {w : Fin (n+1) → ℝ} (hw : w ∈ simplex _) :
    ∃ i, dist (x i) (centerOf x w) ≤ powerBound p.toReal n * D ∧ 0 < w i := by
  have h := zero_lt_one.trans_le (real_one_le hp)
  have h₀ := powerBound_nonneg p.toReal n
  have hm : 0 < momentFactor p.toReal := by unfold momentFactor; positivity
  let R := powerBound p.toReal n * D
  have hR : 0 ≤ R := mul_nonneg h₀ hD
  have hh := (vector_moment_bound hp x hw).trans
    (pair_bound hw.1 hw.2 (fun i j => dist (x i) (x j) ^ p.toReal)
      (fun _ => by rw [dist_self, Real.zero_rpow h.ne']) (Real.rpow_nonneg hD _)
      (fun i j => Real.rpow_le_rpow dist_nonneg (hd i j) h.le))
  have he : ∑ i, w i * dist (x i) (centerOf x w) ^ p.toReal ≤ ∑ i, w i * R ^ p.toReal := by
    rw [← sum_mul, hw.2, one_mul]
    apply le_of_mul_le_mul_left _ hm
    refine hh.trans_eq ?_
    unfold R
    rw [Real.mul_rpow h₀ hD, powerBound_pow hp, ← mul_assoc, mul_div_cancel₀ _ hm.ne']
  by_contra! hu
  have hm' (i) (hi : 0 < w i) : w i * R ^ p.toReal <
      w i * dist (x i) (centerOf x w) ^ p.toReal := by
    apply mul_lt_mul_of_pos_left _ hi
    exact Real.rpow_lt_rpow hR (lt_of_not_ge fun h' => hi.not_ge (hu i h')) h
  obtain ⟨i, hi, hi'⟩ := exists_ne_zero_of_sum_ne_zero (hw.2.trans_ne one_ne_zero)
  apply he.not_gt
  refine sum_lt_sum (fun j _ => ?_) ⟨i, hi, hm' _ (lt_of_le_of_ne (hw.1 i) hi'.symm)⟩
  rcases (hw.1 j).eq_or_lt with he' | hj
  · simp [← he']
  · exact (hm' _ hj).le

/-- The KKM argument on the simplex of weights. -/
theorem center_of_list (hp : p ≠ ∞) (x : Fin (n+1) → Space p n)
    {D : ℝ} (hD : 0 ≤ D) (hd : ∀ i j, dist (x i) (x j) ≤ D) :
    ∃ c : Space p n, ∀ i, dist (x i) c ≤ powerBound p.toReal n * D := by
  let C (i : Fin (n+1)) :=
    {w : Fin (n+1) → ℝ | dist (x i) (centerOf x w) ≤ powerBound p.toReal n * D}
  have hc : IsKKMCover C := (isKKMCover_iff _).mpr
    ⟨fun _ => isClosed_le (continuous_const.dist (centerOf_continuous x)) continuous_const,
      fun _ hw => near_site hp x hD hd hw⟩
  obtain ⟨w, -, σ, hσ⟩ := colorful_kkm (fun _ => C) (fun _ => hc)
  refine ⟨centerOf x w, fun i => ?_⟩
  obtain ⟨j, rfl⟩ := σ.surjective i
  exact hσ j

end TopComb.DenseRips

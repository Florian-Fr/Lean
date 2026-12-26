module

public import TopComb.FinslerVolume.BallVolumes
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import TauCeti.Analysis.InnerProductSpace.Gram.Hadamard

/-!
# The volumes of the cube norm

The values of five volumes of norms at the norm `max |xᵢ|` on `ℝⁿ`, where `αₙ` is the volume of the
Euclidean unit ball:

* circumscribed Euclidean volume: `n^{-n/2}` (`circumscribedVolume_cubeNorm`);
* Holmes–Thompson volume: `2ⁿ / (n! αₙ)` (`holmesThompsonVolume_cubeNorm`);
* Busemann volume: `αₙ / 2ⁿ` (`busemannVolume_cubeNorm`);
* comass volume and inscribed Euclidean volume: `1` (`comassVolume_cubeNorm`,
  `inscribedVolume_cubeNorm`).

For `n ≥ 2` the first three and the number `1` are in strictly increasing order
(`cubeNorm_volumes_lt`). In particular the factor `n^{n/2}` between two volumes of norms cannot be
improved (`inscribedVolume_cubeNorm_eq_mul`).

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Exercise 5.5.17
-/

@[expose] public section

open Module Set Metric MeasureTheory
open scoped NNReal ENNReal RealInnerProductSpace Nat

namespace TopComb.FinslerVolume

local notation "𝔼" n:max => EuclideanSpace ℝ (Fin n)

variable {n : ℕ}

/-! ### The volume of the Euclidean unit ball -/

theorem euclideanBallVolume_eq (n : ℕ) :
    euclideanBallVolume n = √Real.pi ^ n / Real.Gamma (n / 2 + 1) := by
  rcases n.eq_zero_or_pos with rfl | hn
  · have h : closedBall (0 : 𝔼 0) 1 = {0} := by
      ext x
      simp [Subsingleton.elim x 0]
    rw [euclideanBallVolume, h, Measure.real, volume_euclideanSpace_eq_dirac]
    simp
  · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    rw [euclideanBallVolume, Measure.real, EuclideanSpace.volume_closedBall, Fintype.card_fin,
      ENNReal.ofReal_one, one_pow, one_mul, ENNReal.toReal_ofReal]
    exact div_nonneg (by positivity) (Real.Gamma_nonneg_of_nonneg (by positivity))

theorem euclideanBallVolume_add_two (n : ℕ) :
    euclideanBallVolume (n + 2) = euclideanBallVolume n * (2 * Real.pi / (n + 2)) := by
  have h1 : ((n + 2 : ℕ) : ℝ) / 2 + 1 = ((n : ℝ) / 2 + 1) + 1 := by push_cast; ring
  have h2 : (0 : ℝ) < (n : ℝ) / 2 + 1 := by positivity
  rw [euclideanBallVolume_eq, euclideanBallVolume_eq, h1, Real.Gamma_add_one h2.ne', pow_add,
    Real.sq_sqrt Real.pi_pos.le]
  have h3 := (Real.Gamma_pos_of_pos h2).ne'
  field_simp

theorem euclideanBallVolume_two : euclideanBallVolume 2 = Real.pi := by
  rw [euclideanBallVolume, Measure.real, EuclideanSpace.volume_closedBall_fin_two]
  simp [Real.pi_pos.le]

theorem euclideanBallVolume_three : euclideanBallVolume 3 = 4 * Real.pi / 3 := by
  rw [euclideanBallVolume, Measure.real, EuclideanSpace.volume_closedBall_fin_three]
  simp only [ENNReal.ofReal_one, one_pow, one_mul]
  rw [ENNReal.toReal_ofReal (by positivity)]
  ring

/-- Induction in steps of two, starting with `2` and `3`. -/
theorem induction_two_step {P : ℕ → Prop} (h2 : P 2) (h3 : P 3)
    (h : ∀ n, 2 ≤ n → P n → P (n + 2)) : ∀ n, 2 ≤ n → P n
  | 0, h0 | 1, h0 => by omega
  | 2, _ => h2
  | 3, _ => h3
  | n + 4, _ => h (n + 2) (by omega) (induction_two_step h2 h3 h (n + 2) (by omega))

theorem euclideanBallVolume_lt_two_pow (hn : 2 ≤ n) : euclideanBallVolume n < 2 ^ n := by
  have hpi := Real.pi_lt_four
  refine induction_two_step (P := fun n ↦ euclideanBallVolume n < 2 ^ n) ?_ ?_
    (fun n hn ih ↦ ?_) n hn
  · rw [euclideanBallVolume_two]
    linarith
  · rw [euclideanBallVolume_three]
    linarith
  · have h0 := euclideanBallVolume_pos n
    have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have h1 : 2 * Real.pi / (n + 2) ≤ 4 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    rw [euclideanBallVolume_add_two, pow_add]
    calc euclideanBallVolume n * (2 * Real.pi / (n + 2)) ≤ euclideanBallVolume n * 4 := by gcongr
      _ < 2 ^ n * 4 := by gcongr
      _ = _ := by norm_num

/-- The product of the volumes of the cube and its polar set is less than the square of the volume
of the Euclidean unit ball. -/
theorem four_pow_lt_factorial_mul_sq (hn : 2 ≤ n) :
    (4 : ℝ) ^ n < n ! * euclideanBallVolume n ^ 2 := by
  have hpi := Real.pi_gt_three
  refine induction_two_step (P := fun n ↦ (4 : ℝ) ^ n < n ! * euclideanBallVolume n ^ 2) ?_ ?_
    (fun n hn ih ↦ ?_) n hn
  · rw [euclideanBallVolume_two]
    norm_num
    nlinarith
  · rw [euclideanBallVolume_three, show (3 ! : ℕ) = 6 from rfl]
    push_cast
    nlinarith
  · have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    rw [euclideanBallVolume_add_two, Nat.factorial_succ, Nat.factorial_succ, pow_add, mul_pow]
    push_cast
    have h1 : (4 : ℝ) ^ 2 ≤ ((n : ℝ) + 1 + 1) * (n + 1) * (2 * Real.pi / (n + 2)) ^ 2 := by
      have e : ((n : ℝ) + 1 + 1) * (n + 1) * (2 * Real.pi / (n + 2)) ^ 2 =
          4 * Real.pi ^ 2 * (n + 1) / (n + 2) := by
        field_simp
        ring
      rw [e, le_div_iff₀ (by positivity)]
      nlinarith [mul_nonneg (sub_nonneg.2 hpi.le) (by positivity : (0 : ℝ) ≤ Real.pi * (n + 1)),
        mul_nonneg (sub_nonneg.2 hpi.le) (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)]
    calc (4 : ℝ) ^ n * 4 ^ 2 < n ! * euclideanBallVolume n ^ 2 * 4 ^ 2 := by gcongr
      _ ≤ n ! * euclideanBallVolume n ^ 2 *
          (((n : ℝ) + 1 + 1) * (n + 1) * (2 * Real.pi / (n + 2)) ^ 2) := by gcongr
      _ = _ := by ring

theorem factorial_mul_lt_two_pow_mul_sqrt_pow (hn : 2 ≤ n) :
    n ! * euclideanBallVolume n < 2 ^ n * √n ^ n := by
  have hpi := Real.pi_lt_four
  refine induction_two_step (P := fun n ↦ n ! * euclideanBallVolume n < 2 ^ n * √n ^ n) ?_ ?_
    (fun n hn ih ↦ ?_) n hn
  · rw [euclideanBallVolume_two]
    norm_num
    linarith
  · rw [euclideanBallVolume_three, show (3 ! : ℕ) = 6 from rfl]
    have h1 : (1.7 : ℝ) < √(3 : ℕ) := Real.lt_sqrt_of_sq_lt (by norm_num)
    have h2 : √((3 : ℕ) : ℝ) ^ 3 = 3 * √((3 : ℕ) : ℝ) := by
      rw [pow_succ, Real.sq_sqrt (by positivity)]
      norm_num
    rw [h2]
    norm_num at h1 ⊢
    linarith [Real.pi_lt_d2]
  · have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by linarith)
    have h0 := euclideanBallVolume_pos n
    -- Bernoulli's inequality gives `(n + 2)ⁿ ≥ 3 nⁿ`.
    have h1 : 1.7 * √(n : ℝ) ^ n ≤ √((n + 2 : ℕ) : ℝ) ^ n := by
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [mul_pow, ← pow_mul, mul_comm n 2, pow_mul, Real.sq_sqrt (by positivity), ← pow_mul,
        mul_comm n 2, pow_mul, Real.sq_sqrt (by positivity)]
      have h2 : (3 : ℝ) ≤ (1 + 2 / n) ^ n := by
        have h3 := one_add_mul_le_pow (a := 2 / (n : ℝ))
          ((by norm_num : (-2 : ℝ) ≤ 0).trans (by positivity)) n
        rw [mul_div_cancel₀ _ (by positivity)] at h3
        linarith
      calc (1.7 : ℝ) ^ 2 * (n : ℝ) ^ n ≤ (1 + 2 / n) ^ n * (n : ℝ) ^ n := by
            gcongr
            linarith
        _ = ((n + 2 : ℕ) : ℝ) ^ n := by
            rw [← mul_pow]
            congr 1
            push_cast
            field_simp
    have h2 : √((n + 2 : ℕ) : ℝ) ^ (n + 2) = √((n + 2 : ℕ) : ℝ) ^ n * (n + 2) := by
      rw [pow_add, Real.sq_sqrt (by positivity)]
      push_cast
      rfl
    rw [h2, euclideanBallVolume_add_two, Nat.factorial_succ, Nat.factorial_succ]
    push_cast at h1 ⊢
    have e : ((n : ℝ) + 1 + 1) * ((n + 1) * n !) *
        (euclideanBallVolume n * (2 * Real.pi / (n + 2))) =
        n ! * euclideanBallVolume n * (2 * Real.pi * (n + 1)) := by
      field_simp
      ring
    rw [e]
    have ht : 0 < √(n : ℝ) ^ n := by positivity
    calc n ! * euclideanBallVolume n * (2 * Real.pi * (n + 1))
        < 2 ^ n * √n ^ n * (2 * Real.pi * (n + 1)) := by gcongr
      _ ≤ 2 ^ n * √n ^ n * (4 * 1.7 * (n + 2)) := by
          gcongr 2 ^ n * √n ^ n * ?_
          nlinarith [Real.pi_lt_d2]
      _ = 2 ^ (n + 2) * (1.7 * √n ^ n * (n + 2)) := by ring
      _ ≤ _ := by gcongr

/-! ### Values at the cube norm -/

theorem volume_real_closedBall_cubeNorm (n : ℕ) :
    volume.real ((cubeNorm n).closedBall 0 1) = 2 ^ n := by
  have h : (cubeNorm n).closedBall 0 1 =
      (WithLp.ofLp : 𝔼 n → Fin n → ℝ) ⁻¹' closedBall (0 : Fin n → ℝ) 1 := by
    ext x
    rw [Seminorm.mem_closedBall_zero, mem_preimage, mem_closedBall_zero_iff, cubeNorm_apply]
  rw [h, Measure.real, (PiLp.volume_preserving_ofLp (Fin n)).measure_preimage
    measurableSet_closedBall.nullMeasurableSet, Real.volume_pi_closedBall _ zero_le_one]
  simp

/-- The polar set of the cube is the unit ball of the norm `∑ |xᵢ|`. -/
theorem polarBall_cubeNorm (n : ℕ) : polarBall (cubeNorm n) = {x | ∑ i, |x i| ≤ 1} := by
  ext x
  simp only [polarBall, mem_ofPred_eq, Seminorm.mem_closedBall_zero, cubeNorm_le_iff zero_le_one]
  have hin (y : 𝔼 n) : ⟪x, y⟫ = ∑ i, x i * y i := by
    rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_comm]
  simp only [hin]
  constructor
  · intro h
    have h1 := h (WithLp.toLp 2 fun i ↦ (SignType.sign (x i) : ℝ)) fun i ↦ by
      rcases lt_trichotomy (x i) 0 with h0 | h0 | h0 <;> simp [h0]
    simpa [self_mul_sign] using h1
  · intro h y hy
    refine (Finset.sum_le_sum fun i _ ↦ ?_).trans h
    calc x i * y i ≤ |x i| * |y i| := (le_abs_self _).trans (abs_mul _ _).le
      _ ≤ |x i| * 1 := by gcongr; exact hy i
      _ = _ := mul_one _

theorem volume_real_polarBall_cubeNorm (n : ℕ) :
    volume.real (polarBall (cubeNorm n)) = 2 ^ n / n ! := by
  rcases n.eq_zero_or_pos with rfl | hn
  · have h : polarBall (cubeNorm 0) = {0} := by
      rw [polarBall_cubeNorm]
      ext x
      simp [Subsingleton.elim x 0]
    rw [h, Measure.real, volume_euclideanSpace_eq_dirac]
    simp
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have h : polarBall (cubeNorm n) = (WithLp.ofLp : 𝔼 n → Fin n → ℝ) ⁻¹'
      {x : Fin n → ℝ | (∑ i, |x i| ^ (1 : ℝ)) ^ (1 / (1 : ℝ)) ≤ 1} := by
    rw [polarBall_cubeNorm]
    ext x
    simp
  have hm : MeasurableSet {x : Fin n → ℝ | (∑ i, |x i| ^ (1 : ℝ)) ^ (1 / (1 : ℝ)) ≤ 1} := by
    simp only [Real.rpow_one, div_one]
    exact measurableSet_le (by fun_prop) measurable_const
  have h2 : Real.Gamma (1 / 1 + 1) = 1 := by
    have h3 := Real.Gamma_nat_eq_factorial 1
    norm_num at h3 ⊢
  rw [h, Measure.real, (PiLp.volume_preserving_ofLp (Fin n)).measure_preimage hm.nullMeasurableSet,
    volume_sum_rpow_le _ le_rfl, Fintype.card_fin, ENNReal.ofReal_one, one_pow, one_mul,
    h2, div_one, mul_one, Real.Gamma_nat_eq_factorial, ENNReal.toReal_ofReal (by positivity)]

/-- The Busemann volume of the cube norm is `αₙ / 2ⁿ`. -/
theorem busemannVolume_cubeNorm (n : ℕ) :
    busemannVolume (cubeNorm n) = euclideanBallVolume n / 2 ^ n := by
  rw [busemannVolume, volume_real_closedBall_cubeNorm]

/-- The Holmes–Thompson volume of the cube norm is `2ⁿ / (n! αₙ)`. -/
theorem holmesThompsonVolume_cubeNorm (n : ℕ) :
    holmesThompsonVolume (cubeNorm n) = 2 ^ n / (n ! * euclideanBallVolume n) := by
  rw [holmesThompsonVolume, volume_real_polarBall_cubeNorm, div_div]

theorem inscribedVolume_cubeNorm (n : ℕ) : inscribedVolume (cubeNorm n) = 1 := by
  rw [inscribedVolume, maxDet_cubeNorm_normSeminorm, inv_one]

theorem comassVolume_cubeNorm (n : ℕ) : comassVolume (cubeNorm n) = 1 :=
  le_antisymm ((isNormVolume_comassVolume.le_inscribedVolume (isDefinite_cubeNorm n)).trans_eq
    (inscribedVolume_cubeNorm n)) (one_le_maxDet_self (isDefinite_cubeNorm n))

/-- Vectors `c j` of an inner product space have signs with `∑ ‖c j‖² ≤ ‖∑ ± c j‖²`. -/
theorem exists_signs_sum_sq_le {ι F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (s : Finset ι) (c : ι → F) :
    ∃ ε : ι → ℝ, (∀ i, |ε i| = 1) ∧ ∑ i ∈ s, ‖c i‖ ^ 2 ≤ ‖∑ i ∈ s, ε i • c i‖ ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ ↦ 1, by simp, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨ε, hε, h⟩ := ih
    set v := ∑ i ∈ s, ε i • c i
    obtain ⟨t, ht, h1⟩ : ∃ t : ℝ, |t| = 1 ∧ ‖c a‖ ^ 2 + ‖v‖ ^ 2 ≤ ‖t • c a + v‖ ^ 2 := by
      rcases le_total 0 ⟪c a, v⟫ with h0 | h0
      · exact ⟨1, by simp, by rw [one_smul, norm_add_sq_real]; linarith⟩
      · refine ⟨-1, by simp, ?_⟩
        rw [neg_smul, one_smul, norm_add_sq_real, inner_neg_left, norm_neg]
        linarith
    refine ⟨Function.update ε a t, fun i ↦ ?_, ?_⟩
    · by_cases hi : i = a
      · subst hi
        simpa using ht
      · simpa [Function.update_of_ne hi] using hε i
    · have h2 : ∑ i ∈ s, Function.update ε a t i • c i = v :=
        Finset.sum_congr rfl fun i hi ↦ by
          rw [Function.update_of_ne (ne_of_mem_of_not_mem hi ha)]
      rw [Finset.sum_insert ha, Finset.sum_insert ha, h2, Function.update_self]
      linarith

/-- The inequality between the arithmetic and the geometric mean for `n` numbers. -/
theorem prod_le_sum_div_pow (z : Fin n → ℝ) (hz : ∀ i, 0 ≤ z i) :
    ∏ i, z i ≤ ((∑ i, z i) / n) ^ n := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h := Real.geom_mean_le_arith_mean Finset.univ (fun _ ↦ 1) z (fun _ _ ↦ zero_le_one)
    (by simpa using hn) fun i _ ↦ hz i
  simp only [Real.rpow_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one, one_mul] at h
  have h0 : 0 ≤ ∏ i, z i := Finset.prod_nonneg fun i _ ↦ hz i
  calc ∏ i, z i = ((∏ i, z i) ^ (n : ℝ)⁻¹) ^ n := (Real.rpow_inv_natCast_pow h0 hn.ne').symm
    _ ≤ _ := by gcongr

/-- The circumscribed Euclidean volume of the cube norm is `n^{-n/2}`. -/
theorem circumscribedVolume_cubeNorm (n : ℕ) :
    circumscribedVolume (cubeNorm n) = (√n ^ n)⁻¹ := by
  have hE := IsDefinite.normSeminorm (𝔼 n)
  have hC := isDefinite_cubeNorm n
  have hs : 0 < √(n : ℝ) ^ n := by
    rcases n.eq_zero_or_pos with rfl | hn
    · simp
    · have : (0 : ℝ) < n := by exact_mod_cast hn
      positivity
  refine le_antisymm (maxDet_le hE hC fun L hL ↦ ?_) ?_
  · -- The columns `c j` of `L` satisfy `∑ ‖c j‖² ≤ 1`.
    let b := EuclideanSpace.basisFun (Fin n) ℝ
    let c : Fin n → 𝔼 n := fun j ↦ L (b j)
    have h1 : ∑ j, ‖c j‖ ^ 2 ≤ 1 := by
      obtain ⟨ε, hε, h⟩ := exists_signs_sum_sq_le Finset.univ c
      have e : ∑ j, ε j • c j = L (WithLp.toLp 2 ε) := by
        have e' := b.sum_repr (WithLp.toLp 2 ε)
        conv_rhs => rw [← e', map_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by simp [c, b]
      have h2 : ‖L (WithLp.toLp 2 ε)‖ ≤ 1 := (hL _).trans
        ((cubeNorm_le_iff zero_le_one).2 fun i ↦ (hε i).le)
      rw [e] at h
      exact h.trans (pow_le_one₀ (norm_nonneg _) h2)
    have h2 : |LinearMap.det L| ≤ ∏ j, ‖c j‖ := by
      have h := b.toBasis.det_comp L b.toBasis
      rw [Basis.det_self, mul_one] at h
      rw [← h, ← Real.norm_eq_abs]
      refine (b.norm_det_le_prod_norm _).trans_eq ?_
      simp [c]
    have h3 : (∏ j, ‖c j‖) ^ 2 ≤ ((√(n : ℝ) ^ n)⁻¹) ^ 2 := by
      calc (∏ j, ‖c j‖) ^ 2 = ∏ j, ‖c j‖ ^ 2 := by rw [Finset.prod_pow]
        _ ≤ ((∑ j, ‖c j‖ ^ 2) / n) ^ n := prod_le_sum_div_pow _ fun _ ↦ by positivity
        _ ≤ (1 / n) ^ n := by gcongr
        _ = _ := by
          rw [inv_pow, ← pow_mul, mul_comm n 2, pow_mul, Real.sq_sqrt (by positivity), one_div,
            inv_pow]
    exact h2.trans (le_of_sq_le_sq h3 (by positivity))
  · have h := inscribedVolume_le_sqrt_pow_mul hC
    rw [inscribedVolume_cubeNorm] at h
    rwa [inv_le_iff_one_le_mul₀' hs]

/-- The factor `n^{n/2}` between two volumes of norms is attained at the cube norm. -/
theorem inscribedVolume_cubeNorm_eq_mul (n : ℕ) :
    inscribedVolume (cubeNorm n) = √n ^ n * circumscribedVolume (cubeNorm n) := by
  refine le_antisymm (inscribedVolume_le_sqrt_pow_mul (isDefinite_cubeNorm n)) ?_
  rw [circumscribedVolume_cubeNorm, inscribedVolume_cubeNorm]
  exact mul_inv_le_one

/-- **The volumes of the cube norm** in dimension `n ≥ 2`: the circumscribed Euclidean volume, the
Holmes–Thompson volume, the Busemann volume and the comass volume are in strictly increasing
order. -/
theorem cubeNorm_volumes_lt (hn : 2 ≤ n) :
    circumscribedVolume (cubeNorm n) < holmesThompsonVolume (cubeNorm n) ∧
      holmesThompsonVolume (cubeNorm n) < busemannVolume (cubeNorm n) ∧
      busemannVolume (cubeNorm n) < comassVolume (cubeNorm n) := by
  have h0 := euclideanBallVolume_pos n
  have hf : (0 : ℝ) < n ! := by exact_mod_cast n.factorial_pos
  have hn' : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  rw [circumscribedVolume_cubeNorm, holmesThompsonVolume_cubeNorm, busemannVolume_cubeNorm,
    comassVolume_cubeNorm]
  refine ⟨?_, ?_, ?_⟩
  · rw [inv_eq_one_div, div_lt_div_iff₀ (by positivity) (by positivity), one_mul]
    exact factorial_mul_lt_two_pow_mul_sqrt_pow hn
  · rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have h := four_pow_lt_factorial_mul_sq hn
    calc (2 : ℝ) ^ n * 2 ^ n = 4 ^ n := by rw [← mul_pow]; norm_num
      _ < _ := h
      _ = _ := by ring
  · rw [div_lt_one (by positivity)]
    exact euclideanBallVolume_lt_two_pow hn

end TopComb.FinslerVolume

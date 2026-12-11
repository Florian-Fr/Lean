module

public import NonlinearLL.Quantitative

@[expose] public section

/-!
# The improved bound for real coefficients

Theorem 5.1 of Frick–Superdock. The quantified lifted construction makes
the real part of a phase nearly constant in one prescribed weighted L¹ norm.
At a zero of a nonzero-mean real constraint, this forces the first sphere
coordinate to be small, where the range of the lifted phase is shorter.
-/

noncomputable section

open Set MeasureTheory TopComb.MotionPlanning
open TopComb.Examples (Sphere)

namespace NonlinearLL

/-- Theorem 5.1: real L¹ coefficients admit simultaneous smooth annihilation
with norm strictly below `1 + π (2n−1) + ε`. The nonempty-family hypothesis
is necessary for this numerical bound. -/
theorem real_lazarev_lieb (n : ℕ) (hn : 1 ≤ n) (f : Fin n → ℝ → ℝ)
    (hf : ∀ j, IntervalIntegrable (f j) volume 0 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ h : SmoothCircleMap, w11 h < 1 + Real.pi * (2 * (n : ℝ) - 1) + ε ∧
      ∀ j, ∫ x in (0 : ℝ)..1, (f j x : ℂ) * h x = 0 := by
  classical
  by_cases hzeroMean : ∀ j, (∫ x in (0 : ℝ)..1, f j x) = 0
  · refine ⟨SmoothCircleMap.const 1 (by simp), ?_, ?_⟩
    · have hnreal : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hnonneg : 0 ≤ Real.pi * (2 * (n : ℝ) - 1) :=
        mul_nonneg Real.pi_pos.le (by linarith)
      change w11 (fun _ => (1 : ℂ)) < _
      rw [w11_const, norm_one]
      linarith
    · intro j
      simp [SmoothCircleMap.const_apply, intervalIntegral.integral_ofReal, hzeroMean j]
  · obtain ⟨j, hj⟩ := not_forall.mp hzeroMean
    let fc : Fin n → ℝ → ℂ := fun i x => (f i x : ℂ)
    have hfc : ∀ i, IntervalIntegrable (fc i) volume 0 1 :=
      fun i => ⟨(hf i).1.ofReal, (hf i).2.ofReal⟩
    obtain ⟨η, hη, hband⟩ := initialCircle_range_near_zero (by positivity : 0 < ε / 4)
    let m : ℝ := ∫ x in (0 : ℝ)..1, f j x
    have hm : 0 < |m| := abs_pos.mpr hj
    let δ : ℝ := η * |m| / 2
    have hδ : 0 < δ := by dsimp [δ]; positivity
    obtain ⟨α, hgood, herr, hrange⟩ := exists_quantitative_lift (2 * n) (by omega)
      (hfc j) hδ hband
    let β : C(Sphere (2 * n), SmoothCircleMap) :=
      ⟨phase ∘ α, hgood.continuous_projected⟩
    let F : C(Sphere (2 * n), Fin n → ℂ) :=
      ⟨testMap fc ∘ β, (continuous_testMap hfc).comp β.continuous⟩
    have hodd : ∀ x, F (-x) = -F x := by
      intro x
      change testMap fc (phase (α (-x))) = -testMap fc (phase (α x))
      rw [hgood.projected_antipodal]
      exact testMap_neg fc (phase (α x))
    have hdim : Module.finrank ℝ (Fin n → ℂ) ≤ 2 * n := by
      rw [finrank_real_of_complex]
      simp
    obtain ⟨x, hx⟩ := exists_zero_of_continuous_odd_sphere_finrank hdim F hodd
    have hpositiveZero : ∃ x : Sphere (2 * n), IsPositive x.val ∧ F x = 0 := by
      rcases sphere_positive_or_neg x with hp | hp
      · exact ⟨x, hp, hx⟩
      · exact ⟨-x, hp, by rw [hodd, hx, neg_zero]⟩
    obtain ⟨x, hxpos, hxzero⟩ := hpositiveZero
    have hzeroj : (∫ t in (0 : ℝ)..1, (f j t : ℂ) * phase (α x) t) = 0 :=
      congrFun hxzero j
    have hmoment := abs_target_mul_integral_le_realError (hf j) (α x) (x.val 0) hzeroj
    change |x.val 0 * m| ≤ realError (fc j) (α x) (x.val 0) at hmoment
    rw [abs_mul] at hmoment
    have herror : realError (fc j) (α x) (x.val 0) < η * |m| := by
      apply (herr x).trans
      dsimp [δ]
      nlinarith [mul_pos hη hm]
    have hcoord : |x.val 0| < η :=
      (mul_lt_mul_iff_of_pos_right hm).mp (hmoment.trans_lt herror)
    obtain ⟨hl, hu⟩ := hrange x hxpos hcoord
    have hw := w11_phase_le hl hu
    have hcast : ((2 * n - 1 : ℕ) : ℝ) = 2 * (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      rfl
    rw [hcast] at hw
    refine ⟨phase (α x), ?_, fun i => congrFun hxzero i⟩
    linarith

end NonlinearLL

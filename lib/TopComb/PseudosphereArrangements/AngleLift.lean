module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Convex.Contractible

/-!
# Lifting the angle

Let `W` be a continuous function on `Q × ℝ` with values in the nonzero complex numbers and with
period `2π` in the second variable. Assume that the values `W (x, 0)` lie in the upper and the
values `W (x, π)` in the lower open half-plane, that the values on `0 ≤ θ ≤ π` avoid the positive
real axis, and that the values on `π ≤ θ ≤ 2π` avoid the negative real axis. Then `W` has an
argument `Θ` with `Θ (x, θ + 2π) = Θ (x, θ) + 2π` that differs from `θ` by at most `3π` and
satisfies `0 < Θ` for `0 ≤ θ` and `Θ < π` for `θ ≤ 0`, and similar bounds at `θ = -π`
(`exists_angle_lift`).
-/

@[expose] public section

open Set Metric Filter Topology

namespace TopComb.PseudosphereArrangements

/-- A continuous function on a connected set that avoids the ends of an interval and has one value
in the interval has all its values there. -/
theorem forall_mem_Ioo_of_avoid {X : Type*} [TopologicalSpace X] {K : Set X} (hK : IsPreconnected K)
    {u : X → ℝ} (hu : ContinuousOn u K) {a b : ℝ} (ha : ∀ x ∈ K, u x ≠ a) (hb : ∀ x ∈ K, u x ≠ b)
    {x₀ : X} (h₀ : x₀ ∈ K) (h₁ : u x₀ ∈ Ioo a b) : ∀ x ∈ K, u x ∈ Ioo a b := by
  have h := (hK.image u hu).ordConnected
  intro x hx
  by_contra hcon
  rw [mem_Ioo, not_and_or, not_lt, not_lt] at hcon
  rcases hcon with h2 | h2
  · obtain ⟨y, hy, hya⟩ := h.out (mem_image_of_mem u hx) (mem_image_of_mem u h₀) ⟨h2, h₁.1.le⟩
    exact ha y hy hya
  · obtain ⟨y, hy, hya⟩ := h.out (mem_image_of_mem u h₀) (mem_image_of_mem u hx) ⟨h₁.2.le, h2⟩
    exact hb y hy hya

open Real in
/-- **Lifting the angle** of a periodic function with values in the nonzero complex numbers. -/
theorem exists_angle_lift {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] {W : Q × ℝ → ℂ}
    (hW : Continuous W) (h0 : ∀ v, W v ≠ 0) (hper : ∀ x θ, W (x, θ + 2 * π) = W (x, θ))
    (hzero : ∀ x, 0 < (W (x, 0)).im) (hpi : ∀ x, (W (x, π)).im < 0)
    (hup : ∀ x θ, 0 ≤ θ → θ ≤ π → (W (x, θ)).im = 0 → (W (x, θ)).re < 0)
    (hlo : ∀ x θ, π ≤ θ → θ ≤ 2 * π → (W (x, θ)).im = 0 → 0 < (W (x, θ)).re) :
    ∃ Θ : Q × ℝ → ℝ, Continuous Θ ∧ (∀ v, W v = ‖W v‖ * Complex.exp (Θ v * Complex.I)) ∧
      (∀ x θ (j : ℤ), Θ (x, θ + j * (2 * π)) = Θ (x, θ) + j * (2 * π)) ∧
      (∀ v, |Θ v - v.2| ≤ 3 * π) ∧ (∀ v, 0 ≤ v.2 → 0 < Θ v) ∧ (∀ v, v.2 ≤ 0 → Θ v < π) ∧
      (∀ v, v.2 ≤ -π → Θ v < 0) ∧ ∀ v, -π ≤ v.2 → -π < Θ v := by
  have hπ := pi_pos
  -- the unit vector of `W`
  let U : C(Q × ℝ, Circle) :=
    ⟨fun v => ⟨W v / ‖W v‖, mem_sphere_zero_iff_norm.2 (by
      rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 (h0 v))])⟩,
      (hW.div (Complex.continuous_ofReal.comp hW.norm) fun v =>
        Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (h0 v))).subtype_mk _⟩
  have hU : ∀ v, (U v : ℂ) = W v / ‖W v‖ := fun v => rfl
  obtain ⟨F, hF0, hF⟩ := (Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts U (0, 0)
    (Complex.arg (U (0, 0) : ℂ)) (Circle.exp_arg _)).exists
  have hlift : ∀ v, W v = ‖W v‖ * Complex.exp (F v * Complex.I) := fun v => by
    have h1 : (Circle.exp (F v) : ℂ) = U v := congrArg Subtype.val (congrFun hF v)
    rw [← Circle.coe_exp, h1, hU, mul_div_cancel₀ _
      (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (h0 v)))]
  have hn : ∀ v, 0 < ‖W v‖ := fun v => norm_pos_iff.2 (h0 v)
  have him : ∀ v, (W v).im = ‖W v‖ * sin (F v) := fun v => by
    have h1 := congrArg Complex.im (hlift v)
    rwa [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im] at h1
  have hre : ∀ v, (W v).re = ‖W v‖ * cos (F v) := fun v => by
    have h1 := congrArg Complex.re (hlift v)
    rwa [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re] at h1
  have hsin : ∀ v, 0 < (W v).im ↔ 0 < sin (F v) := fun v => by
    rw [him]; exact mul_pos_iff_of_pos_left (hn v)
  have hsin' : ∀ v, (W v).im < 0 ↔ sin (F v) < 0 := fun v => by
    rw [him]; exact ⟨fun h => by by_contra! h1; exact h.not_ge (mul_nonneg (hn v).le h1),
      mul_neg_of_pos_of_neg (hn v)⟩
  have hstrip : ∀ I : Set ℝ, IsPreconnected I → IsPreconnected ((univ : Set Q) ×ˢ I) :=
    fun I hI => isPreconnected_univ.prod hI
  have hFc : ∀ K, ContinuousOn F K := fun K => F.continuous.continuousOn
  -- the start value
  have hstart : F (0, 0) ∈ Ioo 0 π := by
    have h1 : 0 < sin (F (0, 0)) := (hsin _).1 (hzero 0)
    rw [hF0] at h1 ⊢
    refine ⟨?_, (Complex.arg_le_pi _).lt_of_ne fun h2 => ?_⟩
    · by_contra! h2
      exact h1.not_ge (sin_nonpos_of_nonpos_of_neg_pi_le h2 (Complex.neg_pi_lt_arg _).le)
    · rw [h2, sin_pi] at h1
      exact lt_irrefl _ h1
  have hzero' : ∀ x, F (x, 0) ∈ Ioo 0 π := fun x =>
    forall_mem_Ioo_of_avoid (hstrip {0} isPreconnected_singleton) (hFc _)
      (fun v hv h => by
        obtain ⟨y, t⟩ := v
        obtain rfl : t = 0 := hv.2
        have := (hsin _).1 (hzero y)
        rw [h, sin_zero] at this
        exact lt_irrefl _ this)
      (fun v hv h => by
        obtain ⟨y, t⟩ := v
        obtain rfl : t = 0 := hv.2
        have := (hsin _).1 (hzero y)
        rw [h, sin_pi] at this
        exact lt_irrefl _ this)
      (mk_mem_prod (mem_univ (0 : Q)) rfl) hstart _ (mk_mem_prod (mem_univ x) rfl)
  -- the first half of the period
  have hA : ∀ x θ, 0 ≤ θ → θ ≤ π → F (x, θ) ∈ Ioo 0 (2 * π) := by
    intro x θ h1 h2
    refine forall_mem_Ioo_of_avoid (hstrip (Icc 0 π) isPreconnected_Icc) (hFc _) ?_ ?_
      (mk_mem_prod (mem_univ (0 : Q)) ⟨le_rfl, hπ.le⟩) ⟨hstart.1, by linarith [hstart.2]⟩ _
      (mk_mem_prod (mem_univ x) ⟨h1, h2⟩)
    · rintro ⟨y, t⟩ ⟨-, ht⟩ h
      have h3 := hup y t ht.1 ht.2 (by rw [him, h, sin_zero, mul_zero])
      rw [hre, h, cos_zero, mul_one] at h3
      exact (hn _).not_gt h3
    · rintro ⟨y, t⟩ ⟨-, ht⟩ h
      have h3 := hup y t ht.1 ht.2 (by rw [him, h, sin_two_pi, mul_zero])
      rw [hre, h, cos_two_pi, mul_one] at h3
      exact (hn _).not_gt h3
  have hpi' : ∀ x, F (x, π) ∈ Ioo π (2 * π) := by
    intro x
    have h1 := hA x π hπ.le le_rfl
    refine ⟨?_, h1.2⟩
    by_contra! h2
    exact ((hsin' _).1 (hpi x)).not_ge (sin_nonneg_of_nonneg_of_le_pi h1.1.le h2)
  -- the second half of the period
  have hB : ∀ x θ, π ≤ θ → θ ≤ 2 * π → F (x, θ) ∈ Ioo π (3 * π) := by
    intro x θ h1 h2
    have h3π : cos (3 * π) = -1 ∧ sin (3 * π) = 0 := by
      rw [show 3 * π = π + 2 * π by ring, cos_add_two_pi, sin_add_two_pi, cos_pi, sin_pi]
      exact ⟨rfl, rfl⟩
    refine forall_mem_Ioo_of_avoid (hstrip (Icc π (2 * π)) isPreconnected_Icc) (hFc _) ?_ ?_
      (mk_mem_prod (mem_univ (0 : Q)) ⟨le_rfl, by linarith⟩)
      ⟨(hpi' 0).1, by linarith [(hpi' 0).2]⟩ _ (mk_mem_prod (mem_univ x) ⟨h1, h2⟩)
    · rintro ⟨y, t⟩ ⟨-, ht⟩ h
      have h3 := hlo y t ht.1 ht.2 (by rw [him, h, sin_pi, mul_zero])
      rw [hre, h, cos_pi] at h3
      linarith [hn (y, t)]
    · rintro ⟨y, t⟩ ⟨-, ht⟩ h
      have h3 := hlo y t ht.1 ht.2 (by rw [him, h, h3π.2, mul_zero])
      rw [hre, h, h3π.1] at h3
      linarith [hn (y, t)]
  -- the period
  have hmul : ∀ x θ, ∃ m : ℤ, F (x, θ + 2 * π) - F (x, θ) = m * (2 * π) := by
    intro x θ
    have h1 : U (x, θ + 2 * π) = U (x, θ) := Subtype.ext (by rw [hU, hU, hper])
    rw [← congrFun hF, ← congrFun hF (x, θ)] at h1
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h1
    exact ⟨m, by rw [hm]; ring⟩
  have hodd : ∀ m : ℤ, (m : ℝ) * (2 * π) ≠ π ∧ (m : ℝ) * (2 * π) ≠ 3 * π := by
    intro m
    constructor <;> intro h
    · have h1 : (m : ℝ) * 2 = 1 := mul_right_cancel₀ hπ.ne' (by linarith)
      have h2 : m * 2 = 1 := by exact_mod_cast h1
      omega
    · have h1 : (m : ℝ) * 2 = 3 := mul_right_cancel₀ hπ.ne' (by linarith)
      have h2 : m * 2 = 3 := by exact_mod_cast h1
      omega
  have hperF : ∀ x θ, F (x, θ + 2 * π) = F (x, θ) + 2 * π := by
    intro x θ
    have h1 : F (0, 0 + 2 * π) - F (0, 0) ∈ Ioo π (3 * π) := by
      rw [zero_add]
      have h2 := hB 0 (2 * π) (by linarith) le_rfl
      have h3 : 2 * π < F (0, 2 * π) := by
        by_contra! h3
        have h4 : 0 < sin (F (0, 2 * π)) := (hsin _).1 (by
          have := hper 0 0
          rw [zero_add] at this
          rw [this]
          exact hzero 0)
        have h5 : sin (F (0, 2 * π)) ≤ 0 := by
          rw [← sin_sub_two_pi]
          exact sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith [h2.1])
        exact h4.not_ge h5
      constructor
      · linarith [hstart.2]
      · linarith [h2.2, hstart.1]
    have h2 := forall_mem_Ioo_of_avoid (K := (univ : Set (Q × ℝ))) isPreconnected_univ
      (u := fun v => F (v.1, v.2 + 2 * π) - F (v.1, v.2)) (by fun_prop)
      (fun v _ h => by
        obtain ⟨m, hm⟩ := hmul v.1 v.2
        exact (hodd m).1 (hm.symm.trans h))
      (fun v _ h => by
        obtain ⟨m, hm⟩ := hmul v.1 v.2
        exact (hodd m).2 (hm.symm.trans h)) (mem_univ (0, 0)) h1 (x, θ) (mem_univ _)
    obtain ⟨m, hm⟩ := hmul x θ
    dsimp only at h2
    rw [hm] at h2
    have h3 : (0 : ℝ) < m := by
      by_contra! h3
      nlinarith [h2.1]
    have h4 : (m : ℝ) < 2 := by
      by_contra! h4
      nlinarith [h2.2]
    have h5 : m = 1 := by
      have h6 : 0 < m := by exact_mod_cast h3
      have h7 : m < 2 := by exact_mod_cast h4
      omega
    rw [h5, Int.cast_one, one_mul] at hm
    linarith
  -- the bounds in one period
  have hC : ∀ x θ, 0 ≤ θ → θ ≤ 2 * π → F (x, θ) ∈ Ioo 0 (3 * π) := by
    intro x θ h1 h2
    rcases le_total θ π with h3 | h3
    · have := hA x θ h1 h3
      exact ⟨this.1, by linarith [this.2]⟩
    · have := hB x θ h3 h2
      exact ⟨by linarith [this.1], this.2⟩
  have hperZ : ∀ x θ (j : ℤ), F (x, θ + j * (2 * π)) = F (x, θ) + j * (2 * π) := by
    intro x θ j
    induction j using Int.induction_on with
    | zero => simp
    | succ i ih =>
      have h1 := hperF x (θ + i * (2 * π))
      push_cast at ih ⊢
      rw [show θ + ((i : ℝ) + 1) * (2 * π) = θ + i * (2 * π) + 2 * π by ring, h1, ih]
      ring
    | pred i ih =>
      have h1 := hperF x (θ + (-(i : ℝ) - 1) * (2 * π))
      push_cast at ih ⊢
      rw [show θ + (-(i : ℝ) - 1) * (2 * π) + 2 * π = θ + -(i : ℝ) * (2 * π) by ring, ih] at h1
      linarith
  have hD : ∀ x θ, ∃ j : ℤ, j * (2 * π) ≤ θ ∧ θ < j * (2 * π) + 2 * π ∧
      j * (2 * π) < F (x, θ) ∧ F (x, θ) < j * (2 * π) + 3 * π := by
    intro x θ
    have h2π : 0 < 2 * π := by linarith
    have h1 := (le_div_iff₀ h2π).1 (Int.floor_le (θ / (2 * π)))
    have h2 := (div_lt_iff₀ h2π).1 (Int.lt_floor_add_one (θ / (2 * π)))
    set j := ⌊θ / (2 * π)⌋
    have h3 := hC x (θ - j * (2 * π)) (by linarith) (by linarith)
    have h4 := hperZ x (θ - j * (2 * π)) j
    rw [sub_add_cancel] at h4
    exact ⟨j, h1, by linarith, by linarith [h3.1], by linarith [h3.2]⟩
  refine ⟨F, F.continuous, hlift, hperZ, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨x, θ⟩
    obtain ⟨j, h1, h2, h3, h4⟩ := hD x θ
    exact abs_le.2 ⟨by dsimp only; linarith, by dsimp only; linarith⟩
  · rintro ⟨x, θ⟩ h
    obtain ⟨j, h1, h2, h3, h4⟩ := hD x θ
    dsimp only at h
    have h5 : (-1 : ℝ) < j := by
      by_contra! h5
      nlinarith
    have h6 : 0 ≤ j := by
      have : (-1 : ℤ) < j := by exact_mod_cast h5
      omega
    have h7 : (0 : ℝ) ≤ j := by exact_mod_cast h6
    nlinarith
  · rintro ⟨x, θ⟩ h
    rcases (h : θ ≤ 0).eq_or_lt with rfl | h
    · exact (hzero' x).2
    obtain ⟨j, h1, h2, h3, h4⟩ := hD x θ
    have h5 : (j : ℝ) < 0 := by
      by_contra! h5
      nlinarith
    have h6 : j ≤ -1 := by
      have : j < 0 := by exact_mod_cast h5
      omega
    have h7 : (j : ℝ) ≤ -1 := by exact_mod_cast h6
    nlinarith
  · rintro ⟨x, θ⟩ h
    dsimp only at h
    by_contra! h5
    obtain ⟨j, h1, h2, h3, h4⟩ := hD x θ
    have h6 : j = -1 := by
      have h7 : (j : ℝ) < 0 := by
        by_contra! h7
        nlinarith
      have h8 : (-2 : ℝ) < j := by
        by_contra! h8
        nlinarith
      have h9 : j < 0 := by exact_mod_cast h7
      have h10 : -2 < j := by exact_mod_cast h8
      omega
    rw [h6] at h1 h2
    push_cast at h1 h2
    have h7 := (hA x (θ + 2 * π) (by linarith) (by linarith)).2
    rw [hperF] at h7
    linarith
  · rintro ⟨x, θ⟩ h
    dsimp only at h
    by_contra! h5
    obtain ⟨j, h1, h2, h3, h4⟩ := hD x θ
    have h6 : j = -1 := by
      have h7 : (j : ℝ) < 0 := by
        by_contra! h7
        nlinarith
      have h8 : (-2 : ℝ) < j := by
        by_contra! h8
        nlinarith
      have h9 : j < 0 := by exact_mod_cast h7
      have h10 : -2 < j := by exact_mod_cast h8
      omega
    rw [h6] at h1 h2
    push_cast at h1 h2
    have h7 := (hB x (θ + 2 * π) (by linarith) (by linarith)).1
    rw [hperF] at h7
    linarith

end TopComb.PseudosphereArrangements

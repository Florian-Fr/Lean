module

public import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity

/-!
# Separated points in a ball of radius two

Source: M. Naszódi, J. Pach, K. Swanepoel, *Sphere-of-influence graphs in normed spaces*,
arXiv:1605.01872.

* `centeredPackingNumber E`: the largest number `ϑ(E)` of points in the ball of radius `2` around
  the origin of a finite-dimensional normed space `E` such that any two of them have distance at
  least `1` and one of them is the origin. The maximum is attained
  (`isGreatest_centeredPackingNumber`), and `ϑ(E) ≤ 5 ^ d` in dimension `d`
  (`centeredPackingNumber_le_five_pow`), by a comparison of volumes
  (`Besicovitch.multiplicity_le`).
* `le_norm_inv_norm_smul_sub_inv_norm_smul`: the **bow-and-arrow inequality** of Füredi and Loeb.
* `radialProjection`: the radial projection onto the ball of radius `2`, and
  `one_le_norm_radialProjection_sub`: it maps the centers of two balls that meet the unit ball to
  points at distance at least `1`, if neither ball has the center of the other one in its interior
  and one of the radii is at least `1`.
-/

@[expose] public section

noncomputable section

open Metric Module Set

namespace TopComb.SphereOfInfluence

variable {E : Type*} [NormedAddCommGroup E]

/-- The centers of two closed balls that meet have distance at most the sum of the radii. -/
theorem norm_le_add_of_closedBall_inter_nonempty {v w : E} {l r : ℝ}
    (h : (closedBall v l ∩ closedBall w r).Nonempty) : ‖v - w‖ ≤ l + r := by
  obtain ⟨x, hx, hy⟩ := h
  rw [mem_closedBall, dist_comm, dist_eq_norm] at hx
  rw [mem_closedBall, dist_eq_norm] at hy
  exact (norm_sub_le_norm_sub_add_norm_sub v x w).trans (add_le_add hx hy)

/-! ### The packing number -/

variable (E) in
/-- The number `ϑ(E)`: the largest number of points in the ball of radius `2` around the origin such
that any two of them have distance at least `1` and one of them is the origin. -/
def centeredPackingNumber : ℕ :=
  sSup {n | ∃ s : Finset E, s.card = n ∧ 0 ∈ s ∧ (∀ x ∈ s, x ∈ closedBall 0 2) ∧
    ∀ x ∈ s, ∀ y ∈ s, x ≠ y → 1 ≤ ‖x - y‖}

section FiniteDimensional

variable [NormedSpace ℝ E] [FiniteDimensional ℝ E]

variable (E) in
/-- The maximum in the definition of `ϑ(E)` is attained. -/
theorem isGreatest_centeredPackingNumber :
    IsGreatest {n | ∃ s : Finset E, s.card = n ∧ 0 ∈ s ∧ (∀ x ∈ s, x ∈ closedBall 0 2) ∧
      ∀ x ∈ s, ∀ y ∈ s, x ≠ y → 1 ≤ ‖x - y‖} (centeredPackingNumber E) := by
  have hb : BddAbove {n | ∃ s : Finset E, s.card = n ∧ 0 ∈ s ∧ (∀ x ∈ s, x ∈ closedBall 0 2) ∧
      ∀ x ∈ s, ∀ y ∈ s, x ≠ y → 1 ≤ ‖x - y‖} := by
    refine ⟨5 ^ finrank ℝ E, ?_⟩
    rintro _ ⟨s, rfl, -, h2, h1⟩
    exact Besicovitch.card_le_of_separated s (fun x hx => mem_closedBall_zero_iff.1 (h2 x hx)) h1
  exact ⟨Nat.sSup_mem ⟨1, {0}, by simp⟩ hb, fun n hn => le_csSup hb hn⟩

/-- A `1`-separated set of points of the ball of radius `2` that contains the origin has at most
`ϑ(E)` elements. -/
theorem card_le_centeredPackingNumber {s : Finset E} (h0 : 0 ∈ s) (h2 : ∀ x ∈ s, ‖x‖ ≤ 2)
    (h1 : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → 1 ≤ ‖x - y‖) : s.card ≤ centeredPackingNumber E :=
  (isGreatest_centeredPackingNumber E).2
    ⟨s, rfl, h0, fun x hx => mem_closedBall_zero_iff.2 (h2 x hx), h1⟩

variable (E) in
theorem one_le_centeredPackingNumber : 1 ≤ centeredPackingNumber E := by
  simpa using card_le_centeredPackingNumber (E := E) (s := {0}) (by simp) (by simp) (by simp)

variable (E) in
/-- `ϑ(E)` is at most the largest number of `1`-separated points in the ball of radius `2`. -/
theorem centeredPackingNumber_le_multiplicity :
    centeredPackingNumber E ≤ Besicovitch.multiplicity E := by
  obtain ⟨s, hs, -, h2, h1⟩ := (isGreatest_centeredPackingNumber E).1
  rw [← hs]
  exact Besicovitch.card_le_multiplicity (fun x hx => mem_closedBall_zero_iff.1 (h2 x hx)) h1

variable (E) in
/-- The volume bound `ϑ(E) ≤ 5 ^ d` in a normed space of dimension `d` (after Definition 2 of
arXiv:1605.01872). -/
theorem centeredPackingNumber_le_five_pow : centeredPackingNumber E ≤ 5 ^ finrank ℝ E :=
  (centeredPackingNumber_le_multiplicity E).trans Besicovitch.multiplicity_le

end FiniteDimensional

/-! ### The bow-and-arrow inequality -/

variable [NormedSpace ℝ E]

private theorem bow_arrow_aux {a b : E} (hb : b ≠ 0) (hab : ‖b‖ ≤ ‖a‖) :
    ‖a - b‖ - (‖a‖ - ‖b‖) ≤ ‖b‖ * ‖‖a‖⁻¹ • a - ‖b‖⁻¹ • b‖ := by
  have hb' : 0 < ‖b‖ := norm_pos_iff.2 hb
  have ha' : 0 < ‖a‖ := hb'.trans_le hab
  have h1 : a - b = ‖b‖ • (‖a‖⁻¹ • a - ‖b‖⁻¹ • b) + (‖a‖ - ‖b‖) • ‖a‖⁻¹ • a := by
    have e1 : ‖b‖ • ‖b‖⁻¹ • b = b := smul_inv_smul₀ hb'.ne' b
    have e2 : ‖a‖ • ‖a‖⁻¹ • a = a := smul_inv_smul₀ ha'.ne' a
    rw [smul_sub, sub_smul, e1, e2]
    abel
  have h2 : ‖(‖a‖ - ‖b‖) • ‖a‖⁻¹ • a‖ = ‖a‖ - ‖b‖ := by
    rw [norm_smul, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ ha'.ne', mul_one,
      Real.norm_of_nonneg (sub_nonneg.2 hab)]
  have h3 := norm_add_le (‖b‖ • (‖a‖⁻¹ • a - ‖b‖⁻¹ • b)) ((‖a‖ - ‖b‖) • ‖a‖⁻¹ • a)
  rw [← h1, h2, norm_smul, norm_norm] at h3
  linarith

/-- The **bow-and-arrow inequality** of Füredi and Loeb, Lemma 6 of arXiv:1605.01872: a lower bound
for the distance between the unit vectors in the directions of two nonzero vectors `a` and `b`. -/
theorem le_norm_inv_norm_smul_sub_inv_norm_smul {a b : E} (ha : a ≠ 0) (hb : b ≠ 0) :
    (‖a - b‖ - |‖a‖ - ‖b‖|) / ‖b‖ ≤ ‖‖a‖⁻¹ • a - ‖b‖⁻¹ • b‖ := by
  have ha' : 0 < ‖a‖ := norm_pos_iff.2 ha
  have hb' : 0 < ‖b‖ := norm_pos_iff.2 hb
  rw [div_le_iff₀' hb']
  rcases le_total ‖b‖ ‖a‖ with h | h
  · rw [abs_of_nonneg (sub_nonneg.2 h)]
    exact bow_arrow_aux hb h
  · have h1 := bow_arrow_aux ha h
    rw [norm_sub_rev b a, norm_sub_rev (‖b‖⁻¹ • b)] at h1
    rw [abs_of_nonpos (sub_nonpos.2 h)]
    have h2 := mul_le_mul_of_nonneg_right h (norm_nonneg (‖a‖⁻¹ • a - ‖b‖⁻¹ • b))
    linarith

/-! ### The radial projection onto the ball of radius two -/

/-- The radial projection of a normed space onto the ball of radius `2` around the origin. -/
def radialProjection (x : E) : E := if ‖x‖ ≤ 2 then x else (2 / ‖x‖) • x

theorem radialProjection_of_le {x : E} (h : ‖x‖ ≤ 2) : radialProjection x = x :=
  ite_eq_left h

theorem radialProjection_of_le_norm {x : E} (h : 2 ≤ ‖x‖) :
    radialProjection x = (2 / ‖x‖) • x := by
  rcases h.eq_or_lt with h | h
  · rw [radialProjection_of_le h.ge, ← h, div_self two_ne_zero, one_smul]
  · exact ite_eq_right (not_le.2 h)

theorem norm_radialProjection_of_le_norm {x : E} (h : 2 ≤ ‖x‖) : ‖radialProjection x‖ = 2 := by
  have h0 : ‖x‖ ≠ 0 := by linarith
  rw [radialProjection_of_le_norm h, norm_smul, norm_div, norm_norm, Real.norm_ofNat,
    div_mul_cancel₀ _ h0]

theorem norm_radialProjection_le (x : E) : ‖radialProjection x‖ ≤ 2 := by
  rcases le_total ‖x‖ 2 with h | h
  · rwa [radialProjection_of_le h]
  · exact (norm_radialProjection_of_le_norm h).le

theorem one_le_norm_radialProjection {x : E} (h : 1 ≤ ‖x‖) : 1 ≤ ‖radialProjection x‖ := by
  rcases le_total ‖x‖ 2 with h2 | h2
  · rwa [radialProjection_of_le h2]
  · rw [norm_radialProjection_of_le_norm h2]
    exact one_le_two

private theorem one_le_norm_radialProjection_sub_aux {v₁ v₂ : E} {l₁ : ℝ} (h1 : 1 ≤ ‖v₁ - v₂‖)
    (hl : l₁ ≤ ‖v₁ - v₂‖) (hv : ‖v₁‖ ≤ l₁ + 1) (hle : ‖v₂‖ ≤ ‖v₁‖) :
    1 ≤ ‖radialProjection v₁ - radialProjection v₂‖ := by
  rcases le_or_gt ‖v₁‖ 2 with h₁ | h₁
  · rwa [radialProjection_of_le h₁, radialProjection_of_le (hle.trans h₁)]
  have hpos : 0 < ‖v₁‖ := by linarith
  rcases le_or_gt ‖v₂‖ 2 with h₂ | h₂
  · rw [radialProjection_of_le h₂]
    have h3 : ‖v₁ - radialProjection v₁‖ = ‖v₁‖ - 2 := by
      have : v₁ - radialProjection v₁ = (1 - 2 / ‖v₁‖) • v₁ := by
        rw [radialProjection_of_le_norm h₁.le, sub_smul, one_smul]
      have h0 : 0 ≤ 1 - 2 / ‖v₁‖ := sub_nonneg.2 ((div_le_one hpos).2 h₁.le)
      rw [this, norm_smul, Real.norm_of_nonneg h0, sub_mul, one_mul, div_mul_cancel₀ _ hpos.ne']
    have h4 := norm_sub_le_norm_sub_add_norm_sub v₁ (radialProjection v₁) v₂
    linarith
  · have hpos₂ : 0 < ‖v₂‖ := by linarith
    have h3 := bow_arrow_aux (norm_pos_iff.1 hpos₂) hle
    have h4 : radialProjection v₁ - radialProjection v₂ =
        (2 : ℝ) • (‖v₁‖⁻¹ • v₁ - ‖v₂‖⁻¹ • v₂) := by
      rw [radialProjection_of_le_norm h₁.le, radialProjection_of_le_norm h₂.le, smul_sub,
        smul_smul, smul_smul, div_eq_mul_inv, div_eq_mul_inv]
    rw [h4, norm_smul, Real.norm_ofNat]
    by_contra! hlt
    have h5 : ‖v₂‖ * (2 * ‖‖v₁‖⁻¹ • v₁ - ‖v₂‖⁻¹ • v₂‖) < ‖v₂‖ * 1 :=
      mul_lt_mul_of_pos_left hlt hpos₂
    linarith

/-- The metric form of `one_le_norm_radialProjection_sub`: the radial projections of two points with
`‖v₁ - v₂‖ ≥ max l₁ l₂ ≥ 1` and `‖vᵢ‖ ≤ lᵢ + 1` have distance at least `1`. -/
theorem one_le_norm_radialProjection_sub_of_le {v₁ v₂ : E} {l₁ l₂ : ℝ} (h1 : 1 ≤ max l₁ l₂)
    (hl : max l₁ l₂ ≤ ‖v₁ - v₂‖) (hv₁ : ‖v₁‖ ≤ l₁ + 1) (hv₂ : ‖v₂‖ ≤ l₂ + 1) :
    1 ≤ ‖radialProjection v₁ - radialProjection v₂‖ := by
  rcases le_total ‖v₂‖ ‖v₁‖ with h | h
  · exact one_le_norm_radialProjection_sub_aux (h1.trans hl) ((le_max_left _ _).trans hl) hv₁ h
  · rw [norm_sub_rev] at hl ⊢
    exact one_le_norm_radialProjection_sub_aux (h1.trans hl) ((le_max_right _ _).trans hl) hv₂ h

/-- Lemma 7 of arXiv:1605.01872: let `B(v₁, l₁)` and `B(v₂, l₂)` be balls that meet the unit ball
such that neither of them has the center of the other one in its interior. If one of the radii is at
least `1`, then the radial projections of the centers onto the ball of radius `2` have distance at
least `1`. -/
theorem one_le_norm_radialProjection_sub {v₁ v₂ : E} {l₁ l₂ : ℝ} (h1 : 1 ≤ max l₁ l₂)
    (hv₁ : v₁ ∉ interior (closedBall v₂ l₂)) (hv₂ : v₂ ∉ interior (closedBall v₁ l₁))
    (hB₁ : (closedBall v₁ l₁ ∩ closedBall 0 1).Nonempty)
    (hB₂ : (closedBall v₂ l₂ ∩ closedBall 0 1).Nonempty) :
    1 ≤ ‖radialProjection v₁ - radialProjection v₂‖ := by
  refine one_le_norm_radialProjection_sub_of_le h1 (max_le ?_ ?_)
    (by simpa using norm_le_add_of_closedBall_inter_nonempty hB₁)
    (by simpa using norm_le_add_of_closedBall_inter_nonempty hB₂)
  · rw [← dist_eq_norm, dist_comm]
    exact not_lt.1 fun h => hv₂ (ball_subset_interior_closedBall (mem_ball.2 h))
  · rw [← dist_eq_norm]
    exact not_lt.1 fun h => hv₁ (ball_subset_interior_closedBall (mem_ball.2 h))

end TopComb.SphereOfInfluence

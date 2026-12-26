module

public import Mathlib.Analysis.Normed.Group.AddCircle
public import TopComb.AlexandrovSpaces.Conditions
import TopComb.MetricCoverings.Examples
import TopComb.MetricCoverings.LocalProperties
import Mathlib.Tactic.Linarith

/-!
# The exceptional one-dimensional spaces

Let `κ > 0`. The line, the half-line, the segments longer than `π / √κ` and the circles longer than
`2π / √κ` have curvature at least `κ`, because their small triangles are degenerate, but they have
points at a distance greater than `π / √κ`. By a convention of D. Burago, Y. Burago, S. Ivanov, *A
Course in Metric Geometry*, 2001, Chapter 10, p. 351, they are not counted as Alexandrov spaces of
curvature at least `κ`.

* `IsExceptional κ X`: the space `X` is isometric to one of these spaces.
* `IsExceptional.curvatureGE`: these spaces have curvature at least `μ` for every real `μ`.
* `IsExceptional.exists_lt_dist`, `IsExceptional.not_isAlexandrov`: they have points at a distance
  greater than `π / √κ`.
* `IsExceptional.properSpace`: they are proper.

There are no other spaces of this kind, see `TopComb.Globalization.Diameter`.
-/

@[expose] public section

open Metric Real Set TauCeti TopComb.LengthSpaces TopComb.AlexandrovSpaces
open scoped Topology

namespace TopComb.Globalization

variable {X : Type*} [MetricSpace X] {κ : ℝ}

/-- **The exceptional spaces** for `κ > 0`: the spaces isometric to the line, to the half-line, to a
segment of length greater than `π / √κ`, or to a circle of length greater than `2π / √κ`. For
`κ ≤ 0` there are none. (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001,
Chapter 10, p. 351.) -/
def IsExceptional (κ : ℝ) (X : Type*) [MetricSpace X] : Prop :=
  0 < κ ∧ (Nonempty (X ≃ᵢ ℝ) ∨ Nonempty (X ≃ᵢ Ici (0 : ℝ)) ∨
    (∃ L : ℝ, π / √κ < L ∧ Nonempty (X ≃ᵢ Icc 0 L)) ∨
      ∃ ℓ : ℝ, 2 * (π / √κ) < ℓ ∧ Nonempty (X ≃ᵢ AddCircle ℓ))

private theorem pi_div_sqrt_pos (hκ : 0 < κ) : 0 < π / √κ := div_pos pi_pos (sqrt_pos.2 hκ)

/-- An exceptional space has two points at a distance greater than `π / √κ`. -/
theorem IsExceptional.exists_lt_dist (h : IsExceptional κ X) : ∃ x y : X, π / √κ < dist x y := by
  obtain ⟨hκ, h⟩ := h
  have h0 := pi_div_sqrt_pos hκ
  rcases h with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩ | ⟨L, hL, ⟨e⟩⟩ | ⟨ℓ, hℓ, ⟨e⟩⟩
  · refine ⟨e.symm 0, e.symm (π / √κ + 1), ?_⟩
    rw [e.symm.dist_eq, Real.dist_eq, zero_sub, abs_neg, abs_of_pos (by linarith)]
    linarith
  · refine ⟨e.symm ⟨0, le_rfl⟩, e.symm ⟨π / √κ + 1, by rw [mem_Ici]; linarith⟩, ?_⟩
    rw [e.symm.dist_eq, Subtype.dist_eq, Real.dist_eq, zero_sub, abs_neg, abs_of_pos (by linarith)]
    linarith
  · refine ⟨e.symm ⟨0, le_rfl, by linarith⟩, e.symm ⟨L, by linarith, le_rfl⟩, ?_⟩
    rwa [e.symm.dist_eq, Subtype.dist_eq, Real.dist_eq, zero_sub, abs_neg, abs_of_pos (by linarith)]
  · refine ⟨e.symm 0, e.symm ((ℓ / 2 : ℝ) : AddCircle ℓ), ?_⟩
    have hℓ0 : 0 < ℓ := by linarith
    rw [e.symm.dist_eq, dist_eq_norm, zero_sub, norm_neg,
      (AddCircle.norm_coe_eq_abs_iff ℓ hℓ0.ne').2 
        (by rw [abs_of_pos hℓ0, abs_of_pos (by linarith)]),
      abs_of_pos (by linarith)]
    linarith

/-- The exceptional spaces are not Alexandrov spaces of curvature at least `κ`. -/
theorem IsExceptional.not_isAlexandrov (h : IsExceptional κ X) : ¬ IsAlexandrov κ X := by
  intro h'
  obtain ⟨x, y, hxy⟩ := h.exists_lt_dist
  exact (h'.dist_le h.1 x y).not_gt hxy

private theorem properSpace_of_isometryEquiv {Y : Type*} [MetricSpace Y] [ProperSpace Y]
    (e : X ≃ᵢ Y) : ProperSpace X :=
  e.symm.isometry.antilipschitzWith.properSpace e.symm.continuous e.symm.surjective

/-- The exceptional spaces are proper. -/
theorem IsExceptional.properSpace (h : IsExceptional κ X) : ProperSpace X := by
  obtain ⟨hκ, h⟩ := h
  have h0 := pi_div_sqrt_pos hκ
  rcases h with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩ | ⟨L, -, ⟨e⟩⟩ | ⟨ℓ, hℓ, ⟨e⟩⟩
  · exact properSpace_of_isometryEquiv e
  · have : ProperSpace (Ici (0 : ℝ)) := ProperSpace.of_isClosed isClosed_Ici
    exact properSpace_of_isometryEquiv e
  · exact properSpace_of_isometryEquiv e
  · have : Fact (0 < ℓ) := ⟨by linarith⟩
    exact properSpace_of_isometryEquiv e

/-! ### The curvature -/

private theorem compAngle_abs_sub {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : IsModelTriangle κ a b |a - b|) : compAngle κ a b |a - b| = 0 := by
  have h1 := compHav_mul (c := |a - b|) (h.sn_pos₁ ha).ne' (h.sn_pos₂ hb).ne'
  have h2 : hav κ |a - b| = hav κ (a - b) := by
    rcases abs_choice (a - b) with h | h <;> rw [h]
    exact hav_neg _ _
  have h3 : compHav κ a b |a - b| = 0 := by
    rw [h2, sub_self] at h1
    exact (mul_eq_zero.1 h1).resolve_right (mul_pos (h.sn_pos₁ ha) (h.sn_pos₂ hb)).ne'
  have h4 : cos (compAngle κ a b |a - b|) = 1 := by rw [h.cos_compAngle, h3]; ring
  exact (cos_eq_one_iff_of_lt_of_lt (by linarith [compAngle_nonneg κ a b |a - b|, pi_pos])
    (by linarith [compAngle_le_pi κ a b |a - b|, pi_pos])).1 h4

/-- The line is a CBB(κ) space for every real `κ`, because all triangles are degenerate. -/
instance isCBBSpace_real (κ : ℝ) : IsCBBSpace κ ℝ := by
  refine isCBBSpace_iff_quadruple.2 fun p a b c hpa hpb hpc h1 h2 h3 => ?_
  have aux {u v : ℝ} (hu : 0 < dist p u) (hv : 0 < dist p v)
      (h : √κ * (dist p u + dist u v + dist v p) < 2 * π)
      (hs : 0 < (u - p) * (v - p)) : compAngle κ (dist p u) (dist p v) (dist u v) = 0 := by
    have e : dist u v = |dist p u - dist p v| := by
      rw [dist_comm p u, dist_comm p v, Real.dist_eq, Real.dist_eq, Real.dist_eq]
      rcases mul_pos_iff.1 hs with ⟨hu', hv'⟩ | ⟨hu', hv'⟩
      · rw [abs_of_pos hu', abs_of_pos hv', sub_sub_sub_cancel_right]
      · rw [abs_of_neg hu', abs_of_neg hv', ← abs_neg]; ring_nf
    have h' := (isModelTriangle_dist h).swap
    rw [dist_comm v u, dist_comm v p] at h'
    rw [e] at h' ⊢
    exact compAngle_abs_sub hu hv h'
  have hpa' : a - p ≠ 0 := sub_ne_zero.2 (dist_pos.1 hpa).symm
  have hpb' : b - p ≠ 0 := sub_ne_zero.2 (dist_pos.1 hpb).symm
  have hpc' : c - p ≠ 0 := sub_ne_zero.2 (dist_pos.1 hpc).symm
  have p1 := compAngle_le_pi κ (dist p a) (dist p b) (dist a b)
  have p2 := compAngle_le_pi κ (dist p b) (dist p c) (dist b c)
  have p3 := compAngle_le_pi κ (dist p c) (dist p a) (dist c a)
  -- two of the three points lie on the same side of `p`
  have : 0 < (a - p) * (b - p) ∨ 0 < (b - p) * (c - p) ∨ 0 < (c - p) * (a - p) := by
    rcases hpa'.lt_or_gt with ha | ha <;> rcases hpb'.lt_or_gt with hb | hb <;>
      rcases hpc'.lt_or_gt with hc | hc <;>
      first
      | exact Or.inl (mul_pos_of_neg_of_neg ha hb)
      | exact Or.inl (mul_pos ha hb)
      | exact Or.inr (Or.inl (mul_pos_of_neg_of_neg hb hc))
      | exact Or.inr (Or.inl (mul_pos hb hc))
      | exact Or.inr (Or.inr (mul_pos_of_neg_of_neg hc ha))
      | exact Or.inr (Or.inr (mul_pos hc ha))
  rcases this with h | h | h
  · rw [aux hpa hpb h1 h]; linarith
  · rw [aux hpb hpc h2 h]; linarith
  · rw [aux hpc hpa h3 h]; linarith

/-- An interval of the line is a CBB(κ) space for every real `κ`. -/
theorem isCBBSpace_of_ordConnected {s : Set ℝ} (hs : s.OrdConnected) (κ : ℝ) :
    IsCBBSpace κ s := by
  refine IsCBBSpace.of_isometry (Y := ℝ) (f := Subtype.val) isometry_subtype_coe fun x y _ => ?_
  obtain ⟨γ, hγ⟩ := IsGeodesicSpace.exists_isGeodesicSegment (x : ℝ) (y : ℝ)
  have hγs (t) (ht : t ∈ Icc (0 : ℝ) 1) : γ t ∈ s := by
    have h1 := hγ.dist_add_dist ht
    refine hs.uIcc_subset x.2 y.2 ?_
    rw [Real.dist_eq, Real.dist_eq, Real.dist_eq] at h1
    rw [mem_uIcc]
    rcases abs_cases ((x : ℝ) - γ t) with ⟨e1, _⟩ | ⟨e1, _⟩ <;>
      rcases abs_cases (γ t - y) with ⟨e2, _⟩ | ⟨e2, _⟩ <;>
      rcases abs_cases ((x : ℝ) - y) with ⟨e3, _⟩ | ⟨e3, _⟩ <;>
      rw [e1, e2, e3] at h1 <;>
      first
      | exact Or.inl ⟨by linarith, by linarith⟩
      | exact Or.inr ⟨by linarith, by linarith⟩
  classical
  refine ⟨fun t => if ht : t ∈ Icc (0 : ℝ) 1 then ⟨γ t, hγs t ht⟩ else x, ?_, ?_, ?_⟩
  · simp [hγ.source]
  · simp [hγ.target]
  · intro s hs t ht
    simp only [hs, ht, dite_true, Subtype.dist_eq]
    exact hγ.dist_eq s hs t ht

/-- A circle has curvature at least `κ` for every real `κ`. -/
theorem curvatureGE_addCircle {ℓ : ℝ} (hℓ : 0 < ℓ) (κ : ℝ) : CurvatureGE κ (AddCircle ℓ) := by
  have : Fact (0 < ℓ) := ⟨hℓ⟩
  exact ((MetricCoverings.isLocalIsometry_addCircle_mk ℓ).curvatureGE_iff
    QuotientAddGroup.mk_surjective κ).1 inferInstance

/-- **The exceptional spaces have curvature at least `μ` for every real `μ`**, in the local sense.
So the convention that excludes them is needed in the statement that the diameter is at most
`π / √κ`. -/
theorem IsExceptional.curvatureGE (h : IsExceptional κ X) (μ : ℝ) : CurvatureGE μ X := by
  obtain ⟨hκ, h⟩ := h
  have h0 := pi_div_sqrt_pos hκ
  rcases h with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩ | ⟨L, -, ⟨e⟩⟩ | ⟨ℓ, hℓ, ⟨e⟩⟩
  · have := IsCBBSpace.of_isometryEquiv (κ := μ) e.symm
    infer_instance
  · have := isCBBSpace_of_ordConnected (s := Ici (0 : ℝ)) ordConnected_Ici μ
    have := IsCBBSpace.of_isometryEquiv (κ := μ) e.symm
    infer_instance
  · have := isCBBSpace_of_ordConnected (s := Icc 0 L) ordConnected_Icc μ
    have := IsCBBSpace.of_isometryEquiv (κ := μ) e.symm
    infer_instance
  · have := curvatureGE_addCircle (by linarith : 0 < ℓ) μ
    exact e.isLocalIsometry.curvatureGE μ

end TopComb.Globalization

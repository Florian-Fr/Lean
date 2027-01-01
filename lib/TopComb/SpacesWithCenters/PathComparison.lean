module

public import TopComb.SpacesWithCenters.EpsPathMetric
public import TopComb.SpacesWithCenters.Shortcut
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Affine.Convex
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Comparison of the `ε`-path metric of a sample with the length metric

Let `X` and `S` be subsets of a metric space, with Hausdorff distance less than `ξ ε / 2`. Statement
numbers refer to R. Komendarczyk, *Homotopy stability and Vietoris–Rips reconstruction for spaces
with centers*, arXiv:2612.46767, where the space is `ℝ^N`.

* `epsPathEDist_le_lengthEDist` (Proposition 3.5): if `x₁`, `x₂` in `X` and `s₁`, `s₂` in `S`
  satisfy `d(x_i, s_i) < ξ ε / 2`, then
  `d(s₁, s₂) ≤ d_S^ε(s₁, s₂) ≤ d_X^L(x₁, x₂) / (1 - ξ) + ξ ε ≤ (d_X^L(x₁, x₂) + ξ ε) / (1 - ξ)`.
* `lengthEDist_le_epsPathEDist` (Proposition 3.8): in a real normed space, if every point of `S` is
  at distance less than `α` from `X`, `d(x_i, s_i) < α` and `d_S^ε(s₁, s₂) + 2α ≤ R`, then
  `d_X^L(x₁, x₂) ≤ d_S^ε(s₁, s₂) + 2α + ν_R^{ε/2+α}(X)`.
-/

@[expose] public section

noncomputable section

open Set Metric TauCeti
open scoped Topology ENNReal NNReal

namespace TopComb.SpacesWithCenters

section Upper

variable {E : Type*} [MetricSpace E] {X S : Set E} {ξ ε : ℝ}

/-- The estimate of Proposition 3.5 for one path in `X` of length at most `ℓ`: it is divided into
pieces of length at most `(1 - ξ) ε`, and every division point is replaced by a point of `S`. -/
theorem epsPathEDist_le_of_isCurveJoining (hξ : 0 < ξ) (hξ' : ξ < 1) (hε : 0 < ε)
    (hS : ∀ x ∈ X, ∃ s ∈ S, dist x s < ξ * ε / 2) {x₁ x₂ : E} {s₁ s₂ : S}
    (h₁ : dist x₁ s₁ < ξ * ε / 2) (h₂ : dist x₂ s₂ < ξ * ε / 2) {γ : ℝ → E}
    (hγ : IsCurveJoining γ x₁ x₂) (hγX : MapsTo γ (Icc 0 1) X) {l : ℝ≥0}
    (hl : eVariationOn γ (Icc 0 1) ≤ l) :
    epsPathEDist ε s₁ s₂ ≤ ENNReal.ofReal (l / (1 - ξ) + ξ * ε) := by
  classical
  obtain ⟨δ, hδ, hδL, hδm, -⟩ := exists_lipschitzOnWith_of_isCurveJoining hγ hl
  have hξ1 : 0 < 1 - ξ := sub_pos.2 hξ'
  have hm : 0 < (1 - ξ) * ε := mul_pos hξ1 hε
  -- the number of pieces
  set k : ℕ := ⌊(l : ℝ) / ((1 - ξ) * ε)⌋₊ + 1 with hk
  have hk0 : (0 : ℝ) < k := by positivity
  have hk1 : (k : ℝ) ≤ l / ((1 - ξ) * ε) + 1 := by
    rw [hk]
    push_cast
    exact add_le_add_left (Nat.floor_le (by positivity)) 1
  have hk2 : (l : ℝ) / k ≤ (1 - ξ) * ε := by
    rw [div_le_iff₀ hk0, ← div_le_iff₀' hm, hk]
    push_cast
    exact (Nat.lt_floor_add_one _).le
  have ht : ∀ i ≤ k, (i / k : ℝ) ∈ Icc (0 : ℝ) 1 := fun i hi =>
    ⟨by positivity, (div_le_one hk0).2 (by exact_mod_cast hi)⟩
  -- the points of `S`
  have hq : ∀ i : ℕ, ∃ s : S, (i = 0 → s = s₁) ∧ (i = k → s = s₂) ∧
      (i ≤ k → dist (δ (i / k)) s < ξ * ε / 2) := fun i => by
    rcases eq_or_ne i 0 with rfl | h0
    · refine ⟨s₁, fun _ => rfl, fun h => absurd h (by omega), fun _ => ?_⟩
      rwa [Nat.cast_zero, zero_div, hδ.source]
    rcases eq_or_ne i k with rfl | hik
    · refine ⟨s₂, fun h => absurd h h0, fun _ => rfl, fun _ => ?_⟩
      rwa [div_self hk0.ne', hδ.target]
    by_cases hi : i ≤ k
    · obtain ⟨r, hr, hrδ⟩ := hδm (ht i hi)
      obtain ⟨s, hs, hd⟩ := hS (δ (i / k)) (hrδ ▸ hγX hr)
      exact ⟨⟨s, hs⟩, fun h => absurd h h0, fun h => absurd h hik, fun _ => hd⟩
    · exact ⟨s₁, fun h => absurd h h0, fun h => absurd h hik, fun h => absurd h hi⟩
  choose q hq0 hqk hq using hq
  have hstep : ∀ i < k, dist (q i) (q (i + 1)) < l / k + ξ * ε := fun i hi => by
    have h1 := hq i hi.le
    have h2 := hq (i + 1) hi
    have h3 : dist (δ (i / k)) (δ ((i + 1 : ℕ) / k)) ≤ l / k := by
      refine (hδL.dist_le_mul _ (ht i hi.le) _ (ht (i + 1) hi)).trans_eq ?_
      rw [Real.dist_eq, abs_sub_comm, ← sub_div]
      push_cast
      rw [add_sub_cancel_left, abs_of_pos (by positivity), mul_one_div]
    have h4 := dist_triangle4 (q i : E) (δ (i / k)) (δ ((i + 1 : ℕ) / k)) (q (i + 1) : E)
    rw [dist_comm (q i : E) (δ (i / k))] at h4
    rw [Subtype.dist_eq]
    linarith
  have hpath : IsEpsPath ε k q s₁ s₂ :=
    ⟨by omega, hq0 0 rfl, hqk k rfl, fun i hi => (hstep i hi).trans_le (by linarith)⟩
  refine hpath.epsPathEDist_le.trans ?_
  calc epsPathLength k q ≤ ∑ _i ∈ Finset.range k, ENNReal.ofReal (l / k + ξ * ε) := by
        refine Finset.sum_le_sum fun i hi => ?_
        rw [edist_dist]
        exact ENNReal.ofReal_le_ofReal (hstep i (Finset.mem_range.1 hi)).le
    _ = ENNReal.ofReal (k * (l / k + ξ * ε)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ENNReal.ofReal_mul hk0.le,
          ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal (l / (1 - ξ) + ξ * ε) := by
        refine ENNReal.ofReal_le_ofReal ?_
        calc (k : ℝ) * (l / k + ξ * ε) = l + k * (ξ * ε) := by field_simp
          _ ≤ l + (l / ((1 - ξ) * ε) + 1) * (ξ * ε) := by gcongr
          _ = l / (1 - ξ) + ξ * ε := by
              field_simp
              ring

/-- **Proposition 3.5 of arXiv:2612.46767.** Let `0 < ξ < 1`, `ε > 0` and let `S` and `X` have
Hausdorff distance less than `ξ ε / 2`. If `x₁`, `x₂` in `X` and `s₁`, `s₂` in `S` satisfy
`d(x_i, s_i) < ξ ε / 2`, then
`d(s₁, s₂) ≤ d_S^ε(s₁, s₂) ≤ d_X^L(x₁, x₂) / (1 - ξ) + ξ ε ≤ (d_X^L(x₁, x₂) + ξ ε) / (1 - ξ)`.
The set `X` is arbitrary; for a geodesic subspace the right hand sides are finite. -/
theorem epsPathEDist_le_lengthEDist (hξ : 0 < ξ) (hξ' : ξ < 1) (hε : 0 < ε)
    (hSX : hausdorffEDist S X < ENNReal.ofReal (ξ * ε / 2)) {x₁ x₂ : E} {s₁ s₂ : S}
    (h₁ : dist x₁ s₁ < ξ * ε / 2) (h₂ : dist x₂ s₂ < ξ * ε / 2) :
    edist s₁ s₂ ≤ epsPathEDist ε s₁ s₂ ∧
      epsPathEDist ε s₁ s₂ ≤
        lengthEDist X x₁ x₂ / ENNReal.ofReal (1 - ξ) + ENNReal.ofReal (ξ * ε) ∧
      lengthEDist X x₁ x₂ / ENNReal.ofReal (1 - ξ) + ENNReal.ofReal (ξ * ε) ≤
        (lengthEDist X x₁ x₂ + ENNReal.ofReal (ξ * ε)) / ENNReal.ofReal (1 - ξ) := by
  have hξ1 : 0 < 1 - ξ := sub_pos.2 hξ'
  have hS : ∀ x ∈ X, ∃ s ∈ S, dist x s < ξ * ε / 2 := fun x hx => by
    rw [hausdorffEDist_comm] at hSX
    obtain ⟨s, hs, h⟩ := exists_edist_lt_of_hausdorffEDist_lt hx hSX
    exact ⟨s, hs, by rwa [edist_dist, ENNReal.ofReal_lt_ofReal_iff (by positivity)] at h⟩
  refine ⟨edist_le_epsPathEDist s₁ s₂, ?_, ?_⟩
  · refine ENNReal.le_of_forall_pos_le_add fun c hc hfin => ?_
    have hd : lengthEDist X x₁ x₂ ≠ ∞ := fun h => by
      rw [h, ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top, top_add] at hfin
      exact hfin.ne rfl
    have hc' : 0 < ENNReal.ofReal (c * (1 - ξ)) := ENNReal.ofReal_pos.2 (by positivity)
    obtain ⟨γ, hγ, hγX, hl⟩ := lengthEDist_lt_iff.1 (ENNReal.lt_add_right hd hc'.ne')
    have := epsPathEDist_le_of_isCurveJoining hξ hξ' hε hS h₁ h₂ hγ hγX
      (l := (lengthEDist X x₁ x₂ + ENNReal.ofReal (c * (1 - ξ))).toNNReal) (by
        rw [ENNReal.coe_toNNReal (ENNReal.add_ne_top.2 ⟨hd, ENNReal.ofReal_ne_top⟩)]
        exact hl.le)
    refine this.trans_eq ?_
    lift lengthEDist X x₁ x₂ to ℝ≥0 using hd with d
    rw [ENNReal.coe_toNNReal_eq_toReal, ENNReal.toReal_add ENNReal.coe_ne_top
      ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (by positivity), ENNReal.coe_toReal,
      ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_div_of_pos hξ1,
      ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    field_simp
    ring
  · rw [ENNReal.add_div]
    gcongr
    rw [← ENNReal.ofReal_div_of_pos hξ1]
    exact ENNReal.ofReal_le_ofReal (le_div_self (by positivity) hξ1 (by linarith))

end Upper

section Lower

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {A X S : Set E} {ε α R : ℝ}

/-- A segment in `A` bounds the length distance of its end points. -/
theorem lengthEDist_le_edist_of_segment_subset {x y : E} (h : segment ℝ x y ⊆ A) :
    lengthEDist A x y ≤ edist x y := by
  have hL : LipschitzWith (nndist x y) (AffineMap.lineMap x y : ℝ → E) :=
    LipschitzWith.of_dist_le_mul fun a b => by
      rw [dist_lineMap_lineMap, coe_nndist, mul_comm]
  refine (lengthEDist_le (γ := AffineMap.lineMap x y) ⟨hL.continuous.continuousOn, by simp,
    by simp⟩ fun t ht => h ?_).trans ?_
  · rw [segment_eq_image_lineMap]
    exact mem_image_of_mem _ ht
  · refine (hL.lipschitzOnWith.comp_eVariationOn_le (g := id) (mapsTo_id (Icc 0 1))).trans ?_
    rw [eVariationOn_id_Icc, sub_zero, ENNReal.ofReal_one, mul_one, edist_nndist]

/-- A point of a segment of length less than `ε` has distance less than `ε / 2` from an end. -/
theorem dist_lt_or_dist_lt_of_mem_segment {p q z : E} (hpq : dist p q < ε)
    (hz : z ∈ segment ℝ p q) : dist z p < ε / 2 ∨ dist z q < ε / 2 := by
  have h := dist_add_dist_of_mem_segment hz
  rw [dist_comm p z] at h
  by_contra! H
  linarith [H.1, H.2]

/-- **Proposition 3.8 of arXiv:2612.46767.** Let every point of `S` have distance less than `α` from
`X`, let `x₁`, `x₂` in `X` and `s₁`, `s₂` in `S` satisfy `‖x_i - s_i‖ < α`, and let
`d_S^ε(s₁, s₂) + 2α ≤ R`. Then `d_X^L(x₁, x₂) ≤ d_S^ε(s₁, s₂) + 2α + ν_R^{ε/2+α}(X)`. -/
theorem lengthEDist_le_epsPathEDist (hε : 0 < ε) (hS : ∀ s ∈ S, ∃ x ∈ X, dist s x < α)
    {x₁ x₂ : E} (hx₁ : x₁ ∈ X) (hx₂ : x₂ ∈ X) {s₁ s₂ : S} (h₁ : dist x₁ s₁ < α)
    (h₂ : dist x₂ s₂ < α) (hR : epsPathEDist ε s₁ s₂ + ENNReal.ofReal (2 * α) ≤ ENNReal.ofReal R) :
    lengthEDist X x₁ x₂ ≤ epsPathEDist ε s₁ s₂ + ENNReal.ofReal (2 * α) +
      largestShortcut (ε / 2 + α) R X := by
  have hα : 0 < α := dist_nonneg.trans_lt h₁
  set A := thickening (ε / 2 + α) X
  -- the segments between consecutive points and the two segments at the ends lie in `A`
  have hseg : ∀ p ∈ S, ∀ q ∈ S, dist p q < ε → segment ℝ p q ⊆ A := by
    intro p hp q hq hpq z hz
    rcases dist_lt_or_dist_lt_of_mem_segment hpq hz with h | h
    · obtain ⟨x, hx, hxp⟩ := hS p hp
      exact mem_thickening_iff.2 ⟨x, hx, (dist_triangle z p x).trans_lt (add_lt_add h hxp)⟩
    · obtain ⟨x, hx, hxq⟩ := hS q hq
      exact mem_thickening_iff.2 ⟨x, hx, (dist_triangle z q x).trans_lt (add_lt_add h hxq)⟩
  have hend : ∀ x ∈ X, ∀ s : E, dist x s < α → segment ℝ x s ⊆ A := by
    intro x hx s hs z hz
    have h := dist_add_dist_of_mem_segment hz
    refine mem_thickening_iff.2 ⟨x, hx, ?_⟩
    rw [dist_comm]
    linarith [dist_nonneg (x := z) (y := s)]
  have hSA : S ⊆ A := fun s hs => hseg s hs s hs (by simpa using hε) (left_mem_segment ℝ s s)
  have hchain : lengthEDist A (s₁ : E) s₂ ≤ epsPathEDist ε s₁ s₂ := by
    refine le_iInf fun k => le_iInf₂ fun s hs => ?_
    have := lengthEDist_le_sum (A := A) (s := fun i => (s i : E)) (hSA (s 0).2) k
    simp only [hs.zero, hs.last] at this
    refine this.trans (Finset.sum_le_sum fun i hi => ?_)
    exact lengthEDist_le_edist_of_segment_subset
      (hseg _ (s i).2 _ (s (i + 1)).2 (hs.dist_lt i (Finset.mem_range.1 hi)))
  have hle : lengthEDist A x₁ x₂ ≤ epsPathEDist ε s₁ s₂ + ENNReal.ofReal (2 * α) := by
    have e₁ : lengthEDist A x₁ s₁ ≤ ENNReal.ofReal α := by
      refine (lengthEDist_le_edist_of_segment_subset (hend x₁ hx₁ s₁ h₁)).trans ?_
      rw [edist_dist]
      exact ENNReal.ofReal_le_ofReal h₁.le
    have e₂ : lengthEDist A (s₂ : E) x₂ ≤ ENNReal.ofReal α := by
      refine (lengthEDist_le_edist_of_segment_subset ?_).trans ?_
      · rw [segment_symm]
        exact hend x₂ hx₂ s₂ h₂
      · rw [edist_comm, edist_dist]
        exact ENNReal.ofReal_le_ofReal h₂.le
    calc lengthEDist A x₁ x₂ ≤ lengthEDist A x₁ s₁ + lengthEDist A (s₁ : E) x₂ :=
          lengthEDist_triangle _ _ _
      _ ≤ lengthEDist A x₁ s₁ + (lengthEDist A (s₁ : E) s₂ + lengthEDist A (s₂ : E) x₂) := by
          gcongr
          exact lengthEDist_triangle _ _ _
      _ ≤ ENNReal.ofReal α + (epsPathEDist ε s₁ s₂ + ENNReal.ofReal α) := by gcongr
      _ = epsPathEDist ε s₁ s₂ + ENNReal.ofReal (2 * α) := by
          rw [two_mul, ENNReal.ofReal_add hα.le hα.le]
          ring
  exact (lengthEDist_le_add_largestShortcut hx₁ hx₂ (hle.trans hR)).trans (by gcongr)

end Lower

end TopComb.SpacesWithCenters

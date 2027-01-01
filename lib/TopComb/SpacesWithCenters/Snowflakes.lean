module

public import TopComb.SpacesWithCenters.Hausmann
public import Mathlib.Topology.MetricSpace.Snowflaking

/-!
# Snowflakes of spaces with centers

For `0 < α < 1` (more generally `0 < α ≤ 1`) the space `(X, d^α)` is Mathlib's
`Metric.Snowflaking X α`. Statement numbers refer to R. Komendarczyk, *Homotopy stability and
Vietoris–Rips reconstruction for spaces with centers*, arXiv:2612.46767.

* `HasCenters.snowflaking` (Example 2.6): if `X` has `λ`-centers below `D₀`, then `(X, d^α)` has
  `λ^α`-centers below `D₀^α`.
* `mem_ripsComplex_snowflaking` (Example 8.5): `ℛ_t(X, d^α) = ℛ_{t^{1/α}}(X, d)` as simplicial
  complexes, and `HasRipsModelBelow.snowflaking`: if `ℛ_{t₀}(X) ≃ X` for some `0 < t₀ < D₀`, then
  `(X, d^α)` has this property with `t₀^α` and `D₀^α`.
* `HasCenters.nonempty_homotopyEquiv_of_areClose_snowflaking` (Example 8.5): the reconstruction
  result for a space that is `(η, R)`-close to `(X, d^α)`.
-/

@[expose] public section

noncomputable section

open Metric AbstractSimplicialComplex Metric.Snowflaking
open PreAbstractSimplicialComplex (SimplicialMap)

namespace TopComb.SpacesWithCenters

universe u v

attribute [local instance] Classical.decEq

variable {X : Type u} [MetricSpace X] {lam D₀ α : ℝ} {hα₀ : 0 < α} {hα₁ : α ≤ 1}

theorem dist_snowflaking (x y : Snowflaking X α hα₀ hα₁) :
    dist x y = dist (ofSnowflaking x) (ofSnowflaking y) ^ α := by
  conv_lhs => rw [← toSnowflaking_ofSnowflaking x, ← toSnowflaking_ofSnowflaking y,
    dist_toSnowflaking_toSnowflaking]

/-- The `d^α`-diameter of a finite set is `(diam A)^α`. -/
theorem diam_snowflaking (A : Finset (Snowflaking X α hα₀ hα₁)) :
    diam (A : Set (Snowflaking X α hα₀ hα₁)) =
      diam ((A.image ofSnowflaking : Finset X) : Set X) ^ α := by
  apply le_antisymm
  · refine diam_le_of_forall_dist_le (Real.rpow_nonneg diam_nonneg _) fun x hx y hy => ?_
    rw [dist_snowflaking]
    exact Real.rpow_le_rpow dist_nonneg (dist_le_diam_of_mem (Finset.finite_toSet _).isBounded
      (Finset.mem_image_of_mem _ hx) (Finset.mem_image_of_mem _ hy)) hα₀.le
  · rw [← Real.le_rpow_inv_iff_of_pos diam_nonneg diam_nonneg hα₀]
    refine diam_le_of_forall_dist_le (Real.rpow_nonneg diam_nonneg _) fun x hx y hy => ?_
    obtain ⟨x, hx', rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
    obtain ⟨y, hy', rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
    rw [Real.le_rpow_inv_iff_of_pos dist_nonneg diam_nonneg hα₀, ← dist_snowflaking]
    exact dist_le_diam_of_mem A.finite_toSet.isBounded hx' hy'

/-- **Example 2.6 of arXiv:2612.46767.** If `X` has `λ`-centers below `D₀` and `0 < α ≤ 1`, then
`(X, d^α)` has `λ^α`-centers below `D₀^α`. -/
theorem HasCenters.snowflaking (h : HasCenters X lam D₀) :
    HasCenters (Snowflaking X α hα₀ hα₁) (lam ^ α) (D₀ ^ α) := by
  obtain ⟨c⟩ := h
  have hlt : ∀ {A : Finset (Snowflaking X α hα₀ hα₁)},
      diam (A : Set (Snowflaking X α hα₀ hα₁)) < D₀ ^ α →
        diam ((A.image ofSnowflaking : Finset X) : Set X) < D₀ := fun {A} hd => by
    rw [diam_snowflaking A] at hd
    exact (Real.rpow_lt_rpow_iff diam_nonneg c.pos.le hα₀).1 hd
  refine ⟨{
    center := fun A hA => toSnowflaking (c.center (A.image ofSnowflaking) (hA.image _))
    half_le := ?_
    lt_one := Real.rpow_lt_one c.lam_nonneg c.lt_one hα₀
    pos := Real.rpow_pos_of_pos c.pos _
    dist_center_le := fun A hA hd a ha => ?_
    dist_center_center_le := fun A hA hd B hB hBA => ?_ }⟩
  · calc (1 : ℝ) / 2 ≤ lam := c.half_le
      _ = lam ^ (1 : ℝ) := (Real.rpow_one lam).symm
      _ ≤ lam ^ α := Real.rpow_le_rpow_of_exponent_ge c.lam_pos c.lt_one.le hα₁
  · rw [dist_snowflaking, ofSnowflaking_toSnowflaking, diam_snowflaking A,
      ← Real.mul_rpow c.lam_nonneg diam_nonneg]
    exact Real.rpow_le_rpow dist_nonneg (c.dist_center_le _ _ (hlt hd) _
      (Finset.mem_image_of_mem _ ha)) hα₀.le
  · rw [dist_snowflaking, ofSnowflaking_toSnowflaking, ofSnowflaking_toSnowflaking,
      diam_snowflaking A, ← Real.mul_rpow c.lam_nonneg diam_nonneg]
    exact Real.rpow_le_rpow dist_nonneg (c.dist_center_center_le _ _ (hlt hd) _ _
      (Finset.image_subset_image hBA)) hα₀.le

/-- **Example 8.5 of arXiv:2612.46767.** `ℛ_t(X, d^α) = ℛ_{t^{1/α}}(X, d)`: a finite set is a
simplex of the first complex exactly when it is one of the second. -/
theorem mem_ripsComplex_snowflaking {t : ℝ} (ht : 0 < t)
    {σ : Finset (Snowflaking X α hα₀ hα₁)} : σ ∈ ripsComplex (Snowflaking X α hα₀ hα₁) ht ↔
      σ.image ofSnowflaking ∈ ripsComplex X (Real.rpow_pos_of_pos ht (1 / α)) := by
  rw [mem_ripsComplex, mem_ripsComplex, Finset.image_nonempty]
  simp only [Finset.forall_mem_image, dist_snowflaking]
  refine and_congr_right fun _ => forall₂_congr fun x _ => forall₂_congr fun y _ => ?_
  rw [one_div, Real.le_rpow_inv_iff_of_pos dist_nonneg ht.le hα₀]

/-- The realizations of `ℛ_t(X, d^α)` and `ℛ_{t^{1/α}}(X, d)` are homeomorphic. -/
def ripsSnowflakingHomeomorph {t : ℝ} (ht : 0 < t) :
    Realization (ripsComplex (Snowflaking X α hα₀ hα₁) ht) ≃ₜ
      Realization (ripsComplex X (Real.rpow_pos_of_pos ht (1 / α))) :=
  SimplicialMap.realizationHomeomorph
    { toFun := ofSnowflaking
      map_face' := fun _ hσ => (mem_ripsComplex_snowflaking ht).1 hσ }
    { toFun := toSnowflaking
      map_face' := fun σ hσ => (mem_ripsComplex_snowflaking ht).2 (by
        rw [Finset.image_image, ofSnowflaking_comp_toSnowflaking, Finset.image_id]
        exact hσ) }
    (DFunLike.coe_injective (by
      rw [SimplicialMap.coe_comp, SimplicialMap.coe_id]
      exact toSnowflaking_comp_ofSnowflaking))
    (DFunLike.coe_injective (by
      rw [SimplicialMap.coe_comp, SimplicialMap.coe_id]
      exact ofSnowflaking_comp_toSnowflaking))

/-- Example 8.5 of arXiv:2612.46767: if `ℛ_{t₀}(X) ≃ X` for some `0 < t₀ < D₀`, then
`ℛ_{t₀^α}(X, d^α) ≃ (X, d^α)`, and `0 < t₀^α < D₀^α`. -/
theorem HasRipsModelBelow.snowflaking (h : HasRipsModelBelow X D₀) :
    HasRipsModelBelow (Snowflaking X α hα₀ hα₁) (D₀ ^ α) := by
  obtain ⟨t₀, ht₀, htD, ⟨e⟩⟩ := h
  refine ⟨t₀ ^ α, Real.rpow_pos_of_pos ht₀ _, Real.rpow_lt_rpow ht₀.le htD hα₀, ?_⟩
  have ht : (t₀ ^ α) ^ (1 / α) = t₀ := by
    rw [one_div, Real.rpow_rpow_inv ht₀.le hα₀.ne']
  have e₁ : ∀ (s : ℝ) (hs : 0 < s), s = t₀ →
      Nonempty (ContinuousMap.HomotopyEquiv (Realization (ripsComplex X hs)) X) := by
    rintro s hs rfl
    exact ⟨e⟩
  obtain ⟨e₁⟩ := e₁ _ (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos ht₀ α) (1 / α)) ht
  exact ⟨((ripsSnowflakingHomeomorph _).toHomotopyEquiv.trans e₁).trans
    (Snowflaking.homeomorph (hα₀ := hα₀) (hα₁ := hα₁)).symm.toHomotopyEquiv⟩

/-- Example 8.5 of arXiv:2612.46767: let `X` satisfy the hypotheses of Theorem 6.1 and let `S` be
`(η, R)`-close to `(X, d^α)`. If `β ≤ R`, `β + 2η < D₀^α` and
`2 (1 + λ^α) η ≤ (1 - λ^α) β`, then `ℛ_β(S) ≃ X`. -/
theorem HasCenters.nonempty_homotopyEquiv_of_areClose_snowflaking (h : HasCenters X lam D₀)
    (hX : HasRipsModelBelow X D₀) {S : Type v} [MetricSpace S] {η R β : ℝ} (hη : 0 ≤ η)
    (hS : AreClose η R (Snowflaking X α hα₀ hα₁) S) (hβ : 0 < β) (hβR : β ≤ R)
    (hD : β + 2 * η < D₀ ^ α) (hηβ : 2 * (1 + lam ^ α) * η ≤ (1 - lam ^ α) * β) :
    Nonempty (ContinuousMap.HomotopyEquiv (Realization (ripsComplex S hβ)) X) := by
  obtain ⟨e⟩ := (h.snowflaking (hα₀ := hα₀) (hα₁ := hα₁)).nonempty_homotopyEquiv_of_areClose
    hX.snowflaking hη hS hβ hβR hD hηβ
  exact ⟨e.trans (Snowflaking.homeomorph (hα₀ := hα₀) (hα₁ := hα₁)).toHomotopyEquiv⟩

end TopComb.SpacesWithCenters

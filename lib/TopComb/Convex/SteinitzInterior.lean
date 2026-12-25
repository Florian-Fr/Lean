module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Steinitz' theorem on interior points of convex hulls

A point in the interior of the convex hull of a set `S` in a `d`-dimensional real normed space,
`d ≥ 1`, is in the interior of the convex hull of at most `2 d` points of `S`.

## Main results

* `exists_linearIndepOn_conic_combination`: a combination of vectors with nonnegative coefficients
  can be written with linearly independent vectors.
* `zero_mem_interior_convexHull_of_forall_exists_pos`: the origin is in the interior of the convex
  hull of a finite set `T` if every nonzero linear functional is positive somewhere on `T`.
* `exists_card_le_mem_interior_convexHull`: **Steinitz' theorem**.

For the proof let the point be the origin. Choose a basis `b` of the space in `S` and write a
negative multiple of the sum of the basis vectors as a nonnegative combination of linearly
independent vectors of `S`. These vectors together with `b` have the origin in the interior of their
convex hull.

## References

* E. Steinitz, *Bedingt konvergente Reihen und konvexe Systeme*, J. Reine Angew. Math. 143 (1913),
  128–175, 144 (1914), 1–40, 146 (1916), 1–52.
-/

@[expose] public section

open Finset Module Set

namespace TopComb

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- **Carathéodory's theorem for cones**: a combination of finitely many vectors with nonnegative
coefficients is a combination of linearly independent ones among them, with positive coefficients.
-/
theorem exists_linearIndepOn_conic_combination (F : Finset E) (c : E → ℝ) (hc : ∀ v ∈ F, 0 ≤ c v) :
    ∃ G ⊆ F, LinearIndepOn ℝ id (G : Set E) ∧ ∃ c' : E → ℝ, (∀ v ∈ G, 0 < c' v) ∧
      ∑ v ∈ G, c' v • v = ∑ v ∈ F, c v • v := by
  classical
  induction hN : F.card using Nat.strong_induction_on generalizing F c with
  | _ N ih =>
    -- remove a vector with coefficient zero
    have hrem : ∀ c₁ : E → ℝ, (∀ v ∈ F, 0 ≤ c₁ v) → ∑ v ∈ F, c₁ v • v = ∑ v ∈ F, c v • v →
        ∀ m ∈ F, c₁ m = 0 → ∃ G ⊆ F, LinearIndepOn ℝ id (G : Set E) ∧ ∃ c' : E → ℝ,
          (∀ v ∈ G, 0 < c' v) ∧ ∑ v ∈ G, c' v • v = ∑ v ∈ F, c v • v := by
      intro c₁ h1 h2 m hm h3
      obtain ⟨G, h4, h5, c', h6, h7⟩ := ih _ (hN ▸ Finset.card_erase_lt_of_mem hm) (F.erase m) c₁
        (fun v hv => h1 v (Finset.mem_of_mem_erase hv)) rfl
      refine ⟨G, h4.trans (Finset.erase_subset _ _), h5, c', h6, ?_⟩
      rw [h7, ← h2, ← Finset.add_sum_erase F _ hm, h3, zero_smul, zero_add]
    by_cases hpos : ∀ v ∈ F, 0 < c v
    swap
    · push Not at hpos
      obtain ⟨m, hm, h1⟩ := hpos
      exact hrem c hc rfl m hm (le_antisymm h1 (hc m hm))
    by_cases hli : LinearIndepOn ℝ id (F : Set E)
    · exact ⟨F, Finset.Subset.refl F, hli, c, hpos, rfl⟩
    -- a relation with a positive coefficient
    obtain ⟨g, hg, j, hj, hj0⟩ : ∃ g : E → ℝ, ∑ v ∈ F, g v • v = 0 ∧ ∃ j ∈ F, 0 < g j := by
      rw [LinearIndepOn, Fintype.not_linearIndependent_iff] at hli
      obtain ⟨g, hg, ⟨j, hj⟩, hj0⟩ := hli
      let g' : E → ℝ := fun v => if h : v ∈ F then g ⟨v, h⟩ else 0
      have h1 : ∑ v ∈ F, g' v • v = 0 := by
        rw [← Finset.sum_coe_sort F, ← hg]
        exact Finset.sum_congr rfl fun i _ => by simp [g']
      have h2 : g' j = g ⟨j, hj⟩ := dite_eq_left hj
      rcases lt_or_gt_of_ne hj0 with h3 | h3
      · refine ⟨-g', ?_, j, hj, ?_⟩
        · simp only [Pi.neg_apply, neg_smul, Finset.sum_neg_distrib, h1, neg_zero]
        · rw [Pi.neg_apply, h2]
          exact neg_pos.2 h3
      · exact ⟨g', h1, j, hj, h2 ▸ h3⟩
    obtain ⟨m, hm, hmin⟩ := (F.filter fun v => 0 < g v).exists_min_image (fun v => c v / g v)
      ⟨j, Finset.mem_filter.2 ⟨hj, hj0⟩⟩
    obtain ⟨hmF, hm0⟩ := Finset.mem_filter.1 hm
    have hq : 0 ≤ c m / g m := div_nonneg (hc m hmF) hm0.le
    refine hrem (fun v => c v - c m / g m * g v) (fun v hv => ?_) ?_ m hmF ?_
    · rcases le_or_gt (g v) 0 with h | h
      · have := mul_nonpos_of_nonneg_of_nonpos hq h
        linarith [hc v hv]
      · have h1 := hmin v (Finset.mem_filter.2 ⟨hv, h⟩)
        rw [le_div_iff₀ h] at h1
        linarith
    · simp only [sub_smul, mul_smul, Finset.sum_sub_distrib]
      rw [← Finset.smul_sum, hg, smul_zero, sub_zero]
    · rw [div_mul_cancel₀ _ hm0.ne', sub_self]

end TopComb

namespace TopComb

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The origin is in the interior of the convex hull of a finite nonempty set `T` if every nonzero
linear functional is positive somewhere on `T`. -/
theorem zero_mem_interior_convexHull_of_forall_exists_pos {T : Finset E} (hT : T.Nonempty)
    (h : ∀ f : E →L[ℝ] ℝ, f ≠ 0 → ∃ t ∈ T, 0 < f t) :
    (0 : E) ∈ interior (convexHull ℝ (T : Set E)) := by
  have : ProperSpace (E →L[ℝ] ℝ) := FiniteDimensional.proper ℝ _
  -- the support function of `T` is bounded below on the unit sphere
  obtain ⟨μ, hμ, hμT⟩ : ∃ μ : ℝ, 0 < μ ∧ ∀ f : E →L[ℝ] ℝ, ‖f‖ = 1 → μ ≤ T.sup' hT fun t => f t := by
    rcases (Metric.sphere (0 : E →L[ℝ] ℝ) 1).eq_empty_or_nonempty with h0 | h0
    · refine ⟨1, one_pos, fun f hf => ?_⟩
      have : f ∈ Metric.sphere (0 : E →L[ℝ] ℝ) 1 := by simpa using hf
      rw [h0] at this
      exact this.elim
    · obtain ⟨g, hg, hmin⟩ := (isCompact_sphere (0 : E →L[ℝ] ℝ) 1).exists_isMinOn h0
        (f := fun f => T.sup' hT fun t => f t)
        (Continuous.continuousOn (Continuous.finset_sup'_apply hT fun t _ => by fun_prop))
      have hg0 : g ≠ 0 := fun h1 => by simp [h1] at hg
      obtain ⟨t, ht, h1⟩ := h g hg0
      exact ⟨_, h1.trans_le (Finset.le_sup' (fun t => g t) ht),
        fun f hf => hmin (by simpa using hf)⟩
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
  refine ⟨μ, hμ, fun y hy => ?_⟩
  by_contra hnot
  obtain ⟨f, u, hu, huy⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ (T : Set E))
    (T.finite_toSet.isCompact_convexHull ℝ).isClosed hnot
  have hyμ : ‖y‖ < μ := by simpa using hy
  have hf : f ≠ 0 := by
    rintro rfl
    obtain ⟨t, ht⟩ := hT
    have := hu t (subset_convexHull ℝ _ ht)
    simp only [zero_apply] at this huy
    exact lt_asymm this huy
  have hf0 : 0 < ‖f‖ := norm_pos_iff.2 hf
  have h1 := hμT (‖f‖⁻¹ • f) (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hf0.ne'])
  obtain ⟨t, ht, h2⟩ := (Finset.le_sup'_iff hT).1 h1
  rw [smul_apply, smul_eq_mul, le_inv_mul_iff₀ hf0] at h2
  have h3 : f y ≤ ‖f‖ * ‖y‖ := (le_abs_self _).trans (f.le_opNorm y)
  have h4 := hu t (subset_convexHull ℝ _ ht)
  have h5 := mul_lt_mul_of_pos_left hyμ hf0
  linarith

/-- Steinitz' theorem for the origin. -/
theorem exists_card_le_zero_mem_interior_convexHull (hE : 0 < finrank ℝ E) {S : Set E}
    (hS : (0 : E) ∈ interior (convexHull ℝ S)) :
    ∃ T : Finset E, (T : Set E) ⊆ S ∧ T.card ≤ 2 * finrank ℝ E ∧
      (0 : E) ∈ interior (convexHull ℝ (T : Set E)) := by
  classical
  -- a basis in `S`
  have hspan : Submodule.span ℝ S = ⊤ := Submodule.eq_top_of_nonempty_interior' _
    ⟨0, interior_mono (convexHull_min Submodule.subset_span (Submodule.span ℝ S).convex) hS⟩
  obtain ⟨b, hbS, hbspan, hbli⟩ := exists_linearIndependent ℝ S
  rw [hspan] at hbspan
  obtain ⟨B, rfl⟩ := hbli.setFinite.exists_finset_coe
  have hB : B.card ≤ finrank ℝ E := by
    simpa using hbli.fintype_card_le_finrank
  -- a negative multiple of the sum of the basis vectors
  obtain ⟨ε, hε, hεS⟩ : ∃ ε : ℝ, 0 < ε ∧ ε • -∑ v ∈ B, v ∈ convexHull ℝ S := by
    have h1 : Filter.Tendsto (fun ε : ℝ => ε • -∑ v ∈ B, v) (nhds 0) (nhds 0) := by
      have h2 : Continuous fun ε : ℝ => ε • -∑ v ∈ B, v := by fun_prop
      simpa using h2.tendsto 0
    have h2 := (h1.eventually (mem_interior_iff_mem_nhds.1 hS)).filter_mono
      (nhdsWithin_le_nhds (s := Set.Ioi 0))
    obtain ⟨ε, h3, h4⟩ := (h2.and self_mem_nhdsWithin).exists
    exact ⟨ε, h4, h3⟩
  rw [_root_.convexHull_eq_union_convexHull_finite_subsets, Set.mem_iUnion₂] at hεS
  obtain ⟨F, hFS, hF⟩ := hεS
  rw [Finset.mem_convexHull'] at hF
  obtain ⟨c, hc, -, hcF⟩ := hF
  obtain ⟨G, hGF, hGli, c', hc', hsum⟩ := exists_linearIndepOn_conic_combination F c hc
  have hG : G.card ≤ finrank ℝ E := by
    simpa using LinearIndependent.fintype_card_le_finrank hGli
  have hBne : B.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    rw [Finset.coe_empty, Submodule.span_empty] at hbspan
    have := finrank_top ℝ E
    rw [← hbspan, finrank_bot] at this
    omega
  refine ⟨B ∪ G, ?_, (Finset.card_union_le _ _).trans (by omega), ?_⟩
  · rw [Finset.coe_union]
    exact Set.union_subset hbS ((Finset.coe_subset.2 hGF).trans hFS)
  refine zero_mem_interior_convexHull_of_forall_exists_pos (hBne.mono Finset.subset_union_left)
    fun f hf => ?_
  by_contra hcon
  push Not at hcon
  have hB0 : ∀ v ∈ B, f v ≤ 0 := fun v hv => hcon v (Finset.mem_union_left _ hv)
  have hG0 : ∀ v ∈ G, f v ≤ 0 := fun v hv => hcon v (Finset.mem_union_right _ hv)
  have h1 : ε * -∑ v ∈ B, f v ≤ 0 := by
    have h2 : f (ε • -∑ v ∈ B, v) = ∑ v ∈ G, c' v * f v := by
      rw [← hcF, ← hsum, map_sum]
      simp only [map_smul, smul_eq_mul]
    rw [map_smul, map_neg, map_sum, smul_eq_mul] at h2
    rw [h2]
    exact Finset.sum_nonpos fun v hv => mul_nonpos_of_nonneg_of_nonpos (hc' v hv).le (hG0 v hv)
  have h2 : 0 ≤ ∑ v ∈ B, f v := by
    by_contra h3
    exact absurd h1 (not_le.2 (mul_pos hε (neg_pos.2 (not_le.1 h3))))
  have h3 := (Finset.sum_eq_zero_iff_of_nonpos hB0).1 (le_antisymm (Finset.sum_nonpos hB0) h2)
  refine hf (ContinuousLinearMap.coe_injective (LinearMap.ext_on hbspan fun v hv => ?_))
  simpa using h3 v hv

open Pointwise in
/-- **Steinitz' theorem** (E. Steinitz, *Bedingt konvergente Reihen und konvexe Systeme*, J. Reine
Angew. Math. 143 (1913), 144 (1914), 146 (1916)): in a real normed space of dimension `d ≥ 1` every
point in the interior of the convex hull of a set `S` is in the interior of the convex hull of at
most `2 d` points of `S`. -/
theorem exists_card_le_mem_interior_convexHull (hE : 0 < finrank ℝ E) {S : Set E} {x : E}
    (hx : x ∈ interior (convexHull ℝ S)) :
    ∃ T : Finset E, (T : Set E) ⊆ S ∧ T.card ≤ 2 * finrank ℝ E ∧
      x ∈ interior (convexHull ℝ (T : Set E)) := by
  classical
  have key : ∀ (y : E) (A : Set E), interior (convexHull ℝ (y +ᵥ A)) =
      y +ᵥ interior (convexHull ℝ A) := fun y A => by
    rw [← interior_vadd, ← convexHull_vadd]
  obtain ⟨T, hT, hTc, h0⟩ := exists_card_le_zero_mem_interior_convexHull hE (S := -x +ᵥ S) (by
    rw [key]
    exact ⟨x, hx, neg_add_cancel x⟩)
  refine ⟨T.image fun t => x + t, ?_, Finset.card_image_le.trans hTc, ?_⟩
  · rw [Finset.coe_image]
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨s, hs, rfl⟩ := hT ht
    simpa using hs
  · rw [Finset.coe_image]
    change x ∈ interior (convexHull ℝ (x +ᵥ (T : Set E)))
    rw [key]
    exact ⟨0, h0, add_zero x⟩

end TopComb

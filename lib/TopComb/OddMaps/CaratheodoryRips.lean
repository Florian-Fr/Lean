module

public import TopComb.OddMaps.Caratheodory
public import TopComb.MetricThickening.Continuity
public import TopComb.MetricThickening.Realization
public import TopComb.Rips.Critical.CircleUpper

@[expose] public section

/-!
# Carathéodory numbers and Rips critical scales

Integrating the coordinates of a continuous odd map against a finite probability law gives
a continuous odd map on the sphere metric thickening. A coindex bound forces a zero, whose
support witnesses the antipodal Carathéodory property. Thus the Rips critical scale bounds
the Carathéodory number from above. For the circle this gives the upper bound of Remark 4.2
of arXiv:2106.14677, cited there from arXiv:1907.06276.
-/

noncomputable section

open scoped BigOperators
open Set Real

namespace TopComb.OddMaps

open Rips

/-- Integrating an odd map on a sphere thickening of coindex at least `n` gives a zero
convex combination, as in the Carathéodory property of §4 of arXiv:2106.14677. -/
private theorem caraProperty_of_coindexGE {d n : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    (h : CoindexGE (MetricThickening.map (fun x : GeoSphere d => -x)
      (fun x y => (GeoSphere.dist_neg_neg x y).le) (δ := δ)) n) :
    CaraProperty d n δ := by
  classical
  refine ⟨hδ, fun f hf => ?_⟩
  let g (i : Fin n) : C(GeoSphere d, ℝ) :=
    ⟨fun x => f x.toSphere i,
      ((continuous_apply i).comp f.continuous).comp (GeoSphere.homeomorph d).continuous⟩
  have godd (i : Fin n) (x : GeoSphere d) : g i (-x) = -g i x :=
    congrFun (hf x.toSphere) i
  have hg (i : Fin n) :
      Continuous (fun μ : MetricThickening (GeoSphere d) δ =>
        MetricThickening.linearExt (g i) μ) := by
    apply MetricThickening.continuous_linearExt (g i).continuous
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn
      (g i).continuous.continuousOn
    exact ⟨C, fun x => by simpa only [Real.norm_eq_abs] using hC x (mem_univ x)⟩
  obtain ⟨μ, hμ⟩ := h.exists_eq
    (f := fun μ i => MetricThickening.linearExt (g i) μ) (continuous_pi hg)
  have hz (i : Fin n) : μ.weights.sum (fun x t => t * g i x) = 0 := by
    have hi := congrFun hμ i
    rw [MetricThickening.linearExt_map] at hi
    change μ.weights.sum (fun x t => t * g i x) =
      μ.weights.sum (fun x t => t * g i (-x)) at hi
    simp only [godd, mul_neg, Finsupp.sum, Finset.sum_neg_distrib] at hi
    change (∑ x ∈ μ.weights.support, μ.weights x * g i x) = 0
    linarith
  have hsum : ∑ x ∈ μ.weights.support, μ.weights x • f x.toSphere = 0 := by
    ext i
    simpa only [g, ContinuousMap.coe_mk, Finsupp.sum, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Pi.zero_apply]
      using hz i
  have htotal : ∑ x ∈ μ.weights.support, μ.weights x = 1 := μ.total
  refine ⟨(μ.weights.support : Set (GeoSphere d)), μ.dist_le, ?_⟩
  have hmem : μ.weights.support.centerMass μ.weights (fun x => f x.toSphere) ∈
      convexHull ℝ (f '' (μ.weights.support : Set (GeoSphere d))) :=
    μ.weights.support.centerMass_mem_convexHull (fun x _ => μ.nonneg x)
      (by rw [htotal]; exact one_pos) (fun x hx => ⟨x, hx, rfl⟩)
  rwa [Finset.centerMass_eq_of_sum_1 _ _ htotal, hsum] at hmem

/-- The Carathéodory number of §4 of arXiv:2106.14677 is bounded above by the Rips critical
scale of arXiv:2301.00246. -/
theorem caraNum_le_cnk (d n : ℕ) : caraNum d n ≤ cnk d n := by
  by_contra h
  obtain ⟨s, hs, hsc⟩ := exists_between (lt_of_not_ge h)
  have hsπ : s < π := hsc.trans_le (caraNum_le_pi d n)
  have h0 : 0 ≤ s := (cnk_nonneg d n).trans hs.le
  have hc := coindexGE_thickening d hsπ h0 (coindex_of_cnk_lt hs hsπ)
  have hp := caraProperty_of_coindexGE h0 hc
  have hle : caraNum d n ≤ s :=
    csInf_le (s := {t | CaraProperty d n t}) ⟨0, fun _ ht => ht.1⟩ hp
  exact (not_le_of_gt hsc) hle

/-- The circle upper bound in Remark 4.2 of arXiv:2106.14677, cited there from
arXiv:1907.06276: `c_{2k+1}(S¹) ≤ 2πk/(2k+1)`. -/
theorem caraNum_circle_odd_le (k : ℕ) :
    caraNum 1 (2 * k + 1) ≤ 2 * π * k / (2 * k + 1) :=
  (caraNum_le_cnk 1 (2 * k + 1)).trans (cnk_circle_odd_le k)

end TopComb.OddMaps

module

public import TopComb.MetricGluing.Locality
public import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Topology.Separation.CompletelyRegular

/-!
# A complete space with short chains and without curves

For each `n` take the points `k / (n + 1)`, `0 ≤ k ≤ n + 1`, of a segment `I n` of length `1`, and
let all segments `I n` have the same end points, but no other point in common. This is a countable
complete metric space. Two consecutive points of `I n` have distance `1 / (n + 1)`, so the end
points are joined by chains with arbitrarily small steps that add up to `1`. There is no nonconstant
curve, so the intrinsic distance of the end points is infinite
(`exists_completeSpace_stepEDist_eq_one`). Hence the assumption in
`iSup_stepEDist_eq_intrinsicEDist` that closed balls are compact cannot be weakened to completeness.

The space is realized in the product of `ℝ` and the space of bounded sequences: the segment `I n` is
the graph of `a ↦ min a (1 - a)` in the direction of the `n`-th coordinate.

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, AMS, 2001, Exercise 3.1.26.
-/

@[expose] public section

noncomputable section

open Set Filter TauCeti Finset
open scoped ENNReal Topology

namespace TopComb.MetricGluing

namespace ChainsWithoutCurves

/-- The bounded sequences. -/
private abbrev Seq := lp (fun _ : ℕ => ℝ) ∞

/-- The number `k / (n + 1)`, and `1` for `k > n + 1`. -/
private def param (n k : ℕ) : ℝ := (min k (n + 1) : ℕ) / (n + 1)

/-- The `k`-th point of the segment `I n`. -/
private def point (q : ℕ × ℕ) : ℝ × Seq :=
  (param q.1 q.2, lp.single ∞ q.1 (min (param q.1 q.2) (1 - param q.1 q.2)))

private theorem param_mem (n k : ℕ) : 0 ≤ param n k ∧ param n k ≤ 1 := by
  have h : (0 : ℝ) < n + 1 := by positivity
  refine ⟨by unfold param; positivity, (div_le_one h).2 ?_⟩
  exact_mod_cast min_le_right k (n + 1)

private theorem param_zero (n : ℕ) : param n 0 = 0 := by simp [param]

private theorem param_last (n : ℕ) : param n (n + 1) = 1 := by
  have h : (n : ℝ) + 1 ≠ 0 := by positivity
  simp [param, h]

private theorem param_succ {n k : ℕ} (h : k < n + 1) :
    param n (k + 1) = param n k + ((n : ℝ) + 1)⁻¹ := by
  have h' : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [param, param, min_eq_left h.le, min_eq_left (Nat.succ_le_of_lt h)]
  push_cast
  field_simp

private theorem point_zero (n : ℕ) : point (n, 0) = (0, 0) := by simp [point, param_zero]

private theorem point_last (n : ℕ) : point (n, n + 1) = (1, 0) := by simp [point, param_last]

private theorem norm_point_snd (q : ℕ × ℕ) :
    ‖(point q).2‖ = min (point q).1 (1 - (point q).1) := by
  have h := param_mem q.1 q.2
  rw [point, lp.norm_single ENNReal.zero_lt_top, Real.norm_of_nonneg]
  exact le_min h.1 (by linarith [h.2])

private theorem edist_point_succ {n k : ℕ} (h : k < n + 1) :
    edist (point (n, k)) (point (n, k + 1)) = ((n : ℝ≥0∞) + 1)⁻¹ := by
  have h0 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h1 : dist (param n k) (param n (k + 1)) = ((n : ℝ) + 1)⁻¹ := by
    rw [param_succ h, dist_self_add_right, Real.norm_of_nonneg (by positivity)]
  have h2 : dist (point (n, k)) (point (n, k + 1)) = ((n : ℝ) + 1)⁻¹ := by
    refine le_antisymm (max_le h1.le ?_) (h1.ge.trans (le_max_left _ _))
    simp only [point]
    rw [(lp.isometry_single (E := fun _ : ℕ => ℝ) (p := ∞) n).dist_eq, ← h1, Real.dist_eq,
      Real.dist_eq]
    refine (abs_min_sub_min_le_max _ _ _ _).trans_eq ?_
    rw [sub_sub_sub_cancel_left, abs_sub_comm (param n (k + 1)), max_self]
  rw [edist_dist, h2, ENNReal.ofReal_inv_of_pos h0, ENNReal.ofReal_add (by positivity) zero_le_one,
    ENNReal.ofReal_natCast, ENNReal.ofReal_one]

private theorem isClosed_range_point : IsClosed (Set.range point) := by
  refine isClosed_of_closure_subset fun x hx => ?_
  by_cases hv : x.2 = 0
  · -- The heights tend to `0`, so the limit is an end point.
    have hsub : Set.range point ⊆ {p : ℝ × Seq | ‖p.2‖ = min p.1 (1 - p.1)} := by
      rintro _ ⟨q, rfl⟩
      exact norm_point_snd q
    have hcl : IsClosed {p : ℝ × Seq | ‖p.2‖ = min p.1 (1 - p.1)} :=
      isClosed_eq (by fun_prop) (by fun_prop)
    have h := closure_minimal hsub hcl hx
    rw [mem_ofPred_eq, hv, norm_zero] at h
    rcases min_choice x.1 (1 - x.1) with h1 | h1
    · refine ⟨(0, 0), ?_⟩
      rw [point_zero]
      exact Prod.ext (h.trans h1) hv.symm
    · refine ⟨(0, 1), ?_⟩
      have h2 : x.1 = 1 := by linarith [h.trans h1]
      rw [point_last 0]
      exact Prod.ext h2.symm hv.symm
  · -- One coordinate of the limit is not `0`, so only one segment is near the limit.
    obtain ⟨n, hn⟩ : ∃ n, x.2 n ≠ 0 := by
      by_contra! h
      exact hv (lp.ext (funext h))
    have hcoord : Continuous fun p : ℝ × Seq => p.2 n :=
      (LipschitzWith.of_dist_le_mul (K := 1) fun p q : ℝ × Seq => by
        rw [NNReal.coe_one, one_mul, dist_eq_norm]
        refine le_trans ?_ (le_max_right (dist p.1 q.1) (dist p.2 q.2))
        rw [dist_eq_norm p.2]
        exact lp.norm_apply_le_norm ENNReal.top_ne_zero (p.2 - q.2) n).continuous
    have hU : {p : ℝ × Seq | p.2 n ≠ 0} ∈ 𝓝 x := (isOpen_ne_fun hcoord continuous_const).mem_nhds hn
    have hfin : (point '' ({n} ×ˢ Set.Iic (n + 1))).Finite :=
      (((Set.finite_singleton n).prod (Set.finite_Iic (n + 1)))).image _
    have h1 : x ∈ closure (Set.range point ∩ {p : ℝ × Seq | p.2 n ≠ 0}) :=
      mem_closure_iff_nhds.2 fun V hV => by
        obtain ⟨p, ⟨hp1, hp2⟩, hp3⟩ := mem_closure_iff_nhds.1 hx _ (inter_mem hV hU)
        exact ⟨p, hp1, hp3, hp2⟩
    have h2 : Set.range point ∩ {p : ℝ × Seq | p.2 n ≠ 0} ⊆ point '' ({n} ×ˢ Set.Iic (n + 1)) := by
      rintro _ ⟨⟨⟨m, k⟩, rfl⟩, h⟩
      have hm : m = n := by
        by_contra hmn
        exact h (lp.single_apply_ne _ _ _ (Ne.symm hmn))
      subst hm
      refine ⟨(m, min k (m + 1)), ⟨rfl, Set.mem_Iic.2 (min_le_right _ _)⟩, ?_⟩
      simp [point, param]
    exact image_subset_range _ _ (hfin.isClosed.closure_subset_iff.2 h2 h1)

end ChainsWithoutCurves

open ChainsWithoutCurves in
/-- **Short chains without curves.** There are a complete metric space and two points at distance
`1` such that for every `ε > 0` the distance by chains with steps of length at most `ε` is equal to
`1`, but the intrinsic distance is infinite. So Exercise 3.1.26 of D. Burago, Y. Burago, S. Ivanov,
*A Course in Metric Geometry*, 2001, needs an assumption like the compactness of closed balls. -/
theorem exists_completeSpace_stepEDist_eq_one :
    ∃ (X : Type) (_ : MetricSpace X) (_ : CompleteSpace X) (x y : X), edist x y = 1 ∧
      (∀ ε : ℝ≥0∞, 0 < ε → stepEDist ε x y = 1) ∧ intrinsicEDist x y = ∞ := by
  let p (q : ℕ × ℕ) : Set.range point := ⟨point q, q, rfl⟩
  have h0 (n : ℕ) : p (n, 0) = p (0, 0) := Subtype.ext (by simp only [p, point_zero])
  have h1 (n : ℕ) : p (n, n + 1) = p (0, 1) :=
    Subtype.ext ((point_last n).trans (point_last 0).symm)
  have hd : edist (p (0, 0)) (p (0, 1)) = 1 := by
    have h := edist_point_succ (n := 0) (k := 0) one_pos
    rw [Nat.cast_zero, zero_add, zero_add, inv_one] at h
    exact h
  refine ⟨Set.range point, inferInstance, isClosed_range_point.completeSpace_coe, p (0, 0),
    p (0, 1), hd, fun ε hε => ?_, ?_⟩
  · refine le_antisymm ?_ (hd.ge.trans (edist_le_stepEDist ε _ _))
    obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt hε.ne'
    have hstep (k : ℕ) (hk : k < n + 1) :
        edist (p (n, k)) (p (n, k + 1)) = ((n : ℝ≥0∞) + 1)⁻¹ := edist_point_succ hk
    have h := stepEDist_le_sum (ε := ε) (n := n + 1) (z := fun k => p (n, k)) fun k hk => by
      rw [hstep k hk]
      exact (ENNReal.inv_le_inv.2 le_self_add).trans hn.le
    rw [h0, h1, Finset.sum_congr rfl fun k hk => hstep k (Finset.mem_range.1 hk), Finset.sum_const,
      Finset.card_range, nsmul_eq_mul] at h
    refine h.trans_eq ?_
    push_cast
    exact ENNReal.mul_inv_cancel (by positivity) (by finiteness)
  · rw [intrinsicEDist_eq_iInf_isCurveJoining]
    refine iInf₂_eq_top.2 fun γ hγ => absurd ?_ (edist_pos.1 (hd ▸ one_pos))
    have hc : (γ '' Set.Icc 0 1).Countable :=
      Set.countable_univ_iff.2 (Set.countable_range point).to_subtype |>.mono (Set.subset_univ _)
    have h := hc.isTotallyDisconnected _ Subset.rfl (isPreconnected_Icc.image γ hγ.continuousOn)
    have h2 := h ⟨0, by simp, rfl⟩ ⟨1, by simp, rfl⟩
    rwa [hγ.source, hγ.target] at h2

end TopComb.MetricGluing

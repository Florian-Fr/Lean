module

public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import PaperLib.Combinatorics.Configuration.BorsukUlam
public import PaperLib.Topology.MetricSpace.Correspondence

/-!
# Lemma 3.4 (Webster): maps of finite distortion are onto

Lemma 3.4 of arXiv:2607.18447, cited there from Webster. A continuous map `f : V → W` between
finite-dimensional normed spaces with `dim V ≥ dim W` and finite distortion
`dis f = sup |‖x - x'‖ - ‖f x - f x'‖|` (`Metric.mapEDistortion f ≠ ⊤`) satisfies
`dim V = dim W` and is onto.

The proof uses the Borsuk–Ulam theorem in PaperLib's form
(`PaperLib.Configuration.borsuk_ulam`: an odd map from the sup-norm sphere of `ℝⁿ⁺¹` to `ℝⁿ` has
a zero).

* `surjective_of_finrank_eq`: if `dim V = dim W = n` and `f` misses `w`, write
  `x(u) = R e⁻¹(u)` for a linear isomorphism `e : V → ℝⁿ` and a large `R`, and put
  `Q(u, s) = min(1, 1 + s) (f(x(u)) - w)` on `ℝⁿ × ℝ = ℝⁿ⁺¹`. The odd map
  `G(y) = Q(y) - Q(-y)` has no zero on the sup-norm sphere: for `s = ±1` because `f` misses `w`,
  and for `‖u‖ = 1`, `0 ≤ s ≤ 1` because `f(x) - w = (1 - s)(f(-x) - w)` would give
  `2‖x‖ - dis f ≤ ‖f x - f(-x)‖ ≤ ‖f(-x) - w‖ ≤ ‖x‖ + dis f + ‖f 0 - w‖`. This is the homotopy
  `f(x) - w - t(f(-x) - w)` of the paper's argument, glued with its antipodal copy.
* `lemma_3_4`: if `dim V > dim W`, the map `x ↦ (f x, 0)` into `W × ℝ^{dim V - dim W}` has the
  same distortion and misses `(f 0, 1)`, against `surjective_of_finrank_eq`.
-/

@[expose] public section

open Metric Module

namespace NormedGH

/-- The distortion bound for a map of finite distortion. -/
theorem abs_dist_sub_dist_le_mapEDistortion {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {f : X → Y} (hf : mapEDistortion f ≠ ⊤) (x x' : X) :
    |dist x x' - dist (f x) (f x')| ≤ (mapEDistortion f).toReal := by
  have h := edist_dist_le_mapEDistortion f x x'
  rw [edist_dist, Real.dist_eq] at h
  exact (ENNReal.ofReal_le_iff_le_toReal hf).1 h

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- A continuous map of finite distortion between normed spaces of the same finite dimension is
onto. -/
theorem surjective_of_finrank_eq {f : V → W} (hf : Continuous f)
    (hdim : finrank ℝ V = finrank ℝ W) (hdis : mapEDistortion f ≠ ⊤) :
    Function.Surjective f := by
  intro w
  by_contra hw
  push Not at hw
  set n := finrank ℝ W
  set D := (mapEDistortion f).toReal
  have hD := abs_dist_sub_dist_le_mapEDistortion hdis
  let e : V ≃L[ℝ] (Fin n → ℝ) := ContinuousLinearEquiv.ofFinrankEq (by simp [hdim, n])
  let φ : W ≃L[ℝ] (Fin n → ℝ) := ContinuousLinearEquiv.ofFinrankEq (by simp [n])
  set K := ‖(e : V →L[ℝ] (Fin n → ℝ))‖
  set C := ‖f 0 - w‖
  set R := (K + 1) * (2 * D + C + 1)
  have hK : 0 ≤ K := norm_nonneg _
  have hD0 : 0 ≤ D := ENNReal.toReal_nonneg
  -- Points `R e⁻¹(u)` with `‖u‖ = 1` are far from the origin.
  have hfar : ∀ u : Fin n → ℝ, ‖u‖ = 1 → 2 * D + C < ‖R • e.symm u‖ := by
    intro u hu
    have h1 : ‖u‖ ≤ K * ‖e.symm u‖ := by
      have := (e : V →L[ℝ] (Fin n → ℝ)).le_opNorm (e.symm u)
      simpa using this
    have hv := norm_nonneg (e.symm u)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hC : 0 ≤ C := norm_nonneg _
    nlinarith
  let lam : ℝ → ℝ := fun s ↦ min 1 (1 + s)
  let U : (Fin (n + 1) → ℝ) → (Fin n → ℝ) := fun y i ↦ y (Fin.castSucc i)
  let Q : (Fin (n + 1) → ℝ) → W := fun y ↦ lam (y (Fin.last n)) • (f (R • e.symm (U y)) - w)
  let G : (Fin (n + 1) → ℝ) → (Fin n → ℝ) := fun y ↦ φ (Q y - Q (-y))
  have hU : Continuous U := continuous_pi fun i ↦ continuous_apply _
  have hQ : Continuous Q := by
    refine Continuous.smul ?_ ?_
    · exact continuous_const.min (continuous_const.add (continuous_apply _))
    · exact (hf.comp (continuous_const.smul (e.symm.continuous.comp hU))).sub continuous_const
  have hG : Continuous G := φ.continuous.comp (hQ.sub (hQ.comp continuous_neg))
  have hodd : ∀ y, ‖y‖ = 1 → G (-y) = -G y := fun y _ ↦ by
    simp only [G, neg_neg, ← map_neg, neg_sub]
  obtain ⟨y, hy, hGy⟩ := PaperLib.Configuration.borsuk_ulam hG hodd
  have hQy : Q y = Q (-y) := sub_eq_zero.1 (φ.map_eq_zero_iff.1 hGy)
  have hUneg : ∀ y, U (-y) = -U y := fun y ↦ rfl
  -- The key claim, for points of the sphere with nonnegative last coordinate.
  have hclaim : ∀ y : Fin (n + 1) → ℝ, ‖y‖ = 1 → 0 ≤ y (Fin.last n) → Q y ≠ Q (-y) := by
    intro y hy hs heq
    set s := y (Fin.last n)
    set x := R • e.symm (U y)
    have hs1 : s ≤ 1 := (le_abs_self s).trans ((norm_le_pi_norm y _).trans hy.le)
    have hlam1 : lam s = 1 := min_eq_left (by linarith)
    have hlam2 : lam (-y (Fin.last n)) = 1 - s := min_eq_right (by linarith)
    have hQy' : Q y = f x - w := by simp only [Q, hlam1, one_smul, x, s]
    have hx' : R • e.symm (U (-y)) = -x := by
      simp only [hUneg, map_neg, smul_neg, x]
    have hQny : Q (-y) = (1 - s) • (f (-x) - w) := by
      simp only [Q, Pi.neg_apply, hlam2, hx']
    rw [hQy', hQny] at heq
    have hUle : ‖U y‖ ≤ 1 :=
      (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i ↦ (norm_le_pi_norm y _).trans hy.le
    rcases hUle.lt_or_eq with hlt | heq1
    · -- `s = 1`: then `f x = w`.
      have hs : s = 1 := by
        by_contra hs'
        have hslt : |s| < 1 := abs_lt.2 ⟨by linarith, lt_of_le_of_ne hs1 hs'⟩
        have : ‖y‖ < 1 := by
          refine (pi_norm_lt_iff zero_lt_one).2 fun i ↦ ?_
          refine Fin.lastCases ?_ (fun j ↦ ?_) i
          · exact hslt
          · exact lt_of_le_of_lt (norm_le_pi_norm (U y) j) hlt
        linarith
      rw [hs, sub_self, zero_smul, sub_eq_zero] at heq
      exact hw x heq
    · -- `‖u‖ = 1`: the distortion bound.
      have hfar' := hfar (U y) heq1
      have h1 := hD x (-x)
      have h2 := hD (-x) 0
      rw [abs_le] at h1 h2
      have hxx : dist x (-x) = 2 * ‖x‖ := by
        rw [dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ x, norm_smul, Real.norm_two]
      have hx0 : dist (-x) 0 = ‖x‖ := by rw [dist_zero_right, norm_neg]
      have hdiff : f x - f (-x) = (-s) • (f (-x) - w) := by
        rw [show f x - f (-x) = (f x - w) - (f (-x) - w) by abel, sub_eq_iff_eq_add.1 heq]
        module
      have h3 : dist (f x) (f (-x)) ≤ ‖f (-x) - w‖ := by
        rw [dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg hs]
        exact mul_le_of_le_one_left (norm_nonneg _) hs1
      have h4 : ‖f (-x) - w‖ ≤ dist (f (-x)) (f 0) + C := by
        rw [dist_eq_norm, show f (-x) - w = (f (-x) - f 0) + (f 0 - w) by abel]
        exact norm_add_le _ _
      linarith
  rcases le_total 0 (y (Fin.last n)) with hs | hs
  · exact hclaim y hy hs hQy
  · refine hclaim (-y) (by rwa [norm_neg]) (by simpa using hs) ?_
    rw [neg_neg]; exact hQy.symm

/-- **Lemma 3.4 of arXiv:2607.18447** (Webster). Let `f : V → W` be a continuous map between
finite-dimensional normed spaces with `dim V ≥ dim W` and `dis f < ∞`. Then `dim V = dim W` and
`f` is surjective. -/
theorem lemma_3_4 (f : V → W) (hf : Continuous f) (hdim : finrank ℝ W ≤ finrank ℝ V)
    (hdis : mapEDistortion f ≠ ⊤) : finrank ℝ V = finrank ℝ W ∧ Function.Surjective f := by
  rcases hdim.lt_or_eq with hlt | heq
  · exfalso
    set j := finrank ℝ V - finrank ℝ W
    have hj : 0 < j := Nat.sub_pos_of_lt hlt
    let f' : V → W × (Fin j → ℝ) := fun x ↦ (f x, 0)
    have hf' : Continuous f' := hf.prodMk continuous_const
    have hdist : ∀ x x', dist (f' x) (f' x') = dist (f x) (f x') := fun x x' ↦ by
      simp [f', Prod.dist_eq]
    have hdis' : mapEDistortion f' = mapEDistortion f := by
      simp only [mapEDistortion_def, hdist]
    have hdim' : finrank ℝ V = finrank ℝ (W × (Fin j → ℝ)) := by
      rw [finrank_prod, finrank_fin_fun]; omega
    obtain ⟨x, hx⟩ := surjective_of_finrank_eq hf' hdim' (hdis' ▸ hdis) (f 0, fun _ ↦ 1)
    have := congrFun (congrArg Prod.snd hx) ⟨0, hj⟩
    simp [f'] at this
  · exact ⟨heq.symm, surjective_of_finrank_eq hf heq.symm hdis⟩

end NormedGH

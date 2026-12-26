module

public import TopComb.PeriodicMetrics.Overview

/-!
# Chapter 8, Section 5: periodic metrics on the plane

D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, Section 8.5.2, pp. 301–304.

A `ℤⁿ`-periodic length metric on `ℝⁿ` is `d : PeriodicMetric (integerLattice n)` with
`[IsLengthSpace d.Space]`; `ℝⁿ` is `Fin n → ℝ`, `integerLattice n` is `ℤⁿ`, and `d.Space` is `ℝⁿ`
with the metric `d`. The metric induces the topology of `ℝⁿ`.

A loop in the torus with the rotation vector `v` is given by a lift, that is, by a curve in `ℝⁿ`
from a point `x` to the point `x + v`. Its length is the length of the lift for the metric `d`. The
number `ℓ v` is `d.translationLength v`.
-/

@[expose] public section

open Filter Module Set Metric Topology TauCeti TopComb.PeriodicMetrics
open scoped ENNReal

namespace MetricGeometry

section AnyDimension

variable {n : ℕ} (d : PeriodicMetric (integerLattice n)) [IsLengthSpace d.Space]

/-- The definition of `ℓ v` (p. 302): `ℓ v` is the smallest length of a curve in `(ℝⁿ, d)` from a
point `x` to `x + v`, that is, of a loop in the torus with the rotation vector `v`. -/
theorem translationLength_isLeast (v : Fin n → ℝ) :
    IsLeast {l : ℝ≥0∞ | ∃ x : Fin n → ℝ, ∃ γ : ℝ → d.Space,
      IsCurveJoining γ (d.toSpace x) (d.toSpace (x + v)) ∧ l = eVariationOn γ (Icc 0 1)}
      (ENNReal.ofReal (d.translationLength v)) := by
  constructor
  · obtain ⟨x, hx⟩ := d.exists_translationLength_eq v
    have := d.properSpace
    have : IsGeodesicSpace d.Space := isGeodesicSpace_of_properSpace
    obtain ⟨γ, hγ⟩ := IsGeodesicSpace.exists_isGeodesicSegment (d.toSpace x) (d.toSpace (x + v))
    exact ⟨x, γ, hγ.isCurveJoining, by rw [hγ.eVariationOn_eq, edist_dist, d.dist_toSpace, hx]⟩
  · rintro _ ⟨x, γ, hγ, rfl⟩
    refine le_trans ?_ hγ.edist_le
    rw [edist_dist, d.dist_toSpace]
    exact ENNReal.ofReal_le_ofReal (d.translationLength_le x v)

omit [IsLengthSpace d.Space] in
/-- The formula `ℓ v = min_x d (x, x + v)` (p. 302). -/
theorem translationLength_eq_min (v : Fin n → ℝ) :
    IsLeast (range fun x ↦ d.dist x (x + v)) (d.translationLength v) := by
  refine ⟨d.exists_translationLength_eq v, ?_⟩
  rintro _ ⟨x, rfl⟩
  exact d.translationLength_le x v

omit [IsLengthSpace d.Space] in
/-- The remark on p. 302: there is a constant `C` with `d (x, x + v) ≤ ℓ v + C` for all `x`; it does
not depend on `v ∈ ℤⁿ`. -/
theorem dist_le_translationLength_add :
    ∃ C : ℝ, ∀ x, ∀ v ∈ integerLattice n, d.dist x (x + v) ≤ d.translationLength v + C :=
  d.exists_dist_le_translationLength_add

/-- The form of **Theorem 8.5.4** on p. 302: `d (x, y) / ‖x - y‖ → 1` for `‖x - y‖ → ∞`, uniformly
in `x, y ∈ ℝⁿ`, where `‖·‖` is the stable norm. -/
theorem theorem_8_5_4_periodic {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, ∀ x y, R ≤ d.stableNorm (x - y) → |d.dist x y / d.stableNorm (x - y) - 1| ≤ ε :=
  d.exists_abs_dist_div_stableNorm_sub_one_le hε

omit [IsLengthSpace d.Space] in
/-- The formula `‖v‖ = lim d (x, x + n v) / n = lim ℓ (n v) / n` for `v ∈ ℤⁿ` (p. 302). -/
theorem stableNorm_eq_lim {v : Fin n → ℝ} (hv : v ∈ integerLattice n) (x : Fin n → ℝ) :
    Tendsto (fun k : ℕ ↦ d.dist x (x + k • v) / k) atTop (𝓝 (d.stableNorm v)) ∧
      Tendsto (fun k : ℕ ↦ d.translationLength (k • v) / k) atTop (𝓝 (d.stableNorm v)) :=
  ⟨d.tendsto_dist_nsmul_div x hv, d.tendsto_translationLength_nsmul_div hv⟩

/-- **Corollary 8.5.13** (p. 303) in every dimension: there is a constant `C` such that
`|d (x, y) - ‖x - y‖| ≤ C` for all `x, y ∈ ℝⁿ`, where `‖·‖` is the stable norm. For the general
statement see Remark 8.5.9. -/
theorem corollary_8_5_13_of_any_dimension :
    ∃ C : ℝ, ∀ x y, |d.dist x y - d.stableNorm (x - y)| ≤ C :=
  d.exists_abs_dist_sub_stableNorm_le

end AnyDimension

section Plane

variable (d : PeriodicMetric (integerLattice 2)) [IsLengthSpace d.Space]

/-- **Theorem 8.5.10** (p. 302): `ℓ (n v) = n ℓ v` for every `v ∈ ℤ²` and every natural number `n`.
-/
theorem theorem_8_5_10 {v : Fin 2 → ℝ} (hv : v ∈ integerLattice 2) (n : ℕ) :
    d.translationLength (n • v) = n * d.translationLength v :=
  d.translationLength_nsmul (by simp) hv n

/-- **Remark 8.5.11** (p. 302): let `γ : ℝ → ℝ²` be the lift of a periodic curve in the torus that
is given by a loop with the rotation vector `v ≠ 0` and the minimal length `ℓ v`, parametrised by
arc length: `γ (t + ℓ v) = γ t + v`, and `d (γ s, γ t) ≤ t - s` for `0 ≤ s ≤ t ≤ ℓ v`. Then
`d (γ s, γ t) = |s - t|` for all `s` and `t`, so that every interval of `γ` is a shortest path. -/
theorem remark_8_5_11 {v : Fin 2 → ℝ} (hv : v ∈ integerLattice 2) (hv0 : v ≠ 0) {γ : ℝ → Fin 2 → ℝ}
    (hγ : ∀ t, γ (t + d.translationLength v) = γ t + v)
    (h : ∀ s ∈ Icc 0 (d.translationLength v), ∀ t ∈ Icc 0 (d.translationLength v), s ≤ t →
      d.dist (γ s) (γ t) ≤ t - s) (s t : ℝ) : d.dist (γ s) (γ t) = |s - t| :=
  d.dist_eq_abs_sub_of_minimal (by simp) hv hv0 hγ h s t

/-- **Remark 8.5.11** (p. 302), existence: for every `v ∈ ℤ²`, `v ≠ 0`, there is a curve as in
`remark_8_5_11`, through every point `x` with `d (x, x + v) = ℓ v`. -/
theorem remark_8_5_11_exists {v : Fin 2 → ℝ} (hv : v ∈ integerLattice 2) (hv0 : v ≠ 0)
    {x : Fin 2 → ℝ} (hx : d.dist x (x + v) = d.translationLength v) :
    ∃ γ : ℝ → Fin 2 → ℝ, γ 0 = x ∧ (∀ t, γ (t + d.translationLength v) = γ t + v) ∧
      ∀ s t, d.dist (γ s) (γ t) = |s - t| :=
  d.exists_line (by simp) hv hv0 hx

/-- **Corollary 8.5.12** (p. 303): the stable norm of `v` is `ℓ v` for all `v ∈ ℤ²`. -/
theorem corollary_8_5_12 {v : Fin 2 → ℝ} (hv : v ∈ integerLattice 2) :
    d.stableNorm v = d.translationLength v :=
  d.stableNorm_eq_translationLength (by simp) hv

/-- **Corollary 8.5.13** (p. 303): there is a constant `C` such that `|d (x, y) - ‖x - y‖| ≤ C` for
all `x, y ∈ ℝ²`, where `‖·‖` is the stable norm. -/
theorem corollary_8_5_13 : ∃ C : ℝ, ∀ x y, |d.dist x y - d.stableNorm (x - y)| ≤ C :=
  corollary_8_5_13_of_any_dimension d

end Plane

/-- **Lemma 8.5.14** (p. 303): let `γ` be a loop in the torus `ℝ² / ℤ²` with the rotation vector
`n v`, where `v ∈ ℤ²`, `v ≠ 0` and `n > 1`; the curve `c` is a lift of `γ`. Then `γ` is not simple:
there are parameters `s < t` with `(s, t) ≠ (0, 1)` and `γ s = γ t`. Moreover these can be chosen
such that the rotation vectors of the two loops `γ | [s, t]` and `γ | [t, 1] ∪ [0, s]` are `v` and
`(n - 1) v`, in one of the two orders. -/
theorem lemma_8_5_14 {c : ℝ → Fin 2 → ℝ} (hc : ContinuousOn c (Icc 0 1))
    {γ : ℝ → (Fin 2 → ℝ) ⧸ integerLattice 2}
    (hγ : ∀ t ∈ Icc (0 : ℝ) 1, γ t = (integerLattice 2).mkQ (c t)) {v : Fin 2 → ℝ}
    (hv : v ∈ integerLattice 2) (hv0 : v ≠ 0) {n : ℕ} (hn : 1 < n) (h : c 1 = c 0 + n • v) :
    ∃ s ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) 1, s < t ∧ (s, t) ≠ (0, 1) ∧ γ s = γ t ∧
      ((c t - c s = v ∧ (c 1 - c t) + (c s - c 0) = (n - 1) • v) ∨
        (c t - c s = (n - 1) • v ∧ (c 1 - c t) + (c s - c 0) = v)) :=
  exists_self_intersection (by simp) hc hγ hv hv0 hn h

end MetricGeometry

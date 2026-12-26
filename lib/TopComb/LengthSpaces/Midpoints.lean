module

public import TauCeti.Topology.MetricSpace.Length
public import TauCeti.Topology.MetricSpace.Length.Lipschitz
public import Mathlib.Topology.MetricSpace.Completion
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Midpoints in length spaces

Let `X` be a complete metric space. If any two points have a midpoint, then `X` is a geodesic
space, and if any two points have approximate midpoints, then `X` is a length space
(D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Theorem 2.4.16). Both
statements follow from one construction, `exists_lipschitz_curve_of_halving`: a pair of points is
subdivided repeatedly, and the step functions of the subdivisions converge uniformly to a curve
with the expected Lipschitz constant.

The converse statements hold without completeness. They give the criterion by chains of points
with short jumps (Corollary 2.4.17 there) and show that the completion of a length space is a length
space (Exercise 2.4.18 there).

## Main results

* `isGeodesicSpace_of_exists_midpoint`, `isGeodesicSpace_iff_exists_midpoint`
* `isLengthSpace_of_exists_approx_midpoint`, `isLengthSpace_iff_exists_approx_midpoint`
* `isLengthSpace_iff_exists_chain`
* `exists_dist_lt_dist_lt`: in a length space the balls of radii `r` and `s` about two points at
  distance less than `r + s` meet.
* `isLengthSpace_completion`
-/

@[expose] public section

open Set Filter TauCeti
open scoped Topology ENNReal NNReal

namespace TopComb.LengthSpaces

/-! ### Curves by repeated subdivision -/

section Halving

variable {X : Type*} [MetricSpace X]

/-- The value at `k / 2 ^ n` of the subdivision of a pair of points, where `m n u v` is the point
inserted in step `n` between `u` and `v`. -/
private def subdiv (x y : X) (m : ℕ → X → X → X) : ℕ → ℕ → X
  | 0, k => if k = 0 then x else y
  | n + 1, k => if k % 2 = 0 then subdiv x y m n (k / 2)
      else m n (subdiv x y m n (k / 2)) (subdiv x y m n (k / 2 + 1))

omit [MetricSpace X] in
private theorem subdiv_zero (x y : X) (m : ℕ → X → X → X) (n : ℕ) : subdiv x y m n 0 = x := by
  induction n with
  | zero => simp [subdiv]
  | succ n ih => simp [subdiv, ih]

omit [MetricSpace X] in
private theorem subdiv_end (x y : X) (m : ℕ → X → X → X) (n : ℕ) :
    subdiv x y m n (2 ^ n) = y := by
  induction n with
  | zero => simp [subdiv]
  | succ n ih => simp [subdiv, pow_succ, ih]

/-- **Curves by repeated subdivision.** Let `L n ≤ C` and suppose that in step `n` every pair of
points at distance at most `L n / 2 ^ n` has a point at distance at most `L (n + 1) / 2 ^ (n + 1)`
from both. In a complete space two points at distance at most `L 0` are then the values at `0` and
`1` of a curve that is `C`-Lipschitz on `[0, ∞)`. -/
theorem exists_lipschitz_curve_of_halving [CompleteSpace X] {L : ℕ → ℝ} {C : ℝ}
    (hL : ∀ n, L n ≤ C) (hL0 : ∀ n, 0 ≤ L n)
    (h : ∀ n (u v : X), dist u v ≤ L n / 2 ^ n →
      ∃ w, dist u w ≤ L (n + 1) / 2 ^ (n + 1) ∧ dist w v ≤ L (n + 1) / 2 ^ (n + 1))
    {x y : X} (hxy : dist x y ≤ L 0) :
    ∃ γ : ℝ → X, γ 0 = x ∧ γ 1 = y ∧
      ∀ s, 0 ≤ s → ∀ t, 0 ≤ t → dist (γ s) (γ t) ≤ C * |s - t| := by
  classical
  have hC : 0 ≤ C := (hL0 0).trans (hL 0)
  choose! m hm₁ hm₂ using h
  set f := subdiv x y m with hf
  have hstep (n k : ℕ) : dist (f n k) (f n (k + 1)) ≤ L n / 2 ^ n := by
    induction n generalizing k with
    | zero =>
      rcases k.eq_zero_or_pos with rfl | hk
      · simpa [f, subdiv] using hxy
      · simpa [f, subdiv, hk.ne'] using hL0 0
    | succ n ih =>
      rcases k.even_or_odd' with ⟨j, rfl | rfl⟩
      · have e1 : (2 * j) % 2 = 0 := by omega
        have e2 : (2 * j + 1) % 2 ≠ 0 := by omega
        have e3 : (2 * j) / 2 = j := by omega
        have e4 : (2 * j + 1) / 2 = j := by omega
        simp only [f, subdiv, e1, e2, e3, e4, ite_true, ite_false]
        exact hm₁ n _ _ (ih j)
      · have e1 : (2 * j + 1 + 1) % 2 = 0 := by omega
        have e2 : (2 * j + 1) % 2 ≠ 0 := by omega
        have e3 : (2 * j + 1 + 1) / 2 = j + 1 := by omega
        have e4 : (2 * j + 1) / 2 = j := by omega
        simp only [f, subdiv, e1, e2, e3, e4, ite_true, ite_false]
        exact hm₂ n _ _ (ih j)
  have hchain (n k l : ℕ) (hkl : k ≤ l) : dist (f n k) (f n l) ≤ C / 2 ^ n * ((l : ℝ) - k) := by
    induction l, hkl using Nat.le_induction with
    | base => simp
    | succ l _ ih =>
      have h1 := (hstep n l).trans (div_le_div_of_nonneg_right (hL n)
        (by positivity : (0 : ℝ) ≤ 2 ^ n))
      push_cast
      linarith [dist_triangle (f n k) (f n l) (f n (l + 1))]
  let g (n : ℕ) (t : ℝ) : X := f n ⌊2 ^ n * t⌋₊
  have hg (n : ℕ) {t : ℝ} (ht : 0 ≤ t) : dist (g n t) (g (n + 1) t) ≤ C / 2 / 2 ^ n := by
    have e0 : ⌊(2 : ℝ) ^ (n + 1) * t⌋₊ / 2 = ⌊(2 : ℝ) ^ n * t⌋₊ := by
      rw [show (2 : ℝ) ^ (n + 1) * t = 2 ^ n * t * (2 : ℕ) by push_cast; ring]
      exact Nat.mul_cast_floor_div_cancel two_ne_zero _
    have hC2 : C / 2 / 2 ^ n = C / 2 ^ (n + 1) := by rw [pow_succ]; field_simp
    simp only [g]
    rcases (⌊(2 : ℝ) ^ (n + 1) * t⌋₊).even_or_odd' with ⟨j, hj | hj⟩
    · have : f (n + 1) ⌊(2 : ℝ) ^ (n + 1) * t⌋₊ = f n ⌊(2 : ℝ) ^ n * t⌋₊ := by
        have e1 : ⌊(2 : ℝ) ^ (n + 1) * t⌋₊ % 2 = 0 := by omega
        simp only [f, subdiv, e1, ite_true, e0]
      rw [this, dist_self]
      positivity
    · have : f (n + 1) ⌊(2 : ℝ) ^ (n + 1) * t⌋₊ =
          m n (f n ⌊(2 : ℝ) ^ n * t⌋₊) (f n (⌊(2 : ℝ) ^ n * t⌋₊ + 1)) := by
        have e1 : ⌊(2 : ℝ) ^ (n + 1) * t⌋₊ % 2 ≠ 0 := by omega
        simp only [f, subdiv, e1, ite_false, e0]
      rw [this, hC2]
      exact (hm₁ n _ _ (hstep n _)).trans (div_le_div_of_nonneg_right (hL _) (by positivity))
  have hlim (t : ℝ) : ∃ p, 0 ≤ t → Tendsto (fun n => g n t) atTop (𝓝 p) := by
    by_cases ht : 0 ≤ t
    · obtain ⟨p, hp⟩ := cauchySeq_tendsto_of_complete
        (cauchySeq_of_le_geometric_two (f := fun n => g n t) (C := C) fun n => hg n ht)
      exact ⟨p, fun _ => hp⟩
    · exact ⟨x, fun h => (ht h).elim⟩
  choose γ hγ using hlim
  have hpow : Tendsto (fun n : ℕ => C / 2 ^ n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  refine ⟨γ, ?_, ?_, ?_⟩
  · refine tendsto_nhds_unique (hγ 0 le_rfl) ?_
    simp only [g, mul_zero, Nat.floor_zero, hf, subdiv_zero]
    exact tendsto_const_nhds
  · refine tendsto_nhds_unique (hγ 1 zero_le_one) ?_
    have e (n : ℕ) : ⌊(2 : ℝ) ^ n * 1⌋₊ = 2 ^ n := by
      rw [mul_one]; exact_mod_cast Nat.floor_natCast (R := ℝ) (2 ^ n)
    simp only [g, e, hf, subdiv_end]
    exact tendsto_const_nhds
  · have key (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) : dist (γ s) (γ t) ≤ C * |s - t| := by
      have hlim2 : Tendsto (fun n : ℕ => C * |s - t| + C / 2 ^ n) atTop (𝓝 (C * |s - t|)) := by
        simpa using tendsto_const_nhds.add hpow
      refine le_of_tendsto_of_tendsto' ((hγ s hs).dist (hγ t (hs.trans hst))) hlim2 fun n => ?_
      have h2 : (0 : ℝ) < 2 ^ n := by positivity
      have hfl : ⌊(2 : ℝ) ^ n * s⌋₊ ≤ ⌊(2 : ℝ) ^ n * t⌋₊ :=
        Nat.floor_le_floor (mul_le_mul_of_nonneg_left hst h2.le)
      refine (hchain n _ _ hfl).trans ?_
      have h3 := Nat.floor_le (mul_nonneg h2.le (hs.trans hst))
      have h4 := Nat.lt_floor_add_one ((2 : ℝ) ^ n * s)
      have h5 : (⌊(2 : ℝ) ^ n * t⌋₊ : ℝ) - ⌊(2 : ℝ) ^ n * s⌋₊ ≤ 2 ^ n * |s - t| + 1 := by
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hst)]
        linarith
      calc C / 2 ^ n * ((⌊(2 : ℝ) ^ n * t⌋₊ : ℝ) - ⌊(2 : ℝ) ^ n * s⌋₊)
          ≤ C / 2 ^ n * (2 ^ n * |s - t| + 1) := mul_le_mul_of_nonneg_left h5 (by positivity)
        _ = C * |s - t| + C / 2 ^ n := by field_simp
    intro s hs t ht
    rcases le_total s t with hst | hst
    · exact key s t hs hst
    · rw [dist_comm, abs_sub_comm]
      exact key t s ht hst

end Halving

/-! ### Geodesic spaces -/

section Geodesic

variable {X : Type*}

/-- A geodesic segment at time `1 / 2` is a midpoint. -/
theorem _root_.TauCeti.IsGeodesicSegment.dist_half [PseudoMetricSpace X] {γ : ℝ → X} {x y : X}
    (h : IsGeodesicSegment γ x y) :
    dist x (γ (1 / 2)) = dist x y / 2 ∧ dist (γ (1 / 2)) y = dist x y / 2 := by
  have h2 : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  rw [h.dist_source_apply h2, h.dist_apply_target h2]
  constructor <;> ring

/-- Two points of a geodesic space have a midpoint. -/
theorem exists_midpoint [PseudoMetricSpace X] [IsGeodesicSpace X] (x y : X) :
    ∃ m, dist x m = dist x y / 2 ∧ dist m y = dist x y / 2 := by
  obtain ⟨γ, hγ⟩ := IsGeodesicSpace.exists_isGeodesicSegment x y
  exact ⟨_, hγ.dist_half⟩

/-- A curve that is `dist x y`-Lipschitz on `[0, 1]` and runs from `x` to `y` is a geodesic
segment. -/
theorem isGeodesicSegment_of_dist_le_mul_abs [PseudoMetricSpace X] {γ : ℝ → X} {x y : X}
    (h0 : γ 0 = x) (h1 : γ 1 = y)
    (h : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, dist (γ s) (γ t) ≤ dist x y * |s - t|) :
    IsGeodesicSegment γ x y :=
  isGeodesicSegment_of_dist_le h0 h1 fun s hs t ht hst => by
    have := h s hs t ht
    rwa [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hst), mul_comm] at this

/-- **A complete metric space in which any two points have a midpoint is a geodesic space**
(D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Theorem 2.4.16). It is enough
to have a point `m` with `d(x, m) ≤ d(x, y) / 2` and `d(m, y) ≤ d(x, y) / 2`. -/
theorem isGeodesicSpace_of_exists_midpoint [MetricSpace X] [CompleteSpace X]
    (h : ∀ x y : X, ∃ m, dist x m ≤ dist x y / 2 ∧ dist m y ≤ dist x y / 2) :
    IsGeodesicSpace X where
  exists_isGeodesicSegment x y := by
    obtain ⟨γ, h0, h1, hγ⟩ := exists_lipschitz_curve_of_halving (L := fun _ => dist x y)
      (C := dist x y) (fun _ => le_rfl) (fun _ => dist_nonneg) (fun n u v huv => by
        obtain ⟨m, hm₁, hm₂⟩ := h u v
        have : dist u v / 2 ≤ dist x y / 2 ^ (n + 1) := by
          rw [pow_succ, ← div_div]
          exact div_le_div_of_nonneg_right huv zero_le_two
        exact ⟨m, hm₁.trans this, hm₂.trans this⟩) (le_refl (dist x y))
    exact ⟨γ, isGeodesicSegment_of_dist_le_mul_abs h0 h1 fun s hs t ht => hγ s hs.1 t ht.1⟩

/-- A complete metric space is a geodesic space if and only if any two points have a midpoint. -/
theorem isGeodesicSpace_iff_exists_midpoint [MetricSpace X] [CompleteSpace X] :
    IsGeodesicSpace X ↔ ∀ x y : X, ∃ m, dist x m = dist x y / 2 ∧ dist m y = dist x y / 2 :=
  ⟨fun _ => exists_midpoint, fun h => isGeodesicSpace_of_exists_midpoint fun x y =>
    (h x y).imp fun _ hm => ⟨hm.1.le, hm.2.le⟩⟩

end Geodesic

/-! ### Length spaces -/

section Length

variable {X : Type*} [MetricSpace X]

/-- A curve that is `C`-Lipschitz on `[0, 1]` has length at most `C`. -/
theorem eVariationOn_le_ofReal {γ : ℝ → X} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, dist (γ s) (γ t) ≤ C * |s - t|) :
    eVariationOn γ (Icc 0 1) ≤ ENNReal.ofReal C := by
  have hL : LipschitzOnWith C.toNNReal γ (Icc 0 1) :=
    LipschitzOnWith.of_dist_le_mul fun s hs t ht => by
      rw [Real.coe_toNNReal _ hC, Real.dist_eq]
      exact h s hs t ht
  have h' := hL.comp_eVariationOn_le (g := id) (s := Icc (0 : ℝ) 1) fun _ ht => ht
  rw [eVariationOn_id_Icc] at h'
  simpa [ENNReal.ofReal] using h'

/-- A metric space is a length space if for every `r > dist x y` there is a curve from `x` to `y`
that is `r`-Lipschitz on `[0, 1]`. The converse is `TauCeti.IsLengthSpace.exists_lipschitz_path`. -/
theorem isLengthSpace_of_exists_lipschitz_curve
    (h : ∀ (x y : X) (r : ℝ), dist x y < r → ∃ γ : ℝ → X, γ 0 = x ∧ γ 1 = y ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, dist (γ s) (γ t) ≤ r * |s - t|) :
    IsLengthSpace X := by
  refine IsLengthSpace.of_exists_eVariationOn_lt fun x y c hc => ?_
  obtain ⟨q, hq, hqc⟩ := ENNReal.lt_iff_exists_real_btwn.1 hc
  rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff_of_nonneg dist_nonneg] at hqc
  obtain ⟨γ, h0, h1, hγ⟩ := h x y q hqc.1
  have hq0 : 0 ≤ q := dist_nonneg.trans hqc.1.le
  refine ⟨γ, ⟨?_, h0, h1⟩, (eVariationOn_le_ofReal hq0 hγ).trans_lt hqc.2⟩
  exact (LipschitzOnWith.of_dist_le_mul (K := q.toNNReal) fun s hs t ht => by
    rw [Real.coe_toNNReal _ hq0, Real.dist_eq]
    exact hγ s hs t ht).continuousOn

/-- In a length space the open balls of radii `r > 0` and `s > 0` about `x` and `y` meet if
`d(x, y) < r + s` (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001,
Exercise 2.4.11). -/
theorem exists_dist_lt_dist_lt [IsLengthSpace X] {x y : X} {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (h : dist x y < r + s) : ∃ z, dist x z < r ∧ dist z y < s := by
  obtain ⟨c, hc, hc'⟩ := exists_between h
  have hc0 : 0 < c := dist_nonneg.trans_lt hc
  have hrs : 0 < r + s := by positivity
  obtain ⟨f, hf0, hf1, hf⟩ := IsLengthSpace.exists_lipschitz_path hc
  have hd (a b : unitInterval) : dist (f a) (f b) ≤ c * |(a : ℝ) - b| := by
    have := hf.dist_le_mul a b
    rwa [Real.coe_toNNReal _ hc0.le, Subtype.dist_eq, Real.dist_eq] at this
  have hrI : r / (r + s) ∈ Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one hrs).2 (by linarith)⟩
  refine ⟨f ⟨r / (r + s), hrI⟩, ?_, ?_⟩
  · rw [← hf0]
    refine (hd _ _).trans_lt ?_
    simp only [Icc.coe_zero, zero_sub, abs_neg, abs_of_nonneg hrI.1]
    rw [← mul_div_assoc, div_lt_iff₀ hrs]
    nlinarith
  · rw [← hf1]
    refine (hd _ _).trans_lt ?_
    have : |r / (r + s) - 1| = s / (r + s) := by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hrI.2)]
      field_simp; ring
    simp only [Icc.coe_one, this]
    rw [← mul_div_assoc, div_lt_iff₀ hrs]
    nlinarith

/-- In a length space the closed ball of positive radius is the closure of the open ball. -/
theorem closure_ball_eq_closedBall [IsLengthSpace X] (x : X) {r : ℝ} (hr : 0 < r) :
    closure (Metric.ball x r) = Metric.closedBall x r := by
  refine subset_antisymm Metric.closure_ball_subset_closedBall fun y hy => ?_
  refine Metric.mem_closure_iff.2 fun ε hε => ?_
  rw [Metric.mem_closedBall, dist_comm] at hy
  obtain ⟨z, hz, hz'⟩ := exists_dist_lt_dist_lt hr hε (by linarith : dist x y < r + ε)
  exact ⟨z, by rwa [Metric.mem_ball, dist_comm], by rwa [dist_comm]⟩

/-- Points of a length space have approximate midpoints. -/
theorem exists_approx_midpoint [IsLengthSpace X] (x y : X) {ε : ℝ} (hε : 0 < ε) :
    ∃ m, dist x m < dist x y / 2 + ε ∧ dist m y < dist x y / 2 + ε :=
  exists_dist_lt_dist_lt (by positivity) (by positivity) (by linarith)

/-- **A complete metric space in which any two points have approximate midpoints is a length space**
(D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Theorem 2.4.16). -/
theorem isLengthSpace_of_exists_approx_midpoint [CompleteSpace X]
    (h : ∀ x y : X, ∀ ε > 0, ∃ m, dist x m ≤ dist x y / 2 + ε ∧ dist m y ≤ dist x y / 2 + ε) :
    IsLengthSpace X := by
  refine isLengthSpace_of_exists_lipschitz_curve fun x y r hr => ?_
  have hδ : 0 < r - dist x y := sub_pos.2 hr
  -- The bounds `L n = r - (r - d(x, y)) / 2 ^ n` increase from `d(x, y)` to `r`.
  obtain ⟨γ, h0, h1, hγ⟩ := exists_lipschitz_curve_of_halving (x := x) (y := y)
    (L := fun n => r - (r - dist x y) / 2 ^ n) (C := r)
    (fun n => sub_le_self _ (by positivity))
    (fun n => sub_nonneg.2 ((div_le_self hδ.le (one_le_pow₀ one_le_two)).trans
      (sub_le_self _ dist_nonneg))) (fun n u v huv => by
      obtain ⟨m, hm₁, hm₂⟩ := h u v ((r - dist x y) / 2 ^ (n + 1) / 2 ^ (n + 1)) (by positivity)
      have : dist u v / 2 + (r - dist x y) / 2 ^ (n + 1) / 2 ^ (n + 1) ≤
          (r - (r - dist x y) / 2 ^ (n + 1)) / 2 ^ (n + 1) := by
        have e : (r - (r - dist x y) / 2 ^ (n + 1)) / 2 ^ (n + 1) =
            (r - (r - dist x y) / 2 ^ n) / 2 ^ n / 2 +
              (r - dist x y) / 2 ^ (n + 1) / 2 ^ (n + 1) := by
          rw [pow_succ]; field_simp; ring
        rw [e]
        linarith
      exact ⟨m, hm₁.trans this, hm₂.trans this⟩) (by simp)
  exact ⟨γ, h0, h1, fun s hs t ht => hγ s hs.1 t ht.1⟩

/-- A complete metric space is a length space if and only if any two points have approximate
midpoints. -/
theorem isLengthSpace_iff_exists_approx_midpoint [CompleteSpace X] :
    IsLengthSpace X ↔ ∀ x y : X, ∀ ε > 0,
      ∃ m, dist x m ≤ dist x y / 2 + ε ∧ dist m y ≤ dist x y / 2 + ε :=
  ⟨fun _ x y _ hε => (exists_approx_midpoint x y hε).imp fun _ hm => ⟨hm.1.le, hm.2.le⟩,
    isLengthSpace_of_exists_approx_midpoint⟩

/-- **Chains in length spaces** (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*,
2001, Corollary 2.4.17). A complete metric space is a length space if and only if for any two
points `x`, `y` and every `ε > 0` there is a finite chain `x = z 0, …, z n = y` whose jumps are at
most `ε` and add up to less than `d(x, y) + ε`. -/
theorem isLengthSpace_iff_exists_chain [CompleteSpace X] :
    IsLengthSpace X ↔ ∀ x y : X, ∀ ε > 0, ∃ (n : ℕ) (z : ℕ → X), z 0 = x ∧ z n = y ∧
      (∀ i < n, dist (z i) (z (i + 1)) ≤ ε) ∧
      ∑ i ∈ Finset.range n, dist (z i) (z (i + 1)) < dist x y + ε := by
  constructor
  · intro _ x y ε hε
    obtain ⟨c, hc, hc'⟩ := exists_between (lt_add_of_pos_right (dist x y) hε)
    have hc0 : 0 < c := dist_nonneg.trans_lt hc
    obtain ⟨f, hf0, hf1, hf⟩ := IsLengthSpace.exists_lipschitz_path hc
    obtain ⟨n, hn⟩ := exists_nat_gt (c / ε)
    have hn0 : (0 : ℝ) < n := (by positivity : (0 : ℝ) < c / ε).trans hn
    have hn0' : n ≠ 0 := by rintro rfl; simp at hn0
    let p (i : ℕ) : unitInterval := projIcc 0 1 zero_le_one ((i : ℝ) / n)
    have hstep (i : ℕ) : dist (f (p i)) (f (p (i + 1))) ≤ c / n := by
      have h1 := hf.dist_le_mul (p i) (p (i + 1))
      rw [Real.coe_toNNReal _ hc0.le] at h1
      refine h1.trans ?_
      rw [div_eq_mul_inv]
      refine mul_le_mul_of_nonneg_left ?_ hc0.le
      refine ((LipschitzWith.projIcc zero_le_one).dist_le_mul _ _).trans ?_
      rw [NNReal.coe_one, one_mul, Real.dist_eq]
      push_cast
      rw [← sub_div, abs_div, abs_of_pos hn0]
      simp
    refine ⟨n, fun i => f (p i), ?_, ?_, fun i _ => (hstep i).trans ?_, ?_⟩
    · simp [p, projIcc_left, ← hf0]
    · simp [p, div_self hn0.ne', projIcc_right, ← hf1]
    · rw [div_le_iff₀ hn0]
      rw [div_lt_iff₀ hε] at hn
      linarith
    · refine (Finset.sum_le_card_nsmul _ _ (c / n) fun i _ => hstep i).trans_lt ?_
      rw [Finset.card_range, nsmul_eq_mul, mul_div_cancel₀ _ hn0.ne']
      exact hc'
  · intro h
    refine isLengthSpace_of_exists_approx_midpoint fun x y ε hε => ?_
    obtain ⟨n, z, h0, hn, hz, hsum⟩ := h x y ε hε
    -- Take the first point of the chain at distance at least `d(x, y) / 2` from `x`.
    have hex : ∃ i, dist x y / 2 ≤ dist x (z i) :=
      ⟨n, by rw [hn]; linarith [dist_nonneg (x := x) (y := y)]⟩
    classical
    let i := Nat.find hex
    have hi : dist x y / 2 ≤ dist x (z i) := Nat.find_spec hex
    have hin : i ≤ n := Nat.find_min' hex (by rw [hn]; linarith [dist_nonneg (x := x) (y := y)])
    have hxi : dist x (z i) ≤ dist x y / 2 + ε := by
      rcases Nat.eq_zero_or_pos i with hi0 | hi0
      · rw [hi0, h0, dist_self]; positivity
      · have h1 : dist x (z (i - 1)) < dist x y / 2 :=
          not_le.1 (Nat.find_min hex (Nat.sub_lt hi0 one_pos))
        have h2 := hz (i - 1) (by omega)
        rw [Nat.sub_add_cancel hi0] at h2
        linarith [dist_triangle x (z (i - 1)) (z i)]
    refine ⟨z i, hxi, ?_⟩
    have h1 : dist (z 0) (z i) ≤ ∑ j ∈ Finset.range i, dist (z j) (z (j + 1)) :=
      dist_le_range_sum_dist z i
    have h2 : dist (z i) (z n) ≤ ∑ j ∈ Finset.Ico i n, dist (z j) (z (j + 1)) :=
      dist_le_Ico_sum_dist z hin
    have h3 := Finset.sum_range_add_sum_Ico (fun j => dist (z j) (z (j + 1))) hin
    rw [h0] at h1
    rw [hn] at h2
    linarith

/-- **The completion of a length space is a length space** (D. Burago, Y. Burago, S. Ivanov,
*A Course in Metric Geometry*, 2001, Exercise 2.4.18). -/
instance isLengthSpace_completion [IsLengthSpace X] :
    IsLengthSpace (UniformSpace.Completion X) := by
  refine isLengthSpace_of_exists_approx_midpoint fun x y ε hε => ?_
  have hdense := UniformSpace.Completion.denseRange_coe (α := X)
  obtain ⟨a, ha⟩ := Metric.denseRange_iff.1 hdense x (ε / 4) (by positivity)
  obtain ⟨b, hb⟩ := Metric.denseRange_iff.1 hdense y (ε / 4) (by positivity)
  obtain ⟨m, hm₁, hm₂⟩ := exists_approx_midpoint a b (ε := ε / 4) (by positivity)
  rw [← UniformSpace.Completion.dist_eq] at hm₁ hm₂
  rw [← UniformSpace.Completion.dist_eq a b] at hm₁ hm₂
  have h1 := dist_triangle4 (a : UniformSpace.Completion X) x y b
  rw [dist_comm (a : UniformSpace.Completion X) x] at h1
  refine ⟨m, ?_, ?_⟩
  · linarith [dist_triangle x (a : UniformSpace.Completion X) m]
  · linarith [dist_triangle (m : UniformSpace.Completion X) b y,
      dist_comm y (b : UniformSpace.Completion X)]

end Length

end TopComb.LengthSpaces

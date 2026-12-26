module

public import PaperLib.GroupTheory.GeometricGroupTheory.RoughlyGeodesic
public import TauCeti.Topology.MetricSpace.Length
public import Mathlib.Topology.EMetricSpace.BoundedVariation

/-!
# Length spaces are roughly geodesic

In a length space any two points `x` and `y` are joined by a chain of points whose jumps are shorter
than `1` and whose number of steps is less than `dist x y + 1`. So a length space is roughly
geodesic with constant `1` (`isRoughlyGeodesicWith_one_of_isLengthSpace`), and all results on
roughly geodesic spaces hold for length spaces, whether or not shortest paths exist.

A weaker condition is enough for the lemma of Švarc and Milnor and is invariant under
quasi-isometries: a space is *large-scale geodesic* if there are constants `R`, `a`, `b` such that
any two points `x` and `y` are joined by a chain with jumps of size at most `R` and at most
`a * dist x y + b` steps (`IsLargeScaleGeodesicWith`, `IsLargeScaleGeodesic`). The notion is used by
Y. Cornulier and P. de la Harpe, *Metric geometry of locally compact groups* (2016).

## Main results

* `isRoughlyGeodesicWith_one_of_isLengthSpace`, `isRoughlyGeodesic_of_isLengthSpace`
* `isLargeScaleGeodesic_of_isRoughlyGeodesic`
* `IsQuasiIsometric.isLargeScaleGeodesic_iff`
* `isLargeScaleGeodesic_of_exists_approx_midpoint`: a space with midpoints up to a bounded error is
  large-scale geodesic.
-/

@[expose] public section

open Set Metric TauCeti

namespace TopComb.QuasiIsometries

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-! ### Length spaces -/

/-- The distance between two points of a chain is at most the sum of the jumps between them. -/
theorem dist_le_mul_of_chain {γ : ℕ → X} {n : ℕ} {R : ℝ}
    (h : ∀ i < n, dist (γ i) (γ (i + 1)) ≤ R) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ n) :
    dist (γ i) (γ j) ≤ ((j : ℝ) - i) * R := by
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ j _ ih =>
    have h1 := ih (by omega)
    have h2 := h j (by omega)
    push_cast
    linarith [dist_triangle (γ i) (γ j) (γ (j + 1))]

/-- In a length space the open balls of radii `r > 0` and `s > 0` about `x` and `y` meet if
`dist x y < r + s`. This is `LengthSpaces.exists_dist_lt_dist_lt` for pseudometric spaces. -/
private theorem exists_dist_lt_dist_lt [IsLengthSpace X] {x y : X} {r s : ℝ} (hr : 0 < r)
    (hs : 0 < s) (h : dist x y < r + s) : ∃ z, dist x z < r ∧ dist z y < s := by
  rcases lt_or_ge (dist x y) r with hxy | hxy
  · exact ⟨y, hxy, by simpa⟩
  obtain ⟨γ, hγ, hlt⟩ := IsLengthSpace.exists_eVariationOn_lt_ofReal h
  have hcont : ContinuousOn (fun t ↦ dist x (γ t)) (Icc 0 1) :=
    (continuous_const.dist continuous_id).comp_continuousOn hγ.continuousOn
  have hv : eVariationOn γ (Icc 0 1) ≠ ⊤ := (hlt.trans ENNReal.ofReal_lt_top).ne
  set v := (eVariationOn γ (Icc 0 1)).toReal with hvdef
  have hvrs : v < r + s := by
    rw [hvdef, ← ENNReal.lt_ofReal_iff_toReal_lt hv]
    exact hlt
  obtain ⟨c, hc1, hc2⟩ := exists_between (max_lt hr (by linarith : v - s < r))
  have hc0 : 0 ≤ c := (le_max_left _ _).trans hc1.le
  obtain ⟨t, ht, htc⟩ := intermediate_value_Icc zero_le_one hcont
    (show c ∈ Icc (dist x (γ 0)) (dist x (γ 1)) from
      ⟨by simpa [hγ.source] using hc0, by simpa [hγ.target] using hc2.le.trans hxy⟩)
  have h1 : edist x (γ t) + edist (γ t) y ≤ eVariationOn γ (Icc 0 1) := by
    rw [← Icc_union_Icc_eq_Icc ht.1 ht.2,
      eVariationOn.union γ (isGreatest_Icc ht.1) (isLeast_Icc ht.2)]
    refine add_le_add ?_ ?_
    · rw [← hγ.source]
      exact eVariationOn.edist_le γ (left_mem_Icc.2 ht.1) (right_mem_Icc.2 ht.1)
    · rw [← hγ.target]
      exact eVariationOn.edist_le γ (left_mem_Icc.2 ht.2) (right_mem_Icc.2 ht.2)
  have h2 : dist x (γ t) + dist (γ t) y ≤ v := by
    rw [hvdef, ← ENNReal.ofReal_le_iff_le_toReal hv, ENNReal.ofReal_add dist_nonneg dist_nonneg,
      ← edist_dist, ← edist_dist]
    exact h1
  have htc' : dist x (γ t) = c := htc
  exact ⟨γ t, by rwa [htc'], by linarith [(le_max_right _ _).trans_lt hc1]⟩

/-- In a length space two points at distance less than `n` are joined by a chain of `n` steps with
jumps shorter than `1`. -/
theorem exists_chain_of_dist_lt [IsLengthSpace X] {n : ℕ} (hn : 0 < n) {x y : X}
    (h : dist x y < n) :
    ∃ γ : ℕ → X, γ 0 = x ∧ γ n = y ∧ ∀ i < n, dist (γ i) (γ (i + 1)) < 1 := by
  induction n, hn using Nat.le_induction generalizing x with
  | base => exact ⟨fun i ↦ if i = 0 then x else y, by simp, by simp, by simpa using h⟩
  | succ n hn ih =>
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    obtain ⟨z, hxz, hzy⟩ := exists_dist_lt_dist_lt (x := x) (y := y) one_pos hn'
      (by push_cast at h; linarith)
    obtain ⟨γ, h0, h1, hγ⟩ := ih hzy
    refine ⟨fun i ↦ if i = 0 then x else γ (i - 1), by simp, by simpa using h1, fun i hi ↦ ?_⟩
    rcases i with _ | i
    · simpa [h0] using hxz
    · simpa using hγ i (by omega)

/-- **A length space is roughly geodesic**, with constant `1`: any two points `x` and `y` are joined
by a sequence `γ 0 = x, …, γ N = y` with `|(j - i) - dist (γ i) (γ j)| ≤ 1` for all `i ≤ j ≤ N`. -/
theorem isRoughlyGeodesicWith_one_of_isLengthSpace [IsLengthSpace X] :
    IsRoughlyGeodesicWith 1 X := by
  refine ⟨zero_le_one, fun x y ↦ ?_⟩
  have hlt : dist x y < (⌊dist x y⌋₊ + 1 : ℕ) := by exact_mod_cast Nat.lt_floor_add_one _
  obtain ⟨γ, h0, h1, hγ⟩ := exists_chain_of_dist_lt (Nat.succ_pos _) hlt
  refine ⟨_, γ, h0, h1, fun i j hij hj ↦ ?_⟩
  have hle : ∀ i < ⌊dist x y⌋₊ + 1, dist (γ i) (γ (i + 1)) ≤ 1 := fun i hi ↦ (hγ i hi).le
  have h2 := dist_le_mul_of_chain hle hij hj
  have h3 := dist_le_mul_of_chain hle (Nat.zero_le i) (hij.trans hj)
  have h4 := dist_le_mul_of_chain hle hj le_rfl
  have h5 : (⌊dist x y⌋₊ : ℝ) ≤ dist x y := Nat.floor_le dist_nonneg
  have h6 := dist_triangle4 (γ 0) (γ i) (γ j) (γ (⌊dist x y⌋₊ + 1))
  rw [Nat.succ_eq_add_one] at *
  rw [h0, h1] at h6
  rw [h0] at h3
  rw [h1] at h4
  push_cast at *
  rw [abs_le]
  constructor <;> linarith

/-- A length space is roughly geodesic. -/
instance isRoughlyGeodesic_of_isLengthSpace [IsLengthSpace X] : IsRoughlyGeodesic X :=
  isRoughlyGeodesicWith_one_of_isLengthSpace.isRoughlyGeodesic

/-! ### Large-scale geodesic spaces -/

/-- Any two points `x` and `y` of `X` are joined by a chain with jumps of size at most `R` and with
at most `a * dist x y + b` steps. -/
def IsLargeScaleGeodesicWith (R a b : ℝ) (X : Type*) [PseudoMetricSpace X] : Prop :=
  ∀ x y : X, ∃ (n : ℕ) (γ : ℕ → X), γ 0 = x ∧ γ n = y ∧
    (∀ i < n, dist (γ i) (γ (i + 1)) ≤ R) ∧ (n : ℝ) ≤ a * dist x y + b

/-- A space is *large-scale geodesic* if any two points `x` and `y` are joined by a chain with jumps
of bounded size whose number of steps is bounded by an affine function of `dist x y`. -/
class IsLargeScaleGeodesic (X : Type*) [PseudoMetricSpace X] : Prop where
  /-- There are constants for the size of the jumps and the number of steps. -/
  exists_isLargeScaleGeodesicWith : ∃ R a b : ℝ, IsLargeScaleGeodesicWith R a b X

theorem isLargeScaleGeodesic_iff :
    IsLargeScaleGeodesic X ↔ ∃ R a b : ℝ, IsLargeScaleGeodesicWith R a b X :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h⟩⟩

theorem IsLargeScaleGeodesicWith.isLargeScaleGeodesic {R a b : ℝ}
    (h : IsLargeScaleGeodesicWith R a b X) : IsLargeScaleGeodesic X := ⟨R, a, b, h⟩

theorem IsLargeScaleGeodesicWith.mono {R a b R' a' b' : ℝ} (h : IsLargeScaleGeodesicWith R a b X)
    (hR : R ≤ R') (ha : a ≤ a') (hb : b ≤ b') : IsLargeScaleGeodesicWith R' a' b' X := by
  intro x y
  obtain ⟨n, γ, h0, h1, h2, h3⟩ := h x y
  refine ⟨n, γ, h0, h1, fun i hi ↦ (h2 i hi).trans hR, h3.trans ?_⟩
  gcongr

/-- A roughly geodesic space is large-scale geodesic. -/
theorem IsRoughlyGeodesicWith.isLargeScaleGeodesicWith {c : ℝ} (h : IsRoughlyGeodesicWith c X) :
    IsLargeScaleGeodesicWith (1 + c) 1 c X := by
  intro x y
  obtain ⟨n, γ, h0, h1, h2⟩ := h.2 x y
  refine ⟨n, γ, h0, h1, fun i hi ↦ ?_, ?_⟩
  · have := abs_le.1 (h2 (Nat.le_succ i) hi)
    push_cast at this
    linarith [this.1]
  · have := abs_le.1 (h2 (Nat.zero_le n) le_rfl)
    rw [h0, h1] at this
    push_cast at this
    linarith [this.2]

/-- A roughly geodesic space is large-scale geodesic. -/
instance isLargeScaleGeodesic_of_isRoughlyGeodesic [h : IsRoughlyGeodesic X] :
    IsLargeScaleGeodesic X := by
  obtain ⟨c, hc⟩ := isRoughlyGeodesic_iff.1 h
  exact (IsRoughlyGeodesicWith.isLargeScaleGeodesicWith hc).isLargeScaleGeodesic

/-- The image of a large-scale geodesic space under a quasi-isometry is large-scale geodesic. -/
theorem _root_.Metric.IsQuasiIsometry.isLargeScaleGeodesic {L C : ℝ} {f : X → Y}
    (hf : IsQuasiIsometry L C f) [hX : IsLargeScaleGeodesic X] : IsLargeScaleGeodesic Y := by
  obtain ⟨R, a, b, h⟩ := hX.1
  have hL := hf.1.pos
  have hC := hf.1.nonneg
  refine ⟨L * |R| + C, |a| * L, |a| * (L * (3 * C)) + b + 2, fun y y' ↦ ?_⟩
  obtain ⟨x, hx⟩ := hf.2 y
  obtain ⟨x', hx'⟩ := hf.2 y'
  obtain ⟨n, γ, h0, h1, h2, h3⟩ := h x x'
  have hCR : C ≤ L * |R| + C := le_add_of_nonneg_left (by positivity)
  refine ⟨n + 2, fun i ↦ if i = 0 then y else if i ≤ n + 1 then f (γ (i - 1)) else y', by simp,
    by simp, fun i hi ↦ ?_, ?_⟩
  · rcases i with _ | i
    · simpa [h0, dist_comm y] using hx.trans hCR
    · rcases (Nat.lt_succ_iff.1 (by omega : i < n + 1)).eq_or_lt with rfl | hi'
      · simpa [h1] using hx'.trans hCR
      · have h4 : i + 1 ≤ n := hi'
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          Nat.add_sub_cancel, show i + 1 ≤ n + 1 by omega, show i + 1 + 1 ≤ n + 1 by omega]
        refine (hf.1.dist_le _ _).trans ?_
        have := (h2 i hi').trans (le_abs_self R)
        gcongr
  · have h5 : dist x x' ≤ L * (dist y y' + 3 * C) := by
      have h6 := hf.1.le_dist x x'
      have h7 := dist_triangle4 (f x) y y' (f x')
      rw [dist_comm y'] at h7
      have h8 : L⁻¹ * dist x x' ≤ dist y y' + 3 * C := by linarith
      rwa [inv_mul_le_iff₀ hL] at h8
    have h9 : a * dist x x' ≤ |a| * (L * (dist y y' + 3 * C)) := by
      have := le_abs_self a
      gcongr
    push_cast
    linarith

/-- Being large-scale geodesic is invariant under quasi-isometries. -/
theorem _root_.Metric.IsQuasiIsometric.isLargeScaleGeodesic_iff (h : IsQuasiIsometric X Y) :
    IsLargeScaleGeodesic X ↔ IsLargeScaleGeodesic Y := by
  obtain ⟨_, _, _, hf⟩ := h
  obtain ⟨_, hg, -, -⟩ := hf.exists_quasiInverse
  exact ⟨fun _ ↦ hf.isLargeScaleGeodesic, fun _ ↦ hg.isLargeScaleGeodesic⟩

/-- Chains by repeated bisection: if any two points have a midpoint up to the error `C`, then `x`
and `y` are joined by a chain of `2 ^ k` steps with jumps at most `dist x y / 2 ^ k + 2 * C`. -/
theorem exists_chain_of_exists_approx_midpoint {C : ℝ}
    (h : ∀ x y : X, ∃ z, dist x z ≤ dist x y / 2 + C ∧ dist z y ≤ dist x y / 2 + C) (k : ℕ)
    (x y : X) : ∃ γ : ℕ → X, γ 0 = x ∧ γ (2 ^ k) = y ∧
      ∀ i < 2 ^ k, dist (γ i) (γ (i + 1)) ≤ dist x y / 2 ^ k + 2 * C := by
  have hC : 0 ≤ C := by
    obtain ⟨z, hz, -⟩ := h x x
    simpa using dist_nonneg.trans hz
  suffices H : ∃ γ : ℕ → X, γ 0 = x ∧ γ (2 ^ k) = y ∧ ∀ i < 2 ^ k,
      dist (γ i) (γ (i + 1)) ≤ dist x y / 2 ^ k + 2 * C * (1 - 1 / 2 ^ k) by
    obtain ⟨γ, h0, h1, h2⟩ := H
    refine ⟨γ, h0, h1, fun i hi ↦ (h2 i hi).trans ?_⟩
    have : 0 ≤ 2 * C * (1 / 2 ^ k) := by positivity
    linarith
  induction k generalizing x y with
  | zero => exact ⟨fun i ↦ if i = 0 then x else y, by simp, by simp, by simp⟩
  | succ k ih =>
    obtain ⟨z, h1, h2⟩ := h x y
    obtain ⟨α, a0, a1, ha⟩ := ih x z
    obtain ⟨β, b0, b1, hb⟩ := ih z y
    have key {d : ℝ} (hd : d ≤ dist x y / 2 + C) :
        d / 2 ^ k + 2 * C * (1 - 1 / 2 ^ k) ≤
          dist x y / 2 ^ (k + 1) + 2 * C * (1 - 1 / 2 ^ (k + 1)) := by
      have h3 : d / 2 ^ k ≤ (dist x y / 2 + C) / 2 ^ k := by gcongr
      have e : (dist x y / 2 + C) / 2 ^ k + 2 * C * (1 - 1 / 2 ^ k) =
          dist x y / 2 ^ (k + 1) + 2 * C * (1 - 1 / 2 ^ (k + 1)) := by
        rw [pow_succ]; field_simp; ring
      linarith
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
    refine ⟨fun i ↦ if i ≤ 2 ^ k then α i else β (i - 2 ^ k), by simp [a0], ?_, fun i hi ↦ ?_⟩
    · have h3 : ¬ 2 ^ k + 2 ^ k ≤ 2 ^ k := by have := Nat.two_pow_pos k; omega
      simp only [hpow, ite_eq_right h3, Nat.add_sub_cancel, b1]
    · rcases lt_trichotomy i (2 ^ k) with hi' | rfl | hi'
      · have h4 : i + 1 ≤ 2 ^ k := hi'
        simpa only [hi'.le, h4, ↓reduceIte] using (ha i hi').trans (key h1)
      · simpa [a1, b0] using (hb 0 (Nat.two_pow_pos k)).trans (key h2)
      · have h4 : ¬ i ≤ 2 ^ k := by omega
        have h5 : ¬ i + 1 ≤ 2 ^ k := by omega
        simp only [h4, h5, ↓reduceIte, show i + 1 - 2 ^ k = i - 2 ^ k + 1 by omega]
        exact (hb _ (by omega)).trans (key h2)

/-- A space in which any two points have a midpoint up to a bounded error is large-scale
geodesic. -/
theorem isLargeScaleGeodesicWith_of_exists_approx_midpoint {C : ℝ}
    (h : ∀ x y : X, ∃ z, dist x z ≤ dist x y / 2 + C ∧ dist z y ≤ dist x y / 2 + C) :
    IsLargeScaleGeodesicWith (1 + 2 * C) 2 1 X := by
  intro x y
  obtain ⟨k, hk1, hk2⟩ : ∃ k : ℕ, dist x y ≤ 2 ^ k ∧ (2 : ℝ) ^ k ≤ 2 * dist x y + 1 := by
    rcases le_or_gt (dist x y) 1 with h1 | h1
    · exact ⟨0, by simpa, by simp⟩
    · obtain ⟨k, hk1, hk2⟩ := exists_nat_pow_near h1.le (one_lt_two (α := ℝ))
      exact ⟨k + 1, hk2.le, by rw [pow_succ]; linarith⟩
  obtain ⟨γ, h0, h1, h2⟩ := exists_chain_of_exists_approx_midpoint h k x y
  refine ⟨2 ^ k, γ, h0, h1, fun i hi ↦ (h2 i hi).trans ?_, by push_cast; exact hk2⟩
  have : dist x y / 2 ^ k ≤ 1 := (div_le_one (by positivity)).2 hk1
  linarith

/-- A space in which any two points have a midpoint up to a bounded error is large-scale
geodesic. -/
theorem isLargeScaleGeodesic_of_exists_approx_midpoint {C : ℝ}
    (h : ∀ x y : X, ∃ z, dist x z ≤ dist x y / 2 + C ∧ dist z y ≤ dist x y / 2 + C) :
    IsLargeScaleGeodesic X :=
  (isLargeScaleGeodesicWith_of_exists_approx_midpoint h).isLargeScaleGeodesic

end TopComb.QuasiIsometries

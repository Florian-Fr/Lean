module

public import TopComb.GromovHyperbolic.ThinTriangles
public import Mathlib.Topology.EMetricSpace.VariationOnFromTo
import Mathlib.Tactic.FieldSimp

/-!
# Curves that avoid a ball are long

Let `X` be a `δ`-hyperbolic space (`Metric.IsGromovHyperbolicWith δ X`), and let `γ` be a curve of
length `L` that stays at distance at least `R` from a point `p`. Then the Gromov product of its
endpoints at `p` is at least `R - L / 2 ^ (m + 1) - m δ` for every `m`
(`IsGromovHyperbolicWith.le_gromovProduct_of_curve`). If the endpoints `b` and `c` have distance `R`
from `p`, this says that `dist b c ≤ L / 2 ^ m + 2 m δ`
(`IsGromovHyperbolicWith.dist_le_of_curve`): the length of the curve is at least exponential in the
distance of its endpoints. For the proof halve the curve `m` times.

`IsGromovHyperbolicWith.dist_le_div_mul_of_curve` and `HasThinTriangles.dist_le_div_mul_of_curve`
are the consequences `dist b c ≤ (3 / k) L` and `dist b c ≤ (7 / k) L` for `L ≥ R ≥ k ^ 2 δ`, for
the two definitions of hyperbolicity. See Lemma 8.4.22 of D. Burago,
Y. Burago, S. Ivanov, *A Course in Metric Geometry* (2001).
-/

@[expose] public section

open Set Metric TauCeti

namespace TopComb.GromovHyperbolic

variable {X : Type*} [PseudoMetricSpace X] {γ : ℝ → X} {a b δ L R : ℝ} {p : X}

/-- **The length of a rectifiable curve as a function of the endpoint**: a continuous monotone
function `ℓ` on `[a, b]` with `ℓ a = 0`, such that the part of the curve on `[s, t]` has length
`ℓ t - ℓ s`. -/
theorem exists_length_function (hγ : ContinuousOn γ (Icc a b))
    (hv : eVariationOn γ (Icc a b) ≠ ⊤) :
    ∃ ℓ : ℝ → ℝ, ContinuousOn ℓ (Icc a b) ∧ MonotoneOn ℓ (Icc a b) ∧ ℓ a = 0 ∧
      ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t →
        eVariationOn γ (Icc s t) = ENNReal.ofReal (ℓ t - ℓ s) := by
  rcases lt_or_ge b a with hab | hab
  · refine ⟨fun _ ↦ 0, continuousOn_const, fun _ _ _ _ _ ↦ le_rfl, rfl, fun s hs ↦ ?_⟩
    exact absurd (hs.1.trans hs.2) hab.not_ge
  have ha : a ∈ Icc a b := left_mem_Icc.2 hab
  have hb : BoundedVariationOn γ (Icc a b) := hv
  have hl : LocallyBoundedVariationOn γ (Icc a b) := hb.locallyBoundedVariationOn
  refine ⟨variationOnFromTo γ (Icc a b) a,
    fun t ht ↦ (hb.continuousWithinAt_variationOnFromTo_iff ha ht).2 (hγ t ht),
    variationOnFromTo.monotoneOn hl ha, variationOnFromTo.self _ _ _, fun s hs t ht hst ↦ ?_⟩
  have h1 := variationOnFromTo.add hl ha hs ht
  rw [← h1, add_sub_cancel_left, variationOnFromTo.eq_of_le _ _ hst,
    inter_eq_right.2 (Icc_subset_Icc hs.1 ht.2), ENNReal.ofReal_toReal]
  exact ne_top_of_le_ne_top hv (eVariationOn.mono _ (Icc_subset_Icc hs.1 ht.2))

/-- The distance of two points of a curve is at most the length of the part between them. -/
theorem dist_le_of_eVariationOn_le (hab : a ≤ b) (hL : 0 ≤ L)
    (h : eVariationOn γ (Icc a b) ≤ ENNReal.ofReal L) : dist (γ a) (γ b) ≤ L := by
  rw [← ENNReal.ofReal_le_ofReal_iff hL, ← edist_dist]
  exact (eVariationOn.edist_le γ (left_mem_Icc.2 hab) (right_mem_Icc.2 hab)).trans h

/-- **A curve of length `L` outside the ball of radius `R` about `p`**: the Gromov product at `p` of
its endpoints is at least `R - L / 2 ^ (m + 1) - m δ`, for every `m`. -/
theorem _root_.Metric.IsGromovHyperbolicWith.le_gromovProduct_of_curve
    (h : IsGromovHyperbolicWith δ X) (hab : a ≤ b) (hγ : ContinuousOn γ (Icc a b))
    (hL : 0 ≤ L) (hlen : eVariationOn γ (Icc a b) ≤ ENNReal.ofReal L)
    (hR : ∀ t ∈ Icc a b, R ≤ dist p (γ t)) (m : ℕ) :
    R - L / 2 ^ (m + 1) - m * δ ≤ gromovProduct p (γ a) (γ b) := by
  obtain ⟨ℓ, hℓ, hmono, -, hvar⟩ := exists_length_function hγ
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hlen)
  have hdist : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t → dist (γ s) (γ t) ≤ ℓ t - ℓ s :=
    fun s hs t ht hst ↦ dist_le_of_eVariationOn_le hst (sub_nonneg.2 (hmono hs ht hst))
      (hvar s hs t ht hst).le
  -- The statement for parts of the curve, by halving.
  have key : ∀ m : ℕ, ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t →
      R - (ℓ t - ℓ s) / 2 ^ (m + 1) - m * δ ≤ gromovProduct p (γ s) (γ t) := by
    intro m
    induction m with
    | zero =>
      intro s hs t ht hst
      rw [gromovProduct_eq]
      simp only [zero_add, pow_one, CharP.cast_eq_zero, zero_mul, sub_zero]
      linarith [hR s hs, hR t ht, hdist s hs t ht hst]
    | succ m ih =>
      intro s hs t ht hst
      have hsub : Icc s t ⊆ Icc a b := Icc_subset_Icc hs.1 ht.2
      have hle := hmono hs ht hst
      obtain ⟨u, hu, hu'⟩ := intermediate_value_Icc hst (hℓ.mono hsub)
        (show (ℓ s + ℓ t) / 2 ∈ Icc (ℓ s) (ℓ t) from ⟨by linarith, by linarith⟩)
      have h1 := ih s hs u (hsub hu) hu.1
      have h2 := ih u (hsub hu) t ht hu.2
      have h3 := h.le_gromovProduct p (γ s) (γ u) (γ t)
      have h4 : (ℓ u - ℓ s) / 2 ^ (m + 1) = (ℓ t - ℓ s) / 2 ^ (m + 1 + 1) := by
        rw [hu', pow_succ (2 : ℝ) (m + 1)]
        field_simp
        ring
      have h5 : (ℓ t - ℓ u) / 2 ^ (m + 1) = (ℓ t - ℓ s) / 2 ^ (m + 1 + 1) := by
        rw [hu', pow_succ (2 : ℝ) (m + 1)]
        field_simp
        ring
      rw [h4] at h1
      rw [h5] at h2
      push_cast
      linarith [le_min h1 h2]
  refine le_trans ?_ (key m a (left_mem_Icc.2 hab) b (right_mem_Icc.2 hab) hab)
  have h1 : ℓ b - ℓ a ≤ L := by
    rw [← ENNReal.ofReal_le_ofReal_iff hL,
      ← hvar a (left_mem_Icc.2 hab) b (right_mem_Icc.2 hab) hab]
    exact hlen
  gcongr

/-- **A curve outside a ball is long**: if the curve `γ` of length at most `L` connects two points
of the sphere of radius `R` about `p` and does not enter the ball, then the distance of its
endpoints is at most `L / 2 ^ m + 2 m δ`, for every `m`. -/
theorem _root_.Metric.IsGromovHyperbolicWith.dist_le_of_curve
    (h : IsGromovHyperbolicWith δ X) (hab : a ≤ b) (hγ : ContinuousOn γ (Icc a b))
    (hL : 0 ≤ L) (hlen : eVariationOn γ (Icc a b) ≤ ENNReal.ofReal L)
    (hR : ∀ t ∈ Icc a b, R ≤ dist p (γ t)) (ha : dist p (γ a) = R) (hb : dist p (γ b) = R) (m : ℕ) :
    dist (γ a) (γ b) ≤ L / 2 ^ m + 2 * m * δ := by
  have h1 := h.le_gromovProduct_of_curve hab hγ hL hlen hR m
  rw [gromovProduct_eq, ha, hb] at h1
  have h2 : L / 2 ^ (m + 1) * 2 = L / 2 ^ m := by
    rw [pow_succ]
    field_simp
  linarith

/-- **Curves outside large balls**: if `γ` is a curve of length at most `L` outside the ball of
radius `R` about `p`, with endpoints on the sphere, and `L ≥ R ≥ k ^ 2 δ`, then the distance of the
endpoints is at most `(3 / k) L`. -/
theorem _root_.Metric.IsGromovHyperbolicWith.dist_le_div_mul_of_curve
    (h : IsGromovHyperbolicWith δ X) (hab : a ≤ b) (hγ : ContinuousOn γ (Icc a b))
    (hlen : eVariationOn γ (Icc a b) ≤ ENNReal.ofReal L)
    (hR : ∀ t ∈ Icc a b, R ≤ dist p (γ t)) (ha : dist p (γ a) = R) (hb : dist p (γ b) = R)
    {k : ℕ} (hk : 0 < k) (hLR : R ≤ L) (hkR : k ^ 2 * δ ≤ R) :
    dist (γ a) (γ b) ≤ 3 / k * L := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hL : 0 ≤ L := (ha ▸ dist_nonneg : 0 ≤ R).trans hLR
  refine (h.dist_le_of_curve hab hγ hL hlen hR ha hb k).trans ?_
  have h1 : L / 2 ^ k ≤ L / k := by
    gcongr
    exact_mod_cast Nat.lt_two_pow_self.le
  have h2 : 2 * k * δ ≤ 2 / k * L := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hk']
    linarith
  calc L / 2 ^ k + 2 * k * δ ≤ L / k + 2 / k * L := add_le_add h1 h2
    _ = 3 / k * L := by ring

/-- **Curves outside large balls, in spaces with thin triangles**: if `L ≥ R ≥ k ^ 2 δ`, then the
distance of the endpoints is at most `(7 / k) L`. In Lemma 8.4.22 of D. Burago, Y. Burago, S.
Ivanov, *A Course in Metric Geometry* (2001) the constant is `10 / k`. -/
theorem HasThinTriangles.dist_le_div_mul_of_curve [IsGeodesicSpace X]
    (h : HasThinTriangles δ X) (hab : a ≤ b) (hγ : ContinuousOn γ (Icc a b))
    (hlen : eVariationOn γ (Icc a b) ≤ ENNReal.ofReal L)
    (hR : ∀ t ∈ Icc a b, R ≤ dist p (γ t)) (ha : dist p (γ a) = R) (hb : dist p (γ b) = R)
    {k : ℕ} (hk : 0 < k) (hLR : R ≤ L) (hkR : k ^ 2 * δ ≤ R) :
    dist (γ a) (γ b) ≤ 7 / k * L := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hL : 0 ≤ L := (ha ▸ dist_nonneg : 0 ≤ R).trans hLR
  refine (h.isGromovHyperbolicWith.dist_le_of_curve hab hγ hL hlen hR ha hb k).trans ?_
  have h1 : L / 2 ^ k ≤ L / k := by
    gcongr
    exact_mod_cast Nat.lt_two_pow_self.le
  have h2 : 2 * k * (3 * δ) ≤ 6 / k * L := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hk']
    linarith
  calc L / 2 ^ k + 2 * k * (3 * δ) ≤ L / k + 6 / k * L := add_le_add h1 h2
    _ = 7 / k * L := by ring

end TopComb.GromovHyperbolic

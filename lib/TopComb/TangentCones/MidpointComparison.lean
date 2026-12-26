module

public import TopComb.TangentCones.ModelSides
public import TopComb.LengthSpaces.AngleBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Triangle comparison from midpoints

The triangle comparison for curvature at most `κ` follows from the comparison for the medians.

* `nonpos_of_forall_exists_midpoint`: a maximum principle. Let `w` be continuous on `[0, L]` with
  `√κ * L < π` and `w ≤ 0` at both ends. If every interior point `t` is the centre of an interval
  `[t - s, t + s]` with `cs κ s * w t ≤ (w (t - s) + w (t + s)) / 2`, then `w ≤ 0`.
* `dist_le_cevianDist_of_midpoint`: the comparison for one triangle.
* `isCATOn_of_midpoint`: the criterion for a set.
-/

@[expose] public section

open Real Set Filter TauCeti TopComb.LengthSpaces
open scoped Topology

namespace TopComb.TangentCones

variable {κ L a b t s : ℝ}

/-! ### A maximum principle -/

private theorem cs_pos_of_abs (h : √κ * |t| < π / 2) : 0 < curvatureCosine κ t := by
  rcases abs_choice t with h0 | h0
  · rw [← h0]; exact cs_pos (abs_nonneg t) h
  · have := cs_pos (abs_nonneg t) h
    rwa [h0, curvatureCosine_neg] at this

/-- **A maximum principle** for functions that satisfy `w'' ≥ -κ w` in the sense of means. -/
theorem nonpos_of_forall_exists_midpoint {w : ℝ → ℝ} (hL : √κ * L < π)
    (hw : ContinuousOn w (Icc 0 L)) (h0 : w 0 ≤ 0) (h1 : w L ≤ 0)
    (h : ∀ t ∈ Ioo 0 L, ∃ s > 0, s ≤ t ∧ t + s ≤ L ∧
      curvatureCosine κ s * w t ≤ (w (t - s) + w (t + s)) / 2) (ht : t ∈ Icc 0 L) : w t ≤ 0 := by
  let φ : ℝ → ℝ := fun t => curvatureCosine κ (t - L / 2)
  have hφ {t : ℝ} (ht : t ∈ Icc 0 L) : 0 < φ t := by
    refine cs_pos_of_abs ?_
    have h2 : |t - L / 2| ≤ L / 2 := abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
    linarith [mul_le_mul_of_nonneg_left h2 (sqrt_nonneg κ)]
  have hφc : Continuous φ := (contDiff_curvatureCosine κ).continuous.comp (by fun_prop)
  set g : ℝ → ℝ := fun t => w t / φ t with hg
  have hgc : ContinuousOn g (Icc 0 L) :=
    hw.div hφc.continuousOn fun t ht => (hφ ht).ne'
  obtain ⟨u, hu, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨t, ht⟩ hgc
  suffices hle : g u ≤ 0 by
    have h2 : g t ≤ 0 := (hmax ht : g t ≤ g u).trans hle
    have h3 := mul_nonpos_of_nonpos_of_nonneg h2 (hφ ht).le
    rwa [hg, div_mul_cancel₀ _ (hφ ht).ne'] at h3
  by_contra! hpos
  -- the first maximum
  have hZ : IsCompact (Icc 0 L ∩ g ⁻¹' {g u}) := isCompact_Icc.of_isClosed_subset
    (hgc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  obtain ⟨v, ⟨hv, hgv⟩, hmin⟩ := hZ.exists_isLeast ⟨u, hu, rfl⟩
  have hgv : g v = g u := hgv
  have hw' {t : ℝ} (ht : t ∈ Icc 0 L) : w t = g t * φ t := (div_mul_cancel₀ _ (hφ ht).ne').symm
  have hne {t : ℝ} (ht : t ∈ Icc 0 L) (h2 : w t ≤ 0) : v ≠ t := fun e => by
    have := mul_pos (hgv ▸ hpos) (hφ hv)
    rw [← hw' hv, e] at this
    linarith
  have hL0 : 0 ≤ L := ht.1.trans ht.2
  have hv0 : 0 < v := hv.1.lt_of_ne (hne ⟨le_rfl, hL0⟩ h0).symm
  have hvL : v < L := hv.2.lt_of_ne (hne ⟨hL0, le_rfl⟩ h1)
  obtain ⟨s, hs, h2, h3, h4⟩ := h v ⟨hv0, hvL⟩
  have m1 : v - s ∈ Icc 0 L := ⟨by linarith, by linarith⟩
  have m2 : v + s ∈ Icc 0 L := ⟨by linarith, h3⟩
  have k1 : g (v - s) < g u := lt_of_le_of_ne (hmax m1) fun e => by linarith [hmin ⟨m1, e⟩]
  have k2 : g (v + s) ≤ g u := hmax m2
  have k3 : φ (v - s) + φ (v + s) = 2 * curvatureCosine κ s * φ v := by
    simp only [φ]
    rw [show v - s - L / 2 = v - L / 2 - s by ring, show v + s - L / 2 = v - L / 2 + s by ring,
      cs_sub, cs_add]
    ring
  have k4 := mul_lt_mul_of_pos_right k1 (hφ m1)
  have k5 := mul_le_mul_of_nonneg_right k2 (hφ m2).le
  rw [hw' hv, hw' m1, hw' m2, hgv] at h4
  have k6 : g u / 2 * (φ (v - s) + φ (v + s)) = g u / 2 * (2 * curvatureCosine κ s * φ v) := by
    rw [k3]
  linarith

/-! ### The median inequality for the model -/

private theorem cs_mul_hav (κ x s : ℝ) : curvatureCosine κ s * hav κ x =
    (hav κ (x - s) + hav κ (x + s)) / 2 - hav κ s := by
  have h1 := cs_add κ (s / 2) (s / 2)
  rw [add_halves] at h1
  have h2 := curvatureCosine_sq_add_mul_curvatureSine_sq κ (x / 2)
  simp only [hav]
  rw [h1, sub_div x s, add_div x s, sn_sub, sn_add κ (x / 2)]
  linear_combination (-curvatureSine κ (s / 2) ^ 2) * h2

private theorem cs_mul_model (κ a C t s : ℝ) :
    curvatureCosine κ s * (hav κ (a - t) + curvatureSine κ a * curvatureSine κ t * C) =
      ((hav κ (a - (t - s)) + curvatureSine κ a * curvatureSine κ (t - s) * C) +
        (hav κ (a - (t + s)) + curvatureSine κ a * curvatureSine κ (t + s) * C)) / 2 -
        hav κ s := by
  rw [mul_add, cs_mul_hav, sn_sub, sn_add, show a - (t - s) = a - t + s by ring,
    show a - (t + s) = a - t - s by ring]
  ring

/-! ### Triangles -/

variable {X : Type*} [PseudoMetricSpace X] {x y z : X}

/-- **The comparison for a triangle follows from the comparison for medians**, here for the
triangles with the vertex `z` whose opposite side is a part of the side `σ`. -/
theorem dist_le_cevianDist_of_midpoint {σ : ℝ → X} (hσ : IsShortestOn σ (Icc 0 (dist x y)))
    (h0 : σ 0 = x) (h1 : σ (dist x y) = y)
    (hp : √κ * (dist x y + dist y z + dist z x) < 2 * π)
    (h : ∀ t ∈ Icc 0 (dist x y), ∀ s ≥ 0, s ≤ t → t + s ≤ dist x y → dist z (σ t) ≤
      cevianDist κ (dist z (σ (t - s))) (dist z (σ (t + s))) s s) (ht : t ∈ Icc 0 (dist x y)) :
    dist z (σ t) ≤ cevianDist κ (dist z x) (dist z y) t (dist x y - t) := by
  have hL0 : 0 ≤ dist x y := dist_nonneg
  have hT := isModelTriangle_dist hp
  have hL := hT.lt₂
  have hx {t : ℝ} (ht : t ∈ Icc 0 (dist x y)) : dist x (σ t) = t := by
    rw [← h0, hσ 0 ⟨le_rfl, hL0⟩ t ht, zero_sub, abs_neg, abs_of_nonneg ht.1]
  have hy {t : ℝ} (ht : t ∈ Icc 0 (dist x y)) : dist (σ t) y = dist x y - t := by
    conv_lhs => rw [← h1]
    rw [hσ t ht _ ⟨hL0, le_rfl⟩, abs_sub_comm, abs_of_nonneg (by linarith [ht.2])]
  have hd {t : ℝ} (ht : t ∈ Icc 0 (dist x y)) : √κ * dist z (σ t) ≤ π := by
    have e1 := dist_triangle z x (σ t)
    have e2 := dist_triangle_right z (σ t) y
    rw [hx ht] at e1
    rw [hy ht] at e2
    have := mul_le_mul_of_nonneg_left (by rw [dist_comm y z]; linarith :
      2 * dist z (σ t) ≤ dist x y + dist y z + dist z x) (sqrt_nonneg κ)
    linarith
  set C := compHav κ (dist z x) (dist x y) (dist z y)
  let g : ℝ → ℝ := fun t =>
    hav κ (dist z x - t) + curvatureSine κ (dist z x) * curvatureSine κ t * C
  have hg {t : ℝ} (ht : t ∈ Icc 0 (dist x y)) :
      hav κ (cevianDist κ (dist z x) (dist z y) t (dist x y - t)) = g t := by
    rw [IsModelTriangle.hav_cevianDist (by rwa [add_sub_cancel]) ht.1 (by linarith [ht.2]),
      add_sub_cancel]
  rw [le_cevianDist_iff_hav dist_nonneg (hd ht), hg ht, ← sub_nonpos]
  have hσc : ContinuousOn σ (Icc 0 (dist x y)) :=
    (LipschitzOnWith.of_dist_le_mul (K := 1) fun u hu v hv => by
      rw [hσ u hu v hv, NNReal.coe_one, one_mul, Real.dist_eq]).continuousOn
  refine nonpos_of_forall_exists_midpoint (w := fun t => hav κ (dist z (σ t)) - g t) hL
    (((continuous_hav κ).comp_continuousOn
      ((continuous_const.dist continuous_id).comp_continuousOn hσc)).sub
      (Continuous.continuousOn ?_)) ?_ ?_ (fun t ht => ?_) ht
  · exact ((continuous_hav κ).comp (by fun_prop)).add ((continuous_const.mul
      (contDiff_curvatureSine κ).continuous).mul continuous_const)
  · simp [g, h0]
  · have h2 := hg (t := dist x y) ⟨hL0, le_rfl⟩
    have h3 : IsModelTriangle κ (dist z x) (dist x y + 0) (dist z y) := by rwa [add_zero]
    have h4 : IsModelTriangle κ (dist z y) (0 + dist x y) (dist z x) := by
      rw [zero_add]
      exact ⟨by linarith [hT.le₃], by linarith [hT.le₂], by linarith [hT.le₁], by
        have := hT.perimeter_lt
        rwa [show dist z y + dist x y + dist z x = dist z x + dist x y + dist z y by ring]⟩
    rw [sub_self, h3.cevianDist_swap hL0 le_rfl, h4.cevianDist_zero_left_part] at h2
    simp only [h1, h2, sub_self, le_refl]
  · set s := min t (dist x y - t)
    have hs : 0 < s := lt_min ht.1 (by linarith [ht.2])
    have hst : s ≤ t := min_le_left _ _
    have hsL : t + s ≤ dist x y := by linarith [min_le_right t (dist x y - t)]
    refine ⟨s, hs, hst, hsL, ?_⟩
    have m0 : t ∈ Icc 0 (dist x y) := Ioo_subset_Icc_self ht
    have m1 : t - s ∈ Icc 0 (dist x y) := ⟨by linarith, by linarith [ht.2]⟩
    have m2 : t + s ∈ Icc 0 (dist x y) := ⟨by linarith [ht.1], hsL⟩
    have e : dist (σ (t - s)) (σ (t + s)) = s + s := by
      rw [hσ _ m1 _ m2, abs_sub_comm, abs_of_nonneg (by linarith)]; ring
    have hT' : IsModelTriangle κ (dist z (σ (t - s))) (s + s) (dist z (σ (t + s))) := by
      rw [← e]
      refine isModelTriangle_dist (lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ (sqrt_nonneg κ)) hp)
      have e1 := dist_triangle z x (σ (t - s))
      have e2 := dist_triangle_right z (σ (t + s)) y
      rw [hx m1] at e1
      rw [hy m2] at e2
      rw [e, dist_comm (σ (t + s)) z, dist_comm y z]
      linarith
    have h2 := (le_cevianDist_iff_hav dist_nonneg (hd m0)).1 (h t m0 s hs.le hst hsL)
    have hcs : 0 ≤ curvatureCosine κ s := cs_nonneg hs.le (by
      have := hT'.lt₂; linarith)
    have h3 := mul_le_mul_of_nonneg_left h2 hcs
    rw [cs_mul_hav_cevianDist hT' hs.le] at h3
    have h4 := cs_mul_model κ (dist z x) C t s
    simp only [g]
    linarith

/-- **Curvature at most `κ` from midpoints.** Let `W` contain all points between points of `U`, and
let any two points of `W` at distance less than `π / √κ` be joined by a shortest path. If the
comparison for medians holds for all triangles with vertices in `W`, the curvature on `U` is at most
`κ`. -/
theorem isCATOn_of_midpoint {X : Type*} [MetricSpace X] {U W : Set X} (hUW : U ⊆ W)
    (hW : ∀ x ∈ U, ∀ y ∈ U, ∀ m, dist x m + dist m y = dist x y → m ∈ W)
    (hγ : ∀ x ∈ W, ∀ y ∈ W, √κ * dist x y < π → ∃ γ : ℝ → X, IsGeodesicSegment γ x y)
    (h : ∀ x ∈ W, ∀ y ∈ W, ∀ z ∈ W, ∀ m, dist x m = dist x y / 2 → dist m y = dist x y / 2 →
      √κ * (dist x y + dist y z + dist z x) < 2 * π →
        dist z m ≤ cevianDist κ (dist z x) (dist z y) (dist x y / 2) (dist x y / 2)) :
    IsCATOn κ U where
  exists_isGeodesicSegment hx hy hd := hγ _ (hUW hx) _ (hUW hy) hd
  dist_le {x y z m} hx hy hz hm hp := by
    have hL := (isModelTriangle_dist hp).lt₂
    have hmW := hW x hx y hy m hm
    obtain ⟨γ₁, g1⟩ := hγ x (hUW hx) m hmW ((mul_le_mul_of_nonneg_left
      (by linarith [dist_nonneg (x := m) (y := y)]) (sqrt_nonneg κ)).trans_lt hL)
    obtain ⟨γ₂, g2⟩ := hγ m hmW y (hUW hy) ((mul_le_mul_of_nonneg_left
      (by linarith [dist_nonneg (x := x) (y := m)]) (sqrt_nonneg κ)).trans_lt hL)
    obtain ⟨σ', s1, s2, s3, s4⟩ := exists_isShortestOn_through g1 g2 hm
    let σ : ℝ → X := fun t => σ' (t - dist x m)
    have hσ : IsShortestOn σ (Icc 0 (dist x y)) := fun u hu v hv => by
      have := s1 (u - dist x m) ⟨by linarith [hu.1], by linarith [hu.2]⟩ (v - dist x m)
        ⟨by linarith [hv.1], by linarith [hv.2]⟩
      rwa [sub_sub_sub_cancel_right] at this
    have h0 : σ 0 = x := by simp only [σ, zero_sub, s3]
    have h1 : σ (dist x y) = y := by
      simp only [σ]
      rw [show dist x y - dist x m = dist m y by linarith, s4]
    have h2 : σ (dist x m) = m := by simp only [σ, sub_self, s2]
    have hmem {t : ℝ} (ht : t ∈ Icc 0 (dist x y)) :
        dist x (σ t) = t ∧ dist (σ t) y = dist x y - t := by
      have hL0 : 0 ≤ dist x y := dist_nonneg
      constructor
      · conv_lhs => rw [← h0]
        rw [hσ 0 ⟨le_rfl, hL0⟩ t ht, zero_sub, abs_neg, abs_of_nonneg ht.1]
      · conv_lhs => rw [← h1]
        rw [hσ t ht _ ⟨hL0, le_rfl⟩, abs_sub_comm, abs_of_nonneg (by linarith [ht.2])]
    have hσW {t : ℝ} (ht : t ∈ Icc 0 (dist x y)) : σ t ∈ W :=
      hW x hx y hy _ (by rw [(hmem ht).1, (hmem ht).2]; ring)
    have h3 := dist_le_cevianDist_of_midpoint (t := dist x m) hσ h0 h1 hp
      (fun t ht s hs hst hsL => ?_)
      ⟨dist_nonneg, by linarith [dist_nonneg (x := m) (y := y)]⟩
    · rwa [h2, show dist x y - dist x m = dist m y by linarith] at h3
    · have m1 : t - s ∈ Icc 0 (dist x y) := ⟨by linarith, by linarith [ht.2]⟩
      have m2 : t + s ∈ Icc 0 (dist x y) := ⟨by linarith [ht.1], hsL⟩
      have e : dist (σ (t - s)) (σ (t + s)) = s + s := by
        rw [hσ _ m1 _ m2, abs_sub_comm, abs_of_nonneg (by linarith)]; ring
      have e' : dist (σ (t - s)) (σ (t + s)) / 2 = s := by rw [e]; ring
      have h4 := h _ (hσW m1) _ (hσW m2) z (hUW hz) (σ t)
        (by rw [e', hσ _ m1 _ ht, abs_sub_comm, abs_of_nonneg (by linarith)]; ring)
        (by rw [e', hσ _ ht _ m2, abs_sub_comm, abs_of_nonneg (by linarith)]; ring) (by
          refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ (sqrt_nonneg κ)) hp
          have e1 := dist_triangle z x (σ (t - s))
          have e2 := dist_triangle_right z (σ (t + s)) y
          rw [(hmem m1).1] at e1
          rw [(hmem m2).2] at e2
          rw [e, dist_comm (σ (t + s)) z, dist_comm y z]
          linarith)
      rwa [e'] at h4

end TopComb.TangentCones

module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Convexity is a local property

A real function on an interval that is convex near every point of the interval is convex
(`convexOn_of_locally`). Continuity is not assumed: a convex function on an interval is upper
semicontinuous, also at the end points, and this is enough for the maximum principle.
-/

@[expose] public section

open Set Filter
open scoped Topology

namespace TopComb.HadamardSpaces

/-- To show that a function on an interval is convex, it is enough to compare it with its chords. -/
theorem convexOn_of_forall_lt {s : Set ℝ} (hs : s.OrdConnected) {f : ℝ → ℝ}
    (h : ∀ u ∈ s, ∀ v ∈ s, u < v → ∀ t ∈ Icc (0 : ℝ) 1,
      f (u + t * (v - u)) ≤ (1 - t) * f u + t * f v) : ConvexOn ℝ s f := by
  refine LinearOrder.convexOn_of_lt hs.convex fun x hx y hy hxy a b ha hb hab => ?_
  have := h x hx y hy hxy b ⟨hb.le, by linarith⟩
  rw [show 1 - b = a by linarith] at this
  simpa only [smul_eq_mul, show a * x + b * y = x + b * (y - x) by linear_combination x * hab]
    using this

/-- The chord inequality on an interval. -/
theorem _root_.ConvexOn.apply_add_mul_le {s : Set ℝ} {f : ℝ → ℝ} (h : ConvexOn ℝ s f) {u v t : ℝ}
    (hu : u ∈ s) (hv : v ∈ s) (ht : t ∈ Icc (0 : ℝ) 1) :
    f (u + t * (v - u)) ≤ (1 - t) * f u + t * f v := by
  have := h.2 hu hv (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)
  simpa only [smul_eq_mul, show (1 - t) * u + t * v = u + t * (v - u) by ring] using this

/-- A convex function on a set of real numbers is upper semicontinuous at every point that has
points of the set on both sides, or on one side if it is an end point. -/
private theorem upperSemicontinuousWithinAt_Icc {f : ℝ → ℝ} {a b t ε : ℝ} (hε : 0 < ε)
    (ht : t ∈ Icc a b) (h : ConvexOn ℝ (Icc a b ∩ Ioo (t - ε) (t + ε)) f) :
    UpperSemicontinuousWithinAt f (Icc a b) t := by
  have htm : t ∈ Icc a b ∩ Ioo (t - ε) (t + ε) := ⟨ht, by linarith, by linarith⟩
  -- the bound along the chord from `t` to a further point `v`
  have key (v : ℝ) (hv : v ∈ Icc a b ∩ Ioo (t - ε) (t + ε)) (hvt : v ≠ t) (y : ℝ) (hy : f t < y) :
      ∀ᶠ u in 𝓝 t, (u - t) / (v - t) ∈ Icc (0 : ℝ) 1 → f u < y := by
    have hne : v - t ≠ 0 := sub_ne_zero.2 hvt
    have hc : Tendsto (fun u => (1 - (u - t) / (v - t)) * f t + (u - t) / (v - t) * f v) (𝓝 t)
        (𝓝 (f t)) := by
      have : Continuous fun u => (1 - (u - t) / (v - t)) * f t + (u - t) / (v - t) * f v := by
        fun_prop
      simpa using this.tendsto t
    filter_upwards [hc.eventually_lt_const hy] with u hu hmem
    refine lt_of_le_of_lt ?_ hu
    have := h.apply_add_mul_le htm hv hmem
    rwa [div_mul_cancel₀ _ hne, add_sub_cancel] at this
  intro y hy
  have hr : ∀ᶠ u in 𝓝[Icc a b] t, t ≤ u → f u < y := by
    rcases ht.2.eq_or_lt with rfl | htb
    · filter_upwards [self_mem_nhdsWithin] with u hu htu
      rwa [le_antisymm hu.2 htu]
    · have h1 : t < min b (t + ε / 2) := lt_min htb (by linarith)
      filter_upwards [mem_nhdsWithin_of_mem_nhds (key (min b (t + ε / 2))
        ⟨⟨ht.1.trans h1.le, min_le_left _ _⟩, by linarith,
          (min_le_right _ _).trans_lt (by linarith)⟩ h1.ne' y hy),
        mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h1)] with u hu hu1 htu
      exact hu ⟨div_nonneg (by linarith) (by linarith),
        (div_le_one (by linarith)).2 (by linarith [show u < min b (t + ε / 2) from hu1])⟩
  have hl : ∀ᶠ u in 𝓝[Icc a b] t, u ≤ t → f u < y := by
    rcases ht.1.eq_or_lt with rfl | hta
    · filter_upwards [self_mem_nhdsWithin] with u hu htu
      rwa [le_antisymm htu hu.1]
    · have h1 : max a (t - ε / 2) < t := max_lt hta (by linarith)
      filter_upwards [mem_nhdsWithin_of_mem_nhds (key (max a (t - ε / 2))
        ⟨⟨le_max_left _ _, h1.le.trans ht.2⟩, lt_of_lt_of_le (by linarith) (le_max_right _ _),
          by linarith⟩ h1.ne y hy),
        mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds h1)] with u hu hu1 htu
      exact hu ⟨div_nonneg_of_nonpos (by linarith) (by linarith),
        (div_le_one_of_neg (by linarith)).2 (by linarith [show max a (t - ε / 2) < u from hu1])⟩
  filter_upwards [hr, hl] with u h1 h2
  exact (le_total t u).elim h1 h2

/-- **Convexity is a local property**: a function on an interval `s` of the real line that is convex
on a neighbourhood in `s` of every point of `s` is convex on `s`. -/
theorem convexOn_of_locally {s : Set ℝ} (hs : s.OrdConnected) {f : ℝ → ℝ}
    (h : ∀ t ∈ s, ∃ ε > 0, ConvexOn ℝ (s ∩ Ioo (t - ε) (t + ε)) f) : ConvexOn ℝ s f := by
  refine convexOn_of_forall_lt hs fun a ha b hb hab r hr => ?_
  have hsub : Icc a b ⊆ s := hs.out ha hb
  -- the difference of `f` and its chord
  set k : ℝ := (f b - f a) / (b - a) with hk
  set g : ℝ → ℝ := fun t => f t + (-(k * (t - a)) - f a) with hg
  have hkb : k * (b - a) = f b - f a := div_mul_cancel₀ _ (by linarith)
  have hga : g a = 0 := by simp only [hg]; ring
  have hgb : g b = 0 := by simp only [hg, hkb]; ring
  have hloc : ∀ t ∈ Icc a b, ∃ ε > 0, ConvexOn ℝ (Icc a b ∩ Ioo (t - ε) (t + ε)) g := by
    intro t ht
    obtain ⟨ε, hε, hc⟩ := h t (hsub ht)
    refine ⟨ε, hε, convexOn_of_forall_lt (ordConnected_Icc.inter ordConnected_Ioo)
      fun u hu v hv _ w hw => ?_⟩
    have := hc.apply_add_mul_le ⟨hsub hu.1, hu.2⟩ ⟨hsub hv.1, hv.2⟩ hw
    simp only [hg]
    linear_combination this
  have husc : UpperSemicontinuousOn g (Icc a b) := fun t ht => by
    obtain ⟨ε, hε, hc⟩ := hloc t ht
    exact upperSemicontinuousWithinAt_Icc hε ht hc
  suffices hle : ∀ t ∈ Icc a b, g t ≤ 0 by
    have hm : a + r * (b - a) ∈ Icc a b := by constructor <;> nlinarith [hr.1, hr.2]
    have := hle _ hm
    simp only [hg] at this
    linear_combination this + r * hkb
  by_contra! ⟨u, hu, hgu⟩
  obtain ⟨v, hv, hmax⟩ := husc.exists_isMaxOn ⟨u, hu⟩ isCompact_Icc
  rw [isMaxOn_iff] at hmax
  obtain ⟨t₀, ⟨ht₀, ht₀v : g v ≤ g t₀⟩, hleast⟩ :=
    (husc.isCompact_inter_preimage_Ici isCompact_Icc (g v)).exists_isLeast ⟨v, hv, le_rfl⟩
  have hM : 0 < g v := hgu.trans_le (hmax _ hu)
  have h0 : a < t₀ := ht₀.1.lt_of_ne (by rintro rfl; linarith)
  have h1 : t₀ < b := ht₀.2.lt_of_ne (by rintro rfl; linarith)
  obtain ⟨ε, hε, hc⟩ := hloc t₀ ht₀
  set δ := min (ε / 2) (min (t₀ - a) (b - t₀))
  have hδ : 0 < δ := lt_min (half_pos hε) (lt_min (by linarith) (by linarith))
  have hδ1 : δ ≤ ε / 2 := min_le_left _ _
  have hδ2 : δ ≤ t₀ - a := (min_le_right _ _).trans (min_le_left _ _)
  have hδ3 : δ ≤ b - t₀ := (min_le_right _ _).trans (min_le_right _ _)
  have hl : t₀ - δ ∈ Icc a b := ⟨by linarith, by linarith⟩
  have hr' : t₀ + δ ∈ Icc a b := ⟨by linarith, by linarith⟩
  have hlt : g (t₀ - δ) < g v := lt_of_not_ge fun hge => by linarith [hleast ⟨hl, hge⟩]
  have := hc.apply_add_mul_le (u := t₀ - δ) (v := t₀ + δ) (t := 1 / 2)
    ⟨hl, by linarith, by linarith⟩ ⟨hr', by linarith, by linarith⟩ (by norm_num)
  rw [show t₀ - δ + 1 / 2 * (t₀ + δ - (t₀ - δ)) = t₀ by ring] at this
  linarith [hmax _ hr']

/-- A bounded convex function on a half-line does not increase. -/
theorem antitoneOn_of_convexOn_of_bddAbove {f : ℝ → ℝ} {a C : ℝ} (hf : ConvexOn ℝ (Ici a) f)
    (hC : ∀ t ∈ Ici a, f t ≤ C) : AntitoneOn f (Ici a) := by
  intro u hu v hv huv
  rcases huv.eq_or_lt with rfl | huv
  · exact le_rfl
  by_contra! hlt
  -- the chord from `u` to a point far to the right passes above `v`
  have hd : 0 < f v - f u := sub_pos.2 hlt
  have hCv : f v ≤ C := hC v hv
  set T : ℝ := (C - f u + 1) / (f v - f u) with hT
  have hTd : T * (f v - f u) = C - f u + 1 := div_mul_cancel₀ _ hd.ne'
  have hT1 : 1 < T := (one_lt_div hd).2 (by linarith)
  have hT0 : 0 < T := one_pos.trans hT1
  have hw : u + T * (v - u) ∈ Ici a :=
    le_trans hu (le_add_of_nonneg_right (mul_nonneg hT0.le (by linarith)))
  have := hf.apply_add_mul_le hu hw (t := T⁻¹) ⟨by positivity, inv_le_one_of_one_le₀ hT1.le⟩
  rw [show u + T⁻¹ * (u + T * (v - u) - u) = v by field_simp; ring] at this
  have h2 : T * f v ≤ (T - 1) * f u + f (u + T * (v - u)) := by
    have := mul_le_mul_of_nonneg_left this hT0.le
    rwa [mul_add, ← mul_assoc, ← mul_assoc, mul_sub, mul_inv_cancel₀ hT0.ne', mul_one,
      one_mul] at this
  linarith [hC _ hw]

end TopComb.HadamardSpaces

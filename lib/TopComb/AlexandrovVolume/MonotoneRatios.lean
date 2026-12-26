module

public import Mathlib.Topology.Order.OrderClosed
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.LeftRightNhds

/-!
# Monotone quotients of two functions with comparable increments

Let `v` and `W` be monotone functions on an interval `(0, b)`. Suppose that for `s' < s` the small
increments of `v` at `s'` are at least `θ` times those of `v` at `s`, and that the corresponding
increments of `W` have approximately the ratio `θ`. Then `v / W` is nonincreasing
(`mul_le_mul_of_increments`). In the application `v (r)` is the volume of the ball of radius `r` in
a space of curvature bounded below and `W (r)` the volume of the ball of the same radius in the
model space. The functions need not be absolutely continuous; the proof uses only suprema.
-/

@[expose] public section

open Set Filter
open scoped Topology

namespace TopComb.AlexandrovVolume

/-- A function that does not drop when the argument increases to a limit, and that to the right of
every point takes values at least as large arbitrarily close to the point, has a larger value at the
end of an interval. -/
theorem le_of_frequently_right_le {g : ℝ → ℝ} {a r : ℝ} (har : a ≤ r)
    (hleft : ∀ σ ∈ Ioc a r, ∀ η > 0, ∀ᶠ s in 𝓝[<] σ, g s ≤ g σ + η)
    (hright : ∀ s ∈ Ico a r, ∃ᶠ h in 𝓝[>] (0 : ℝ), g s ≤ g (s + h)) : g a ≤ g r := by
  set S := {s | s ∈ Icc a r ∧ g a ≤ g s} with hS
  have haS : a ∈ S := ⟨⟨le_rfl, har⟩, le_rfl⟩
  have hbdd : BddAbove S := ⟨r, fun s hs => hs.1.2⟩
  set σ := sSup S with hσ
  have haσ : a ≤ σ := le_csSup hbdd haS
  have hσr : σ ≤ r := csSup_le ⟨a, haS⟩ fun s hs => hs.1.2
  have hσS : σ ∈ S := by
    by_contra hnot
    have hlt : a < σ := lt_of_le_of_ne haσ fun h => hnot (h ▸ haS)
    refine hnot ⟨⟨haσ, hσr⟩, le_of_forall_pos_le_add fun η hη => ?_⟩
    obtain ⟨l, hl, H⟩ := (mem_nhdsLT_iff_exists_Ioo_subset).1 (hleft σ ⟨hlt, hσr⟩ η hη)
    obtain ⟨s, hs, hls⟩ := exists_lt_of_lt_csSup ⟨a, haS⟩ hl
    have hsσ : s < σ := lt_of_le_of_ne (le_csSup hbdd hs) fun h => hnot (h ▸ hs)
    exact hs.2.trans (H ⟨hls, hsσ⟩)
  rcases hσr.eq_or_lt with h | h
  · exact h ▸ hσS.2
  · have hev : ∀ᶠ h in 𝓝[>] (0 : ℝ), h ∈ Ioo 0 (r - σ) := Ioo_mem_nhdsGT (by linarith)
    obtain ⟨h, hh, hh'⟩ := ((hright σ ⟨haσ, h⟩).and_eventually hev).exists
    have : σ + h ∈ S := ⟨⟨by linarith [hh'.1], by linarith [hh'.2]⟩, hσS.2.trans hh⟩
    linarith [le_csSup hbdd this, hh'.1]

variable {v W : ℝ → ℝ} {b : ℝ}

/-- The hypothesis on the increments, in the form used in the proof. -/
private theorem frequently_increment_le (hW : MonotoneOn W (Ioo 0 b)) {s' s : ℝ} (hs' : 0 < s')
    (hs : s' < s) (hsb : s < b)
    (H : ∀ ε ∈ Ioo (0 : ℝ) 1, ∃ l > 0, ∃ θ > 0, ∀ᶠ h in 𝓝[>] (0 : ℝ),
      (1 - ε) * (θ * (v (s + h) - v s)) ≤ v (s' + l * h) - v s' ∧
      (1 - ε) * (W (s' + l * h) - W s') ≤ θ * (W (s + h) - W s)) {c c' : ℝ} (hc' : 0 ≤ c')
    (hcc : c' < c) (h : ∃ᶠ h in 𝓝[>] (0 : ℝ), c * (W (s + h) - W s) ≤ v (s + h) - v s) :
    ∃ᶠ h in 𝓝[>] (0 : ℝ), c' * (W (s' + h) - W s') ≤ v (s' + h) - v s' := by
  have hc : 0 < c := hc'.trans_lt hcc
  obtain ⟨l, hl, θ, hθ, H⟩ := H ((c - c') / (2 * c)) ⟨by have := sub_pos.2 hcc; positivity, by
    rw [div_lt_one (by positivity)]; linarith⟩
  set ε := (c - c') / (2 * c) with hε
  have hε1 : ε ≤ 1 / 2 := by
    rw [hε, div_le_div_iff₀ (by positivity) two_pos]; linarith
  have hε2 : c' ≤ (1 - ε) ^ 2 * c := by
    have : (1 - 2 * ε) * c = c' := by rw [hε]; field_simp; ring
    nlinarith [mul_nonneg (sq_nonneg ε) hc.le]
  have hlim : Tendsto (fun h => l * h) (𝓝[>] (0 : ℝ)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun h => l * h) (𝓝 (0 : ℝ)) (𝓝 (l * 0)) := tendsto_id.const_mul l
      rw [mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with h hh using mul_pos hl hh
  refine hlim.frequently ?_
  have hev : ∀ᶠ h in 𝓝[>] (0 : ℝ), h ∈ Ioo 0 ((b - s') / l) :=
    Ioo_mem_nhdsGT (div_pos (by linarith) hl)
  refine (h.and_eventually (H.and hev)).mono fun h hh => ?_
  obtain ⟨h0, ⟨h1, h2⟩, h3⟩ := hh
  have h4 : s' + l * h < b := by have := (lt_div_iff₀ hl).1 h3.2; linarith
  have h5 : 0 ≤ W (s' + l * h) - W s' := sub_nonneg.2 (hW ⟨hs', by linarith⟩
    ⟨by have := mul_pos hl h3.1; linarith, h4⟩ (by have := mul_pos hl h3.1; linarith))
  calc c' * (W (s' + l * h) - W s') ≤ (1 - ε) ^ 2 * c * (W (s' + l * h) - W s') :=
        mul_le_mul_of_nonneg_right hε2 h5
    _ = (1 - ε) * c * ((1 - ε) * (W (s' + l * h) - W s')) := by ring
    _ ≤ (1 - ε) * c * (θ * (W (s + h) - W s)) :=
        mul_le_mul_of_nonneg_left h2 (mul_nonneg (by linarith) hc.le)
    _ = (1 - ε) * θ * (c * (W (s + h) - W s)) := by ring
    _ ≤ (1 - ε) * θ * (v (s + h) - v s) :=
        mul_le_mul_of_nonneg_left h0 (mul_nonneg (by linarith) hθ.le)
    _ ≤ _ := by rw [mul_assoc]; exact h1

/-- **Monotone quotients from comparable increments.** Let `v` and `W` be nonnegative, monotone and
continuous from the left on `(0, b)`, with `W → 0` at `0`. Suppose that for `0 < s' < s < b` and
`ε > 0` there are factors `l, θ > 0` such that for small `h > 0` the increment of `v` on
`[s', s' + l h]` is at least `(1 - ε) θ` times that on `[s, s + h]`, and the increment of `W` on
`[s', s' + l h]` is at most `θ / (1 - ε)` times that on `[s, s + h]`. Then `v / W` is nonincreasing
on `(0, b)`, in the form `v R * W r ≤ v r * W R` for `r ≤ R`. -/
theorem mul_le_mul_of_increments (hv : MonotoneOn v (Ioo 0 b)) (hW : MonotoneOn W (Ioo 0 b))
    (hv0 : ∀ s ∈ Ioo 0 b, 0 ≤ v s) (hvc : ∀ s ∈ Ioo 0 b, ContinuousWithinAt v (Iio s) s)
    (hWc : ∀ s ∈ Ioo 0 b, ContinuousWithinAt W (Iio s) s) (hW0 : Tendsto W (𝓝[>] 0) (𝓝 0))
    (H : ∀ s' s, 0 < s' → s' < s → s < b → ∀ ε ∈ Ioo (0 : ℝ) 1, ∃ l > 0, ∃ θ > 0,
      ∀ᶠ h in 𝓝[>] (0 : ℝ), (1 - ε) * (θ * (v (s + h) - v s)) ≤ v (s' + l * h) - v s' ∧
        (1 - ε) * (W (s' + l * h) - W s') ≤ θ * (W (s + h) - W s)) {r R : ℝ} (hr : 0 < r)
    (hrR : r ≤ R) (hRb : R < b) : v R * W r ≤ v r * W R := by
  have hrb : r ∈ Ioo 0 b := ⟨hr, by linarith⟩
  have hWle {s : ℝ} (hs : s ∈ Ioo 0 b) : 0 ≤ W s := by
    refine le_of_tendsto hW0 ?_
    filter_upwards [Ioo_mem_nhdsGT hs.1] with t ht
    exact hW ⟨ht.1, ht.2.trans hs.2⟩ hs ht.2.le
  rcases (hWle hrb).eq_or_lt with h0 | h0
  · rw [← h0, mul_zero]; exact mul_nonneg (hv0 r hrb) (hWle ⟨by linarith, hRb⟩)
  set C := v r / W r with hC
  have hC0 : 0 ≤ C := div_nonneg (hv0 r hrb) h0.le
  -- At `r` the increments of `v` are less than `c` times those of `W`, for `c > C`.
  have key1 {c : ℝ} (hc : C < c) :
      ¬ ∃ᶠ h in 𝓝[>] (0 : ℝ), c * (W (r + h) - W r) ≤ v (r + h) - v r := by
    intro hf
    obtain ⟨c₁, hc₁, hc₁'⟩ := exists_between hc
    have h1 (a : ℝ) (ha : a ∈ Ioo 0 r) : c₁ * (W r - W a) ≤ v r := by
      have h2 : v a - c₁ * W a ≤ v r - c₁ * W r := by
        refine le_of_frequently_right_le (g := fun s => v s - c₁ * W s) ha.2.le
          (fun σ hσ η hη => ?_) fun s hs => ?_
        · have hσb : σ ∈ Ioo 0 b := ⟨ha.1.trans hσ.1, hσ.2.trans_lt hrb.2⟩
          have h3 := (((hWc σ hσb).const_mul c₁).eventually_const_lt
            (show c₁ * W σ - η < c₁ * W σ by linarith))
          filter_upwards [h3, Ioo_mem_nhdsLT hσb.1] with s hs hs'
          have := hv ⟨hs'.1, hs'.2.trans hσb.2⟩ hσb hs'.2.le
          linarith
        · have hs0 : 0 < s := ha.1.trans_le hs.1
          refine (frequently_increment_le hW hs0 hs.2 hrb.2 (H s r hs0 hs.2 hrb.2)
            (hC0.trans hc₁.le) hc₁' hf).mono fun h hh => ?_
          linarith
      have := hv0 a ⟨ha.1, ha.2.trans hrb.2⟩
      linarith
    have h2 : c₁ * (W r - 0) ≤ v r := by
      refine le_of_tendsto ((tendsto_const_nhds.sub hW0).const_mul c₁) ?_
      filter_upwards [Ioo_mem_nhdsGT hr] with a ha using h1 a ha
    rw [hC, div_lt_iff₀ h0] at hc₁
    linarith
  -- To the right of `r` the increments of `v` are at most `c` times those of `W`.
  have key2 {c : ℝ} (hc : C < c) : v R - v r ≤ c * (W R - W r) := by
    have hc0 : 0 < c := hC0.trans_lt hc
    have h2 : c * W r - v r ≤ c * W R - v R := by
      refine le_of_frequently_right_le (g := fun s => c * W s - v s) hrR
        (fun σ hσ η hη => ?_) fun s hs => ?_
      · have hσb : σ ∈ Ioo 0 b := ⟨hr.trans hσ.1, hσ.2.trans_lt hRb⟩
        have h3 := (hvc σ hσb).eventually_const_lt (show v σ - η < v σ by linarith)
        filter_upwards [h3, Ioo_mem_nhdsLT hσb.1] with s hs hs'
        have := mul_le_mul_of_nonneg_left (hW ⟨hs'.1, hs'.2.trans hσb.2⟩ hσb hs'.2.le) hc0.le
        linarith
      · by_contra hnot
        rw [not_frequently] at hnot
        have hf : ∃ᶠ h in 𝓝[>] (0 : ℝ), c * (W (s + h) - W s) ≤ v (s + h) - v s :=
          (hnot.mono fun h hh => by linarith [not_le.1 hh]).frequently
        rcases hs.1.eq_or_lt with rfl | hrs
        · exact key1 hc hf
        · obtain ⟨c₁, hc₁, hc₁'⟩ := exists_between hc
          have hsb : s < b := hs.2.trans hRb
          exact key1 hc₁ (frequently_increment_le hW hr hrs hsb (H r s hr hrs hsb)
            (hC0.trans hc₁.le) hc₁' hf)
    linarith
  have h3 : v R - v r ≤ C * (W R - W r) := by
    have hlim : Tendsto (fun c => c * (W R - W r)) (𝓝[>] C) (𝓝 (C * (W R - W r))) :=
      (tendsto_id.mul_const _).mono_left nhdsWithin_le_nhds
    refine ge_of_tendsto hlim ?_
    filter_upwards [self_mem_nhdsWithin] with c hc using key2 hc
  have h4 : C * W r = v r := div_mul_cancel₀ _ h0.ne'
  calc v R * W r ≤ (C * W R) * W r := mul_le_mul_of_nonneg_right (by linarith) h0.le
    _ = C * W r * W R := by ring
    _ = v r * W R := by rw [h4]

end TopComb.AlexandrovVolume

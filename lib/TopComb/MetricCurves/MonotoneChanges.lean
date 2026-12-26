module

public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.EMetricSpace.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Nondecreasing continuous changes of variable

Three facts on nondecreasing continuous maps between intervals, which are used for curves up to
reparametrization.

* `continuousOn_image_of_comp_monotoneOn`: a nondecreasing continuous map from an interval onto its
  image is a quotient map.
* `exists_continuous_monotone_range_eq`: every nonempty interval is the image of `ℝ` under a
  nondecreasing continuous map.
* `exists_monotone_comp_eq_comp`: two nondecreasing continuous functions on `ℝ` with the same range
  become equal after nondecreasing continuous changes of variable from `ℝ` onto `ℝ`.
-/

@[expose] public section

open Set Filter
open scoped Topology Pointwise

namespace TopComb.MetricCurves

/-! ### Quotient maps between intervals -/

section Quotient

variable {Y : Type*} [TopologicalSpace Y] {I : Set ℝ} {φ : ℝ → ℝ} {g : ℝ → Y}

/-- One side of `continuousOn_image_of_comp_monotoneOn`. -/
theorem continuousWithinAt_image_inter_Ici (hI : I.OrdConnected) (hφ : ContinuousOn φ I)
    (hm : MonotoneOn φ I) (h : ContinuousOn (g ∘ φ) I) {t₀ : ℝ} (h₀ : t₀ ∈ I) :
    ContinuousWithinAt g (φ '' I ∩ Ici (φ t₀)) (φ t₀) := by
  by_cases hmax : ∀ t ∈ I, φ t ≤ φ t₀
  · refine (continuousWithinAt_singleton (f := g) (x := φ t₀)).mono ?_
    rintro _ ⟨⟨t, ht, rfl⟩, h1⟩
    exact le_antisymm (hmax t ht) h1
  push Not at hmax
  obtain ⟨t₁, h₁, h01⟩ := hmax
  have hlt : t₀ < t₁ := by
    by_contra hle
    exact h01.not_ge (hm h₁ h₀ (not_lt.1 hle))
  have hsub : Icc t₀ t₁ ⊆ I := hI.out h₀ h₁
  -- The last parameter `s` with the value `φ t₀`.
  have hK : IsCompact (Icc t₀ t₁ ∩ φ ⁻¹' {φ t₀}) :=
    isCompact_Icc.of_isClosed_subset
      ((hφ.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton)
      inter_subset_left
  obtain ⟨s, ⟨hs, hsφ⟩, hmaxs⟩ := hK.exists_isGreatest ⟨t₀, left_mem_Icc.2 hlt.le, rfl⟩
  have hs1 : s < t₁ := hs.2.lt_of_ne fun e => h01.ne' (e ▸ hsφ)
  intro V hV
  have hsφ' : φ s = φ t₀ := hsφ
  have hc : ContinuousWithinAt (g ∘ φ) (Icc s t₁) s :=
    (h s (hsub hs)).mono ((Icc_subset_Icc_left hs.1).trans hsub)
  have hV' : (g ∘ φ) ⁻¹' V ∈ 𝓝[≥] s := by
    have := hc (by rwa [Function.comp_apply, hsφ'])
    rwa [mem_map, nhdsWithin_Icc_eq_nhdsGE hs1] at this
  obtain ⟨u, hu, hu'⟩ := mem_nhdsGE_iff_exists_Icc_subset.1 hV'
  set r := min u t₁
  have hsr : s < r := lt_min hu hs1
  have hrI : r ∈ Icc t₀ t₁ := ⟨hs.1.trans hsr.le, min_le_right _ _⟩
  have hφr : φ t₀ < φ r := by
    refine (hm h₀ (hsub hrI) hrI.1).lt_of_ne fun e => ?_
    exact hsr.not_ge (hmaxs ⟨hrI, e.symm⟩)
  refine mem_map.2 (mem_nhdsWithin.2 ⟨Iio (φ r), isOpen_Iio, hφr, ?_⟩)
  rintro z ⟨hz, -, hz'⟩
  obtain ⟨w, hw, rfl⟩ := intermediate_value_Icc hsr.le
    (hφ.mono ((Icc_subset_Icc hs.1 hrI.2).trans hsub)) ⟨hsφ'.trans_le hz', hz.le⟩
  exact hu' ⟨hw.1, hw.2.trans (min_le_left _ _)⟩

/-- **A nondecreasing continuous map of intervals is a quotient map**: if `φ` is continuous and
nondecreasing on the interval `I` and `g ∘ φ` is continuous on `I`, then `g` is continuous on the
image of `I`. -/
theorem continuousOn_image_of_comp_monotoneOn (hI : I.OrdConnected) (hφ : ContinuousOn φ I)
    (hm : MonotoneOn φ I) (h : ContinuousOn (g ∘ φ) I) : ContinuousOn g (φ '' I) := by
  rintro _ ⟨t₀, h₀, rfl⟩
  have h1 := continuousWithinAt_image_inter_Ici hI hφ hm h h₀
  -- The other side by the change of variable `t ↦ -t`.
  have hneg : MapsTo (fun t : ℝ => -t) (-I) I := fun _ ht => ht
  have h2 := continuousWithinAt_image_inter_Ici (I := -I) (φ := fun t => -φ (-t))
    (g := fun z => g (-z)) (t₀ := -t₀)
    ⟨fun x hx y hy z hz => hI.out hy hx ⟨neg_le_neg hz.2, neg_le_neg hz.1⟩⟩
    ((hφ.comp continuous_neg.continuousOn hneg).neg)
    (fun x hx y hy hxy => neg_le_neg (hm hy hx (neg_le_neg hxy)))
    (by
      have := h.comp continuous_neg.continuousOn hneg
      simpa [Function.comp_def] using this)
    (by simpa using h₀)
  simp only [neg_neg] at h2
  have h3 : ContinuousWithinAt g (φ '' I ∩ Iic (φ t₀)) (φ t₀) := by
    have h4 : ContinuousWithinAt (fun z : ℝ => -z) (φ '' I ∩ Iic (φ t₀)) (φ t₀) :=
      continuous_neg.continuousWithinAt
    have h5 := h2.comp (f := fun z : ℝ => -z) h4 (by
      rintro _ ⟨⟨t, ht, rfl⟩, h'⟩
      exact ⟨⟨-t, by simpa using ht, by simp⟩, neg_le_neg h'⟩)
    simpa [Function.comp_def] using h5
  refine (h3.union h1).mono fun z hz => ?_
  exact (le_total z (φ t₀)).imp (fun h => ⟨hz, h⟩) fun h => ⟨hz, h⟩

end Quotient

/-! ### Intervals as images of the line -/

/-- The part of an interval to the right of one of its points is the image of `[0, ∞)` under a
nondecreasing continuous map. -/
theorem exists_continuous_monotone_image_Ici {I : Set ℝ} (hI : I.OrdConnected) {p : ℝ}
    (hp : p ∈ I) : ∃ f : ℝ → ℝ, Continuous f ∧ Monotone f ∧ (∀ t ≤ 0, f t = p) ∧
      f '' Ici 0 = I ∩ Ici p := by
  by_cases hb : BddAbove I
  · set b := sSup I with hbdef
    have hpb : p ≤ b := le_csSup hb hp
    by_cases hbI : b ∈ I
    · refine ⟨fun t => max p (min (p + t) b), by fun_prop, fun s t hst => ?_, fun t ht => ?_, ?_⟩
      · dsimp only
        gcongr
      · simp only [max_eq_left_iff]
        exact (min_le_left _ _).trans (by linarith)
      · ext z
        simp only [mem_image, mem_Ici, mem_inter_iff]
        constructor
        · rintro ⟨t, _, rfl⟩
          have h1 : p ≤ max p (min (p + t) b) := le_max_left _ _
          exact ⟨hI.out hp hbI ⟨h1, max_le hpb (min_le_right _ _)⟩, h1⟩
        · rintro ⟨hz, hz'⟩
          refine ⟨z - p, by linarith, ?_⟩
          rw [show p + (z - p) = z by ring, min_eq_left (le_csSup hb hz), max_eq_right hz']
    · have hpb' : p < b := hpb.lt_of_ne fun e => hbI (e ▸ hp)
      have hlt (z : ℝ) (hz : z ∈ I) : z < b :=
        (le_csSup hb hz).lt_of_ne fun e => hbI (hbdef.trans e.symm ▸ hz)
      have hpos (t : ℝ) : 0 < 1 + max t 0 := by positivity
      have hform (t : ℝ) : b - (b - p) / (1 + max t 0) < b :=
        sub_lt_self _ (div_pos (sub_pos.2 hpb') (hpos t))
      have hge (t : ℝ) : p ≤ b - (b - p) / (1 + max t 0) := by
        have : (b - p) / (1 + max t 0) ≤ b - p :=
          div_le_self (sub_pos.2 hpb').le (by linarith [le_max_right t 0])
        linarith
      refine ⟨fun t => b - (b - p) / (1 + max t 0), ?_, fun s t hst => ?_, fun t ht => ?_, ?_⟩
      · exact continuous_const.sub (continuous_const.div (by fun_prop) fun t => (hpos t).ne')
      · have := hpos s
        dsimp only
        have h1 : 0 ≤ b - p := (sub_pos.2 hpb').le
        gcongr
      · simp [max_eq_right ht]
      · ext z
        simp only [mem_image, mem_Ici, mem_inter_iff]
        constructor
        · rintro ⟨t, _, rfl⟩
          obtain ⟨w, hw, hw'⟩ := exists_lt_of_lt_csSup ⟨p, hp⟩ (hform t)
          exact ⟨hI.out hp hw ⟨hge t, hw'.le⟩, hge t⟩
        · rintro ⟨hz, hz'⟩
          have h1 : 0 < b - z := sub_pos.2 (hlt z hz)
          have h2 : 0 ≤ (z - p) / (b - z) := div_nonneg (sub_nonneg.2 hz') h1.le
          refine ⟨(z - p) / (b - z), h2, ?_⟩
          rw [max_eq_left h2]
          have h3 : 1 + (z - p) / (b - z) = (b - p) / (b - z) := by
            field_simp
            ring
          rw [h3, div_div_cancel₀ (sub_pos.2 hpb').ne']
          ring
  · refine ⟨fun t => p + max t 0, by fun_prop, fun s t hst => ?_, fun t ht => ?_, ?_⟩
    · dsimp only
      gcongr
    · simp [max_eq_right ht]
    · ext z
      simp only [mem_image, mem_Ici, mem_inter_iff]
      constructor
      · rintro ⟨t, _, rfl⟩
        have h1 : p ≤ p + max t 0 := le_add_of_nonneg_right (le_max_right _ _)
        obtain ⟨w, hw, hw'⟩ := not_bddAbove_iff.1 hb (p + max t 0)
        exact ⟨hI.out hp hw ⟨h1, hw'.le⟩, h1⟩
      · rintro ⟨hz, hz'⟩
        exact ⟨z - p, by linarith, by rw [max_eq_left (by linarith)]; ring⟩

/-- **Every nonempty interval is the image of `ℝ` under a nondecreasing continuous map.** -/
theorem exists_continuous_monotone_range_eq {I : Set ℝ} (hI : I.OrdConnected) (hne : I.Nonempty) :
    ∃ f : ℝ → ℝ, Continuous f ∧ Monotone f ∧ range f = I := by
  obtain ⟨p, hp⟩ := hne
  obtain ⟨f, hf, hfm, hf0, hfI⟩ := exists_continuous_monotone_image_Ici hI hp
  obtain ⟨g, hg, hgm, hg0, hgI⟩ := exists_continuous_monotone_image_Ici (I := -I) (p := -p)
    ⟨fun x hx y hy z hz => hI.out hy hx ⟨neg_le_neg hz.2, neg_le_neg hz.1⟩⟩ (by simpa using hp)
  refine ⟨fun t => f t - g (-t) - p, by fun_prop, fun s t hst => ?_, ?_⟩
  · have h1 := hfm hst
    have h2 := hgm (neg_le_neg hst)
    dsimp only
    linarith
  · ext z
    constructor
    · rintro ⟨t, rfl⟩
      dsimp only
      rcases le_total 0 t with ht | ht
      · rw [hg0 (-t) (by linarith)]
        have : f t ∈ I ∩ Ici p := hfI ▸ mem_image_of_mem f ht
        simpa using this.1
      · rw [hf0 t ht]
        have : g (-t) ∈ -I ∩ Ici (-p) := hgI ▸ mem_image_of_mem g (by simpa using ht)
        simpa using this.1
    · intro hz
      rcases le_total p z with h | h
      · obtain ⟨t, ht, rfl⟩ : z ∈ f '' Ici 0 := hfI ▸ ⟨hz, h⟩
        exact ⟨t, by simp [hg0 (-t) (by simpa using ht)]⟩
      · obtain ⟨t, ht, h'⟩ : -z ∈ g '' Ici 0 := hgI ▸ ⟨by simpa using hz, neg_le_neg h⟩
        exact ⟨-t, by simp [hf0 (-t) (by simpa using ht), h']⟩

/-! ### Common changes of variable -/

section Pullback

variable {φ₁ φ₂ : ℝ → ℝ}

/-- For nondecreasing continuous `φ₁`, `φ₂` with the same range and for every `u` there are `s`, `t`
with `s + t = u` and `φ₁ s = φ₂ t`. The solutions `s` form a closed set, and the one next to `u / 2`
is chosen. -/
theorem exists_nearest_solution (h₁ : Continuous φ₁) (h₂ : Continuous φ₂) (m₁ : Monotone φ₁)
    (m₂ : Monotone φ₂) (hr : range φ₁ = range φ₂) (u : ℝ) :
    ∃ s, φ₁ s = φ₂ (u - s) ∧ ∀ s', φ₁ s' = φ₂ (u - s') → |s - u / 2| ≤ |s' - u / 2| := by
  set L : Set ℝ := {s | φ₁ s = φ₂ (u - s)}
  have hL : IsClosed L := isClosed_eq h₁ (h₂.comp (continuous_const.sub continuous_id))
  have hne : L.Nonempty := by
    -- There is a point where `φ₁ s ≤ φ₂ (u - s)`, and one with the other inequality.
    obtain ⟨t, ht⟩ : φ₁ 0 ∈ range φ₂ := hr ▸ mem_range_self 0
    have hc : Continuous fun s => φ₁ s - φ₂ (u - s) :=
      h₁.sub (h₂.comp (continuous_const.sub continuous_id))
    have ha : φ₁ (min 0 (u - t)) - φ₂ (u - min 0 (u - t)) ≤ 0 := by
      have h3 := m₁ (min_le_left 0 (u - t))
      have h4 := m₂ (show t ≤ u - min 0 (u - t) by linarith [min_le_right 0 (u - t)])
      linarith
    have hb : 0 ≤ φ₁ (max 0 (u - t)) - φ₂ (u - max 0 (u - t)) := by
      have h3 := m₁ (le_max_left 0 (u - t))
      have h4 := m₂ (show u - max 0 (u - t) ≤ t by linarith [le_max_right 0 (u - t)])
      linarith
    obtain ⟨s, -, hs⟩ := intermediate_value_Icc (min_le_max (a := (0 : ℝ)) (b := u - t))
      hc.continuousOn ⟨ha, hb⟩
    exact ⟨s, sub_eq_zero.1 hs⟩
  obtain ⟨s, hs, h⟩ := hL.exists_infDist_eq_dist hne (u / 2)
  refine ⟨s, hs, fun s' hs' => ?_⟩
  rw [← Real.dist_eq, ← Real.dist_eq, dist_comm s, dist_comm s', ← h]
  exact Metric.infDist_le_dist_of_mem hs'

/-- The chosen solution does not decrease. -/
theorem le_of_nearest_solution (m₁ : Monotone φ₁) (m₂ : Monotone φ₂) {u u' s s' : ℝ} (huu : u < u')
    (hs : φ₁ s = φ₂ (u - s)) (hs' : φ₁ s' = φ₂ (u' - s'))
    (h : ∀ r, φ₁ r = φ₂ (u - r) → |s - u / 2| ≤ |r - u / 2|)
    (h' : ∀ r, φ₁ r = φ₂ (u' - r) → |s' - u' / 2| ≤ |r - u' / 2|) : s ≤ s' := by
  by_contra hlt
  push Not at hlt
  -- The two solutions belong to the same rectangle on which both functions are constant.
  have e1 := m₁ hlt.le
  have e2 := m₂ (show u - s ≤ u' - s' by linarith)
  have e3 := m₂ (show u - s ≤ u - s' by linarith)
  have e4 := m₂ (show u - s' ≤ u' - s' by linarith)
  have e5 := m₂ (show u - s ≤ u' - s by linarith)
  have e6 := m₂ (show u' - s ≤ u' - s' by linarith)
  have h1 := h s' (by linarith)
  have h2 := h' s (by linarith)
  have h3 : s + s' ≤ u := by
    by_contra hc
    push Not at hc
    have h5 : |s' - u / 2| < |s - u / 2| := by
      rw [abs_of_pos (a := s - u / 2) (by linarith), abs_lt]
      constructor <;> linarith
    exact h5.not_ge h1
  have h4 : u' ≤ s + s' := by
    by_contra hc
    push Not at hc
    have h5 : |s - u' / 2| < |s' - u' / 2| := by
      rw [abs_of_neg (a := s' - u' / 2) (by linarith), abs_lt]
      constructor <;> linarith
    exact h5.not_ge h2
  linarith

/-- **Common changes of variable.** For two nondecreasing continuous functions `φ₁`, `φ₂` on `ℝ`
with the same range there are nondecreasing continuous maps `ψ₁`, `ψ₂` from `ℝ` onto `ℝ` with
`φ₁ ∘ ψ₁ = φ₂ ∘ ψ₂`. -/
theorem exists_monotone_comp_eq_comp (h₁ : Continuous φ₁) (h₂ : Continuous φ₂) (m₁ : Monotone φ₁)
    (m₂ : Monotone φ₂) (hr : range φ₁ = range φ₂) :
    ∃ ψ₁ ψ₂ : ℝ → ℝ, Continuous ψ₁ ∧ Continuous ψ₂ ∧ Monotone ψ₁ ∧ Monotone ψ₂ ∧
      Function.Surjective ψ₁ ∧ Function.Surjective ψ₂ ∧ φ₁ ∘ ψ₁ = φ₂ ∘ ψ₂ := by
  choose σ hσ hmin using exists_nearest_solution h₁ h₂ m₁ m₂ hr
  -- By symmetry `u - σ u` is the chosen solution for the pair `φ₂, φ₁`.
  have hσ' (u : ℝ) : φ₂ (u - σ u) = φ₁ (u - (u - σ u)) := by rw [sub_sub_cancel, hσ]
  have habs (u r : ℝ) : |u - r - u / 2| = |r - u / 2| := by
    rw [← abs_neg]
    congr 1
    ring
  have hmin' (u r : ℝ) (h : φ₂ r = φ₁ (u - r)) : |u - σ u - u / 2| ≤ |r - u / 2| := by
    rw [habs, ← habs u r]
    exact hmin u (u - r) (by rw [sub_sub_cancel, h])
  have mσ : Monotone σ := fun u u' huu => huu.eq_or_lt.elim (fun e => e ▸ le_rfl) fun hlt =>
    le_of_nearest_solution m₁ m₂ hlt (hσ u) (hσ u') (hmin u) (hmin u')
  have mτ : Monotone fun u => u - σ u := fun u u' huu =>
    huu.eq_or_lt.elim (fun e => e ▸ le_rfl) fun hlt =>
      le_of_nearest_solution m₂ m₁ hlt (hσ' u) (hσ' u') (hmin' u) (hmin' u')
  have hlip : LipschitzWith 1 σ := by
    refine LipschitzWith.of_le_add fun u u' => ?_
    rcases le_total u u' with h | h
    · exact (mσ h).trans (le_add_of_nonneg_right dist_nonneg)
    · have := mτ h
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 h)]
      dsimp only at this
      linarith
  have hc := hlip.continuous
  have hc' : Continuous fun u => u - σ u := continuous_id.sub hc
  -- Both functions are unbounded in both directions.
  have key {φ₁ φ₂ : ℝ → ℝ} {σ : ℝ → ℝ} (m₁ : Monotone φ₁) (m₂ : Monotone φ₂)
      (hr : range φ₁ = range φ₂) (hc : Continuous σ) (hσ : ∀ u, φ₁ (σ u) = φ₂ (u - σ u))
      (hmin : ∀ u r, φ₁ r = φ₂ (u - r) → |σ u - u / 2| ≤ |r - u / 2|) :
      Function.Surjective σ := by
    intro s
    obtain ⟨t, ht⟩ : φ₁ s ∈ range φ₂ := hr ▸ mem_range_self s
    have hge : s ≤ σ (s + max s t) := by
      by_contra hlt
      push Not at hlt
      set u := s + max s t with hu
      have hu2 : 2 * s ≤ u := by linarith [le_max_left s t]
      have e1 := m₁ hlt.le
      have e2 := m₂ (show t ≤ u - s by linarith [le_max_right s t])
      have e3 := m₂ (show u - s ≤ u - σ u by linarith)
      have h1 := hmin u s (by linarith [hσ u])
      rw [abs_of_nonpos (a := s - u / 2) (by linarith),
        abs_of_nonpos (a := σ u - u / 2) (by linarith)] at h1
      linarith
    have hle : σ (s + min s t) ≤ s := by
      by_contra hlt
      push Not at hlt
      set u := s + min s t with hu
      have hu2 : u ≤ 2 * s := by linarith [min_le_left s t]
      have e1 := m₁ hlt.le
      have e2 := m₂ (show u - s ≤ t by linarith [min_le_right s t])
      have e3 := m₂ (show u - σ u ≤ u - s by linarith)
      have h1 := hmin u s (by linarith [hσ u])
      rw [abs_of_nonneg (a := s - u / 2) (by linarith),
        abs_of_nonneg (a := σ u - u / 2) (by linarith)] at h1
      linarith
    obtain ⟨u, -, hu⟩ := intermediate_value_Icc
      (show s + min s t ≤ s + max s t by gcongr; exact min_le_max) hc.continuousOn ⟨hle, hge⟩
    exact ⟨u, hu⟩
  refine ⟨σ, fun u => u - σ u, hc, hc', mσ, mτ, key m₁ m₂ hr hc hσ hmin,
    key m₂ m₁ hr.symm hc' hσ' hmin', funext hσ⟩

end Pullback

end TopComb.MetricCurves

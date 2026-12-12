module

public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
public import Mathlib.Topology.EMetricSpace.Diam

@[expose] public section

/-! # Modulus of discontinuity and the small-scale diameter estimate -/

noncomputable section
namespace TopComb.Rips

open Set Filter Topology Metric
open scoped ENNReal

variable {X Y Z : Type*}

/-- Pointwise modulus of discontinuity, the infimum of the diameters of neighborhood images. -/
def modDiscAt [TopologicalSpace X] [PseudoEMetricSpace Y] (f : X → Y) (x : X) : ℝ≥0∞ :=
  ⨅ U ∈ 𝓝 x, ediam (f '' U)

/-- Modulus of discontinuity. Every point must have a neighborhood whose image has diameter
at most the specified common bound. -/
def modDisc [TopologicalSpace X] [PseudoEMetricSpace Y] (f : X → Y) : ℝ≥0∞ :=
  ⨅ (δ : ℝ≥0∞) (_ : ∀ x, ∃ U ∈ 𝓝 x, ediam (f '' U) ≤ δ), δ

theorem modDisc_le_of_local [TopologicalSpace X] [PseudoEMetricSpace Y] (f : X → Y) {δ : ℝ≥0∞}
    (h : ∀ x, ∃ U ∈ 𝓝 x, ediam (f '' U) ≤ δ) : modDisc f ≤ δ :=
  iInf_le_of_le δ (iInf_le_of_le h le_rfl)

theorem modDisc_le_ediam_range [TopologicalSpace X] [PseudoEMetricSpace Y] (f : X → Y) :
    modDisc f ≤ ediam (range f) :=
  modDisc_le_of_local f fun _ => ⟨univ, univ_mem, by rw [image_univ]⟩

theorem modDisc_eq_iSup [TopologicalSpace X] [PseudoEMetricSpace Y] (f : X → Y) :
    modDisc f = ⨆ x, modDiscAt f x := by
  apply le_antisymm
  · apply le_of_forall_gt
    intro b hb
    obtain ⟨c,hc,hcb⟩ := exists_between hb
    apply lt_of_le_of_lt _ hcb
    apply modDisc_le_of_local
    intro x
    have lt : modDiscAt f x < c := (le_iSup _ x).trans_lt hc
    obtain ⟨U, hU⟩ := iInf_lt_iff.mp lt
    obtain ⟨mem, hdiam⟩ := iInf_lt_iff.mp hU
    exact ⟨U,mem,hdiam.le⟩
  · apply iSup_le
    intro x
    apply le_iInf
    intro b
    apply le_iInf
    intro h
    obtain ⟨U,hU,hu⟩ := h x
    exact iInf_le_of_le U (iInf_le_of_le hU hu)

/-- The pointwise modulus vanishes exactly at the points of continuity. -/
theorem modDiscAt_eq_zero_iff_continuousAt {X Y : Type*} [TopologicalSpace X] [PseudoEMetricSpace Y]
    (f : X → Y) (x : X) : modDiscAt f x = 0 ↔ ContinuousAt f x := by
  constructor
  · intro h
    apply EMetric.continuousAt_iff'.mpr
    intro ε hε
    have hh : modDiscAt f x < ε := h.trans_lt hε
    obtain ⟨U,hU⟩ := iInf_lt_iff.mp hh
    obtain ⟨mem,diam⟩ := iInf_lt_iff.mp hU
    filter_upwards [mem] with y hy
    exact (edist_le_ediam_of_mem (mem_image_of_mem f hy) (mem_image_of_mem f (mem_of_mem_nhds mem))).trans_lt diam
  · intro h
    apply le_antisymm _ bot_le
    apply le_of_forall_gt
    intro ε hε
    obtain ⟨δ,hδ,hδε⟩ := exists_between hε
    have he : 0 < δ/2 := ENNReal.half_pos hδ.ne'
    let U := f ⁻¹' eball (f x) (δ/2)
    have hU : U ∈ 𝓝 x := h.preimage_mem_nhds (eball_mem_nhds _ he)
    have diam : ediam (f '' U) ≤ δ := calc
      _ ≤ ediam (eball (f x) (δ/2)) := ediam_mono (image_preimage_subset _ _)
      _ ≤ 2*(δ/2) := ediam_eball_le
      _ = δ := by rw [mul_comm]; exact ENNReal.div_mul_cancel (by norm_num) (by norm_num)
    exact (iInf_le_of_le U (iInf_le_of_le hU diam)).trans_lt hδε

/-- The global modulus vanishes exactly for continuous functions. -/
theorem modDisc_eq_zero_iff_continuous {X Y : Type*} [TopologicalSpace X] [PseudoEMetricSpace Y]
    (f : X → Y) : modDisc f = 0 ↔ Continuous f := by
  rw [modDisc_eq_iSup, continuous_iff_continuousAt]
  change (⨆ x, modDiscAt f x) = ⊥ ↔ _
  rw [iSup_eq_bot]
  exact forall_congr' (modDiscAt_eq_zero_iff_continuousAt f)

/-- Lemma 7.10(1) of arXiv:2301.00246. A continuous precomposition cannot increase the local
modulus. -/
theorem modDiscAt_comp_le [TopologicalSpace X] [TopologicalSpace Y] [PseudoEMetricSpace Z]
    (f : Y → Z) (g : X → Y) (hg : Continuous g) (x : X) :
    modDiscAt (f ∘ g) x ≤ modDiscAt f (g x) := by
  apply le_iInf
  intro U
  apply le_iInf
  intro hU
  apply iInf_le_of_le (g ⁻¹' U)
  apply iInf_le_of_le (hg.continuousAt.preimage_mem_nhds hU)
  exact ediam_mono (fun _ ⟨z,hz,eq⟩ => ⟨g z,hz,eq⟩)

/-- Lemma 7.10(2) of arXiv:2301.00246. A continuous precomposition cannot increase the global
modulus. -/
theorem modDisc_comp_le [TopologicalSpace X] [TopologicalSpace Y] [PseudoEMetricSpace Z]
    (f : Y → Z) (g : X → Y) (hg : Continuous g) : modDisc (f ∘ g) ≤ modDisc f := by
  rw [modDisc_eq_iSup, modDisc_eq_iSup]
  exact iSup_le fun x => (modDiscAt_comp_le f g hg x).trans (le_iSup _ (g x))

/-- Compactness turns a strict upper bound on the modulus into a uniform input scale, as in
Lemma 7.4 of arXiv:2301.00246. The function can be discontinuous. -/
theorem exists_scale_of_modDisc_lt [PseudoMetricSpace X] [CompactSpace X] [PseudoEMetricSpace Y]
    (f : X → Y) {b : ℝ≥0∞} (hb : modDisc f < b) :
    ∃ α : ℝ, 0 < α ∧ ∀ x y, dist x y ≤ α → edist (f x) (f y) < b := by
  obtain ⟨δ, hd⟩ := iInf_lt_iff.mp hb
  obtain ⟨loc, lt⟩ := iInf_lt_iff.mp hd
  choose U mem hU using loc
  have cover : (univ : Set X) ⊆ ⋃ x, interior (U x) :=
    fun x _ => mem_iUnion.mpr ⟨x, mem_interior_iff_mem_nhds.mpr (mem x)⟩
  obtain ⟨r, hr, Leb⟩ := lebesgue_number_lemma_of_metric isCompact_univ (fun x => isOpen_interior (s := U x)) cover
  refine ⟨r/2, half_pos hr, fun x y hxy => ?_⟩
  obtain ⟨i, hi⟩ := Leb x (mem_univ _)
  have hx := interior_subset (hi (mem_ball_self hr))
  have hy := interior_subset (hi (mem_ball.mpr (by rw [dist_comm]; exact hxy.trans_lt (half_lt_self hr))))
  exact ((edist_le_ediam_of_mem (mem_image_of_mem f hx) (mem_image_of_mem f hy)).trans (hU i)).trans_lt lt

/-- The metric estimate in Lemma 7.4 of arXiv:2301.00246, including the case of infinite modulus. -/
theorem exists_scale_lt_modDisc_add [PseudoMetricSpace X] [CompactSpace X] [PseudoMetricSpace Y]
    (f : X → Y) {ε : ℝ} (hε : 0 < ε) :
    ∃ α : ℝ, 0 < α ∧ ∀ x y, dist x y ≤ α → edist (f x) (f y) < modDisc f + ENNReal.ofReal ε := by
  by_cases h : modDisc f = ⊤
  · exact ⟨1, one_pos, fun x y _ => by simp only [h, top_add]; exact edist_lt_top _ _⟩
  · apply exists_scale_of_modDisc_lt
    exact ENNReal.lt_add_right h (ENNReal.ofReal_ne_zero_iff.mpr hε)

end TopComb.Rips

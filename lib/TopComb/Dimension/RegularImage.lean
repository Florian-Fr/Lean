module

public import TopComb.Dimension.Hausdorff
public import TopComb.Dimension.RegularLevel

/-!
# Dimension of differentiable images of regular levels

Use countably many charts of the submersion normal form. On a fibre the
first coordinate is constant, and the second parametrizes each piece.
Differentiability with respect to that parameter controls the Hausdorff
dimension even when the image is neither embedded nor closed.
-/

@[expose] public section

open Set Topology TopologicalSpace Module TauCeti
open scoped Manifold ContDiff ENNReal

namespace TopComb

private theorem dimH_image_le_of_local {M Y : Type*} [TopologicalSpace M]
    [SecondCountableTopology M] [EMetricSpace Y] {A : Set M} {g : M → Y} {d : ℝ≥0∞}
    (h : ∀ x ∈ A, ∃ V ∈ 𝓝[A] x, dimH (g '' V) ≤ d) :
    dimH (g '' A) ≤ d := by
  choose! V hV hdim using h
  obtain ⟨t, ht, hc, hs⟩ := countable_cover_nhdsWithin hV
  have := hc.to_subtype
  rw [biUnion_eq_iUnion] at hs
  refine (dimH_mono (image_mono (f := g) hs)).trans ?_
  rw [image_iUnion, dimH_iUnion]
  exact iSup_le fun i => hdim i (ht i.property)

variable {E F H G M N Y : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  [TopologicalSpace M] [SecondCountableTopology M] [ChartedSpace H M]
  [TopologicalSpace N] [ChartedSpace G N]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {r : ℕ∞ω} [IsManifold I r M] [IsManifold J r N]
  {K U : Set M} {f : M → N} {c : N} {g : M → Y}

/-- A differentiable image of any regular portion of a level has Hausdorff
dimension bounded by the expected dimension of the fibre. -/
theorem dimH_image_regular_level (hr : 1 ≤ r) (hu : IsOpen U) (hk : K ⊆ U)
    (hf : ContMDiffOn I J r f U)
    (hreg : ∀ x ∈ K, f x = c → IsRegularPoint I J f x)
    (hg : MDifferentiableOn I 𝓘(ℝ, Y) g {x ∈ K | f x = c}) :
    dimH (g '' {x ∈ K | f x = c}) ≤ ↑(finrank ℝ E - finrank ℝ F : ℕ) := by
  let A := {x ∈ K | f x = c}
  let d := finrank ℝ E - finrank ℝ F
  refine dimH_image_le_of_local fun x hx => ?_
  have h := hf.isSubmersionAtOfComplement_of_surjective_mfderiv hu (hk hx.1) hr
    (isRegularPoint_iff.mp (hreg x hx.1 hx.2))
  let e := h.domChart.extend I
  let D := A ∩ e.source
  refine ⟨D, inter_mem_nhdsWithin _ (h.domChart.extend_source_mem_nhds h.mem_domChart_source), ?_⟩
  let p : M → Fin d → ℝ := fun y => (h.equiv (e y)).2
  let σ : (Fin d → ℝ) → E := fun z => h.equiv.symm (h.codChart.extend J c, z)
  have hσ : Differentiable ℝ σ :=
    h.equiv.symm.differentiable.comp ((differentiable_const _).prodMk differentiable_id)
  have he (y) (hy : y ∈ D) : σ (p y) = e y := by
    have heq := h.codChart_extend_apply (y := y)
      (show y ∈ h.domChart.source by rw [← h.domChart.extend_source (I := I)]; exact hy.2)
    rw [show f y = c from hy.1.2, h.projection_apply] at heq
    dsimp only [σ, p, e]
    rw [heq]
    exact h.equiv.symm_apply_apply _
  have hxσ : MapsTo σ (p '' D) (I '' h.domChart.target) := by
    rintro _ ⟨y, hy, rfl⟩
    rw [he y hy, ← h.domChart.extend_target']
    exact e.map_source hy.2
  have hσ' : MDifferentiableOn 𝓘(ℝ, Fin d → ℝ) I (e.symm ∘ σ) (p '' D) :=
    ((contMDiffOn_extend_symm h.domChart_mem_maximalAtlas).mdifferentiableOn
      (ne_of_gt (zero_lt_one.trans_le hr))).comp
      (mdifferentiableOn_iff_differentiableOn.mpr hσ.differentiableOn) hxσ
  have hi (y) (hy : y ∈ D) : (e.symm ∘ σ) (p y) = y := by
    rw [Function.comp_apply, he y hy, e.left_inv hy.2]
  have hm : MapsTo (e.symm ∘ σ) (p '' D) A := by
    rintro _ ⟨y, hy, rfl⟩
    rw [hi y hy]
    exact hy.1
  have hdiff := mdifferentiableOn_iff_differentiableOn.mp (hg.comp hσ' hm)
  have hs : g '' D ⊆ (g ∘ e.symm ∘ σ) '' (p '' D) := by
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨p y, mem_image_of_mem p hy, congrArg g (hi y hy)⟩
  exact (dimH_mono hs).trans (hdiff.dimH_image_le.trans
    ((dimH_mono (subset_univ _)).trans_eq (Real.dimH_univ_pi_fin d)))

/-- Countably many regular levels may be projected simultaneously. -/
theorem dimH_image_regular_levels {ι : Type*} [Countable ι]
    {φ : ι → M → N} {b : ι → N} (hr : 1 ≤ r) (hu : IsOpen U) (hk : K ⊆ U)
    (hf : ∀ i, ContMDiffOn I J r (φ i) U)
    (hreg : ∀ i, ∀ x ∈ K, φ i x = b i → IsRegularPoint I J (φ i) x)
    (hg : MDifferentiableOn I 𝓘(ℝ, Y) g K) :
    dimH (g '' {x ∈ K | ∃ i, φ i x = b i}) ≤ ↑(finrank ℝ E - finrank ℝ F : ℕ) := by
  have he : {x ∈ K | ∃ i, φ i x = b i} = ⋃ i, {x ∈ K | φ i x = b i} := by
    ext x
    simp only [mem_ofPred, mem_iUnion, exists_and_left]
  rw [he, image_iUnion, dimH_iUnion]
  exact iSup_le fun i => dimH_image_regular_level hr hu hk (hf i) (hreg i)
    (hg.mono fun _ hx => hx.1)

/-- Covering dimension of the projected union, with no closedness hypothesis
on the levels or their images. -/
theorem hasCoveringDimLE_image_regular_levels [FiniteDimensional ℝ Y]
    {ι : Type*} [Countable ι] {φ : ι → M → N} {b : ι → N}
    (hr : 1 ≤ r) (hu : IsOpen U) (hk : K ⊆ U)
    (hf : ∀ i, ContMDiffOn I J r (φ i) U)
    (hreg : ∀ i, ∀ x ∈ K, φ i x = b i → IsRegularPoint I J (φ i) x)
    (hg : MDifferentiableOn I 𝓘(ℝ, Y) g K) :
    HasCoveringDimLE (g '' {x ∈ K | ∃ i, φ i x = b i}) (finrank ℝ E - finrank ℝ F) :=
  hasCoveringDimLE_of_dimH_le (dimH_image_regular_levels hr hu hk hf hreg hg)

end TopComb

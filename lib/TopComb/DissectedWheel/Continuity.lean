module

public import TopComb.DissectedWheel.Regions

/-!
# Continuous region masses and the diagonal cut

Only affine inequalities with nonzero linear parts occur, including
when the triangle becomes flat.
-/

@[expose] public section

open MeasureTheory Set Filter TopComb.NestedPartitions
open scoped Topology

namespace TopComb.DissectedWheel

variable {μ : Measure Plane} [IsFiniteMeasure μ] {P : Type*} [TopologicalSpace P]
  [FirstCountableTopology P] {d w s : ℝ}

theorem three (μ : Measure Plane) [IsFiniteMeasure μ]
    (f g l : P → Plane → ℝ)
    (cf : Continuous (Function.uncurry f)) (cg : Continuous (Function.uncurry g))
    (cl : Continuous (Function.uncurry l)) (nf : ∀ z, μ {p | f z p = 0} = 0)
    (ng : ∀ z, μ {p | g z p = 0} = 0) (nl : ∀ z, μ {p | l z p = 0} = 0) :
    Continuous (fun z => μ.real {p | 0 ≤ f z p ∧ 0 ≤ g z p ∧ 0 ≤ l z p}) := by
  have h := MassPartition.continuous_measureReal_setOf_forall_nonneg μ ![f,g,l]
    (by intro i; fin_cases i; exact cf; exact cg; exact cl)
    (by intro z i; fin_cases i; exact nf z; exact ng z; exact nl z)
  simpa [Fin.forall_fin_succ] using h

theorem continuous_outer (hμ : μ ≪ volume) (hd : d ≠ 0) (hw : 0 < w) (hs : s ≠ 0)
    (t : ℝ) {a h : P → ℝ} (ca : Continuous a) (ch : Continuous h) :
    Continuous fun z => μ.real (outer t d w (a z) (h z) s) := by
  apply three μ (fun _ => y t d) (fun z p => s * q t d (a z) p)
    (fun z => wall t d w (a z) (h z) s)
  · unfold Function.uncurry y; fun_prop
  · unfold Function.uncurry q y; fun_prop
  · unfold Function.uncurry wall q y; fun_prop
  · exact fun _ => y_null hμ _ _ hd
  · intro z
    simpa [hs] using q_null hμ t d (a z)
  · exact fun _ => wall_null hμ hd hw hs _ _ _

theorem continuous_core (hμ : μ ≪ volume) (hd : d ≠ 0) (hw : 0 < w)
    (t : ℝ) {a h : P → ℝ} (ca : Continuous a) (ch : Continuous h) :
    Continuous fun z => μ.real (core t d w (a z) (h z)) := by
  have m := three μ (fun _ : P => y t d) (fun z p => -wall t d w (a z) (h z) 1 p)
    (fun z p => -wall t d w (a z) (h z) (-1) p)
    (by unfold Function.uncurry y; fun_prop)
    (by unfold Function.uncurry wall q y; fun_prop)
    (by unfold Function.uncurry wall q y; fun_prop)
    (fun _ => y_null hμ _ _ hd)
    (fun z => by simpa using wall_null hμ hd hw one_ne_zero t (a z) (h z))
    (fun z => by simpa using wall_null hμ hd hw (neg_ne_zero.mpr one_ne_zero) t (a z) (h z))
  simpa [core] using m

/-- An arbitrarily thin strip of small mass above the diagonal. -/
theorem strip (hμ : μ ≪ volume) (hd : d ≠ 0) (t : ℝ) {b : ℝ} (hb : 0 < b) :
    ∃ e : ℝ, 0 < e ∧ μ.real {p | 0 ≤ y t d p ∧ y t d p ≤ e} < b := by
  have hc : Continuous (fun e : ℝ => μ.real {p | 0 ≤ y t d p ∧ y t d p ≤ e}) := by
    have m := three μ (fun _ : ℝ => y t d) (fun _ => y t d) (fun e p => e - y t d p)
      (by unfold Function.uncurry y; fun_prop)
      (by unfold Function.uncurry y; fun_prop)
      (by unfold Function.uncurry y; fun_prop)
      (fun _ => y_null hμ _ _ hd) (fun _ => y_null hμ _ _ hd)
      (fun e => by
        refine measure_mono_null ?_ (y_null hμ t e hd)
        exact fun p hp => (sub_eq_zero.mp hp).symm)
    simpa [sub_nonneg] using m
  have hz : μ.real {p | 0 ≤ y t d p ∧ y t d p ≤ 0} < b := by
    rw [show {p | 0 ≤ y t d p ∧ y t d p ≤ 0} = {p | y t d p = 0} by
      ext; simp only [mem_ofPred_eq]; exact ⟨fun h => le_antisymm h.2 h.1, fun e => by simp [e]⟩,
      measureReal_def, y_null hμ _ _ hd, ENNReal.toReal_zero]
    exact hb
  have h := (hc.continuousWithinAt (x := 0) (s := Ioi 0)).eventually (gt_mem_nhds hz)
  obtain ⟨e, he, he'⟩ := (h.and self_mem_nhdsWithin).exists
  exact ⟨e, he', he⟩

omit [IsFiniteMeasure μ] in
theorem norm_bound (hb : Bornology.IsBounded μ.support) :
    ∃ B : ℝ, 0 < B ∧ ∀ p ∈ μ.support, ∀ i, |p i| < B := by
  obtain ⟨C, hC⟩ := hb.exists_norm_le
  refine ⟨|C|+1, by positivity, fun p hp i => ?_⟩
  have h : |p i| ≤ ‖p‖ := by rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le p i
  linarith [hC p hp, le_abs_self C]

theorem mass_le_support {S T : Set Plane} (h : ∀ p ∈ μ.support, p ∈ S → p ∈ T) :
    μ.real S ≤ μ.real T := by
  apply ENNReal.toReal_mono (measure_ne_top μ T)
  apply measure_mono_ae
  filter_upwards [Measure.support_mem_ae (μ := μ)] with p hp using h p hp

end TopComb.DissectedWheel

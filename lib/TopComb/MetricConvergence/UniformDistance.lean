module

public import TopComb.MetricConvergence.ApproxIsometry

/-!
# The uniform distance

Metric spaces `X n` converge uniformly to `Y` if there are homeomorphisms `X n → Y` whose
distortions converge to zero (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry* (2001),
Definition 7.1.5). This is the convergence for the distance `uniformEDist X Y`, the infimum of the
distortions of the homeomorphisms from `X` to `Y`, with the value `∞` if there is none.

## Main results

* `uniformEDist_self`, `uniformEDist_comm`, `uniformEDist_triangle`: an extended pseudometric.
* `uniformEDist_le_ofReal`, `exists_homeomorph_of_uniformEDist_lt`: the distance in terms of
  homeomorphisms that change distances by at most `ε`.
* `tendsto_uniformEDist_iff`, `tendsto_uniformEDist_atTop_iff`: uniform convergence.
* `correspondenceEGHDist_le_uniformEDist`: `d_GH ≤ uniformEDist / 2`. Hence uniform convergence
  implies Gromov–Hausdorff convergence, `tendsto_correspondenceEGHDist_of_uniformEDist`.
-/

@[expose] public section

open Filter Metric Set Topology
open scoped ENNReal NNReal

namespace TopComb.MetricConvergence

variable {X Y Z : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] [PseudoMetricSpace Z]

/-! ### The distortion of maps -/

theorem mapEDistortion_comp_le (g : Y → Z) (f : X → Y) :
    mapEDistortion (g ∘ f) ≤ mapEDistortion f + mapEDistortion g :=
  mapEDistortion_le_iff.2 fun x x' ↦ (edist_triangle _ (dist (f x) (f x')) _).trans
    (add_le_add (edist_dist_le_mapEDistortion f x x')
      (edist_dist_le_mapEDistortion g (f x) (f x')))

theorem mapEDistortion_symm (e : X ≃ Y) : mapEDistortion e.symm = mapEDistortion e := by
  have key {X Y : Type _} [PseudoMetricSpace X] [PseudoMetricSpace Y] (e : X ≃ Y) :
      mapEDistortion e.symm ≤ mapEDistortion e := mapEDistortion_le_iff.2 fun y y' ↦ by
    simpa [edist_comm] using edist_dist_le_mapEDistortion e (e.symm y) (e.symm y')
  refine le_antisymm (key e) ?_
  refine mapEDistortion_le_iff.2 fun x x' ↦ ?_
  simpa [edist_comm] using edist_dist_le_mapEDistortion e.symm (e x) (e x')

theorem mapEDistortion_eq_zero_iff {f : X → Y} : mapEDistortion f = 0 ↔ Isometry f := by
  rw [← nonpos_iff_eq_zero, ← ENNReal.ofReal_zero, mapEDistortion_le_ofReal_iff le_rfl,
    isometry_iff_dist_eq]
  simp only [abs_nonpos_iff, sub_eq_zero]

/-! ### The uniform distance -/

variable (X Y) in
/-- The **uniform distance** of two metric spaces: the infimum of the distortions of the
homeomorphisms from `X` to `Y`, and `∞` if there is no homeomorphism. -/
noncomputable def uniformEDist : ℝ≥0∞ := ⨅ e : X ≃ₜ Y, mapEDistortion e

@[simp]
theorem uniformEDist_self : uniformEDist X X = 0 :=
  nonpos_iff_eq_zero.1 <| (iInf_le _ (Homeomorph.refl X)).trans
    (mapEDistortion_eq_zero_iff.2 isometry_id).le

variable (X Y) in
theorem uniformEDist_comm : uniformEDist X Y = uniformEDist Y X := by
  have h : Function.Surjective (Homeomorph.symm : (X ≃ₜ Y) → (Y ≃ₜ X)) :=
    fun e ↦ ⟨e.symm, e.symm_symm⟩
  exact h.iInf_congr _ fun e ↦ mapEDistortion_symm e.toEquiv

variable (X Y Z) in
theorem uniformEDist_triangle :
    uniformEDist X Z ≤ uniformEDist X Y + uniformEDist Y Z := by
  refine ENNReal.le_iInf_add_iInf fun e e' ↦ (iInf_le _ (e.trans e')).trans ?_
  exact mapEDistortion_comp_le e' e

theorem uniformEDist_le_ofReal {ε : ℝ} (hε : 0 ≤ ε) (e : X ≃ₜ Y)
    (h : ∀ x x', |dist (e x) (e x') - dist x x'| ≤ ε) : uniformEDist X Y ≤ ENNReal.ofReal ε :=
  (iInf_le _ e).trans ((mapEDistortion_le_ofReal_iff hε).2 h)

theorem exists_homeomorph_of_uniformEDist_lt {ε : ℝ} (h : uniformEDist X Y < ENNReal.ofReal ε) :
    ∃ e : X ≃ₜ Y, ∀ x x', |dist (e x) (e x') - dist x x'| ≤ ε := by
  obtain ⟨e, he⟩ := iInf_lt_iff.1 h
  exact ⟨e, (mapEDistortion_le_ofReal_iff (ENNReal.ofReal_pos.1 (h.bot_lt)).le).1 he.le⟩

/-- Isometric spaces have uniform distance zero. -/
theorem uniformEDist_eq_zero_of_isometryEquiv (e : X ≃ᵢ Y) : uniformEDist X Y = 0 :=
  nonpos_iff_eq_zero.1 <| (iInf_le _ e.toHomeomorph).trans
    (mapEDistortion_eq_zero_iff.2 e.isometry).le

/-- The Gromov–Hausdorff distance is at most half the uniform distance. -/
theorem correspondenceEGHDist_le_uniformEDist :
    correspondenceEGHDist X Y ≤ uniformEDist X Y / 2 := by
  rw [correspondenceEGHDist_def]
  gcongr
  refine le_iInf fun e ↦ (iInf₂_le (range fun x ↦ (x, e x))
    ⟨fun x ↦ ⟨e x, x, rfl⟩, fun y ↦ ⟨e.symm y, e.symm y, by simp⟩⟩).trans ?_
  refine edistortion_le_iff.2 ?_
  rintro _ ⟨x, rfl⟩ _ ⟨x', rfl⟩
  exact edist_dist_le_mapEDistortion e x x'

/-! ### Uniform convergence -/

section Convergence

variable {ι : Type*} {l : Filter ι} {X : ι → Type*} [∀ i, PseudoMetricSpace (X i)]
  {Y : Type*} [PseudoMetricSpace Y]

theorem tendsto_uniformEDist_iff : Tendsto (fun i ↦ uniformEDist (X i) Y) l (𝓝 0) ↔
    ∀ ε > 0, ∀ᶠ i in l, ∃ e : X i ≃ₜ Y, ∀ x x', |dist (e x) (e x') - dist x x'| ≤ ε := by
  rw [ENNReal.tendsto_nhds_zero]
  refine ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ ?_⟩
  · filter_upwards [h (ENNReal.ofReal (ε / 2)) (by positivity)] with i hi
    exact exists_homeomorph_of_uniformEDist_lt
      (hi.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hε).2 (by linarith)))
  · obtain ⟨r, hr0, hr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hε
    filter_upwards [h r (by simpa using hr0)] with i ⟨e, he⟩
    exact (uniformEDist_le_ofReal r.coe_nonneg e he).trans (by simpa using hr.le)

/-- **Uniform convergence.** For a sequence of spaces that are homeomorphic to `Y`, the uniform
distances to `Y` converge to zero if and only if there are homeomorphisms `X n → Y` whose
distortions converge to zero (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry* (2001),
Definition 7.1.5 and Exercise 7.1.7). -/
theorem tendsto_uniformEDist_atTop_iff {X : ℕ → Type*} [∀ n, PseudoMetricSpace (X n)]
    (hX : ∀ n, Nonempty (X n ≃ₜ Y)) : Tendsto (fun n ↦ uniformEDist (X n) Y) atTop (𝓝 0) ↔
      ∃ e : ∀ n, X n ≃ₜ Y, Tendsto (fun n ↦ mapEDistortion (e n)) atTop (𝓝 0) := by
  refine ⟨fun h ↦ ?_, fun ⟨e, he⟩ ↦
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he (fun _ ↦ zero_le)
      fun n ↦ iInf_le _ (e n)⟩
  have key (n : ℕ) : ∃ e : X n ≃ₜ Y, mapEDistortion e ≤ uniformEDist (X n) Y + (n : ℝ≥0∞)⁻¹ := by
    by_cases hn : uniformEDist (X n) Y = ⊤
    · exact ⟨(hX n).some, by simp [hn]⟩
    · obtain ⟨e, he⟩ := iInf_lt_iff.1 (show uniformEDist (X n) Y < uniformEDist (X n) Y +
        (n : ℝ≥0∞)⁻¹ from ENNReal.lt_add_right hn (by simp))
      exact ⟨e, he.le⟩
  choose e he using key
  refine ⟨e, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
    (fun _ ↦ zero_le) he⟩
  simpa using h.add ENNReal.tendsto_inv_nat_nhds_zero

/-- Uniform convergence implies Gromov–Hausdorff convergence. -/
theorem tendsto_correspondenceEGHDist_of_uniformEDist
    (h : Tendsto (fun i ↦ uniformEDist (X i) Y) l (𝓝 0)) :
    Tendsto (fun i ↦ correspondenceEGHDist (X i) Y) l (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ ↦ zero_le) fun _ ↦
    correspondenceEGHDist_le_uniformEDist.trans ENNReal.half_le_self

end Convergence

end TopComb.MetricConvergence

module

public import TopComb.MetricThickening.CriticalSphere.SphereCritical

@[expose] public section

/-!
# Chordal versions of Proposition 5.3

The identity on the unit sphere transports the geodesic proof via the chord-angle
homeomorphism of metric thickenings.

The numbered statements are those of M. Adamaszek, H. Adams, F. Frick, *Metric reconstruction via
optimal transport*, arXiv:1706.04876.
-/

noncomputable section

open TopComb TopComb.Discontinuity Real
open scoped Classical ContinuousMap

namespace TopComb.CriticalSphere

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The chordal diameter of an inscribed regular simplex. -/
def regularSimplexChord (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    ℝ := √(2 + 2 / (Module.finrank ℝ E : ℝ))

theorem regularSimplexChord_pos : 0 < regularSimplexChord E := by
  unfold regularSimplexChord
  positivity

theorem regularSimplexChord_le_two (hdim : 0 < Module.finrank ℝ E) :
    regularSimplexChord E ≤ 2 := by
  have h : (1 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hdim
  rw [regularSimplexChord, sqrt_le_left (by norm_num : (0 : ℝ) ≤ 2)]
  have h' : 2 / (Module.finrank ℝ E : ℝ) ≤ 2 :=
    (div_le_iff₀ (by linarith)).mpr (by linarith)
  linarith

theorem arcsin_regularSimplexChord (hdim : 0 < Module.finrank ℝ E) :
    2 * arcsin (regularSimplexChord E / 2) = regularSimplexAngle E := by
  let c := regularSimplexChord E
  have hc : c ≤ 2 := regularSimplexChord_le_two hdim
  have hc0 : 0 ≤ c := regularSimplexChord_pos.le
  have ha : 0 ≤ arcsin (c / 2) := arcsin_nonneg.mpr (by positivity)
  have hπ := arcsin_le_pi_div_two (c / 2)
  have hc2 : c ^ 2 = 2 + 2 / (Module.finrank ℝ E : ℝ) := by
    unfold c regularSimplexChord
    rw [sq_sqrt (by positivity)]
  have hs : sin (arcsin (c / 2)) = c / 2 := sin_arcsin (by linarith) (by linarith)
  have heq : cos (2 * arcsin (c / 2)) = -1 / (Module.finrank ℝ E : ℝ) := by
    rw [cos_two_mul_eq_one_sub, hs]
    linear_combination -1 / 2 * hc2
  change 2 * arcsin (c / 2) = arccos _
  rw [← heq, arccos_cos (by linarith) (by linarith)]

theorem regularSimplexAngle_pos (hdim : 0 < Module.finrank ℝ E) :
    0 < regularSimplexAngle E := by
  rw [← arcsin_regularSimplexChord hdim]
  exact mul_pos (by norm_num) (arcsin_pos.mpr (half_pos regularSimplexChord_pos))

variable [FiniteDimensional ℝ E]

/-- Proposition 5.3 for the closed chordal thickening below the regular-simplex diameter. -/
theorem proposition_5_3_subcritical_chordal_le (hdim : 0 < Module.finrank ℝ E)
    {c : ℝ} (hc0 : 0 < c) (hc : c < regularSimplexChord E) :
    ∃ e : ComplexThickening (vietorisRipsLe (Metric.sphere (0 : E) 1) c) ≃ₕ
        Metric.sphere (0 : E) 1,
      (∀ μ, ∃ hm : sphereMean (FiniteProbability.map AngSphere.ofSphere μ.1) ≠ 0,
        e.toFun μ = (AngSphere.normalize _ hm).toSphere) ∧
      ∀ x, e.invFun x = ComplexThickening.diracMap (singleton_mem_vietorisRipsLe hc0.le) x := by
  have hc2 := hc.le.trans (regularSimplexChord_le_two hdim)
  have hr0 : 0 < 2 * arcsin (c / 2) := mul_pos (by norm_num) (arcsin_pos.mpr (half_pos hc0))
  have hr : 2 * arcsin (c / 2) < regularSimplexAngle E := by
    rw [← arcsin_regularSimplexChord hdim]
    exact mul_lt_mul_of_pos_left (strictMonoOn_arcsin (by constructor <;> linarith)
      (by constructor <;> linarith [regularSimplexChord_pos (E := E),
        regularSimplexChord_le_two (E := E) hdim]) (by linarith)) (by norm_num)
  obtain ⟨e₀, h₁, h₂⟩ := proposition_5_3_subcritical_le hdim hr0 hr
  refine exists_chord_homotopyEquiv (fun σ hσ => ?_) (fun τ hτ => ?_) _ _ e₀ h₁ h₂
  · refine ⟨hσ.1.image _, ?_⟩
    simp only [Finset.mem_image]
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact (chord_le_iff hc0.le hc2 x y).mp (hσ.2 x hx y hy)
  · refine ⟨hτ.1.image _, ?_⟩
    simp only [Finset.mem_image]
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact (chord_le_iff hc0.le hc2 _ _).mpr (hτ.2 x hx y hy)

/-- Proposition 5.3 for the open chordal thickening through the regular-simplex diameter. -/
theorem proposition_5_3_through_critical_chordal_lt (hdim : 0 < Module.finrank ℝ E)
    {c : ℝ} (hc0 : 0 < c) (hc : c ≤ regularSimplexChord E) :
    ∃ e : ComplexThickening (vietorisRipsLt (Metric.sphere (0 : E) 1) c) ≃ₕ
        Metric.sphere (0 : E) 1,
      (∀ μ, ∃ hm : sphereMean (FiniteProbability.map AngSphere.ofSphere μ.1) ≠ 0,
        e.toFun μ = (AngSphere.normalize _ hm).toSphere) ∧
      ∀ x, e.invFun x = ComplexThickening.diracMap (singleton_mem_vietorisRipsLt hc0) x := by
  have hc2 := hc.trans (regularSimplexChord_le_two hdim)
  have hr0 : 0 < 2 * arcsin (c / 2) := mul_pos (by norm_num) (arcsin_pos.mpr (half_pos hc0))
  have hr : 2 * arcsin (c / 2) ≤ regularSimplexAngle E := by
    rw [← arcsin_regularSimplexChord hdim]
    exact mul_le_mul_of_nonneg_left (arcsin_le_arcsin (by linarith)) (by norm_num)
  obtain ⟨e₀, h₁, h₂⟩ := proposition_5_3_through_critical_lt hdim hr0 hr
  refine exists_chord_homotopyEquiv (fun σ hσ => ?_) (fun τ hτ => ?_) _ _ e₀ h₁ h₂
  · refine ⟨hσ.1.image _, ?_⟩
    simp only [Finset.mem_image]
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact (chord_lt_iff hc0.le hc2 x y).mp (hσ.2 x hx y hy)
  · refine ⟨hτ.1.image _, ?_⟩
    simp only [Finset.mem_image]
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact (chord_lt_iff hc0.le hc2 _ _).mpr (hτ.2 x hx y hy)

omit [FiniteDimensional ℝ E] in
/-- At the critical diameter, the chordal and angular metrics give the same thickening topology. -/
def criticalChordAngleHomeomorph (hdim : 0 < Module.finrank ℝ E) :
    ComplexThickening (vietorisRipsLe (Metric.sphere (0 : E) 1) (regularSimplexChord E)) ≃ₜ
      ComplexThickening (vietorisRipsLe (AngSphere E) (regularSimplexAngle E)) := by
  have hle := chord_le_iff (E := E) regularSimplexChord_pos.le (regularSimplexChord_le_two hdim)
  simp only [arcsin_regularSimplexChord hdim] at hle
  refine chordAngleHomeomorph (fun σ hσ => ?_) (fun τ hτ => ?_)
  · refine ⟨hσ.1.image _, ?_⟩
    simp only [Finset.mem_image]
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact (hle x y).mp (hσ.2 x hx y hy)
  · refine ⟨hτ.1.image _, ?_⟩
    simp only [Finset.mem_image]
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact (hle x.toSphere y.toSphere).mpr (hτ.2 x hx y hy)

/-- The set of laws on the full regular simplices in the critical chordal thickening. -/
def regularSimplexChordalLaws (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    Set (ComplexThickening (vietorisRipsLe (Metric.sphere (0 : E) 1) (regularSimplexChord E))) :=
  {μ | IsRegularSphereSimplex ((FiniteProbability.map AngSphere.ofSphere μ.1).weights.support)}

/-- Proposition 5.3 for the critical closed chordal thickening with the open regular simplices
removed. -/
theorem proposition_5_3_critical_chordal (hdim : 0 < Module.finrank ℝ E) :
    ∃ e : {μ // μ ∉ regularSimplexChordalLaws E} ≃ₕ Metric.sphere (0 : E) 1,
      (∀ μ, ∃ hm : sphereMean (FiniteProbability.map AngSphere.ofSphere μ.1.1) ≠ 0,
        e.toFun μ = (AngSphere.normalize _ hm).toSphere) ∧
      ∀ x, (e.invFun x).1.1 = FiniteProbability.dirac x := by
  let j := criticalChordAngleHomeomorph hdim
  have hj (μ : ComplexThickening (vietorisRipsLe (Metric.sphere (0 : E) 1)
      (regularSimplexChord E))) : μ ∉ regularSimplexChordalLaws E ↔ j μ ∉ regularSimplexLaws E :=
    Iff.rfl
  let k := j.subtype (p := fun μ => μ ∉ regularSimplexChordalLaws E)
    (q := fun μ => μ ∉ regularSimplexLaws E) hj
  obtain ⟨e₀, h₁, h₂⟩ := proposition_5_3_critical hdim
  refine ⟨(k.toHomotopyEquiv.trans e₀).trans AngSphere.homeomorph.toHomotopyEquiv,
    fun μ => ?_, fun x => ?_⟩
  · obtain ⟨hm, h⟩ := h₁ (k μ)
    refine ⟨hm, ?_⟩
    change (e₀.toFun (k μ)).toSphere = _
    rw [h]
    rfl
  · change FiniteProbability.map AngSphere.toSphere (e₀.invFun (AngSphere.ofSphere x)).1.1 = _
    rw [h₂, FiniteProbability.map_dirac, AngSphere.toSphere_ofSphere]

end TopComb.CriticalSphere

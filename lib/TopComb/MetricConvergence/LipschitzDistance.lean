module

public import TopComb.MetricConvergence.UniformDistance
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
public import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# The Lipschitz distance

The dilatation of a map `f` is `sup d(f x, f x') / d(x, x')`, the least Lipschitz constant. The
Lipschitz distance of two metric spaces is the infimum of `log max {1, dil e, dil e⁻¹}` over the
homeomorphisms `e : X → Y`, with the value `∞` if there is no bi-Lipschitz homeomorphism
(D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry* (2001), Definition 7.2.1). The
number `1` in the maximum matters only for spaces with at most one point, whose maps have dilatation
zero.

## Main definitions

* `dilatation f`, with values in `[0, ∞]`; `dilatation_le_iff`.
* `lipschitzEDist X Y`, with values in `[0, ∞]`.

## Main results

* `lipschitzEDist_lt_iff`: the distance is less than `r` if and only if some homeomorphism and its
  inverse have Lipschitz constant `exp s` with `s < r`.
* `lipschitzEDist_self`, `lipschitzEDist_comm`, `lipschitzEDist_triangle`; for compact spaces
  `lipschitzEDist_eq_zero_iff`: the distance is zero if and only if the spaces are isometric.
* `uniformEDist_le_of_lipschitz`, `tendsto_uniformEDist_of_lipschitzEDist`: Lipschitz convergence to
  a bounded space implies uniform convergence.
* `tendsto_lipschitzEDist_iff_uniformEDist`: the converse holds for a finite limit space.
* `tendsto_uniformEDist_rootInterval`, `lipschitzEDist_rootInterval`: the converse does not hold for
  the interval `[0, 1]`: its metrics `|x - y| + √|x - y| / (n + 1)` converge uniformly to `|x - y|`,
  and none of them is bi-Lipschitz equivalent to `|x - y|`.
-/

@[expose] public section

open Filter Metric Set Topology
open scoped ENNReal NNReal

namespace TopComb.MetricConvergence

variable {X Y Z : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] [PseudoMetricSpace Z]

/-! ### The dilatation -/

/-- The **dilatation** of a map between metric spaces, `sup d(f x, f x') / d(x, x')`, where `0 / 0`
is `0`. It is finite if and only if `f` is Lipschitz, and then it is the least Lipschitz constant.
-/
noncomputable def dilatation (f : X → Y) : ℝ≥0∞ := ⨆ (x) (x'), edist (f x) (f x') / edist x x'

theorem dilatation_le_iff {f : X → Y} {K : ℝ≥0} : dilatation f ≤ K ↔ LipschitzWith K f := by
  simp only [dilatation, iSup_le_iff, LipschitzWith]
  exact forall₂_congr fun x x' ↦
    ENNReal.div_le_iff_le_mul (.inr ENNReal.coe_ne_top) (.inl (edist_ne_top x x'))

theorem dilatation_ne_top_iff {f : X → Y} : dilatation f ≠ ⊤ ↔ ∃ K, LipschitzWith K f :=
  ⟨fun h ↦ ⟨(dilatation f).toNNReal, dilatation_le_iff.1 (ENNReal.coe_toNNReal h).ge⟩,
    fun ⟨_, hK⟩ ↦ ne_top_of_le_ne_top ENNReal.coe_ne_top (dilatation_le_iff.2 hK)⟩

theorem dilatation_comp_le {g : Y → Z} {f : X → Y} (hg : dilatation g ≠ ⊤)
    (hf : dilatation f ≠ ⊤) : dilatation (g ∘ f) ≤ dilatation g * dilatation f := by
  lift dilatation g to ℝ≥0 using hg with K hK
  lift dilatation f to ℝ≥0 using hf with L hL
  rw [← ENNReal.coe_mul, dilatation_le_iff]
  exact (dilatation_le_iff.1 hK.ge).comp (dilatation_le_iff.1 hL.ge)

/-! ### The distance -/

variable (X Y) in
/-- The **Lipschitz distance** of two metric spaces: the infimum of `log max {1, dil e, dil e⁻¹}`
over the homeomorphisms `e : X → Y`. It is `∞` if there is no bi-Lipschitz homeomorphism (D. Burago,
Y. Burago, S. Ivanov, *A Course in Metric Geometry* (2001), Definition 7.2.1). -/
noncomputable def lipschitzEDist : ℝ≥0∞ :=
  ⨅ e : X ≃ₜ Y, (ENNReal.log (max 1 (max (dilatation e) (dilatation e.symm)))).toENNReal

/-- The homeomorphism `e` and its inverse have the Lipschitz constant `exp r`. -/
def IsExpBiLipschitz (r : ℝ) (e : X ≃ₜ Y) : Prop :=
  ∀ x x', dist (e x) (e x') ≤ Real.exp r * dist x x' ∧ dist x x' ≤ Real.exp r * dist (e x) (e x')

theorem toENNReal_log_max_le_iff {e : X ≃ₜ Y} {r : ℝ} (hr : 0 ≤ r) :
    (ENNReal.log (max 1 (max (dilatation e) (dilatation e.symm)))).toENNReal ≤ ENNReal.ofReal r ↔
      IsExpBiLipschitz r e := by
  have h1 : ENNReal.ofReal r = ((r : ℝ) : EReal).toENNReal := by
    rw [EReal.toENNReal_of_ne_top (EReal.coe_ne_top r), EReal.toReal_coe]
  have h2 (m : ℝ≥0∞) (hm : 1 ≤ m) : (ENNReal.log m).toENNReal ≤ ENNReal.ofReal r ↔
      m ≤ (Real.exp r).toNNReal := by
    have h3 : ENNReal.log ((Real.exp r).toNNReal) = (r : EReal) := by
      change ENNReal.log (ENNReal.ofReal (Real.exp r)) = _
      rw [ENNReal.log_ofReal_of_pos (Real.exp_pos r), Real.log_exp]
    rw [← ENNReal.log_le_log_iff (x := m), h3, h1]
    have hr' : (0 : EReal) ≤ (r : EReal) := by exact_mod_cast hr
    rw [← EReal.coe_ennreal_le_coe_ennreal_iff, EReal.coe_toENNReal hr',
      EReal.coe_toENNReal (ENNReal.zero_le_log_iff.2 hm)]
  have h4 : (1 : ℝ≥0∞) ≤ (Real.exp r).toNNReal := by
    simpa [Real.one_le_toNNReal] using hr
  rw [h2 _ (le_max_left _ _), max_le_iff, max_le_iff, and_iff_right h4, dilatation_le_iff,
    dilatation_le_iff, lipschitzWith_iff_dist_le_mul, lipschitzWith_iff_dist_le_mul,
    Real.coe_toNNReal _ (Real.exp_pos r).le]
  refine ⟨fun h x x' ↦ ⟨h.1 x x', by simpa using h.2 (e x) (e x')⟩,
    fun h ↦ ⟨fun x x' ↦ (h x x').1, fun y y' ↦ ?_⟩⟩
  simpa using (h (e.symm y) (e.symm y')).2

theorem lipschitzEDist_le_ofReal {r : ℝ} (hr : 0 ≤ r) {e : X ≃ₜ Y} (he : IsExpBiLipschitz r e) :
    lipschitzEDist X Y ≤ ENNReal.ofReal r :=
  (iInf_le _ e).trans ((toENNReal_log_max_le_iff hr).2 he)

/-- The Lipschitz distance is less than `r` if and only if a homeomorphism `e` and its inverse have
the Lipschitz constant `exp s` for some `s < r`. -/
theorem lipschitzEDist_lt_iff {r : ℝ} : lipschitzEDist X Y < ENNReal.ofReal r ↔
    ∃ s, 0 ≤ s ∧ s < r ∧ ∃ e : X ≃ₜ Y, IsExpBiLipschitz s e := by
  refine ⟨fun h ↦ ?_, fun ⟨s, hs, hsr, e, he⟩ ↦ (lipschitzEDist_le_ofReal hs he).trans_lt
    ((ENNReal.ofReal_lt_ofReal_iff (hs.trans_lt hsr)).2 hsr)⟩
  obtain ⟨e, he⟩ := iInf_lt_iff.1 h
  have hne := ne_top_of_lt he
  refine ⟨_, ENNReal.toReal_nonneg, ?_, e, (toENNReal_log_max_le_iff ENNReal.toReal_nonneg).1
    (ENNReal.ofReal_toReal hne).ge⟩
  rw [← ENNReal.ofReal_toReal hne] at he
  exact (ENNReal.ofReal_lt_ofReal_iff'.1 he).1

/-- The Lipschitz distance is finite if and only if there is a bi-Lipschitz homeomorphism. -/
theorem lipschitzEDist_ne_top_iff : lipschitzEDist X Y ≠ ⊤ ↔
    ∃ e : X ≃ₜ Y, (∃ K, LipschitzWith K e) ∧ ∃ K, LipschitzWith K e.symm := by
  simp only [lipschitzEDist, ne_eq, iInf_eq_top, not_forall, EReal.toENNReal_eq_top_iff,
    ENNReal.log_eq_top_iff, max_eq_top, ENNReal.one_ne_top, false_or, not_or,
    ← dilatation_ne_top_iff]

@[simp]
theorem lipschitzEDist_self : lipschitzEDist X X = 0 := by
  simpa using lipschitzEDist_le_ofReal le_rfl (e := Homeomorph.refl X) fun x x' ↦ by simp

/-- Isometric spaces have Lipschitz distance zero. -/
theorem lipschitzEDist_eq_zero_of_isometryEquiv (e : X ≃ᵢ Y) : lipschitzEDist X Y = 0 := by
  simpa using lipschitzEDist_le_ofReal le_rfl (e := e.toHomeomorph) fun x x' ↦ by simp [e.dist_eq]

variable (X Y) in
theorem lipschitzEDist_comm : lipschitzEDist X Y = lipschitzEDist Y X := by
  have h : Function.Surjective (Homeomorph.symm : (X ≃ₜ Y) → (Y ≃ₜ X)) :=
    fun e ↦ ⟨e.symm, e.symm_symm⟩
  refine h.iInf_congr _ fun e ↦ ?_
  rw [Homeomorph.symm_symm, max_comm (dilatation e.symm)]

theorem IsExpBiLipschitz.trans {r s : ℝ} {e : X ≃ₜ Y} {e' : Y ≃ₜ Z} (he : IsExpBiLipschitz r e)
    (he' : IsExpBiLipschitz s e') : IsExpBiLipschitz (r + s) (e.trans e') := fun x x' ↦ by
  obtain ⟨h1, h2⟩ := he x x'
  obtain ⟨h3, h4⟩ := he' (e x) (e x')
  rw [Real.exp_add]
  refine ⟨?_, ?_⟩
  · calc _ ≤ Real.exp s * (Real.exp r * dist x x') :=
          h3.trans (mul_le_mul_of_nonneg_left h1 (Real.exp_pos s).le)
      _ = _ := by ring
  · calc _ ≤ Real.exp r * (Real.exp s * dist (e' (e x)) (e' (e x'))) :=
          h2.trans (mul_le_mul_of_nonneg_left h4 (Real.exp_pos r).le)
      _ = _ := by rw [← mul_assoc]; rfl

variable (X Y Z) in
/-- The triangle inequality for the Lipschitz distance. -/
theorem lipschitzEDist_triangle :
    lipschitzEDist X Z ≤ lipschitzEDist X Y + lipschitzEDist Y Z := by
  refine ENNReal.le_iInf_add_iInf fun e e' ↦ ?_
  set a := (ENNReal.log (max 1 (max (dilatation e) (dilatation e.symm)))).toENNReal with ha
  set b := (ENNReal.log (max 1 (max (dilatation e') (dilatation e'.symm)))).toENNReal with hb
  by_cases hab : a = ⊤ ∨ b = ⊤
  · rcases hab with h | h <;> simp [h]
  obtain ⟨h1, h2⟩ := not_or.1 hab
  have h3 : IsExpBiLipschitz a.toReal e := (toENNReal_log_max_le_iff ENNReal.toReal_nonneg).1
    (ENNReal.ofReal_toReal h1).ge
  have h4 : IsExpBiLipschitz b.toReal e' := (toENNReal_log_max_le_iff ENNReal.toReal_nonneg).1
    (ENNReal.ofReal_toReal h2).ge
  refine (lipschitzEDist_le_ofReal (by positivity) (h3.trans h4)).trans ?_
  rw [ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal h1,
    ENNReal.ofReal_toReal h2]

/-! ### Comparison with the uniform distance -/

/-- If `Y` has diameter at most `D`, a homeomorphism that is bi-Lipschitz with constant `exp r` has
distortion at most `(exp r - 1) D`. -/
theorem IsExpBiLipschitz.abs_dist_sub_le {r D : ℝ} {e : X ≃ₜ Y} (he : IsExpBiLipschitz r e)
    (hr : 0 ≤ r) (hD : ∀ y y' : Y, dist y y' ≤ D) (x x' : X) :
    |dist (e x) (e x') - dist x x'| ≤ (Real.exp r - 1) * D := by
  obtain ⟨h1, h2⟩ := he x x'
  have h3 : 0 ≤ Real.exp r - 1 := sub_nonneg.2 (Real.one_le_exp hr)
  have h4 := mul_le_mul_of_nonneg_left (hD (e x) (e x')) h3
  have h5 : 0 < Real.exp r := Real.exp_pos r
  have h6 := mul_nonneg h3 (dist_nonneg (x := e x) (y := e x'))
  refine abs_le.2 ⟨by linarith, ?_⟩
  refine le_trans ?_ h4
  have h7 : Real.exp r * (dist (e x) (e x') - dist x x') ≤
      Real.exp r * ((Real.exp r - 1) * dist (e x) (e x')) := by
    nlinarith [mul_nonneg h3 h6]
  exact le_of_mul_le_mul_left h7 h5

theorem uniformEDist_le_of_lipschitz {r D : ℝ} {e : X ≃ₜ Y} (he : IsExpBiLipschitz r e)
    (hr : 0 ≤ r) (hD0 : 0 ≤ D) (hD : ∀ y y' : Y, dist y y' ≤ D) :
    uniformEDist X Y ≤ ENNReal.ofReal ((Real.exp r - 1) * D) :=
  uniformEDist_le_ofReal (mul_nonneg (sub_nonneg.2 (Real.one_le_exp hr)) hD0) e
    (he.abs_dist_sub_le hr hD)

section Convergence

variable {ι : Type*} {l : Filter ι} {X : ι → Type*} [∀ i, PseudoMetricSpace (X i)]
  {Y : Type*}

theorem tendsto_lipschitzEDist_iff [PseudoMetricSpace Y] :
    Tendsto (fun i ↦ lipschitzEDist (X i) Y) l (𝓝 0) ↔
      ∀ r > 0, ∀ᶠ i in l, ∃ e : X i ≃ₜ Y, IsExpBiLipschitz r e := by
  rw [ENNReal.tendsto_nhds_zero]
  refine ⟨fun h r hr ↦ ?_, fun h ε hε ↦ ?_⟩
  · filter_upwards [h (ENNReal.ofReal (r / 2)) (by positivity)] with i hi
    obtain ⟨s, -, hsr, e, he⟩ := lipschitzEDist_lt_iff.1
      (hi.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hr).2 (half_lt_self hr)))
    have := Real.exp_le_exp.2 hsr.le
    exact ⟨e, fun x x' ↦ ⟨(he x x').1.trans (mul_le_mul_of_nonneg_right this dist_nonneg),
      (he x x').2.trans (mul_le_mul_of_nonneg_right this dist_nonneg)⟩⟩
  · obtain ⟨r, hr0, hr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hε
    filter_upwards [h r (by simpa using hr0)] with i ⟨e, he⟩
    exact (lipschitzEDist_le_ofReal r.coe_nonneg he).trans (by simpa using hr.le)

/-- **Lipschitz convergence implies uniform convergence** if the limit is bounded, in particular if
it is compact (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry* (2001),
Exercise 7.2.6). -/
theorem tendsto_uniformEDist_of_lipschitzEDist [PseudoMetricSpace Y] [BoundedSpace Y]
    (h : Tendsto (fun i ↦ lipschitzEDist (X i) Y) l (𝓝 0)) :
    Tendsto (fun i ↦ uniformEDist (X i) Y) l (𝓝 0) := by
  rw [tendsto_lipschitzEDist_iff] at h
  refine tendsto_uniformEDist_iff.2 fun ε hε ↦ ?_
  have hc : Tendsto (fun r ↦ (Real.exp r - 1) * diam (univ : Set Y)) (𝓝[>] 0) (𝓝 0) := by
    have : Continuous fun r ↦ (Real.exp r - 1) * diam (univ : Set Y) := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  obtain ⟨r, hr, hr0⟩ := ((hc.eventually_le_const hε).and self_mem_nhdsWithin).exists
  filter_upwards [h r hr0] with i ⟨e, he⟩
  exact ⟨e, fun x x' ↦ (he.abs_dist_sub_le (le_of_lt hr0) (fun y y' ↦ dist_le_diam_of_mem
    (Bornology.IsBounded.all univ) (mem_univ y) (mem_univ y')) x x').trans hr⟩

/-- If different points of `Y` have distance at least `δ`, a homeomorphism with distortion
`ε ≤ δ / 2` is bi-Lipschitz with constant `exp (2ε / δ)`. -/
theorem isExpBiLipschitz_of_abs_dist_sub_le {X : Type*} [MetricSpace X] [MetricSpace Y] {ε δ : ℝ}
    (hε : 0 ≤ ε) (hδ : 0 < δ) (hεδ : 2 * ε ≤ δ) (hY : ∀ y y' : Y, y ≠ y' → δ ≤ dist y y')
    {e : X ≃ₜ Y} (he : ∀ x x', |dist (e x) (e x') - dist x x'| ≤ ε) :
    IsExpBiLipschitz (2 * ε / δ) e := fun x x' ↦ by
  rcases eq_or_ne x x' with rfl | hx
  · simp
  have h1 := abs_le.1 (he x x')
  have h2 := hY _ _ (e.injective.ne hx)
  have h3 : 2 * ε / δ + 1 ≤ Real.exp (2 * ε / δ) := Real.add_one_le_exp _
  have h4 : 0 ≤ 2 * ε / δ := by positivity
  have h5 : 2 * ε / δ * (δ / 2) = ε := by field_simp
  constructor
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right h3 dist_nonneg)
    nlinarith [mul_le_mul_of_nonneg_left (show δ / 2 ≤ dist x x' by linarith) h4]
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right h3 dist_nonneg)
    nlinarith [mul_le_mul_of_nonneg_left (show δ / 2 ≤ dist (e x) (e x') by linarith) h4]

/-- In a finite metric space the distances of different points have a positive lower bound. -/
theorem exists_pos_le_dist_of_finite (Y : Type*) [MetricSpace Y] [Finite Y] :
    ∃ δ > 0, ∀ y y' : Y, y ≠ y' → δ ≤ dist y y' := by
  have hfin : {p : Y × Y | p.1 ≠ p.2}.Finite := toFinite _
  rcases {p : Y × Y | p.1 ≠ p.2}.eq_empty_or_nonempty with h | h
  · exact ⟨1, one_pos, fun y y' hy ↦ absurd (show (y, y') ∈ {p : Y × Y | p.1 ≠ p.2} from hy)
      (by simp [h])⟩
  · obtain ⟨p, hp, hmin⟩ := exists_min_image _ (fun p : Y × Y ↦ dist p.1 p.2) hfin h
    exact ⟨_, dist_pos.2 hp, fun y y' hy ↦ hmin (y, y') hy⟩

/-- **For a finite limit, uniform and Lipschitz convergence are equivalent** (D. Burago, Y. Burago,
S. Ivanov, *A Course in Metric Geometry* (2001), Exercise 7.2.7). -/
theorem tendsto_lipschitzEDist_iff_uniformEDist {X : ι → Type*} [∀ i, MetricSpace (X i)]
    [MetricSpace Y] [Finite Y] : Tendsto (fun i ↦ lipschitzEDist (X i) Y) l (𝓝 0) ↔
      Tendsto (fun i ↦ uniformEDist (X i) Y) l (𝓝 0) := by
  have : BoundedSpace Y := inferInstance
  refine ⟨tendsto_uniformEDist_of_lipschitzEDist,
    fun h ↦ tendsto_lipschitzEDist_iff.2 fun r hr ↦ ?_⟩
  obtain ⟨δ, hδ, hY⟩ := exists_pos_le_dist_of_finite Y
  set s := min r 1
  have hs : 0 < s := lt_min hr one_pos
  filter_upwards [tendsto_uniformEDist_iff.1 h (s * δ / 2) (by positivity)] with i ⟨e, he⟩
  have h1 := isExpBiLipschitz_of_abs_dist_sub_le (by positivity) hδ
    (by nlinarith [min_le_right r 1]) hY he
  have h2 : 2 * (s * δ / 2) / δ ≤ r := by
    rw [show 2 * (s * δ / 2) / δ = s by field_simp]
    exact min_le_left r 1
  exact ⟨e, fun x x' ↦ ⟨(h1 x x').1.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 h2)
    dist_nonneg), (h1 x x').2.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 h2)
    dist_nonneg)⟩⟩

end Convergence

/-! ### Compact spaces -/

/-- If a bounded space `Y` has Lipschitz distance zero from `X`, then the uniform distance is
zero. -/
theorem uniformEDist_eq_zero_of_lipschitzEDist [BoundedSpace Y] (h : lipschitzEDist X Y = 0) :
    uniformEDist X Y = 0 := by
  have h1 : Tendsto (fun _ : ℕ ↦ lipschitzEDist X Y) atTop (𝓝 0) := by simp [h]
  exact tendsto_nhds_unique tendsto_const_nhds (tendsto_uniformEDist_of_lipschitzEDist h1)

/-- Compact metric spaces with Gromov–Hausdorff distance zero are isometric. -/
theorem correspondenceEGHDist_eq_zero_iff {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    [CompactSpace X] [CompactSpace Y] :
    correspondenceEGHDist X Y = 0 ↔ Nonempty (X ≃ᵢ Y) := by
  refine ⟨fun h ↦ ?_, fun ⟨e⟩ ↦ ?_⟩
  · obtain ⟨f, hf⟩ := exists_isApproxIsometry_of_correspondenceEGHDist_lt (ε := 1)
      (h.trans_lt (by simp))
    rcases isEmpty_or_nonempty X with hX | hX
    · have : IsEmpty Y := by rw [← not_nonempty_iff, ← hf.nonempty_iff, not_nonempty_iff]; exact hX
      exact ⟨⟨Equiv.equivOfIsEmpty X Y, fun x ↦ isEmptyElim x⟩⟩
    · have : Nonempty Y := hf.nonempty_iff.1 hX
      rw [← GromovHausdorff.toGHSpace_eq_toGHSpace_iff_isometryEquiv, ← dist_eq_zero]
      change GromovHausdorff.ghDist X Y = 0
      rw [GromovHausdorff.ghDist_eq_toReal_correspondenceEGHDist, h, ENNReal.toReal_zero]
  · exact nonpos_iff_eq_zero.1 (e.isApproxIsometry.correspondenceEGHDist_le.trans (by simp))

/-- Compact metric spaces with uniform distance zero are isometric. -/
theorem uniformEDist_eq_zero_iff {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    [CompactSpace X] [CompactSpace Y] : uniformEDist X Y = 0 ↔ Nonempty (X ≃ᵢ Y) :=
  ⟨fun h ↦ correspondenceEGHDist_eq_zero_iff.1 <| nonpos_iff_eq_zero.1 <|
    correspondenceEGHDist_le_uniformEDist.trans (by simp [h]),
    fun ⟨e⟩ ↦ uniformEDist_eq_zero_of_isometryEquiv e⟩

/-- **Compact metric spaces have Lipschitz distance zero if and only if they are isometric**
(D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry* (2001), Theorem 7.2.4). -/
theorem lipschitzEDist_eq_zero_iff {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    [CompactSpace X] [CompactSpace Y] : lipschitzEDist X Y = 0 ↔ Nonempty (X ≃ᵢ Y) :=
  ⟨fun h ↦ uniformEDist_eq_zero_iff.1 (have : BoundedSpace Y := inferInstance
      uniformEDist_eq_zero_of_lipschitzEDist h),
    fun ⟨e⟩ ↦ lipschitzEDist_eq_zero_of_isometryEquiv e⟩

/-! ### Uniform convergence does not imply Lipschitz convergence -/

private theorem sqrt_add_le_add_sqrt' {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : √(a + b) ≤ √a + √b :=
  Real.sqrt_le_iff.2 ⟨by positivity, by
    nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sqrt_nonneg a, Real.sqrt_nonneg b,
      mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)]⟩

/-- The interval `[0, 1]` with the metric `|x - y| + √|x - y| / (n + 1)`. -/
@[nolint unusedArguments]
def RootInterval (_n : ℕ) : Type := unitInterval

/-- The point of the interval. -/
def RootInterval.val {n : ℕ} (x : RootInterval n) : ℝ := (x : unitInterval).1

noncomputable instance (n : ℕ) : MetricSpace (RootInterval n) where
  dist x y := |x.val - y.val| + √|x.val - y.val| / (n + 1)
  dist_self x := by simp
  dist_comm x y := by rw [abs_sub_comm]
  dist_triangle x y z := by
    have h := abs_sub_le x.val y.val z.val
    have h1 := (Real.sqrt_le_sqrt h).trans (sqrt_add_le_add_sqrt'
      (abs_nonneg _) (abs_nonneg _))
    have h2 := div_le_div_of_nonneg_right h1 (show (0 : ℝ) ≤ n + 1 by positivity)
    rw [add_div] at h2
    linarith
  eq_of_dist_eq_zero h := by
    have h1 := (add_eq_zero_iff_of_nonneg (abs_nonneg _) (by positivity)).1 h
    exact Subtype.ext (sub_eq_zero.1 (abs_eq_zero.1 h1.1))

theorem RootInterval.dist_eq {n : ℕ} (x y : RootInterval n) :
    dist x y = |x.val - y.val| + √|x.val - y.val| / (n + 1) := rfl

theorem RootInterval.abs_sub_le_one {n : ℕ} (x y : RootInterval n) : |x.val - y.val| ≤ 1 := by
  have h1 := (x : unitInterval).2
  have h2 := (y : unitInterval).2
  exact abs_le.2 ⟨by simp only [val]; linarith [h1.1, h2.2],
    by simp only [val]; linarith [h1.2, h2.1]⟩

/-- The identity map from the interval `[0, 1]` with its usual metric. -/
noncomputable def RootInterval.homeomorph (n : ℕ) : unitInterval ≃ₜ RootInterval n :=
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.refl unitInterval) <| by
    refine continuous_iff_continuousAt.2 fun x ↦ tendsto_iff_dist_tendsto_zero.2 ?_
    have : Continuous fun y : unitInterval ↦ |(y : ℝ) - x| + √|(y : ℝ) - x| / (n + 1) := by
      fun_prop
    have h := this.tendsto x
    rw [sub_self, abs_zero, Real.sqrt_zero, zero_div, add_zero] at h
    exact h

/-- The metrics `|x - y| + √|x - y| / (n + 1)` on `[0, 1]` converge uniformly to `|x - y|`. -/
theorem tendsto_uniformEDist_rootInterval :
    Tendsto (fun n ↦ uniformEDist (RootInterval n) unitInterval) atTop (𝓝 0) := by
  refine tendsto_uniformEDist_iff.2 fun ε hε ↦ ?_
  filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const hε] with n hn
  refine ⟨(RootInterval.homeomorph n).symm, fun x y ↦ ?_⟩
  have h1 : dist ((RootInterval.homeomorph n).symm x) ((RootInterval.homeomorph n).symm y) =
    |x.val - y.val| := rfl
  rw [h1, RootInterval.dist_eq, sub_add_cancel_left, abs_neg, abs_of_nonneg (by positivity)]
  refine (div_le_div_of_nonneg_right ?_ (by positivity)).trans hn
  exact Real.sqrt_le_one.2 (x.abs_sub_le_one y)

/-- The interval `[0, 1]` with the metric `|x - y| + √|x - y| / (n + 1)` is not bi-Lipschitz
equivalent to `[0, 1]` with the usual metric, because the inverse map would be Hölder with exponent
two. -/
theorem lipschitzEDist_rootInterval (n : ℕ) : lipschitzEDist (RootInterval n) unitInterval = ⊤ := by
  by_contra hne
  obtain ⟨e, -, K, hK⟩ := lipschitzEDist_ne_top_iff.1 hne
  let g (x : unitInterval) : ℝ := (e.symm x).val
  have hg : HolderWith ((K * (n + 1)) ^ 2) 2 g := fun a b ↦ by
    have h1 : √|g a - g b| / (n + 1) ≤ K * dist a b := le_trans
      (le_add_of_nonneg_left (abs_nonneg _)) (hK.dist_le_mul a b)
    have h2 : √|g a - g b| ≤ K * (n + 1) * dist a b := by
      rw [div_le_iff₀ (by positivity)] at h1
      linarith
    have h3 : dist (g a) (g b) ≤ ((K * (n + 1)) ^ 2 : ℝ≥0) * dist a b ^ (2 : ℝ) := by
      rw [Real.dist_eq, ← Real.sq_sqrt (abs_nonneg (g a - g b)), Real.rpow_two]
      refine (pow_le_pow_left₀ (Real.sqrt_nonneg _) h2 2).trans_eq ?_
      push_cast
      ring
    rw [edist_dist, edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg (by simp),
      ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul NNReal.zero_le_coe]
    exact ENNReal.ofReal_le_ofReal h3
  have h1 : dimH (Icc (0 : ℝ) 1) = 1 := by
    simpa using Real.dimH_of_nonempty_interior (E := ℝ) (s := Icc 0 1) (by simp)
  have h2 : range g = Icc (0 : ℝ) 1 := by
    refine subset_antisymm (range_subset_iff.2 fun x ↦ (e.symm x : unitInterval).2) fun t ht ↦ ?_
    let z : RootInterval n := (⟨t, ht⟩ : unitInterval)
    exact ⟨e z, by simp only [g, Homeomorph.symm_apply_apply]; rfl⟩
  have h3 : dimH (univ : Set unitInterval) = 1 := by
    rw [← h1, ← isometry_subtype_coe.dimH_image univ, image_univ, Subtype.range_coe]
  have h4 := hg.dimH_range_le two_pos
  rw [h2, h1, h3] at h4
  norm_num at h4

end TopComb.MetricConvergence

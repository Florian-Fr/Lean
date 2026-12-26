module

public import MetricGeometry.Chapter1.Section1Metrics
public import MetricGeometry.Chapter1.Section3Topology
public import PaperLib.Topology.MetricSpace.BiLipschitz
public import TopComb.MetricConvergence.LipschitzDistance
public import TopComb.AlexandrovSpaces.Spheres
import TopComb.LengthStructures.LocalProperties
import TopComb.FinslerVolume.NormVolume
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Chapter 1, Section 4: Lipschitz maps

D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, Section 1.4, pp. 9–10.

* `dil f`: the dilatation of a map between metric spaces with distances in `[0, ∞]`. For finite
  metrics it is `TopComb.MetricConvergence.dilatation f`.
* `dilAt f x`: the dilatation of `f` at the point `x`.
* `LipschitzEquivalent d₁ d₂`: two distance functions on the same set are Lipschitz equivalent.
-/

@[expose] public section

open Set Filter TauCeti TopComb.Discontinuity
open scoped ENNReal NNReal Topology Real

namespace MetricGeometry

section Dilatation

variable {X Y Z : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y] [PseudoEMetricSpace Z]

/-- **Definition 1.4.1** (p. 9): the dilatation of `f` is the infimum of its Lipschitz constants. It
is `∞` if `f` is not Lipschitz. -/
noncomputable def dil (f : X → Y) : ℝ≥0∞ := ⨅ (C : ℝ≥0) (_ : LipschitzWith C f), (C : ℝ≥0∞)

theorem dil_le {f : X → Y} {C : ℝ≥0} (h : LipschitzWith C f) : dil f ≤ C := iInf₂_le C h

theorem dil_lt_iff {f : X → Y} {a : ℝ≥0∞} : dil f < a ↔ ∃ C : ℝ≥0, LipschitzWith C f ∧ C < a := by
  simp only [dil, iInf_lt_iff, exists_prop]

theorem lipschitzWith_of_dil_lt {f : X → Y} {C : ℝ≥0} (h : dil f < C) : LipschitzWith C f := by
  obtain ⟨K, hK, hKC⟩ := dil_lt_iff.1 h
  exact hK.weaken (by exact_mod_cast hKC.le)

/-- **Definition 1.4.1** (p. 9): the Lipschitz maps, and a map is Lipschitz if and only if its
dilatation is finite. -/
theorem definition_1_4_1 {f : X → Y} :
    ((∃ C, LipschitzWith C f) ↔ ∃ C : ℝ≥0, ∀ x₁ x₂, edist (f x₁) (f x₂) ≤ C * edist x₁ x₂) ∧
      ((∃ C, LipschitzWith C f) ↔ dil f < ∞) := by
  refine ⟨Iff.rfl, ?_⟩
  simp only [dil_lt_iff, ENNReal.coe_lt_top, and_true]

/-- If the distances of `X` are finite, or `C ≠ 0`, then `dil f ≤ C` means that `C` is a Lipschitz
constant. -/
theorem dil_le_iff {f : X → Y} {C : ℝ≥0} (h : C ≠ 0 ∨ ∀ x y : X, edist x y ≠ ∞) :
    dil f ≤ C ↔ LipschitzWith C f := by
  refine ⟨fun hC x y => ?_, dil_le⟩
  refine ENNReal.le_mul_of_forall_lt (h.imp (ENNReal.coe_ne_zero.2) fun h => h x y)
    (.inl ENNReal.coe_ne_top) fun a ha b hb => ?_
  obtain ⟨K, hK, hKa⟩ := dil_lt_iff.1 (hC.trans_lt ha)
  exact (hK x y).trans (mul_le_mul' hKa.le hb.le)

/-- **Definition 1.4.1** (p. 9): for finite metrics the dilatation of a Lipschitz map is its least
Lipschitz constant. -/
theorem definition_1_4_1_isLeast {X Y : Type*} [MetricSpace X] [MetricSpace Y] {f : X → Y}
    (h : ∃ C, LipschitzWith C f) : IsLeast {C : ℝ≥0 | LipschitzWith C f} (dil f).toNNReal := by
  have h1 : ((dil f).toNNReal : ℝ≥0∞) = dil f := ENNReal.coe_toNNReal (definition_1_4_1.2.1 h).ne
  refine ⟨(dil_le_iff (.inr edist_ne_top)).1 h1.ge, fun C hC => ?_⟩
  have := dil_le hC
  rw [← h1] at this
  exact_mod_cast this

/-- For finite metrics `dil f` is the dilatation of the library,
`sup |f(x) f(x')| / |x x'|`. -/
theorem dil_eq_dilatation {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] (f : X → Y) :
    dil f = TopComb.MetricConvergence.dilatation f := by
  refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun a ha => ?_) ?_
  · obtain ⟨C, hC, hCa⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 ha
    exact (dil_le (TopComb.MetricConvergence.dilatation_le_iff.1 hC.le)).trans hCa.le
  · exact le_iInf₂ fun C hC => TopComb.MetricConvergence.dilatation_le_iff.2 hC

/-- **Definition 1.4.1** (p. 9): nonexpanding maps are the maps with Lipschitz constant `1`. -/
theorem definition_1_4_1_nonexpanding {f : X → Y} :
    LipschitzWith 1 f ↔ ∀ x₁ x₂, edist (f x₁) (f x₂) ≤ edist x₁ x₂ := by
  simp only [LipschitzWith, ENNReal.coe_one, one_mul]

/-- **Exercise 1.4.2** (p. 9): the distance from a set is a nonexpanding function. -/
theorem exercise_1_4_2 (S : Set X) (x y : X) :
    Metric.infEDist x S ≤ edist x y + Metric.infEDist y S :=
  Metric.infEDist_le_edist_add_infEDist

/-- **Exercise 1.4.2** (p. 9) for finite metrics, with real numbers as distances. -/
theorem exercise_1_4_2_finite {X : Type*} [MetricSpace X] (S : Set X) :
    LipschitzWith 1 fun x => Metric.infDist x S :=
  Metric.lipschitz_infDist_pt S

/-- **Proposition 1.4.3** (1) (p. 9): Lipschitz maps are continuous. -/
theorem proposition_1_4_3_1 {f : X → Y} (h : dil f < ∞) : Continuous f := by
  obtain ⟨C, hC⟩ := definition_1_4_1.2.2 h
  exact hC.continuous

/-- **Proposition 1.4.3** (2) (p. 9): the composition of Lipschitz maps is Lipschitz, and
`dil (g ∘ f) ≤ dil f · dil g`. -/
theorem proposition_1_4_3_2 {f : X → Y} {g : Y → Z} (hf : dil f < ∞) (hg : dil g < ∞) :
    dil (g ∘ f) < ∞ ∧ dil (g ∘ f) ≤ dil f * dil g := by
  have h : dil (g ∘ f) ≤ dil f * dil g := by
    refine ENNReal.le_mul_of_forall_lt (.inr hg.ne) (.inl hf.ne) fun a ha b hb => ?_
    obtain ⟨K, hK, hKa⟩ := dil_lt_iff.1 ha
    obtain ⟨L, hL, hLb⟩ := dil_lt_iff.1 hb
    refine (dil_le (hL.comp hK)).trans ?_
    rw [ENNReal.coe_mul, mul_comm]
    exact mul_le_mul' hKa.le hLb.le
  exact ⟨h.trans_lt (ENNReal.mul_lt_top hf hg), h⟩

/-- **Proposition 1.4.3** (3) (p. 9): sums of Lipschitz maps to a normed space are Lipschitz, and
`dil (f + g) ≤ dil f + dil g`. -/
theorem proposition_1_4_3_3_add {E : Type*} [NormedAddCommGroup E] {f g : X → E} (hf : dil f < ∞)
    (hg : dil g < ∞) : dil (f + g) < ∞ ∧ dil (f + g) ≤ dil f + dil g := by
  have h : dil (f + g) ≤ dil f + dil g := by
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    have hε2 : (0 : ℝ≥0∞) < (ε / 2 : ℝ≥0) := by exact_mod_cast half_pos hε
    obtain ⟨K, hK, hKa⟩ := dil_lt_iff.1 (ENNReal.lt_add_right hf.ne hε2.ne')
    obtain ⟨L, hL, hLb⟩ := dil_lt_iff.1 (ENNReal.lt_add_right hg.ne hε2.ne')
    refine (dil_le (hK.add hL)).trans ?_
    rw [ENNReal.coe_add]
    refine (add_le_add hKa.le hLb.le).trans (le_of_eq ?_)
    rw [add_add_add_comm, ← ENNReal.coe_add, add_halves]
  exact ⟨h.trans_lt (ENNReal.add_lt_top.2 ⟨hf, hg⟩), h⟩

/-- **Proposition 1.4.3** (3) (p. 9): multiples of Lipschitz maps to a normed space are Lipschitz,
and `dil (c f) = |c| dil f`. -/
theorem proposition_1_4_3_3_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : X → E}
    (hf : dil f < ∞) (c : ℝ) : dil (c • f) < ∞ ∧ dil (c • f) = ‖c‖ₑ * dil f := by
  have key (g : X → E) (hg : dil g < ∞) (c : ℝ) : dil (c • g) ≤ ‖c‖ₑ * dil g := by
    refine ENNReal.le_mul_of_forall_lt (.inr hg.ne) (.inl eNorm_ne_top) fun a ha b hb => ?_
    obtain ⟨K, hK, hKb⟩ := dil_lt_iff.1 hb
    have h1 : LipschitzWith (‖c‖₊ * K) (c • g) := fun x y => by
      rw [Pi.smul_apply, Pi.smul_apply, edist_smul₀, ENNReal.smul_def, smul_eq_mul,
        ENNReal.coe_mul, mul_assoc]
      gcongr
      exact hK x y
    refine (dil_le h1).trans ?_
    rw [ENNReal.coe_mul]
    exact mul_le_mul' ha.le hKb.le
  refine ⟨(key f hf c).trans_lt (ENNReal.mul_lt_top eNorm_lt_top hf), (key f hf c).antisymm ?_⟩
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  have h2 := key (c • f) ((key f hf c).trans_lt (ENNReal.mul_lt_top eNorm_lt_top hf)) c⁻¹
  rw [inv_smul_smul₀ hc] at h2
  calc ‖c‖ₑ * dil f ≤ ‖c‖ₑ * (‖c⁻¹‖ₑ * dil (c • f)) := by gcongr
    _ = dil (c • f) := by
      rw [← mul_assoc, ← eNorm_mul, mul_inv_cancel₀ hc, eNorm_one, one_mul]

/-! ### The dilatation at a point -/

/-- **Definition 1.4.4** (p. 9): the dilatation of `f` at `x`, the infimum of the dilatations of the
restrictions of `f` to neighbourhoods of `x`. -/
noncomputable def dilAt (f : X → Y) (x : X) : ℝ≥0∞ := ⨅ U ∈ 𝓝 x, dil (U.domRestrict f)

theorem dilAt_lt_iff {f : X → Y} {x : X} {a : ℝ≥0∞} :
    dilAt f x < a ↔ ∃ C : ℝ≥0, C < a ∧ ∃ U ∈ 𝓝 x, LipschitzOnWith C f U := by
  simp only [dilAt, iInf_lt_iff, dil_lt_iff, lipschitzOnWith_iff_restrict]
  tauto

theorem dilAt_le {f : X → Y} {x : X} {C : ℝ≥0} {U : Set X} (hU : U ∈ 𝓝 x)
    (h : LipschitzOnWith C f U) : dilAt f x ≤ C :=
  (iInf₂_le U hU).trans (dil_le (lipschitzOnWith_iff_restrict.1 h))

/-- A map with `dilAt f x < C` is Lipschitz with constant `C` near `x`. -/
theorem exists_lipschitzOnWith_of_dilAt_lt {f : X → Y} {x : X} {C : ℝ≥0} (h : dilAt f x < C) :
    ∃ U ∈ 𝓝 x, LipschitzOnWith C f U := by
  obtain ⟨K, hK, U, hU, h⟩ := dilAt_lt_iff.1 h
  exact ⟨U, hU, h.weaken (by exact_mod_cast hK.le)⟩

/-- **Definition 1.4.4** (p. 9): a map is locally Lipschitz if each point has a neighbourhood on
which the map is Lipschitz, that is, if its dilatation at each point is finite. -/
theorem definition_1_4_4 {f : X → Y} :
    (LocallyLipschitz f ↔ ∀ x, ∃ U ∈ 𝓝 x, ∃ C, LipschitzOnWith C f U) ∧
      (LocallyLipschitz f ↔ ∀ x, dilAt f x < ∞) := by
  have h : LocallyLipschitz f ↔ ∀ x, ∃ U ∈ 𝓝 x, ∃ C, LipschitzOnWith C f U := by
    refine forall_congr' fun x => ⟨?_, ?_⟩
    · rintro ⟨C, U, hU, h⟩
      exact ⟨U, hU, C, h⟩
    · rintro ⟨U, hU, C, h⟩
      exact ⟨C, U, hU, h⟩
  refine ⟨h, h.trans (forall_congr' fun x => ?_)⟩
  simp only [dilAt_lt_iff, ENNReal.coe_lt_top, true_and]
  exact ⟨fun ⟨U, hU, C, h⟩ => ⟨C, U, hU, h⟩, fun ⟨C, U, hU, h⟩ => ⟨U, hU, C, h⟩⟩

theorem dilAt_le_dil (f : X → Y) (x : X) : dilAt f x ≤ dil f := by
  refine le_iInf₂ fun C hC => dilAt_le univ_mem (hC.lipschitzOnWith)

/-- In a length space with finite distances the dilatation of a map is the supremum of its
dilatations at the points. -/
theorem dil_eq_iSup_dilAt {X : Type*} [PseudoMetricSpace X] [IsLengthSpace X] (f : X → Y) :
    dil f = ⨆ x, dilAt f x := by
  refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun a ha => ?_) (iSup_le (dilAt_le_dil f))
  obtain ⟨C, hC, hCa⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 ha
  exact (dil_le (TopComb.LengthStructures.lipschitzWith_of_locally' fun x =>
    exists_lipschitzOnWith_of_dilAt_lt ((le_iSup _ x).trans_lt hC))).trans hCa.le

/-- **Exercise 1.4.5** (p. 9): the dilatation of a map `f : ℝ → X` is the supremum of its
dilatations at the points of `ℝ`. -/
theorem exercise_1_4_5 {X : Type*} [EMetricSpace X] (f : ℝ → X) : dil f = ⨆ t, dilAt f t :=
  dil_eq_iSup_dilAt f

/-- **Exercise 1.4.5** (p. 9) for maps of the circle with the arc length metric. -/
theorem exercise_1_4_5_circle {X : Type*} [EMetricSpace X]
    (f : AngSphere (EuclideanSpace ℝ (Fin 2)) → X) : dil f = ⨆ p, dilAt f p := by
  have : IsGeodesicSpace (AngSphere (EuclideanSpace ℝ (Fin 2))) := by
    refine TopComb.AlexandrovSpaces.isGeodesicSpace_angSphere ?_
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace, Fintype.card_fin]
    exact_mod_cast one_lt_two
  exact dil_eq_iSup_dilAt f

end Dilatation

/-- **Exercise 1.4.5** (p. 9): for the circle with the metric restricted from `ℝ²` the statement
does not hold. The identity map to the circle with the arc length metric has dilatation at most `1`
at each point; its dilatation is at least `π / 2`, because opposite points have the distances `2`
and `π`. -/
theorem exercise_1_4_5_chordal :
    ∃ f : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → AngSphere (EuclideanSpace ℝ (Fin 2)),
      ⨆ p, dilAt f p ≤ 1 ∧ ENNReal.ofReal (π / 2) ≤ dil f := by
  have hπ := Real.pi_pos
  refine ⟨AngSphere.ofSphere, ?_, ?_⟩
  · refine iSup_le fun p => le_of_forall_gt_imp_ge_of_dense fun a ha => ?_
    obtain ⟨C, hC, hCa⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 ha
    have hC1 : (1 : ℝ) < C := by exact_mod_cast hC
    refine le_trans ?_ hCa.le
    obtain ⟨δ, hδ, hδ1, hδC⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 1 ≤ C * (1 - δ) := by
      have h0 : (0 : ℝ) < C := one_pos.trans hC1
      refine ⟨(C - 1) / C, div_pos (sub_pos.2 hC1) h0, ?_, le_of_eq ?_⟩
      · rw [div_le_one h0]
        linarith
      · field_simp
        ring
    refine dilAt_le (Metric.ball_mem_nhds p (half_pos hδ)) (LipschitzOnWith.of_dist_le_mul
      fun y hy z hz => ?_)
    have h1 : dist y z < δ := by
      have := dist_triangle_right y z p
      rw [Metric.mem_ball] at hy hz
      linarith
    have h2 : dist (AngSphere.ofSphere y) (AngSphere.ofSphere z) ≤ π / 2 * dist y z :=
      AngSphere.angle_le_mul_chord y z
    have h3 : dist y z = 2 * Real.sin (dist (AngSphere.ofSphere y) (AngSphere.ofSphere z) / 2) :=
      AngSphere.chord_eq_two_mul_sin y z
    have h0 : 0 ≤ dist (AngSphere.ofSphere y) (AngSphere.ofSphere z) := dist_nonneg
    set θ := dist (AngSphere.ofSphere y) (AngSphere.ofSphere z)
    rcases h0.eq_or_lt with h0 | h0
    · rw [← h0]
      positivity
    have h4 : θ / 2 ≤ δ := by nlinarith [Real.pi_le_four, dist_nonneg (x := y) (y := z)]
    have h5 := Real.sin_gt_sub_cube (half_pos h0)
    have h6 : θ * (1 - δ) ≤ dist y z := by
      have h7 : (θ / 2) ^ 2 ≤ δ := by nlinarith
      rw [h3]
      nlinarith [mul_le_mul_of_nonneg_left h7 h0.le, mul_pos h0 hδ]
    calc θ = θ * 1 := (mul_one θ).symm
      _ ≤ θ * (C * (1 - δ)) := by gcongr
      _ = C * (θ * (1 - δ)) := by ring
      _ ≤ C * dist y z := by gcongr
  · refine le_iInf₂ fun C hC => ?_
    let p := circlePoint 0
    have h1 : dist (AngSphere.ofSphere (AngSphere.toSphere p))
        (AngSphere.ofSphere (AngSphere.toSphere (-p))) = π := example_1_2_9_opposite p
    have h2 := hC.dist_le_mul (AngSphere.toSphere p) (AngSphere.toSphere (-p))
    have h3 : dist (AngSphere.toSphere p) (AngSphere.toSphere (-p)) = 2 := by
      have := AngSphere.chord_eq_two_mul_sin (AngSphere.toSphere p) (AngSphere.toSphere (-p))
      rw [this]
      change 2 * Real.sin (dist p (-p) / 2) = 2
      rw [example_1_2_9_opposite, Real.sin_pi_div_two, mul_one]
    rw [h1, h3] at h2
    rw [ENNReal.ofReal_le_iff_le_toReal ENNReal.coe_ne_top, ENNReal.coe_toReal]
    linarith

/-- **Exercise 1.4.5** (p. 9): so the dilatation of this map is larger than the supremum of its
dilatations at the points. -/
theorem exercise_1_4_5_chordal_lt :
    ∃ f : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → AngSphere (EuclideanSpace ℝ (Fin 2)),
      ⨆ p, dilAt f p < dil f := by
  obtain ⟨f, h1, h2⟩ := exercise_1_4_5_chordal
  refine ⟨f, h1.trans_lt (lt_of_lt_of_le ?_ h2)⟩
  rw [ENNReal.one_lt_ofReal]
  linarith [Real.pi_gt_three]

/-! ### Bi-Lipschitz maps and Lipschitz equivalent metrics -/

section BiLipschitz

variable {X Y : Type*} [EMetricSpace X] [EMetricSpace Y]

/-- **Definition 1.4.6** (p. 9): bi-Lipschitz maps, with the two inequalities of the book. In the
library `BiLipschitzWith K₁ K₂ f` means `|x₁x₂| ≤ K₁ |f(x₁)f(x₂)|` and `|f(x₁)f(x₂)| ≤ K₂ |x₁x₂|`.
-/
theorem definition_1_4_6 {f : X → Y} : (∃ K₁ K₂, BiLipschitzWith K₁ K₂ f) ↔
    ∃ c C : ℝ≥0, 0 < c ∧ 0 < C ∧ ∀ x₁ x₂,
      c * edist x₁ x₂ ≤ edist (f x₁) (f x₂) ∧ edist (f x₁) (f x₂) ≤ C * edist x₁ x₂ := by
  constructor
  · rintro ⟨K₁, K₂, h1, h2⟩
    refine ⟨(K₁ + 1)⁻¹, K₂ + 1, by positivity, by positivity, fun x y => ⟨?_, ?_⟩⟩
    · rw [ENNReal.coe_inv (by positivity), ← ENNReal.div_eq_inv_mul]
      refine ENNReal.div_le_of_le_mul' ((h1 x y).trans ?_)
      gcongr
      exact le_self_add
    · refine (h2 x y).trans ?_
      gcongr
      exact le_self_add
  · rintro ⟨c, C, hc, -, h⟩
    refine ⟨c⁻¹, C, fun x y => ?_, fun x y => (h x y).2⟩
    rw [ENNReal.coe_inv hc.ne', ← ENNReal.div_eq_inv_mul,
      ENNReal.le_div_iff_mul_le (.inl (by exact_mod_cast hc.ne')) (.inl ENNReal.coe_ne_top),
      mul_comm]
    exact (h x y).1

/-- The remark after Definition 1.4.6 (p. 9): a bi-Lipschitz map is a homeomorphism onto its image.
-/
theorem definition_1_4_6_isEmbedding {f : X → Y} {K₁ K₂ : ℝ≥0} (h : BiLipschitzWith K₁ K₂ f) :
    Topology.IsEmbedding f :=
  (h.1.isUniformEmbedding h.2.uniformContinuous).isEmbedding

end BiLipschitz

/-- **Definition 1.4.7** (p. 9): two metrics `d₁` and `d₂` on the same set are Lipschitz equivalent
if there are positive constants `c` and `C` with `c d₁ ≤ d₂ ≤ C d₁`. -/
def LipschitzEquivalent {X : Type*} (d₁ d₂ : X → X → ℝ≥0∞) : Prop :=
  ∃ c C : ℝ≥0, 0 < c ∧ 0 < C ∧ ∀ x y, c * d₁ x y ≤ d₂ x y ∧ d₂ x y ≤ C * d₁ x y

/-- It is enough to have positive constants `a` and `b` with `d₁ ≤ a d₂` and `d₂ ≤ b d₁`. -/
theorem lipschitzEquivalent_of_le {X : Type*} {d₁ d₂ : X → X → ℝ≥0∞} {a b : ℝ≥0} (ha : 0 < a)
    (hb : 0 < b) (h1 : ∀ x y, d₁ x y ≤ a * d₂ x y) (h2 : ∀ x y, d₂ x y ≤ b * d₁ x y) :
    LipschitzEquivalent d₁ d₂ := by
  refine ⟨a⁻¹, b, inv_pos.2 ha, hb, fun x y => ⟨?_, h2 x y⟩⟩
  rw [ENNReal.coe_inv ha.ne', ← ENNReal.div_eq_inv_mul]
  exact ENNReal.div_le_of_le_mul' (h1 x y)

theorem LipschitzEquivalent.exists_le {X : Type*} {d₁ d₂ : X → X → ℝ≥0∞}
    (h : LipschitzEquivalent d₁ d₂) : ∃ a b : ℝ≥0, 0 < a ∧ 0 < b ∧ (∀ x y, d₁ x y ≤ a * d₂ x y) ∧
      ∀ x y, d₂ x y ≤ b * d₁ x y := by
  obtain ⟨c, C, hc, hC, h⟩ := h
  refine ⟨c⁻¹, C, inv_pos.2 hc, hC, fun x y => ?_, fun x y => (h x y).2⟩
  rw [ENNReal.coe_inv hc.ne', ← ENNReal.div_eq_inv_mul,
    ENNReal.le_div_iff_mul_le (.inl (by exact_mod_cast hc.ne')) (.inl ENNReal.coe_ne_top), mul_comm]
  exact (h x y).1

/-- **Definition 1.4.7** (p. 10): Lipschitz equivalence is an equivalence relation. -/
theorem definition_1_4_7_equivalence (X : Type*) :
    Equivalence (LipschitzEquivalent (X := X)) := by
  refine ⟨fun d => ⟨1, 1, one_pos, one_pos, fun x y => by simp⟩, fun {d₁ d₂} h => ?_,
    fun {d₁ d₂ d₃} h h' => ?_⟩
  · obtain ⟨a, b, ha, hb, h1, h2⟩ := h.exists_le
    exact lipschitzEquivalent_of_le hb ha h2 h1
  · obtain ⟨a, b, ha, hb, h1, h2⟩ := h.exists_le
    obtain ⟨a', b', ha', hb', h1', h2'⟩ := h'.exists_le
    refine lipschitzEquivalent_of_le (mul_pos ha ha') (mul_pos hb' hb) (fun x y => ?_) fun x y => ?_
    · rw [ENNReal.coe_mul, mul_assoc]
      exact (h1 x y).trans (mul_le_mul_right (h1' x y) _)
    · rw [ENNReal.coe_mul, mul_assoc]
      exact (h2' x y).trans (mul_le_mul_right (h2 x y) _)

/-- **Definition 1.4.7** (p. 10): Lipschitz equivalent metrics determine the same topology. -/
theorem LipschitzEquivalent.isOpenFor_iff {X : Type*} {d₁ d₂ : X → X → ℝ≥0∞}
    (h : LipschitzEquivalent d₁ d₂) (U : Set X) : IsOpenFor d₁ U ↔ IsOpenFor d₂ U := by
  have key {d₁ d₂ : X → X → ℝ≥0∞} {a : ℝ≥0} (ha : 0 < a) (h : ∀ x y, d₁ x y ≤ a * d₂ x y)
      (hU : IsOpenFor d₁ U) : IsOpenFor d₂ U := fun x hx => by
    obtain ⟨ε, hε, h'⟩ := hU x hx
    refine ⟨ε / a, ENNReal.div_pos hε.ne' ENNReal.coe_ne_top, fun y hy => h' y ?_⟩
    refine (h y x).trans_lt ?_
    rw [mul_comm]
    exact (ENNReal.lt_div_iff_mul_lt (.inl (by exact_mod_cast ha.ne'))
      (.inl ENNReal.coe_ne_top)).1 hy
  obtain ⟨a, b, ha, hb, h1, h2⟩ := h.exists_le
  exact ⟨key ha h1, key hb h2⟩

/-- Replacing a distance function `d` by `min {d, 1}` does not change the topology. -/
theorem isOpenFor_min_one_iff {X : Type*} {d : X → X → ℝ≥0∞} {U : Set X} :
    IsOpenFor (fun x y => min (d x y) 1) U ↔ IsOpenFor d U := by
  refine forall₂_congr fun x hx => ⟨?_, ?_⟩
  · rintro ⟨ε, hε, h⟩
    exact ⟨ε, hε, fun y hy => h y ((min_le_left _ _).trans_lt hy)⟩
  · rintro ⟨ε, hε, h⟩
    refine ⟨min ε 1, lt_min hε one_pos, fun y hy => h y ?_⟩
    rcases min_lt_iff.1 hy with h' | h'
    · exact h'.trans_le (min_le_left _ _)
    · exact absurd h' (min_le_right _ _).not_gt

/-- **Exercise 1.4.8** (p. 10): the metric `min {|x - y|, 1}` on `ℝ` determines the same topology as
`|x - y|`, and the two metrics are not Lipschitz equivalent. -/
theorem exercise_1_4_8 :
    ∃ m : EMetricSpace ℝ, (∀ x y, m.edist x y = min (ENNReal.ofReal |x - y|) 1) ∧
      (∀ U, IsOpenFor m.edist U ↔ IsOpenFor (fun x y : ℝ => ENNReal.ofReal |x - y|) U) ∧
        ¬LipschitzEquivalent (fun x y : ℝ => ENNReal.ofReal |x - y|) m.edist := by
  have he (x y : ℝ) : ENNReal.ofReal |x - y| = edist x y := by
    rw [edist_dist, Real.dist_eq]
  obtain ⟨m, hm⟩ := exists_eMetricSpace (fun x y : ℝ => min (ENNReal.ofReal |x - y|) 1)
    (fun x y => by
      rw [he, ← edist_eq_zero (x := x)]
      exact ⟨fun h => (min_eq_iff.1 h).elim (fun h => h.1) fun h => absurd h.1 one_ne_zero,
        fun h => by rw [h, min_eq_left zero_le_one]⟩)
    (fun x y => by rw [abs_sub_comm]) fun x y z => by
      simp only [he]
      rcases le_total (edist x y) 1 with h1 | h1
      · rcases le_total (edist y z) 1 with h2 | h2
        · rw [min_eq_left h1, min_eq_left h2]
          exact (min_le_left _ _).trans (edist_triangle x y z)
        · rw [min_eq_right h2]
          exact (min_le_right _ _).trans le_add_self
      · rw [min_eq_right h1]
        exact (min_le_right _ _).trans le_self_add
  refine ⟨m, hm, fun U => ?_, fun h => ?_⟩
  · rw [show m.edist = _ from funext₂ hm]
    exact isOpenFor_min_one_iff (d := fun x y : ℝ => ENNReal.ofReal |x - y|)
  · obtain ⟨a, _, _, _, h1, _⟩ := h.exists_le
    have h2 := (h1 (a + 1 : ℝ) 0).trans (mul_le_mul_right ((hm _ _).trans_le (min_le_right _ _)) _)
    rw [mul_one, sub_zero, abs_of_pos (by positivity),
      ENNReal.ofReal_le_iff_le_toReal ENNReal.coe_ne_top, ENNReal.coe_toReal] at h2
    linarith

section Products

variable {X Y : Type*} [EMetricSpace X] [EMetricSpace Y]

/-- The three metrics on the product satisfy `d_∞ ≤ d₂ ≤ d₁ ≤ 2 d_∞`, for numbers `a`, `b` in
`[0, ∞]`. -/
theorem max_le_sqrt_le_add_le (a b : ℝ≥0∞) : max a b ≤ (a ^ 2 + b ^ 2) ^ (1 / 2 : ℝ) ∧
    (a ^ 2 + b ^ 2) ^ (1 / 2 : ℝ) ≤ a + b ∧ a + b ≤ 2 * max a b := by
  have h (c : ℝ≥0∞) : (c ^ 2) ^ (1 / 2 : ℝ) = c := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    simp
  refine ⟨max_le ?_ ?_, ?_, ?_⟩
  · rw [← h a]
    gcongr
    exact (h a).symm ▸ le_self_add
  · rw [← h b]
    gcongr
    exact (h b).symm ▸ le_add_self
  · conv_rhs => rw [← h (a + b)]
    gcongr
    rw [add_sq, add_right_comm]
    exact le_self_add
  · rw [two_mul]
    exact add_le_add (le_max_left _ _) (le_max_right _ _)

/-- **Exercise 1.4.9** (p. 10): the product metric `√(|x₁x₂|² + |y₁y₂|²)`, the metric
`d₁ = |x₁x₂| + |y₁y₂|` and the metric `d_∞ = max {|x₁x₂|, |y₁y₂|}` are Lipschitz equivalent. -/
theorem exercise_1_4_9 :
    LipschitzEquivalent (fun p q : X × Y => (edist p.1 q.1 ^ 2 + edist p.2 q.2 ^ 2) ^ (1 / 2 : ℝ))
      (fun p q => edist p.1 q.1 + edist p.2 q.2) ∧
    LipschitzEquivalent (fun p q : X × Y => (edist p.1 q.1 ^ 2 + edist p.2 q.2 ^ 2) ^ (1 / 2 : ℝ))
      (fun p q => max (edist p.1 q.1) (edist p.2 q.2)) ∧
    LipschitzEquivalent (fun p q : X × Y => edist p.1 q.1 + edist p.2 q.2)
      (fun p q => max (edist p.1 q.1) (edist p.2 q.2)) := by
  have h (p q : X × Y) := max_le_sqrt_le_add_le (edist p.1 q.1) (edist p.2 q.2)
  refine ⟨lipschitzEquivalent_of_le one_pos two_pos (fun p q => ?_) fun p q => ?_,
    lipschitzEquivalent_of_le two_pos one_pos (fun p q => ?_) fun p q => ?_,
    lipschitzEquivalent_of_le two_pos one_pos (fun p q => ?_) fun p q => ?_⟩
  all_goals simp only [ENNReal.coe_one, one_mul, ENNReal.coe_ofNat]
  · exact (h p q).2.1
  · exact (h p q).2.2.trans (mul_le_mul_right (h p q).1 _)
  · exact (h p q).2.1.trans (h p q).2.2
  · exact (h p q).1
  · exact (h p q).2.2
  · exact (h p q).1.trans (h p q).2.1

/-- **Exercise 1.4.10** (p. 10): the metric of `X` is a Lipschitz function on `X × X` for each of
the three metrics: `| |x₁x₂| - |y₁y₂| | ≤ C D((x₁, x₂), (y₁, y₂))` with `C = 1` for the sum and `C =
2` for the other two. The inequality is written as a sum, because the distances may be infinite. -/
theorem exercise_1_4_10 (p q : X × X) :
    edist p.1 p.2 ≤ edist q.1 q.2 + (edist p.1 q.1 + edist p.2 q.2) ∧
      edist p.1 p.2 ≤ edist q.1 q.2 + 2 * (edist p.1 q.1 ^ 2 + edist p.2 q.2 ^ 2) ^ (1 / 2 : ℝ) ∧
      edist p.1 p.2 ≤ edist q.1 q.2 + 2 * max (edist p.1 q.1) (edist p.2 q.2) := by
  have h0 := max_le_sqrt_le_add_le (edist p.1 q.1) (edist p.2 q.2)
  have h1 : edist p.1 p.2 ≤ edist q.1 q.2 + (edist p.1 q.1 + edist p.2 q.2) := by
    refine (edist_triangle4 p.1 q.1 q.2 p.2).trans (le_of_eq ?_)
    rw [edist_comm q.2 p.2]
    ring
  exact ⟨h1, h1.trans (add_le_add_right (h0.2.2.trans (mul_le_mul_right h0.1 _)) _),
    h1.trans (add_le_add_right h0.2.2 _)⟩

/-- **Exercise 1.4.10** (p. 10) for finite metrics, in terms of the library notion of a Lipschitz
map; the product has the metric `d_∞`. -/
theorem exercise_1_4_10_finite {X : Type*} [MetricSpace X] :
    LipschitzWith 2 (fun p : X × X => dist p.1 p.2) :=
  LipschitzWith.dist

end Products

/-! ### Norms -/

section Norms

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- **Theorem 1.4.11** 1. (p. 10): two norms on a vector space determine the same topology if and
only if they are Lipschitz equivalent. The statement holds for seminorms. -/
theorem theorem_1_4_11_1 (N₁ N₂ : Seminorm ℝ V) :
    (∀ U : Set V, IsOpenFor (fun v w => ENNReal.ofReal (N₁ (v - w))) U ↔
      IsOpenFor (fun v w => ENNReal.ofReal (N₂ (v - w))) U) ↔
      LipschitzEquivalent (fun v w => ENNReal.ofReal (N₁ (v - w)))
        fun v w => ENNReal.ofReal (N₂ (v - w)) := by
  refine ⟨fun h => ?_, fun h U => h.isOpenFor_iff U⟩
  have key {N₁ N₂ : Seminorm ℝ V} (h : ∀ U : Set V,
      IsOpenFor (fun v w => ENNReal.ofReal (N₂ (v - w))) U →
        IsOpenFor (fun v w => ENNReal.ofReal (N₁ (v - w))) U) :
      ∃ a : ℝ≥0, 0 < a ∧ ∀ v w, ENNReal.ofReal (N₂ (v - w)) ≤ a * ENNReal.ofReal (N₁ (v - w)) := by
    have hU : IsOpenFor (fun v w => ENNReal.ofReal (N₂ (v - w))) {v | N₂ v < 1} := fun x hx => by
      refine ⟨ENNReal.ofReal (1 - N₂ x), ENNReal.ofReal_pos.2 (sub_pos.2 hx), fun y hy => ?_⟩
      rw [ENNReal.ofReal_lt_ofReal_iff (sub_pos.2 hx)] at hy
      have := map_add_le_add N₂ (y - x) x
      rw [sub_add_cancel] at this
      change N₂ y < 1
      linarith
    obtain ⟨ε, hε, hball⟩ := h _ hU 0 (by simp)
    obtain ⟨r, hr0, hr⟩ : ∃ r : ℝ≥0, 0 < r ∧ (r : ℝ≥0∞) < ε := by
      obtain ⟨r, hr0, hr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hε
      exact ⟨r, by exact_mod_cast hr0, hr⟩
    refine ⟨r⁻¹, inv_pos.2 hr0, fun v w => ?_⟩
    generalize v - w = u
    have hr0' : (0 : ℝ) < r := hr0
    suffices N₂ u ≤ (r : ℝ)⁻¹ * N₁ u by
      rw [show ((r⁻¹ : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (r : ℝ)⁻¹ by
        rw [ENNReal.ofReal_inv_of_pos hr0', ENNReal.ofReal_coe_nnreal, ENNReal.coe_inv hr0.ne'],
        ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal this
    refine le_of_forall_gt_imp_ge_of_dense fun t ht => ?_
    have ht0 : 0 < t := lt_of_le_of_lt (by positivity) ht
    have h1 : N₁ (t⁻¹ • u) < r := by
      rw [map_smul_eq_mul, Real.norm_of_nonneg (by positivity), inv_mul_lt_iff₀ ht0]
      rwa [inv_mul_lt_iff₀ hr0', mul_comm] at ht
    have h2 : N₂ (t⁻¹ • u) < 1 := hball _ (by
      change ENNReal.ofReal (N₁ (t⁻¹ • u - 0)) < ε
      rw [sub_zero]
      refine lt_of_le_of_lt ?_ hr
      rw [← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_le_ofReal h1.le)
    rw [map_smul_eq_mul, Real.norm_of_nonneg (by positivity), inv_mul_lt_iff₀ ht0, mul_one] at h2
    exact h2.le
  obtain ⟨a, ha, h1⟩ := key fun U => (h U).2
  obtain ⟨b, hb, h2⟩ := key fun U => (h U).1
  exact lipschitzEquivalent_of_le hb ha h2 h1

/-- **Theorem 1.4.11** 2. (p. 10): all norms on a finite-dimensional vector space are Lipschitz
equivalent. -/
theorem theorem_1_4_11_2 [FiniteDimensional ℝ V] (N₁ N₂ : Seminorm ℝ V)
    (h1 : ∀ v, N₁ v = 0 → v = 0) (h2 : ∀ v, N₂ v = 0 → v = 0) :
    LipschitzEquivalent (fun v w => ENNReal.ofReal (N₁ (v - w)))
      fun v w => ENNReal.ofReal (N₂ (v - w)) := by
  let e : V ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ V)) :=
    LinearEquiv.ofFinrankEq _ _ finrank_euclideanSpace_fin.symm
  have key (N : Seminorm ℝ V) (h : ∀ v, N v = 0 → v = 0) : ∃ a b : ℝ≥0, 0 < a ∧ 0 < b ∧
      ∀ v, N v ≤ a * ‖e v‖ ∧ ‖e v‖ ≤ b * N v := by
    have hd : TopComb.FinslerVolume.IsDefinite (N.comp e.symm.toLinearMap) := fun x hx =>
      e.symm.map_eq_zero_iff.1 (h _ hx)
    obtain ⟨c, hc, C, hC, h'⟩ := hd.exists_bounds
    refine ⟨⟨C, hC.le⟩, ⟨c⁻¹, by positivity⟩, hC, inv_pos.2 hc, fun v => ?_⟩
    have h1 := h' (e v)
    have h2 : N.comp e.symm.toLinearMap (e v) = N v := congrArg N (e.symm_apply_apply v)
    rw [h2] at h1
    refine ⟨h1.2, ?_⟩
    change ‖e v‖ ≤ c⁻¹ * N v
    exact (le_inv_mul_iff₀ hc).2 h1.1
  have key' {N N' : Seminorm ℝ V} (h : ∀ v, N v = 0 → v = 0) (h' : ∀ v, N' v = 0 → v = 0) :
      ∃ a : ℝ≥0, 0 < a ∧ ∀ v w, ENNReal.ofReal (N (v - w)) ≤ a * ENNReal.ofReal (N' (v - w)) := by
    obtain ⟨a, _, ha, _, h1⟩ := key N h
    obtain ⟨_, b, _, hb, h2⟩ := key N' h'
    refine ⟨a * b, mul_pos ha hb, fun v w => ?_⟩
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ((h1 (v - w)).1.trans ?_)
    rw [NNReal.coe_mul, mul_assoc]
    gcongr
    exact (h2 (v - w)).2
  obtain ⟨a, ha, h⟩ := key' h1 h2
  obtain ⟨b, hb, h'⟩ := key' h2 h1
  exact lipschitzEquivalent_of_le ha hb h h'

end Norms

end MetricGeometry

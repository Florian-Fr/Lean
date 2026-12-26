module

public import TopComb.WarpedProducts.Topology
public import TopComb.MetricCones.Lengths
public import TopComb.MetricCones.Topology
public import TopComb.LengthStructures.LocalProperties
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Cones and suspensions as warped products

Let `X` be a length space. The cone `KCone κ X` of curvature `κ` is the warped product of the
interval `Radii κ` of the radii (`[0, ∞)` for `κ ≤ 0` and `[0, π / √κ]` for `0 < κ`) and of `X`
with the function `curvatureSine κ` (`coneEquiv`). In particular

* the Euclidean cone over `X` is `[0, ∞) ×_f X` with `f t = t` (`euclideanConeEquiv`);
* the spherical suspension of `X` is `[0, π] ×_f X` with `f t = sin t` (`suspensionEquiv`).

The diameter of `X` can be arbitrary, since the distances of `X` are truncated at `π` in the
definition of the cone.

The length of a Lipschitz path `t ↦ (ρ t, x t)` in the cone is `∫ √(|ρ'|² + sn(ρ)² |x'|²) dt`,
where `sn = curvatureSine κ` (`eVariationOn_conePoint`). So the distance in the cone is at
most the distance in the warped product. Conversely, a path in the cone that avoids the poles comes
from a Lipschitz path of the same length, and the path through a pole is as long as in the warped
product, because the paths in the fibre over a pole have length zero.

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, AMS, 2001, Exercises 3.6.23 and
  3.6.24.
-/

@[expose] public section

open Set Filter MeasureTheory Real TauCeti TopComb.LengthStructures TopComb.MetricCones
  TopComb.LengthSpaces
open scoped Topology ENNReal NNReal

noncomputable section

namespace TopComb.WarpedProducts

/-! ### The model sine near zero -/

section Sine

variable {ι : Type*} {l : Filter ι} {u h : ι → ℝ} {v : ℝ}

/-- `|sn(u / 2)| = g u * |u|` with a function `g` that is continuous at `0` with value `1 / 2`. -/
theorem exists_sine_factor (κ : ℝ) : ∃ g : ℝ → ℝ, Tendsto g (𝓝 0) (𝓝 (1 / 2)) ∧
    ∀ u, |curvatureSine κ (u / 2)| = g u * |u| := by
  classical
  refine ⟨Function.update (fun u => |curvatureSine κ (u / 2)| / |u|) 0 (1 / 2), ?_, fun u => ?_⟩
  · have h1 : Tendsto (fun u : ℝ => u / 2) (𝓝[≠] 0) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have h : Tendsto (fun u : ℝ => u / 2) (𝓝 0) (𝓝 (0 / 2)) :=
          (continuous_id.div_const 2).tendsto 0
        rw [zero_div] at h
        exact h.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with u hu
        exact div_ne_zero hu two_ne_zero
    have h2 := (((tendsto_curvatureSine_div_zero κ).comp h1).abs).div_const 2
    rw [abs_one] at h2
    have h3 := continuousAt_update_same (f := fun u : ℝ => |curvatureSine κ (u / 2)| / |u|)
      (x := 0) (y := 1 / 2) |>.2 (h2.congr fun u => by
        simp only [Function.comp_apply]
        rw [abs_div, abs_div, abs_two]
        ring)
    simpa [ContinuousAt] using h3
  · rcases eq_or_ne u 0 with rfl | hu
    · simp
    · rw [Function.update_of_ne hu, div_mul_cancel₀ _ (abs_ne_zero.2 hu)]

theorem tendsto_sine_half_div (κ : ℝ) (hu : Tendsto u l (𝓝 0))
    (hv : Tendsto (fun i => |u i| / h i) l (𝓝 v)) :
    Tendsto (fun i => |curvatureSine κ (u i / 2)| / h i) l (𝓝 (v / 2)) := by
  obtain ⟨g, hg, hg'⟩ := exists_sine_factor κ
  have h1 := (hg.comp hu).mul hv
  rw [show v / 2 = 1 / 2 * v by ring]
  exact h1.congr fun i => by rw [hg', Function.comp_apply]; ring

theorem tendsto_div_of_tendsto_sine_half_div (κ : ℝ) (hu : Tendsto u l (𝓝 0))
    (hv : Tendsto (fun i => |curvatureSine κ (u i / 2)| / h i) l (𝓝 (v / 2))) :
    Tendsto (fun i => |u i| / h i) l (𝓝 v) := by
  obtain ⟨g, hg, hg'⟩ := exists_sine_factor κ
  have h0 := hg.comp hu
  have h1 := hv.div h0 (by norm_num)
  rw [show v / 2 / (1 / 2) = v by ring] at h1
  refine h1.congr' ?_
  filter_upwards [h0.eventually_ne (by norm_num : (1 / 2 : ℝ) ≠ 0)] with i hi
  simp only [Function.comp_apply] at hi ⊢
  rw [Pi.div_apply, Function.comp_apply, hg']
  field_simp

/-- Bounds of the model sine near `0`. -/
theorem eventually_sine_half (κ : ℝ) : ∀ᶠ u in 𝓝 (0 : ℝ),
    |u| ≤ 4 * |curvatureSine κ (u / 2)| ∧ |curvatureSine κ (u / 2)| ≤ |u| := by
  obtain ⟨g, hg, hg'⟩ := exists_sine_factor κ
  filter_upwards [hg.eventually_const_lt (by norm_num : (1 / 4 : ℝ) < 1 / 2),
    hg.eventually_lt_const (by norm_num : (1 / 2 : ℝ) < 1)] with u h1 h2
  rw [hg']
  constructor <;> nlinarith [abs_nonneg u]

theorem curvatureSine_one (t : ℝ) : curvatureSine 1 t = sin t := by
  simp [curvatureSine_of_pos one_pos]

end Sine

/-! ### The interval of the radii -/

/-- The radii of the points of a cone of curvature `κ`: the interval `[0, ∞)` for `κ ≤ 0` and
`[0, π / √κ]` for `0 < κ`. -/
abbrev Radii (κ : ℝ) : Type := {r : ℝ // 0 ≤ r ∧ √κ * r ≤ π}

/-- The model sine as a function on the interval of the radii. -/
def radiusSine (κ : ℝ) : C(Radii κ, ℝ) :=
  ⟨fun r => curvatureSine κ r, (contDiff_curvatureSine κ).continuous.comp continuous_subtype_val⟩

@[simp]
theorem radiusSine_apply (κ : ℝ) (r : Radii κ) : radiusSine κ r = curvatureSine κ r := rfl

instance (κ : ℝ) : IsGeodesicSpace (Radii κ) := by
  refine isGeodesicSpace_of_convex (A := {r : ℝ | 0 ≤ r ∧ √κ * r ≤ π}) ?_
  intro x hx y hy s t hs ht hst
  refine ⟨?_, ?_⟩
  · have := hx.1
    have := hy.1
    simp only [smul_eq_mul]
    positivity
  · have h1 := mul_le_mul_of_nonneg_left hx.2 hs
    have h2 := mul_le_mul_of_nonneg_left hy.2 ht
    simp only [smul_eq_mul]
    calc √κ * (s * x + t * y) = s * (√κ * x) + t * (√κ * y) := by ring
      _ ≤ s * π + t * π := add_le_add h1 h2
      _ = π := by rw [← add_mul, hst, one_mul]

variable {X : Type*} [MetricSpace X] {κ : ℝ} {γ : ℝ → Radii κ × X} {a b : ℝ} {K : ℝ≥0}

/-- The point of the cone with given polar coordinates. -/
def conePoint (p : Radii κ × X) : KCone κ X := KCone.mk κ p.1 p.2

theorem dist_conePoint (p q : Radii κ × X) :
    dist (conePoint p) (conePoint q) = sideDist κ p.1 q.1 (angDist p.2 q.2) :=
  KCone.dist_mk_mk p.1.2.1 p.1.2.2 q.1.2.1 q.1.2.2 _ _

/-- The distance in the cone by half angles. -/
theorem sine_half_dist_conePoint_sq (p q : Radii κ × X) :
    curvatureSine κ (dist (conePoint p) (conePoint q) / 2) ^ 2 =
      curvatureSine κ (((p.1 : ℝ) - q.1) / 2) ^ 2 +
        curvatureSine κ p.1 * curvatureSine κ q.1 * sin (angDist p.2 q.2 / 2) ^ 2 := by
  have h := hav_sideDist (κ := κ) p.1.2.1 p.1.2.2 q.1.2.1 q.1.2.2 (angDist p.2 q.2)
  rw [← dist_conePoint] at h
  exact h

theorem continuous_conePoint : Continuous (conePoint : Radii κ × X → KCone κ X) :=
  KCone.continuous_mk.comp (continuous_subtype_val.prodMap continuous_id)

theorem sine_radius_nonneg (r : Radii κ) : 0 ≤ curvatureSine κ r := by
  rcases r.2.1.eq_or_lt with h | h
  · rw [← h, curvatureSine_zero_right]
  · rcases r.2.2.eq_or_lt with h' | h'
    · rw [eq_pi_div_sqrt h', curvatureSine_pi_div_sqrt]
    · exact ((sn_pos_iff r.2.1 r.2.2).2 ⟨h, h'⟩).le

/-! ### The length of paths in the cone -/

/-- Lipschitz paths in polar coordinates give Lipschitz paths in the cone. -/
theorem exists_lipschitzOnWith_conePoint (hγ : LipschitzOnWith K γ (Icc a b)) :
    ∃ C : ℝ≥0, LipschitzOnWith C (fun t => conePoint (γ t)) (Icc a b) := by
  obtain ⟨M, hM⟩ := exists_enorm_le (radiusSine κ) hγ.continuousOn
  have hM' (t : ℝ) (ht : t ∈ Icc a b) : curvatureSine κ (γ t).1 ≤ M := by
    have h := hM t ht
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_le_coe] at h
    exact (le_abs_self _).trans h
  refine ⟨4 * (K + M * K) + 1, lipschitzOnWith_Icc_of_eventually (by positivity) fun t ht => ?_⟩
  have h1 : Tendsto (fun s => dist (conePoint (γ t)) (conePoint (γ s))) (𝓝[Icc a b] t) (𝓝 0) := by
    have h := (tendsto_const_nhds (x := conePoint (γ t))).dist
      ((continuous_conePoint.tendsto _).comp (hγ.continuousOn t ht))
    rwa [dist_self] at h
  have h2 : Tendsto (fun s => ((γ t).1 : ℝ) - (γ s).1) (𝓝[Icc a b] t) (𝓝 0) := by
    have h := (tendsto_const_nhds (x := ((γ t).1 : ℝ))).sub
      (((continuous_subtype_val.comp continuous_fst).tendsto _).comp (hγ.continuousOn t ht))
    rwa [show ((γ t).1 : ℝ) - (Subtype.val ∘ Prod.fst) (γ t) = 0 from sub_self _] at h
  filter_upwards [h1.eventually (eventually_sine_half κ), h2.eventually (eventually_sine_half κ),
    self_mem_nhdsWithin] with s h3 h4 hs
  have e1 := (lipschitzOnWith_fst hγ).dist_le_mul t ht s hs
  have e2 := (lipschitzOnWith_snd hγ).dist_le_mul t ht s hs
  rw [Subtype.dist_eq, Real.dist_eq] at e1
  have e3 := sine_half_dist_conePoint_sq (γ t) (γ s)
  have hM0 : (0 : ℝ) ≤ M := M.2
  have hθ := angDist_nonneg (γ t).2 (γ s).2
  have e4 : |sin (angDist (γ t).2 (γ s).2 / 2)| ≤ dist (γ t).2 (γ s).2 := by
    have h5 := angDist_le_dist (γ t).2 (γ s).2
    have h6 : 0 ≤ angDist (γ t).2 (γ s).2 / 2 := by positivity
    have h7 := angDist_le_pi (γ t).2 (γ s).2
    rw [abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi h6 (by linarith))]
    linarith [Real.sin_le h6]
  have e5 : |curvatureSine κ (dist (conePoint (γ t)) (conePoint (γ s)) / 2)| ≤
      |curvatureSine κ ((((γ t).1 : ℝ) - (γ s).1) / 2)| + M * dist (γ t).2 (γ s).2 := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |> abs_le.2
    rw [e3, add_sq, sq_abs]
    have e6 : curvatureSine κ (γ t).1 * curvatureSine κ (γ s).1 ≤ M * M :=
      mul_le_mul (hM' t ht) (hM' s hs) (sine_radius_nonneg _) hM0
    have e7 : sin (angDist (γ t).2 (γ s).2 / 2) ^ 2 ≤ dist (γ t).2 (γ s).2 ^ 2 := by
      rw [← sq_abs (sin _)]
      gcongr
    have e8 := mul_le_mul e6 e7 (sq_nonneg _) (mul_nonneg hM0 hM0)
    have e9 : 0 ≤ 2 * |curvatureSine κ ((((γ t).1 : ℝ) - (γ s).1) / 2)| *
      (M * dist (γ t).2 (γ s).2) := by positivity
    nlinarith
  rw [edist_nndist, edist_nndist, ← ENNReal.coe_mul, ENNReal.coe_le_coe, ← NNReal.coe_le_coe]
  push_cast
  have e10 := h3.1
  rw [abs_of_nonneg dist_nonneg] at e10
  have e11 := mul_le_mul_of_nonneg_left e2 hM0
  have e12 := dist_nonneg (x := t) (y := s)
  nlinarith [h4.2]

/-- **The speed of a path in the cone** in polar coordinates `(ρ, x)` is `√(|ρ'|² + sn(ρ)² |x'|²)`,
at parameters where the speeds of the components exist. -/
theorem tendsto_dist_conePoint_div {t v₁ v₂ : ℝ} (hc : ContinuousAt γ t)
    (h₁ : Tendsto (fun s => dist (γ s).1 (γ t).1 / dist s t) (𝓝[≠] t) (𝓝 v₁))
    (h₂ : Tendsto (fun s => dist (γ s).2 (γ t).2 / dist s t) (𝓝[≠] t) (𝓝 v₂)) :
    Tendsto (fun s => dist (conePoint (γ s)) (conePoint (γ t)) / dist s t) (𝓝[≠] t)
      (𝓝 (√(v₁ ^ 2 + (curvatureSine κ (γ t).1 * v₂) ^ 2))) := by
  have hc' : Tendsto γ (𝓝[≠] t) (𝓝 (γ t)) := hc.mono_left nhdsWithin_le_nhds
  have d1 : Tendsto (fun s => ((γ s).1 : ℝ) - (γ t).1) (𝓝[≠] t) (𝓝 0) := by
    have h := (((continuous_subtype_val.comp continuous_fst).tendsto _).comp hc').sub_const
      ((γ t).1 : ℝ)
    rwa [show (Subtype.val ∘ Prod.fst) (γ t) - ((γ t).1 : ℝ) = 0 from sub_self _] at h
  have d2 : Tendsto (fun s => dist (γ s).2 (γ t).2) (𝓝[≠] t) (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.1 ((continuous_snd.tendsto _).comp hc')
  have d3 : Tendsto (fun s => angDist (γ s).2 (γ t).2) (𝓝[≠] t) (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds d2 (fun _ => angDist_nonneg _ _)
      fun _ => angDist_le_dist _ _
  have d4 : Tendsto (fun s => dist (conePoint (γ s)) (conePoint (γ t))) (𝓝[≠] t) (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.1 ((continuous_conePoint.tendsto _).comp hc')
  have q1 := tendsto_sine_half_div κ d1 (h := fun s => dist s t) (v := v₁)
    (h₁.congr fun s => by rw [Subtype.dist_eq, Real.dist_eq])
  have q2 := tendsto_sine_half_div 1 d3 (h := fun s => dist s t) (v := v₂) (by
    refine h₂.congr' ?_
    filter_upwards [d2.eventually_lt_const pi_pos] with s hs
    rw [abs_of_nonneg (angDist_nonneg _ _), angDist_eq_dist hs.le])
  have q3 : Tendsto (fun s => curvatureSine κ (γ s).1) (𝓝[≠] t) (𝓝 (curvatureSine κ (γ t).1)) :=
    (((contDiff_curvatureSine κ).continuous.comp (continuous_subtype_val.comp
      continuous_fst)).tendsto _).comp hc'
  have q4 := ((q1.pow 2).add ((q3.mul_const (curvatureSine κ (γ t).1)).mul (q2.pow 2))).sqrt
  have e : √((v₁ / 2) ^ 2 + curvatureSine κ (γ t).1 * curvatureSine κ (γ t).1 * (v₂ / 2) ^ 2) =
      √(v₁ ^ 2 + (curvatureSine κ (γ t).1 * v₂) ^ 2) / 2 := by
    rw [show (v₁ / 2) ^ 2 + curvatureSine κ (γ t).1 * curvatureSine κ (γ t).1 * (v₂ / 2) ^ 2 =
      (v₁ ^ 2 + (curvatureSine κ (γ t).1 * v₂) ^ 2) / 2 ^ 2 by ring,
      Real.sqrt_div' _ (by positivity), Real.sqrt_sq (by norm_num)]
  rw [e] at q4
  refine (tendsto_div_of_tendsto_sine_half_div κ d4 (q4.congr fun s => ?_)).congr fun s => by
    rw [abs_of_nonneg dist_nonneg]
  rw [curvatureSine_one, div_pow, div_pow, sq_abs, sq_abs, ← mul_div_assoc, ← add_div,
    ← sine_half_dist_conePoint_sq, Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq_eq_abs,
    Real.sqrt_sq dist_nonneg]

theorem tendsto_dist_div {Z : Type*} [PseudoMetricSpace Z] {δ : ℝ → Z} {t : ℝ} {v : ℝ≥0∞}
    (hv : v ≠ ∞) (h : Tendsto (fun s => edist (δ s) (δ t) / edist s t) (𝓝[≠] t) (𝓝 v)) :
    Tendsto (fun s => dist (δ s) (δ t) / dist s t) (𝓝[≠] t) (𝓝 v.toReal) :=
  ((ENNReal.tendsto_toReal hv).comp h).congr fun s => by
    rw [Function.comp_apply, ENNReal.toReal_div, dist_edist, dist_edist]

/-- **The length of a path in the cone.** For a Lipschitz path `t ↦ (ρ t, x t)` in polar coordinates
the length in the cone of curvature `κ` is `∫ √(|ρ'|² + sn(ρ)² |x'|²) dt`. -/
theorem eVariationOn_conePoint (hab : a ≤ b) (hγ : LipschitzOnWith K γ (Icc a b)) :
    eVariationOn (fun t => conePoint (γ t)) (Icc a b) = warpedLength (radiusSine κ) γ a b := by
  obtain ⟨C, hC⟩ := exists_lipschitzOnWith_conePoint hγ
  rw [eVariationOn_eq_lintegral_metricDerivative hab hC]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_tendsto_metricDerivative hab (lipschitzOnWith_fst hγ),
    ae_tendsto_metricDerivative hab (lipschitzOnWith_snd hγ), ae_tendsto_metricDerivative hab hC,
    ae_metricDerivative_le_of_lipschitzOnWith (lipschitzOnWith_fst hγ),
    ae_metricDerivative_le_of_lipschitzOnWith (lipschitzOnWith_snd hγ),
    ae_metricDerivative_le_of_lipschitzOnWith hC, ae_mem_Ioo a b] with t h1 h2 h3 h4 h5 h6 ht
  have f1 := ne_top_of_le_ne_top ENNReal.coe_ne_top h4
  have f2 := ne_top_of_le_ne_top ENNReal.coe_ne_top h5
  have f3 := ne_top_of_le_ne_top ENNReal.coe_ne_top h6
  have h := tendsto_dist_conePoint_div (hγ.continuousOn.continuousAt (Icc_mem_nhds ht.1 ht.2))
    (tendsto_dist_div f1 h1) (tendsto_dist_div f2 h2)
  have h7 := tendsto_nhds_unique (tendsto_dist_div f3 h3) h
  rw [← ENNReal.ofReal_toReal f3, h7, warpedSpeed, combine, Real.sqrt_eq_rpow,
    ← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
    ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_pow ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal f1, ENNReal.ofReal_pow (mul_nonneg (sine_radius_nonneg _)
      ENNReal.toReal_nonneg), ENNReal.ofReal_mul (sine_radius_nonneg _), ENNReal.ofReal_toReal f2,
    radiusSine_apply, Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sine_radius_nonneg _)]

/-- The distance in the cone is at most the distance in the warped product. -/
theorem edist_conePoint_le (p q : Radii κ × X) :
    edist (conePoint p) (conePoint q) ≤ warpedEDist (radiusSine κ) p q := by
  refine le_warpedEDist_iff.2 fun γ a b K hab hK h0 h1 => ?_
  rw [← h0, ← h1, ← eVariationOn_conePoint hab hK]
  exact eVariationOn.edist_le (fun t => conePoint (γ t)) (left_mem_Icc.2 hab) (right_mem_Icc.2 hab)

/-! ### Paths in the cone that avoid the poles -/

/-- **Lifts of paths in the cone.** A Lipschitz path in the cone that avoids the poles is Lipschitz
in polar coordinates. -/
theorem exists_lift_conePoint [Nonempty X] (hab : a ≤ b) {Γ : ℝ → KCone κ X}
    (hΓ : LipschitzOnWith K Γ (Icc a b))
    (h0 : ∀ t ∈ Icc a b, 0 < KCone.radius (Γ t) ∧ √κ * KCone.radius (Γ t) < π) :
    ∃ (γ : ℝ → Radii κ × X) (C : ℝ≥0), LipschitzOnWith C γ (Icc a b) ∧
      ∀ t, Γ t = conePoint (γ t) := by
  choose x hx using fun t => (Γ t).exists_eq_mk
  let ρ : ℝ → Radii κ := fun t =>
    ⟨KCone.radius (Γ t), KCone.radius_nonneg _, KCone.sqrt_mul_radius_le _⟩
  have hΓ' (t : ℝ) : Γ t = conePoint (ρ t, x t) := hx t
  have hρ : LipschitzOnWith K ρ (Icc a b) := LipschitzOnWith.of_dist_le_mul fun s hs t ht => by
    rw [Subtype.dist_eq, Real.dist_eq]
    exact (KCone.abs_radius_sub_le _ _).trans (hΓ.dist_le_mul s hs t ht)
  -- A positive lower bound of the model sine along the path.
  have hsc : ContinuousOn (fun t => curvatureSine κ (ρ t)) (Icc a b) :=
    ((contDiff_curvatureSine κ).continuous.comp continuous_subtype_val).comp_continuousOn
      hρ.continuousOn
  obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hab) hsc
  set m := curvatureSine κ (ρ t₀) with hm
  have hm0 : 0 < m :=
    (sn_pos_iff (KCone.radius_nonneg _) (KCone.sqrt_mul_radius_le _)).2 (h0 t₀ ht₀)
  have hx' : LipschitzOnWith (4 * (m⁻¹).toNNReal * K + 1) x (Icc a b) := by
    refine lipschitzOnWith_Icc_of_eventually (by positivity) fun t ht => ?_
    have h1 : Tendsto (fun s => dist (Γ t) (Γ s)) (𝓝[Icc a b] t) (𝓝 0) := by
      have h := (tendsto_const_nhds (x := Γ t)).dist (hΓ.continuousOn t ht)
      rwa [dist_self] at h
    have h2 : Tendsto (fun s => dist (x t) (x s)) (𝓝[Icc a b] t) (𝓝 0) := by
      have h3 : ContinuousOn x (Icc a b) :=
        KCone.continuousOn_base h0 (hΓ.continuousOn.congr fun t _ => (hx t).symm)
      have h := (tendsto_const_nhds (x := x t)).dist (h3 t ht)
      rwa [dist_self] at h
    filter_upwards [h1.eventually (eventually_sine_half κ), h2.eventually (eventually_sine_half 1),
      h2.eventually_lt_const pi_pos, self_mem_nhdsWithin] with s h3 h4 h5 hs
    have e1 := sine_half_dist_conePoint_sq (ρ t, x t) (ρ s, x s)
    rw [← hΓ', ← hΓ', angDist_eq_dist h5.le] at e1
    simp only at e1
    have e2 : m * |sin (dist (x t) (x s) / 2)| ≤ |curvatureSine κ (dist (Γ t) (Γ s) / 2)| := by
      refine abs_le_of_sq_le_sq' ?_ (abs_nonneg _) |>.2
      rw [sq_abs, mul_pow, sq_abs, e1]
      have e3 : m * m ≤ curvatureSine κ (ρ t) * curvatureSine κ (ρ s) :=
        mul_le_mul (hmin ht) (hmin hs) hm0.le (sine_radius_nonneg _)
      have e4 := mul_le_mul_of_nonneg_right e3 (sq_nonneg (sin (dist (x t) (x s) / 2)))
      nlinarith [sq_nonneg (curvatureSine κ (((ρ t : ℝ) - ρ s) / 2))]
    have e5 := h4.1
    rw [curvatureSine_one, abs_of_nonneg dist_nonneg] at e5
    have e6 := h3.2
    rw [abs_of_nonneg dist_nonneg] at e6
    have e7 := hΓ.dist_le_mul t ht s hs
    have e8 : dist (x t) (x s) ≤ 4 * m⁻¹ * (K * dist t s) := by
      have e9 : |sin (dist (x t) (x s) / 2)| ≤ m⁻¹ * (K * dist t s) := by
        rw [inv_mul_eq_div, le_div_iff₀ hm0, mul_comm]
        linarith
      linarith
    rw [edist_nndist, edist_nndist, ← ENNReal.coe_mul, ENNReal.coe_le_coe, ← NNReal.coe_le_coe]
    push_cast
    rw [Real.coe_toNNReal _ (inv_nonneg.2 hm0.le)]
    nlinarith [dist_nonneg (x := t) (y := s)]
  exact ⟨fun t => (ρ t, x t), _, lipschitzOnWith_prodMk hρ hx', hΓ'⟩

/-! ### The cone is a warped product -/

/-- The path through a point `z` where the function vanishes. -/
theorem warpedEDist_le_of_zero {B : Type*} [MetricSpace B] [IsLengthSpace B] [IsLengthSpace X]
    {f : C(B, ℝ)} {z : B} (hz : f z = 0) (p q : B × X) :
    warpedEDist f p q ≤ edist p.1 z + edist z q.1 := by
  refine (warpedEDist_triangle p (z, p.2) q).trans ?_
  gcongr
  · exact (warpedEDist_same_snd f p.1 z p.2).le
  · refine (warpedEDist_triangle (z, p.2) (z, q.2) q).trans ?_
    rw [warpedEDist_same_fst_of_eq_zero hz, zero_add]
    exact (warpedEDist_same_snd f z q.1 q.2).le

/-- **The distance in the cone is the distance in the warped product.** -/
theorem edist_conePoint [IsLengthSpace X] (p q : Radii κ × X) :
    edist (conePoint p) (conePoint q) = warpedEDist (radiusSine κ) p q := by
  have : Nonempty X := ⟨p.2⟩
  refine le_antisymm (edist_conePoint_le p q) ?_
  have hle : dist (conePoint p) (conePoint q) ≤ sideDist κ p.1 q.1 π := by
    rw [dist_conePoint]
    exact sideDist_le_sideDist p.1.2.1 p.1.2.2 q.1.2.1 q.1.2.2 (angDist_nonneg _ _)
      (angDist_le_pi _ _) le_rfl
  rcases hle.eq_or_lt with h | h
  · -- The path through a pole is shortest.
    rcases le_total (√κ * ((p.1 : ℝ) + q.1)) π with h1 | h1
    · rw [edist_dist, h, sideDist_pi p.1.2.1 p.1.2.2 q.1.2.1 q.1.2.2 h1,
        ENNReal.ofReal_add p.1.2.1 q.1.2.1]
      have h0 : (0 : ℝ) ≤ 0 ∧ √κ * 0 ≤ π := ⟨le_rfl, by simpa using pi_pos.le⟩
      refine (warpedEDist_le_of_zero (z := ⟨0, h0⟩) (by simp) p q).trans_eq ?_
      rw [edist_dist, edist_dist, Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq,
        sub_zero, zero_sub, abs_neg, abs_of_nonneg p.1.2.1, abs_of_nonneg q.1.2.1]
    · have hκ : 0 < κ := by
        by_contra hκ
        have h2 : √κ = 0 := Real.sqrt_eq_zero_of_nonpos (not_lt.1 hκ)
        have h3 : √κ * ((p.1 : ℝ) + q.1) = 0 := by simp [h2]
        exact pi_pos.not_ge (h1.trans_eq h3)
      have h2 := (sqrt_mul_le_iff hκ).1 p.1.2.2
      have h3 := (sqrt_mul_le_iff hκ).1 q.1.2.2
      have h0 : 0 ≤ π / √κ ∧ √κ * (π / √κ) ≤ π :=
        ⟨by positivity, sqrt_mul_pi_div_le κ⟩
      rw [edist_dist, h, sideDist_pi_of_pi_le hκ p.1.2.2 q.1.2.2 h1,
        show 2 * (π / √κ) - ((p.1 : ℝ) + q.1) = (π / √κ - p.1) + (π / √κ - q.1) by ring,
        ENNReal.ofReal_add (sub_nonneg.2 h2) (sub_nonneg.2 h3)]
      refine (warpedEDist_le_of_zero (z := ⟨π / √κ, h0⟩)
        (by simp [curvatureSine_pi_div_sqrt]) p q).trans_eq ?_
      rw [edist_dist, edist_dist, Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq,
        abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h2), abs_of_nonneg (sub_nonneg.2 h3)]
  · -- Paths that are nearly shortest avoid the poles.
    refine le_of_forall_gt_imp_ge_of_dense fun r hr => ?_
    have h' : edist (conePoint p) (conePoint q) < ENNReal.ofReal (sideDist κ p.1 q.1 π) := by
      rw [edist_dist]
      exact (ENNReal.ofReal_lt_ofReal_iff (dist_nonneg.trans_lt h)).2 h
    obtain ⟨L, hL, hL'⟩ := exists_between (lt_min hr h')
    have hLt : L ≠ ∞ := (hL'.trans_le le_top).ne
    lift L to ℝ≥0 using hLt
    obtain ⟨Γ, hΓ, hΓ'⟩ := exists_lipschitzOnWith hL
    have hlen : eVariationOn Γ (Icc 0 1) ≤ L := by
      rw [eVariationOn_eq_lintegral_metricDerivative zero_le_one hΓ']
      exact (lintegral_mono_ae (ae_metricDerivative_le_of_lipschitzOnWith hΓ')).trans_eq (by simp)
    have hr1 : KCone.radius (conePoint p) = p.1 := KCone.radius_mk p.1.2.1 p.1.2.2 _
    have hr2 : KCone.radius (conePoint q) = q.1 := KCone.radius_mk q.1.2.1 q.1.2.2 _
    have havoid (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
        0 < KCone.radius (Γ t) ∧ √κ * KCone.radius (Γ t) < π :=
      KCone.radius_mem_of_eVariationOn_lt hΓ
        (by rw [hr1, hr2]; exact hlen.trans_lt (hL'.trans_le (min_le_right _ _))) ht
    obtain ⟨γ, C, hγ, hΓγ⟩ := exists_lift_conePoint zero_le_one hΓ' havoid
    have hinj {p' p : Radii κ × X} (h1 : conePoint p' = conePoint p)
        (h2 : 0 < KCone.radius (conePoint p) ∧ √κ * KCone.radius (conePoint p) < π) : p' = p := by
      have hr : KCone.radius (conePoint p) = p.1 := KCone.radius_mk p.1.2.1 p.1.2.2 _
      rw [hr] at h2
      obtain ⟨h3, h4⟩ := (KCone.mk_eq_mk_iff p'.1.2.1 p'.1.2.2 p.1.2.1 p.1.2.2).1 h1
      rw [h3] at h4
      exact Prod.ext (Subtype.ext h3) (edist_eq_zero.1
        ((h4.resolve_left h2.1.ne').resolve_left h2.2.ne))
    have e0 : γ 0 = p := hinj ((hΓγ 0).symm.trans hΓ.source)
      (hΓ.source ▸ havoid 0 (left_mem_Icc.2 zero_le_one))
    have e1 : γ 1 = q := hinj ((hΓγ 1).symm.trans hΓ.target)
      (hΓ.target ▸ havoid 1 (right_mem_Icc.2 zero_le_one))
    have hfin := warpedEDist_le (f := radiusSine κ) zero_le_one hγ
    rw [e0, e1, ← eVariationOn_conePoint zero_le_one hγ, ← funext hΓγ] at hfin
    exact (hfin.trans hlen).trans (hL'.le.trans (min_le_left _ _))

/-- **The cone of curvature `κ` as a warped product.** The cone over a nonempty length space `X` is
the warped product of the interval of the radii and `X`, with the function `curvatureSine κ`. -/
def coneEquiv (κ : ℝ) (X : Type*) [MetricSpace X] [Nonempty X] [IsLengthSpace X] :
    WarpedProduct (radiusSine κ) X ≃ᵢ KCone κ X :=
  WarpedProduct.isometryEquivOfMap conePoint (fun p => by
    obtain ⟨x, hx⟩ := p.exists_eq_mk
    exact ⟨(⟨KCone.radius p, KCone.radius_nonneg p, KCone.sqrt_mul_radius_le p⟩, x), hx.symm⟩)
    edist_conePoint

@[simp]
theorem coneEquiv_mk [Nonempty X] [IsLengthSpace X] (r : Radii κ) (x : X) :
    coneEquiv κ X (WarpedProduct.mk (radiusSine κ) r x) = KCone.mk κ r x := rfl

/-! ### The Euclidean cone and the suspension -/

/-- The function `f t = t` on `[0, ∞)`. -/
def coneFunction : C(Ici (0 : ℝ), ℝ) := ⟨fun t => t, continuous_subtype_val⟩

/-- The function `f t = sin t` on `[0, π]`. -/
def suspensionFunction : C(Icc (0 : ℝ) π, ℝ) :=
  ⟨fun t => sin t, continuous_sin.comp continuous_subtype_val⟩

@[simp]
theorem coneFunction_apply (t : Ici (0 : ℝ)) : coneFunction t = t := rfl

@[simp]
theorem suspensionFunction_apply (t : Icc (0 : ℝ) π) : suspensionFunction t = sin t := rfl

/-- The interval `[0, ∞)` as the interval of the radii for `κ = 0`. -/
def radiiZeroEquiv : Ici (0 : ℝ) ≃ᵢ Radii 0 where
  toEquiv := Equiv.subtypeEquivRight fun r => by simp [pi_pos.le]
  isometry_toFun := fun _ _ => rfl

/-- The interval `[0, π]` as the interval of the radii for `κ = 1`. -/
def radiiOneEquiv : Icc (0 : ℝ) π ≃ᵢ Radii 1 where
  toEquiv := Equiv.subtypeEquivRight fun r => by simp
  isometry_toFun := fun _ _ => rfl

/-- **The Euclidean cone as a warped product** (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric
Geometry*, 2001, Exercise 3.6.23): the cone over a length space `X` is `[0, ∞) ×_f X` with
`f t = t`. -/
def euclideanConeEquiv (X : Type*) [MetricSpace X] [Nonempty X] [IsLengthSpace X] :
    WarpedProduct coneFunction X ≃ᵢ KCone 0 X :=
  (WarpedProduct.congr radiiZeroEquiv (IsometryEquiv.refl X) fun r => by
    change ‖curvatureSine 0 r‖ₑ = ‖(r : ℝ)‖ₑ
    rw [curvatureSine_zero_left]).trans (coneEquiv 0 X)

@[simp]
theorem euclideanConeEquiv_mk [Nonempty X] [IsLengthSpace X] (t : Ici (0 : ℝ)) (x : X) :
    euclideanConeEquiv X (WarpedProduct.mk coneFunction t x) = KCone.mk 0 t x := rfl

/-- **The suspension as a warped product** (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric
Geometry*, 2001, Exercise 3.6.24): the spherical suspension of a length space `X` is `[0, π] ×_f X`
with `f t = sin t`. -/
def suspensionEquiv (X : Type*) [MetricSpace X] [Nonempty X] [IsLengthSpace X] :
    WarpedProduct suspensionFunction X ≃ᵢ KCone 1 X :=
  (WarpedProduct.congr radiiOneEquiv (IsometryEquiv.refl X) fun r => by
    change ‖curvatureSine 1 r‖ₑ = ‖sin r‖ₑ
    rw [curvatureSine_one]).trans (coneEquiv 1 X)

@[simp]
theorem suspensionEquiv_mk [Nonempty X] [IsLengthSpace X] (t : Icc (0 : ℝ) π) (x : X) :
    suspensionEquiv X (WarpedProduct.mk suspensionFunction t x) = KCone.mk 1 t x := rfl

end TopComb.WarpedProducts

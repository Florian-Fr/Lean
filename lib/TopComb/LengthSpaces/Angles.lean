module

public import TopComb.LengthSpaces.CurvatureBounds
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.MetricSpace.UniformConvergence

/-!
# Angles between shortest paths

Let `γ` and `η` be curves that start at a point `p`. The angle between them is the limit of the
comparison angles, in the Euclidean plane, at `p` for the points `γ s` and `η t` as `s, t → 0+`
(`HasAngle γ η θ`). The upper angle `upperAngle γ η` is the upper limit; it always exists. See D.
Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry* (2001), Section 3.6.5.

* `tendsto_compAngleAt_iff`: the comparison angles in the plane of curvature `κ` give the same
  angle, for every real `κ`.
* `upperAngle_le_add`: the triangle inequality for upper angles.
* `hasAngle_pi_of_isShortestOn`: the two directions of a shortest path at an interior point form the
  angle `π`.
-/

@[expose] public section

open Real Set Filter TauCeti
open scoped Topology

namespace TopComb.LengthSpaces

/-! ### Comparison angles of small triangles -/

section Small

variable {ι : Type*} {l : Filter ι} {a b c : ι → ℝ} {κ : ℝ}

private theorem exists_quot (κ : ℝ) : ∃ g : ℝ → ℝ, (∀ t, curvatureSine κ t = t * g t) ∧
    Tendsto g (𝓝 0) (𝓝 1) := by
  refine ⟨Function.update (fun t => curvatureSine κ t / t) 0 1, fun t => ?_, ?_⟩
  · rcases eq_or_ne t 0 with rfl | ht
    · simp
    · rw [Function.update_of_ne ht, mul_div_cancel₀ _ ht]
  · have := continuousAt_update_same.2 (tendsto_curvatureSine_div_zero κ)
    rw [ContinuousAt, Function.update_self] at this
    exact this

/-- For small triangles the comparison angles in the planes of curvature `κ` and `0` are close to
each other. -/
theorem tendsto_compAngle_sub_compAngle_zero (κ : ℝ) (ha : Tendsto a l (𝓝 0))
    (hb : Tendsto b l (𝓝 0))
    (h : ∀ᶠ i in l, 0 < a i ∧ 0 < b i ∧ a i ≤ b i + c i ∧ b i ≤ a i + c i ∧ c i ≤ a i + b i) :
    Tendsto (fun i => compAngle κ (a i) (b i) (c i) - compAngle 0 (a i) (b i) (c i)) l (𝓝 0) := by
  obtain ⟨g, hg, hg1⟩ := exists_quot κ
  have hu : Tendsto (fun i => (c i + a i - b i) / 2) l (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ha
      (h.mono fun i hi => by linarith) (h.mono fun i hi => by linarith)
  have hv : Tendsto (fun i => (c i - a i + b i) / 2) l (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
      (h.mono fun i hi => by linarith) (h.mono fun i hi => by linarith)
  have hG : Tendsto (fun i => g ((c i + a i - b i) / 2) * g ((c i - a i + b i) / 2) /
      (g (a i) * g (b i)) - 1) l (𝓝 0) := by
    simpa using ((((hg1.comp hu).mul (hg1.comp hv)).div ((hg1.comp ha).mul (hg1.comp hb))
      (by norm_num)).sub_const 1)
  have h0 : ∀ᶠ i in l, IsModelTriangle 0 (a i) (b i) (c i) :=
    h.mono fun i hi => .of_nonpos le_rfl hi.2.2.1 hi.2.2.2.1 hi.2.2.2.2
  have hs : ∀ᶠ i in l, IsModelTriangle κ (a i) (b i) (c i) := by
    have h1 : Tendsto (fun i => √κ * (2 * (a i + b i))) l (𝓝 0) := by
      simpa using ((ha.add hb).const_mul 2).const_mul √κ
    filter_upwards [h, (tendsto_order.1 h1).2 (2 * π) (by positivity)] with i hi hi'
    refine ⟨hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2, lt_of_le_of_lt ?_ hi'⟩
    exact mul_le_mul_of_nonneg_left (by linarith) (sqrt_nonneg κ)
  have hdiff : Tendsto (fun i => compHav κ (a i) (b i) (c i) - compHav 0 (a i) (b i) (c i)) l
    (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa using hG.norm)
    filter_upwards [h, h0] with i hi hi0
    have e : compHav κ (a i) (b i) (c i) = compHav 0 (a i) (b i) (c i) *
        (g ((c i + a i - b i) / 2) * g ((c i - a i + b i) / 2) / (g (a i) * g (b i))) := by
      simp only [compHav, curvatureSine_zero_left, hg]
      rw [div_mul_div_comm]
      congr 1 <;> ring
    rw [e, ← mul_sub_one, norm_mul]
    refine mul_le_of_le_one_left (norm_nonneg _) ?_
    rw [Real.norm_eq_abs, abs_of_nonneg hi0.compHav_nonneg]
    exact hi0.compHav_le_one
  have huc := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).uniformContinuousOn_of_continuous
    continuous_arccos.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨δ, hδ, hδ'⟩ := huc ε hε
  filter_upwards [h0, hs, (Metric.tendsto_nhds.1 hdiff) (δ / 2) (by positivity)] with i h0 hs hi
  rw [Real.dist_eq, sub_zero] at hi ⊢
  refine hδ' _ ⟨by linarith [hs.compHav_le_one], by linarith [hs.compHav_nonneg]⟩ _
    ⟨by linarith [h0.compHav_le_one], by linarith [h0.compHav_nonneg]⟩ ?_
  rw [Real.dist_eq, show 1 - 2 * compHav κ (a i) (b i) (c i) -
    (1 - 2 * compHav 0 (a i) (b i) (c i)) =
    -(2 * (compHav κ (a i) (b i) (c i) - compHav 0 (a i) (b i) (c i))) by ring, abs_neg, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith

/-- The Euclidean comparison angle is at most `θ` if and only if the opposite side is at most the
third side of the Euclidean triangle with the angle `θ`. -/
theorem compAngle_zero_le_iff {a b c θ : ℝ} (h : IsModelTriangle 0 a b c) (ha : 0 < a) (hb : 0 < b)
    (hθ : θ ∈ Icc 0 π) : compAngle 0 a b c ≤ θ ↔ c ^ 2 ≤ a ^ 2 + b ^ 2 - 2 * a * b * cos θ := by
  rw [← strictAntiOn_cos.le_iff_ge hθ ⟨compAngle_nonneg _ _ _ _, compAngle_le_pi _ _ _ _⟩,
    h.cos_compAngle_zero ha hb, le_div_iff₀ (by positivity)]
  constructor <;> intro h <;> linarith

/-- Two Euclidean triangles with a common side `t` and angles `θ₁`, `θ₂` form a triangle with the
angle `θ₁ + θ₂`. -/
private theorem exists_common_side {a c θ₁ θ₂ : ℝ} (ha : 0 < a) (hc : 0 < c) (h₁ : 0 < θ₁)
    (h₂ : 0 < θ₂)
    (h : θ₁ + θ₂ < π) : ∃ t p q : ℝ, 0 < t ∧ t ≤ max a c ∧ 0 ≤ p ∧ 0 ≤ q ∧
      p ^ 2 = a ^ 2 + t ^ 2 - 2 * a * t * cos θ₁ ∧ q ^ 2 = t ^ 2 + c ^ 2 - 2 * t * c * cos θ₂ ∧
      (p + q) ^ 2 = a ^ 2 + c ^ 2 - 2 * a * c * cos (θ₁ + θ₂) := by
  have s1 := sin_pos_of_pos_of_lt_pi h₁ (by linarith)
  have s2 := sin_pos_of_pos_of_lt_pi h₂ (by linarith)
  have s3 := sin_pos_of_pos_of_lt_pi (add_pos h₁ h₂) h
  have t1 := sin_sq_add_cos_sq θ₁
  have t2 := sin_sq_add_cos_sq θ₂
  have hN : 0 < a * sin θ₁ + c * sin θ₂ := by positivity
  have hD : 0 ≤ a ^ 2 + c ^ 2 - 2 * a * c * cos (θ₁ + θ₂) := by
    nlinarith [sq_nonneg (a - c), cos_le_one (θ₁ + θ₂), mul_pos ha hc]
  have hD2 := sq_sqrt hD
  set D := √(a ^ 2 + c ^ 2 - 2 * a * c * cos (θ₁ + θ₂))
  have hD0 : 0 ≤ D := sqrt_nonneg _
  refine ⟨a * c * sin (θ₁ + θ₂) / (a * sin θ₁ + c * sin θ₂), a * sin θ₁ *
    D / (a * sin θ₁ + c * sin θ₂),
    c * sin θ₂ * D / (a * sin θ₁ + c * sin θ₂), by positivity, ?_, by positivity, by positivity, ?_,
    ?_, ?_⟩
  · rw [div_le_iff₀ hN]
    have h3 : sin (θ₁ + θ₂) ≤ sin θ₁ + sin θ₂ := by
      rw [sin_add]
      nlinarith [cos_le_one θ₁, cos_le_one θ₂]
    have h4 : a * c = max a c * min a c := (max_mul_min a c).symm
    have h5 : min a c * (sin θ₁ + sin θ₂) ≤ a * sin θ₁ + c * sin θ₂ := by
      nlinarith [min_le_left a c, min_le_right a c]
    have h6 : 0 < min a c := lt_min ha hc
    have h7 : 0 < max a c := lt_max_of_lt_left ha
    rw [h4, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left h3 h6.le).trans h5) h7.le
  · field_simp
    rw [hD2, cos_add, sin_add]
    linear_combination c ^ 2 * (sin θ₂ ^ 2 * t1 - sin θ₁ ^ 2 * t2) + 2 * a * c * sin θ₁ * sin θ₂ *
    t1
  · field_simp
    rw [hD2, cos_add, sin_add]
    linear_combination a ^ 2 * (sin θ₁ ^ 2 * t2 - sin θ₂ ^ 2 * t1) + 2 * a * c * sin θ₁ * sin θ₂ *
    t2
  · rw [← add_div, ← add_mul, mul_div_cancel_left₀ _ hN.ne', hD2]

end Small

/-! ### Angles -/

section Defs

variable {X : Type*} [PseudoMetricSpace X] {γ η σ : ℝ → X} {θ κ : ℝ}

/-- The comparison angle in the plane of curvature `κ` at the common starting point of the curves
`γ` and `η` for the points `γ q.1` and `η q.2`. -/
noncomputable def compAngleAt (κ : ℝ) (γ η : ℝ → X) (q : ℝ × ℝ) : ℝ :=
  compAngle κ (dist (γ 0) (γ q.1)) (dist (η 0) (η q.2)) (dist (γ q.1) (η q.2))

/-- The curves `γ` and `η` **form the angle `θ`** at their common starting point: the Euclidean
comparison angles for `γ s` and `η t` converge to `θ` as `s, t → 0+` (D. Burago, Y. Burago, S.
Ivanov, *A Course in Metric Geometry*, 2001, Definition 3.6.26). -/
def HasAngle (γ η : ℝ → X) (θ : ℝ) : Prop :=
  Tendsto (compAngleAt 0 γ η) (𝓝[>] 0 ×ˢ 𝓝[>] 0) (𝓝 θ)

/-- The **upper angle** between two curves at their common starting point (D. Burago, Y. Burago, S.
Ivanov, *A Course in Metric Geometry*, 2001, Definition 3.6.32). -/
noncomputable def upperAngle (γ η : ℝ → X) : ℝ := limsup (compAngleAt 0 γ η) (𝓝[>] 0 ×ˢ 𝓝[>] 0)

theorem compAngleAt_nonneg (κ : ℝ) (γ η : ℝ → X) (q : ℝ × ℝ) : 0 ≤ compAngleAt κ γ η q :=
  compAngle_nonneg _ _ _ _

theorem compAngleAt_le_pi (κ : ℝ) (γ η : ℝ → X) (q : ℝ × ℝ) : compAngleAt κ γ η q ≤ π :=
  compAngle_le_pi _ _ _ _

theorem compAngleAt_swap (κ : ℝ) (γ η : ℝ → X) (q : ℝ × ℝ) :
    compAngleAt κ η γ q.swap = compAngleAt κ γ η q := by
  rw [compAngleAt, compAngleAt, compAngle_comm, Prod.fst_swap, Prod.snd_swap, dist_comm (η _) (γ _)]

private theorem isBoundedUnder_le : IsBoundedUnder (· ≤ ·) (𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ))
    (compAngleAt 0 γ η) := isBoundedUnder_of ⟨π, compAngleAt_le_pi 0 γ η⟩

private theorem isBoundedUnder_ge : IsBoundedUnder (· ≥ ·) (𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ))
    (compAngleAt 0 γ η) := isBoundedUnder_of ⟨0, compAngleAt_nonneg 0 γ η⟩

theorem HasAngle.upperAngle_eq (h : HasAngle γ η θ) : upperAngle γ η = θ := h.limsup_eq

theorem HasAngle.unique {θ' : ℝ} (h : HasAngle γ η θ) (h' : HasAngle γ η θ') : θ = θ' :=
  tendsto_nhds_unique h h'

private theorem map_compAngleAt_swap (γ η : ℝ → X) :
    map (compAngleAt 0 η γ) (𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)) =
      map (compAngleAt 0 γ η) (𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)) := by
  conv_lhs => rw [prod_comm, map_map]
  exact congrArg (map · _) (funext fun q => compAngleAt_swap 0 γ η q)

theorem HasAngle.symm (h : HasAngle γ η θ) : HasAngle η γ θ := by
  rwa [HasAngle, Tendsto, map_compAngleAt_swap]

theorem upperAngle_nonneg (γ η : ℝ → X) : 0 ≤ upperAngle γ η :=
  le_limsup_of_frequently_le (.of_forall fun q => compAngleAt_nonneg 0 γ η q) isBoundedUnder_le

theorem upperAngle_le_pi (γ η : ℝ → X) : upperAngle γ η ≤ π :=
  limsup_le_of_le isBoundedUnder_ge.isCoboundedUnder_le
  (.of_forall fun q => compAngleAt_le_pi 0 γ η q)

theorem upperAngle_comm (γ η : ℝ → X) : upperAngle γ η = upperAngle η γ := by
  rw [upperAngle, upperAngle, limsup, limsup, map_compAngleAt_swap]

theorem HasAngle.mem_Icc (h : HasAngle γ η θ) : θ ∈ Icc 0 π :=
  h.upperAngle_eq ▸ ⟨upperAngle_nonneg γ η, upperAngle_le_pi γ η⟩

theorem eventually_prod_nhdsGT {P : ℝ × ℝ → Prop} : (∀ᶠ q in 𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ), P q) ↔
    ∃ δ > 0, ∀ s ∈ Ioo 0 δ, ∀ t ∈ Ioo 0 δ, P (s, t) := by
  rw [(nhdsGT_basis (0 : ℝ)).prod_self.eventually_iff]
  simp only [Prod.forall, mem_prod, and_imp]
  exact exists_congr fun δ => and_congr_right fun _ => ⟨fun h s hs t ht => h s t hs ht,
    fun h s t hs ht => h s hs t ht⟩

/-! ### Shortest paths -/

variable {a b : ℝ}

theorem IsShortestOn.dist_zero (h : IsShortestOn γ (Icc 0 a)) {t : ℝ} (ht : t ∈ Icc 0 a) :
    dist (γ 0) (γ t) = t := by
  rw [h 0 ⟨le_rfl, ht.1.trans ht.2⟩ t ht, zero_sub, abs_neg, abs_of_nonneg ht.1]

/-- For shortest paths from a common point the comparison angles in the plane of curvature `κ`
define the same angle as the Euclidean ones. -/
theorem tendsto_compAngleAt_iff (κ : ℝ) (ha : 0 < a) (hb : 0 < b) (hγ : IsShortestOn γ (Icc 0 a))
    (hη : IsShortestOn η (Icc 0 b)) (h0 : γ 0 = η 0) :
    Tendsto (compAngleAt κ γ η) (𝓝[>] 0 ×ˢ 𝓝[>] 0) (𝓝 θ) ↔ HasAngle γ η θ := by
  have key : Tendsto (fun q => compAngleAt κ γ η q - compAngleAt 0 γ η q)
      (𝓝[>] 0 ×ˢ 𝓝[>] 0) (𝓝 0) := by
    have hlim (c : ℝ) (hc : 0 < c) (ζ : ℝ → X) (hζ : IsShortestOn ζ (Icc 0 c)) :
        Tendsto (fun s => dist (ζ 0) (ζ s)) (𝓝[>] 0) (𝓝 0) := by
      refine (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hc] with s hs
      exact (hζ.dist_zero (Ioo_subset_Icc_self hs)).symm
    refine tendsto_compAngle_sub_compAngle_zero κ ((hlim a ha γ hγ).comp tendsto_fst)
      ((hlim b hb η hη).comp tendsto_snd) ?_
    filter_upwards [prod_mem_prod (Ioo_mem_nhdsGT ha) (Ioo_mem_nhdsGT hb)] with q hq
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hγ.dist_zero (Ioo_subset_Icc_self hq.1)]; exact hq.1.1
    · rw [hη.dist_zero (Ioo_subset_Icc_self hq.2)]; exact hq.2.1
    · rw [h0, dist_comm (γ _) (η _)]; exact dist_triangle _ _ _
    · rw [← h0]; exact dist_triangle _ _ _
    · rw [← h0]; exact dist_triangle_left _ _ _
  constructor
  · intro h
    have := h.sub key
    simp only [sub_sub_cancel, sub_zero] at this
    exact this
  · intro h
    have := Tendsto.add h key
    simpa only [add_sub_cancel, add_zero] using this

/-- **The triangle inequality for upper angles** between shortest paths from a common point (D.
Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Theorem 3.6.34 and Proposition
3.6.37). -/
theorem upperAngle_le_add {c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hγ : IsShortestOn γ (Icc 0 a))
    (hη : IsShortestOn η (Icc 0 b)) (hσ : IsShortestOn σ (Icc 0 c)) (h₁ : γ 0 = η 0)
    (h₂ : η 0 = σ 0) :
    upperAngle γ σ ≤ upperAngle γ η + upperAngle η σ := by
  by_contra! hlt
  obtain ⟨ε, hε, hε'⟩ : ∃ ε > 0, upperAngle γ η + ε + (upperAngle η σ + ε) < upperAngle γ σ :=
    ⟨(upperAngle γ σ - (upperAngle γ η + upperAngle η σ)) / 4, by linarith, by linarith⟩
  set θ₁ := upperAngle γ η + ε
  set θ₂ := upperAngle η σ + ε
  have hθ₁ : 0 < θ₁ := add_pos_of_nonneg_of_pos (upperAngle_nonneg _ _) hε
  have hθ₂ : 0 < θ₂ := add_pos_of_nonneg_of_pos (upperAngle_nonneg _ _) hε
  have hπ : θ₁ + θ₂ < π := hε'.trans_le (upperAngle_le_pi _ _)
  obtain ⟨δ₁, hδ₁, e1⟩ := eventually_prod_nhdsGT.1
    (eventually_lt_of_limsup_lt (lt_add_of_pos_right (upperAngle γ η) hε) isBoundedUnder_le)
  obtain ⟨δ₂, hδ₂, e2⟩ := eventually_prod_nhdsGT.1
    (eventually_lt_of_limsup_lt (lt_add_of_pos_right (upperAngle η σ) hε) isBoundedUnder_le)
  have hfreq := frequently_lt_of_lt_limsup isBoundedUnder_ge.isCoboundedUnder_le hε'
  obtain ⟨δ, hδ, hδ'⟩ : ∃ δ > 0, δ ≤ δ₁ ∧ δ ≤ δ₂ ∧ δ ≤ a ∧ δ ≤ b ∧ δ ≤ c :=
    ⟨min δ₁ (min δ₂ (min a (min b c))), by positivity, by simp, by simp, by simp, by simp, by simp⟩
  obtain ⟨hd1, hd2, hda, hdb, hdc⟩ := hδ'
  obtain ⟨⟨s, u⟩, hq, hs, hu⟩ := (hfreq.and_eventually
    (prod_mem_prod (Ioo_mem_nhdsGT hδ) (Ioo_mem_nhdsGT hδ))).exists
  obtain ⟨t, p, q, ht0, htm, hp, hq', hpe, hqe, hpq⟩ := exists_common_side hs.1 hu.1 hθ₁ hθ₂ hπ
  have ht : t ∈ Ioo 0 δ := ⟨ht0, htm.trans_lt (max_lt hs.2 hu.2)⟩
  have hI {w d : ℝ} (hw : w ∈ Ioo 0 δ) (hd : δ ≤ d) : w ∈ Icc 0 d := ⟨hw.1.le, hw.2.le.trans hd⟩
  have mt {w w' d d' : ℝ} {ζ ξ : ℝ → X} (hζ : IsShortestOn ζ (Icc 0 d))
    (hξ : IsShortestOn ξ (Icc 0 d'))
      (h : ζ 0 = ξ 0) (hw : w ∈ Icc 0 d) (hw' : w' ∈ Icc 0 d') :
      IsModelTriangle 0 w w' (dist (ζ w) (ξ w')) := by
    have h1 := hζ.dist_zero hw
    have h2 := hξ.dist_zero hw'
    refine .of_nonpos le_rfl ?_ ?_ ?_
    · have := dist_triangle_right (ζ 0) (ζ w) (ξ w')
      rw [h] at this h1; linarith
    · have := dist_triangle (ζ 0) (ζ w) (ξ w')
      rw [h] at this h1; linarith
    · have := dist_triangle_left (ζ w) (ξ w') (ζ 0)
      rw [h] at this h1; linarith
  have f1 : dist (γ s) (η t) ≤ p := by
    have h := (e1 s ⟨hs.1, hs.2.trans_le hd1⟩ t ⟨ht.1, ht.2.trans_le hd1⟩).le
    rw [compAngleAt, hγ.dist_zero (hI hs hda), hη.dist_zero (hI ht hdb),
      compAngle_zero_le_iff (mt hγ hη h₁ (hI hs hda) (hI ht hdb)) hs.1 ht.1 ⟨hθ₁.le, by linarith⟩,
      ← hpe] at h
    exact le_of_sq_le_sq h hp
  have f2 : dist (η t) (σ u) ≤ q := by
    have h := (e2 t ⟨ht.1, ht.2.trans_le hd2⟩ u ⟨hu.1, hu.2.trans_le hd2⟩).le
    rw [compAngleAt, hη.dist_zero (hI ht hdb), hσ.dist_zero (hI hu hdc),
      compAngle_zero_le_iff (mt hη hσ h₂ (hI ht hdb) (hI hu hdc)) ht.1 hu.1 ⟨hθ₂.le, by linarith⟩,
      ← hqe] at h
    exact le_of_sq_le_sq h hq'
  refine hq.not_ge ?_
  rw [compAngleAt, hγ.dist_zero (hI hs hda), hσ.dist_zero (hI hu hdc),
    compAngle_zero_le_iff (mt hγ hσ (h₁.trans h₂) (hI hs hda) (hI hu hdc)) hs.1 hu.1
      ⟨by linarith, hπ.le⟩, ← hpq]
  exact pow_le_pow_left₀ dist_nonneg ((dist_triangle _ (η t) _).trans (add_le_add f1 f2)) 2

/-- The two directions of a shortest path at an interior point form the angle `π`. -/
theorem hasAngle_pi_of_isShortestOn (ha : 0 < a) (hb : 0 < b) (h : IsShortestOn γ (Icc (-a) b)) :
    HasAngle γ (fun t => γ (-t)) π := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [prod_mem_prod (Ioo_mem_nhdsGT hb) (Ioo_mem_nhdsGT ha)] with q hq
  have e1 : dist (γ 0) (γ q.1) = q.1 := by
    rw [h 0 ⟨by linarith, hb.le⟩ _ ⟨by linarith [hq.1.1], hq.1.2.le⟩, zero_sub, abs_neg,
      abs_of_pos hq.1.1]
  have e2 : dist (γ (-0)) (γ (-q.2)) = q.2 := by
    rw [neg_zero, h 0 ⟨by linarith, hb.le⟩ _ ⟨by linarith [hq.2.2], by linarith [hq.2.1]⟩, zero_sub,
      neg_neg, abs_of_pos hq.2.1]
  have e3 : dist (γ q.1) (γ (-q.2)) = q.1 + q.2 := by
    rw [h _ ⟨by linarith [hq.1.1], hq.1.2.le⟩ _ ⟨by linarith [hq.2.2], by linarith [hq.2.1]⟩,
      sub_neg_eq_add, abs_of_pos (add_pos hq.1.1 hq.2.1)]
  simp only [compAngleAt, e1, e2, e3]
  exact ((compAngle_eq_pi_iff (.of_nonpos le_rfl (by linarith [hq.1.1, hq.2.1])
    (by linarith [hq.1.1, hq.2.1]) le_rfl) hq.1.1 hq.2.1).2 rfl).symm

/-- A shortest path forms the angle zero with itself. -/
theorem hasAngle_zero_self (ha : 0 < a) (h : IsShortestOn γ (Icc 0 a)) : HasAngle γ γ 0 := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [prod_mem_prod (Ioo_mem_nhdsGT ha) (Ioo_mem_nhdsGT ha)] with q hq
  have h1 := h.dist_zero (Ioo_subset_Icc_self hq.1)
  have h2 := h.dist_zero (Ioo_subset_Icc_self hq.2)
  have h3 := h _ (Ioo_subset_Icc_self hq.1) _ (Ioo_subset_Icc_self hq.2)
  simp only [compAngleAt, h1, h2, h3]
  refine (le_antisymm ?_ (compAngle_nonneg _ _ _ _)).symm
  have h4 := le_abs_self (q.1 - q.2)
  have h5 := neg_abs_le (q.1 - q.2)
  rw [compAngle_zero_le_iff (.of_nonpos le_rfl (by linarith) (by linarith) (abs_le.2
    ⟨by linarith [hq.1.1, hq.2.1], by linarith [hq.1.1, hq.2.1]⟩)) hq.1.1 hq.2.1
    ⟨le_rfl, pi_pos.le⟩, sq_abs,
    cos_zero]
  exact le_of_eq (by ring)

end Defs

end TopComb.LengthSpaces

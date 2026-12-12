module

public import TopComb.MassPartition.MomentCurve.Curve
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
public import Mathlib.Topology.Sequences

/-!
# The lower bound of Avis and Ramos for measures

D. Avis and E. A. Ramos (Theorem 3.1 of arXiv:1502.02975) showed that `k` affine hyperplanes
can equipartition any `m` absolutely continuous probability measures on `ℝ^d` only if
`(2^k − 1) m ≤ k d`.

`EquipartPropK m k d` is the existence of such equipartitions in the orthant language of
`TestMap.lean`. The measures used against it concentrate near arcs of the moment curve:
`arcMeasure d l n` is the law of `γ(t) + z` with `t` uniform in `[l, l + 1]` and `z` uniform in
the ball of radius `1/(n + 1)`. A limit of equipartitions of these measures, by compactness of
`(S^d)^k`, puts a point `γ(t)` with `t ∈ [l, l + 1]` into every orthant, since the hyperplanes
meet the curve in finitely many points (`exists_mem_orthant_of_equipartPropK`). Between two
points of the curve in different orthants lies a root of one of the `k` polynomials, which have
at most `k d` roots altogether (`le_of_forall_mem_orthant`).

* `avis_ramos_measure`: `EquipartPropK m k d → (2^k − 1) m ≤ k d`.
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace TopComb.MassPartition

open TopComb.Products

/-- Any `m` absolutely continuous probability measures on `ℝ^d` have a common equipartition by
`k` oriented affine hyperplanes (points of `S^d`, possibly at infinity): every orthant has mass
`2^{-k}` for every measure. -/
def EquipartPropK (m k d : ℕ) : Prop :=
  ∀ μ : Fin m → Measure (E d), (∀ l, IsProbabilityMeasure (μ l) ∧ μ l ≪ volume) →
    ∃ x : Fin k → Examples.Sphere d, ∀ l β,
      μ l (orthant (fun i => (x i : EuclideanSpace ℝ (Fin (d + 1)))) β) = (2 ^ k)⁻¹

variable {d k : ℕ}

/-! ### Two hyperplanes -/

/-- The point `(u, a)` of `ℝ^{d+1}`, the oriented hyperplane `⟪u, y⟫ = a`. -/
def hypPoint (u : E d) (a : ℝ) : EuclideanSpace ℝ (Fin (d + 1)) :=
  WithLp.toLp 2 (Fin.snoc (fun i => u i) a)

theorem hypValue_hypPoint (u : E d) (a : ℝ) (y : E d) :
    hypValue (hypPoint u a) y = inner ℝ u y - a := by
  simp [hypValue, hypNormal, hypPoint]

theorem hypValue_smul (c : ℝ) (p : EuclideanSpace ℝ (Fin (d + 1))) (y : E d) :
    hypValue (c • p) y = c * hypValue p y := by
  rw [hypValue_eq, hypValue_eq, mul_sub, Finset.mul_sum]
  simp [mul_assoc]

/-- A common equipartition by two hyperplanes in the sense of `IsEquipartition` is one in the
sense of orthants, after normalizing the points `(u, a)` and `(v, b)` to the sphere. -/
theorem equipartPropK_two_of_equipartProp {m : ℕ} (h : EquipartProp m d) :
    EquipartPropK m 2 d := by
  intro μ hμ
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · refine ⟨fun _ => ⟨EuclideanSpace.single 0 1, by simp⟩, fun l => l.elim0⟩
  obtain ⟨u, a, v, b, huv⟩ := h μ hμ
  let P : Fin 2 → EuclideanSpace ℝ (Fin (d + 1)) := ![hypPoint u a, hypPoint v b]
  have hval : ∀ y, hypValue (P 0) y = inner ℝ u y - a ∧ hypValue (P 1) y = inner ℝ v y - b :=
    fun y => ⟨hypValue_hypPoint u a y, hypValue_hypPoint v b y⟩
  have hP : ∀ i, P i ≠ 0 := by
    have h0 := huv ⟨0, hm⟩ 1 1 one_ne_zero one_ne_zero
    have hz : ∀ i, P i = 0 → ∀ y, hypValue (P i) y = 0 := fun i hi y => by
      simp [hypValue_eq, hi]
    refine Fin.forall_fin_two.mpr ⟨fun hi => ?_, fun hi => ?_⟩ <;>
      refine absurd h0 (ne_of_eq_of_ne (measure_mono_null (fun y hy => ?_) measure_empty)
        (by rw [one_div, ne_comm, ENNReal.inv_ne_zero]; simp))
    · have := hy.1
      rw [← (hval y).1, hz 0 hi y] at this
      simp at this
    · have := hy.2
      rw [← (hval y).2, hz 1 hi y] at this
      simp at this
  have hsign : ∀ c : ZMod 2, ∃ s : SignType, s ≠ 0 ∧ (s : ℝ) = walshSign c := by
    have h01 : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
    intro c
    rcases h01 c with rfl | rfl
    · exact ⟨1, one_ne_zero, by simp [walshSign_zero]⟩
    · exact ⟨-1, by decide, by simp [walshSign_one]⟩
  refine ⟨fun i => ⟨‖P i‖⁻¹ • P i, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hP i))]⟩, fun l β => ?_⟩
  obtain ⟨s, hs, hs'⟩ := hsign (β 0)
  obtain ⟨t, ht, ht'⟩ := hsign (β 1)
  have hpos : ∀ i, 0 < ‖P i‖⁻¹ := fun i => inv_pos.mpr (norm_pos_iff.mpr (hP i))
  convert huv l s t hs ht using 2
  · ext y
    simp only [orthant, Set.mem_ofPred_eq, Fin.forall_fin_two, hypValue_smul, ← hs', ← ht',
      ← (hval y).1, ← (hval y).2]
    rw [mul_left_comm, mul_pos_iff_of_pos_left (hpos 0), mul_left_comm,
      mul_pos_iff_of_pos_left (hpos 1)]
  · norm_num

/-- `EquipartPropK m 2 d` is `EquipartProp m d`. -/
theorem equipartPropK_two_iff {m : ℕ} : EquipartPropK m 2 d ↔ EquipartProp m d := by
  refine ⟨fun h μ hμ => ?_, equipartPropK_two_of_equipartProp⟩
  obtain ⟨x, hx⟩ := h μ hμ
  exact ⟨_, _, _, _, fun l => isEquipartition_of_orthant _ fun β => by
    rw [hx l β]; norm_num⟩

/-! ### Counting roots along the moment curve -/

/-- The number of roots of the hyperplanes `x` along the moment curve below `t`. -/
def rootsBelow (x : Fin k → EuclideanSpace ℝ (Fin (d + 1))) (t : ℝ) : ℕ :=
  ((curveRoots x).filter (· < t)).card

theorem rootsBelow_mono (x : Fin k → EuclideanSpace ℝ (Fin (d + 1))) {s t : ℝ} (h : s ≤ t) :
    rootsBelow x s ≤ rootsBelow x t :=
  Finset.card_le_card fun z hz => by
    simp only [Finset.mem_filter] at hz ⊢
    exact ⟨hz.1, hz.2.trans_le h⟩

theorem rootsBelow_le (x : Fin k → EuclideanSpace ℝ (Fin (d + 1))) (t : ℝ) :
    rootsBelow x t ≤ k * d :=
  (Finset.card_filter_le _ _).trans (card_curveRoots_le x)

theorem rootsBelow_lt {x : Fin k → EuclideanSpace ℝ (Fin (d + 1))} (hx : ∀ i, x i ≠ 0) {s t : ℝ}
    (hst : s < t) {β γ : Fin k → ZMod 2} (hs : momentCurve d s ∈ orthant x β)
    (ht : momentCurve d t ∈ orthant x γ) (hβγ : β ≠ γ) :
    rootsBelow x s < rootsBelow x t := by
  obtain ⟨z, hz, hsz, hzt⟩ := exists_root_between hx hst hs ht hβγ
  refine Finset.card_lt_card ⟨fun w hw => ?_, fun hsub => ?_⟩
  · simp only [Finset.mem_filter] at hw ⊢
    exact ⟨hw.1, hw.2.trans hst⟩
  · have := (Finset.mem_filter.mp (hsub (Finset.mem_filter.mpr ⟨hz, hzt⟩))).2
    linarith

/-- If every orthant of `k` hyperplanes contains a point `γ(t)` of the moment curve with
`t ∈ [l, l + 1]`, for each `l < m`, then `(2^k − 1) m ≤ k d`. -/
theorem le_of_forall_mem_orthant {m : ℕ} {x : Fin k → EuclideanSpace ℝ (Fin (d + 1))}
    (hx : ∀ i, x i ≠ 0)
    (h : ∀ (l : Fin m) β, ∃ t ∈ Set.Icc (l : ℝ) (l + 1), momentCurve d t ∈ orthant x β) :
    (2 ^ k - 1) * m ≤ k * d := by
  classical
  have hstep (l : Fin m) : rootsBelow x (l : ℕ) + 2 ^ k ≤ rootsBelow x ((l : ℕ) + 1) + 1 := by
    choose t ht hO using h l
    have hmaps : Set.MapsTo (fun β => rootsBelow x (t β))
        (Finset.univ : Finset (Fin k → ZMod 2))
        (Finset.Icc (rootsBelow x (l : ℕ)) (rootsBelow x ((l : ℕ) + 1)) : Finset ℕ) := by
      intro β _
      exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr
        ⟨rootsBelow_mono x (ht β).1, rootsBelow_mono x (ht β).2⟩)
    have hinj : Set.InjOn (fun β => rootsBelow x (t β))
        (Finset.univ : Finset (Fin k → ZMod 2)) := by
      intro β _ γ _ hβγ
      by_contra hne
      rcases lt_trichotomy (t β) (t γ) with hlt | heq | hgt
      · exact (rootsBelow_lt hx hlt (hO β) (hO γ) hne).ne hβγ
      · exact Set.disjoint_left.mp (disjoint_orthant x hne) (hO β) (heq ▸ hO γ)
      · exact (rootsBelow_lt hx hgt (hO γ) (hO β) (Ne.symm hne)).ne' hβγ
    have := Finset.card_le_card_of_injOn _ hmaps hinj
    simp only [Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin,
      Nat.card_Icc] at this
    have := Nat.one_le_two_pow (n := k)
    omega
  have hind : ∀ j, j ≤ m → j * (2 ^ k - 1) ≤ rootsBelow x (j : ℕ) := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have h1 := ih (by omega)
      have h2 := hstep ⟨j, by omega⟩
      simp only at h2
      rw [Nat.cast_succ, Nat.succ_mul]
      have := Nat.one_le_two_pow (n := k)
      omega
  rw [mul_comm]
  exact (hind m le_rfl).trans (rootsBelow_le x _)

/-! ### Measures near arcs of the moment curve -/

/-- The law of `γ(t) + z` with `t` uniform in `[l, l + 1]` and `z` uniform in the ball of radius
`1/(n + 1)` around the origin of `ℝ^d`. -/
def arcMeasure (d l n : ℕ) : Measure (E d) :=
  ((volume.restrict (Set.Icc (l : ℝ) (l + 1))).prod
    (cond volume (Metric.ball (0 : E d) ((n : ℝ) + 1)⁻¹))).map
    fun p => momentCurve d p.1 + p.2

theorem continuous_momentCurve (d : ℕ) : Continuous (momentCurve d) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ => continuous_pow _)

theorem measurable_arcMap (d : ℕ) :
    Measurable fun p : ℝ × E d => momentCurve d p.1 + p.2 :=
  ((continuous_momentCurve d).comp continuous_fst |>.add continuous_snd).measurable

instance isProbabilityMeasure_restrict_Icc (a : ℝ) :
    IsProbabilityMeasure (volume.restrict (Set.Icc a (a + 1))) :=
  ⟨by simp [Real.volume_Icc]⟩

instance isProbabilityMeasure_cond_ball (r : ℕ) :
    IsProbabilityMeasure (cond volume (Metric.ball (0 : E d) ((r : ℝ) + 1)⁻¹)) :=
  cond_isProbabilityMeasure_of_finite (Metric.measure_ball_pos _ _ (by positivity)).ne'
    measure_ball_lt_top.ne

instance isProbabilityMeasure_arcMeasure (l n : ℕ) : IsProbabilityMeasure (arcMeasure d l n) := by
  unfold arcMeasure
  infer_instance

theorem arcMeasure_apply (l n : ℕ) {A : Set (E d)} (hA : MeasurableSet A) :
    arcMeasure d l n A = ∫⁻ t in Set.Icc (l : ℝ) (l + 1),
      cond volume (Metric.ball (0 : E d) ((n : ℝ) + 1)⁻¹) {z | momentCurve d t + z ∈ A} := by
  rw [arcMeasure, Measure.map_apply (measurable_arcMap d) hA,
    Measure.prod_apply (measurable_arcMap d hA)]
  rfl

theorem arcMeasure_absolutelyContinuous (l n : ℕ) : arcMeasure d l n ≪ volume := by
  refine Measure.AbsolutelyContinuous.mk fun A hA h0 => ?_
  rw [arcMeasure_apply l n hA]
  refine (lintegral_congr fun t => ?_).trans lintegral_zero
  refine cond_absolutelyContinuous ?_
  change volume ((fun z => momentCurve d t + z) ⁻¹' A) = 0
  rw [measure_preimage_add, h0]

theorem continuous_hypValue_sphere (i : Fin k) :
    Continuous fun p : (Fin k → Examples.Sphere d) × E d =>
      hypValue (p.1 i : EuclideanSpace ℝ (Fin (d + 1))) p.2 := by
  have hc : Continuous fun p : (Fin k → Examples.Sphere d) × E d =>
      (p.1 i : EuclideanSpace ℝ (Fin (d + 1))) := by fun_prop
  simp_rw [hypValue_eq]
  fun_prop

/-- The mass of an orthant near a point `y` off the hyperplanes, for hyperplanes converging to
`x₀` and radii converging to `0`, converges to `1` or `0`, as `y` lies in the orthant or not. -/
theorem tendsto_cond_ball_orthant {x : ℕ → Fin k → Examples.Sphere d}
    {x₀ : Fin k → Examples.Sphere d} (hx : Tendsto x atTop (𝓝 x₀)) {r : ℕ → ℕ}
    (hr : Tendsto r atTop atTop) {y : E d}
    (hy : ∀ i, hypValue (x₀ i : EuclideanSpace ℝ (Fin (d + 1))) y ≠ 0) (β : Fin k → ZMod 2) :
    Tendsto (fun n => cond volume (Metric.ball (0 : E d) ((r n : ℝ) + 1)⁻¹)
        {z | y + z ∈ orthant (fun i => (x n i : EuclideanSpace ℝ (Fin (d + 1)))) β}) atTop
      (𝓝 ((orthant (fun i => (x₀ i : EuclideanSpace ℝ (Fin (d + 1)))) β).indicator 1 y)) := by
  obtain ⟨γ, hγ, -⟩ := existsUnique_mem_orthant _ hy
  -- the orthant `γ` contains a uniform neighbourhood of `(x₀, y)`
  let U : Set ((Fin k → Examples.Sphere d) × E d) :=
    {p | p.2 ∈ orthant (fun i => (p.1 i : EuclideanSpace ℝ (Fin (d + 1)))) γ}
  have hU : IsOpen U := by
    have : U = ⋂ i, {p | 0 < walshSign (γ i) *
        hypValue (p.1 i : EuclideanSpace ℝ (Fin (d + 1))) p.2} := by
      ext p; simp [U, orthant]
    rw [this]
    exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const
      (continuous_const.mul (continuous_hypValue_sphere i))
  obtain ⟨V, hV, W, hW, hVW⟩ := mem_nhds_prod_iff.mp (hU.mem_nhds (x := (x₀, y)) hγ)
  obtain ⟨δ, hδ, hδW⟩ := Metric.mem_nhds_iff.mp hW
  have hsmall : ∀ᶠ n in atTop, ((r n : ℝ) + 1)⁻¹ < δ := by
    have : Tendsto (fun n => ((r n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_right _ 1 (tendsto_natCast_atTop_atTop.comp hr))
    exact this.eventually (gt_mem_nhds hδ)
  have hball : ∀ᶠ n in atTop, Metric.ball (0 : E d) ((r n : ℝ) + 1)⁻¹ ⊆
      {z | y + z ∈ orthant (fun i => (x n i : EuclideanSpace ℝ (Fin (d + 1)))) γ} := by
    filter_upwards [hx.eventually hV, hsmall] with n hn hn' z hz
    have : y + z ∈ W := hδW (Metric.mem_ball.mpr (by
      rw [dist_self_add_left]
      exact (mem_ball_zero_iff.mp hz).trans hn'))
    have h2 : (x n, y + z) ∈ U := hVW ⟨hn, this⟩
    exact h2
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hball] with n hn
  symm
  by_cases hβ : β = γ
  · subst hβ
    rw [Set.indicator_of_mem hγ, Pi.one_apply]
    refine le_antisymm prob_le_one ?_
    calc (1 : ℝ≥0∞) = cond volume (Metric.ball (0 : E d) ((r n : ℝ) + 1)⁻¹)
          (Metric.ball (0 : E d) ((r n : ℝ) + 1)⁻¹) :=
          (cond_apply_self (Metric.measure_ball_pos _ _ (by positivity)).ne'
            measure_ball_lt_top.ne).symm
      _ ≤ _ := measure_mono hn
  · rw [Set.indicator_of_notMem (fun h => Set.disjoint_left.mp (disjoint_orthant _ hβ) h hγ)]
    rw [cond_apply measurableSet_ball]
    convert mul_zero _
    convert measure_empty (μ := (volume : Measure (E d)))
    ext z
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
      not_and]
    exact fun hz h => Set.disjoint_left.mp (disjoint_orthant _ hβ) h (hn hz)

/-- From equipartitions of the measures near arcs of the moment curve, a limit gives hyperplanes
with a point `γ(t)`, `t ∈ [l, l + 1]`, in every orthant. -/
theorem exists_mem_orthant_of_equipartPropK {m : ℕ} (h : EquipartPropK m k d) :
    ∃ x : Fin k → Examples.Sphere d, ∀ (l : Fin m) β, ∃ t ∈ Set.Icc (l : ℝ) (l + 1),
      momentCurve d t ∈ orthant (fun i => (x i : EuclideanSpace ℝ (Fin (d + 1)))) β := by
  classical
  choose x hx using fun n : ℕ => h (fun l => arcMeasure d l n) fun l =>
    ⟨inferInstance, arcMeasure_absolutelyContinuous l n⟩
  obtain ⟨x₀, -, φ, hφ, hlim⟩ := isCompact_univ.tendsto_subseq (x := x) fun _ => trivial
  refine ⟨x₀, fun l β => ?_⟩
  have hx₀ : ∀ i, (x₀ i : EuclideanSpace ℝ (Fin (d + 1))) ≠ 0 := fun i h0 => by
    simpa [h0] using (x₀ i).2
  set O := orthant (fun i => (x₀ i : EuclideanSpace ℝ (Fin (d + 1)))) β
  -- the orthant masses converge to the mass of the arc in the limit orthant
  have hconv : Tendsto (fun n => arcMeasure d l (φ n)
      (orthant (fun i => (x (φ n) i : EuclideanSpace ℝ (Fin (d + 1)))) β)) atTop
      (𝓝 (∫⁻ t in Set.Icc (l : ℝ) (l + 1), O.indicator 1 (momentCurve d t))) := by
    simp_rw [arcMeasure_apply _ _ (measurableSet_orthant _ β)]
    refine tendsto_lintegral_of_dominated_convergence (fun _ => 1) (fun n => ?_)
      (fun n => ae_of_all _ fun t => prob_le_one) (by simp) ?_
    · exact measurable_measure_prodMk_left
        ((measurable_arcMap d) (measurableSet_orthant _ β))
    · have hfin : (volume.restrict (Set.Icc (l : ℝ) (l + 1)))
          (curveRoots fun i => (x₀ i : EuclideanSpace ℝ (Fin (d + 1))) : Set ℝ) = 0 :=
        (curveRoots _).finite_toSet.measure_zero _
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp hfin] with t ht
      exact tendsto_cond_ball_orthant (hlim) hφ.tendsto_atTop
        (fun i h0 => ht (mem_curveRoots hx₀ i h0)) β
  have hval : ∫⁻ t in Set.Icc (l : ℝ) (l + 1), O.indicator 1 (momentCurve d t) = (2 ^ k)⁻¹ :=
    tendsto_nhds_unique hconv (by simp_rw [hx]; exact tendsto_const_nhds)
  by_contra hno
  push Not at hno
  have h0 : ∫⁻ t in Set.Icc (l : ℝ) (l + 1), O.indicator 1 (momentCurve d t) = 0 := by
    rw [setLIntegral_congr_fun measurableSet_Icc (g := fun _ => 0) fun t ht =>
      Set.indicator_of_notMem (hno t ht) _]
    simp
  rw [h0] at hval
  exact ENNReal.inv_ne_zero.mpr (by simp) hval.symm

/-- **The lower bound of Avis and Ramos for measures** (Theorem 3.1 of arXiv:1502.02975): if any
`m` absolutely continuous probability measures on `ℝ^d` have a common equipartition by `k`
hyperplanes, then `(2^k − 1) m ≤ k d`. -/
theorem avis_ramos_measure {m k d : ℕ} (h : EquipartPropK m k d) : (2 ^ k - 1) * m ≤ k * d := by
  obtain ⟨x, hx⟩ := exists_mem_orthant_of_equipartPropK h
  refine le_of_forall_mem_orthant (fun i h0 => ?_) hx
  simpa [h0] using (x i).2

/-- The lower bound of Avis and Ramos for two hyperplanes: `EquipartProp m d → 3 m ≤ 2 d`. -/
theorem three_mul_le_of_equipartProp {m d : ℕ} (h : EquipartProp m d) : 3 * m ≤ 2 * d :=
  avis_ramos_measure (equipartPropK_two_of_equipartProp h)

end TopComb.MassPartition

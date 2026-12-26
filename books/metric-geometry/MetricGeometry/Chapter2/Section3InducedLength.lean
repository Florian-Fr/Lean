module

public import TopComb.LengthStructures.Overview
import TauCeti.Topology.EMetricSpace.BoundedVariation

/-!
# Chapter 2, Section 3: length structures induced by metrics

D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, Section 2.3, pp. 33–38.

The length `L_d(γ)` of a curve in a metric space is `eVariationOn γ (Icc a b)`. The length structure
induced by the metric is `TopComb.LengthStructures.ofMetric X`, and the intrinsic metric induced by
the metric is `TauCeti.intrinsicEDist`; the space with this metric is `(ofMetric X).Space`.
Distances may be infinite.
-/

@[expose] public section

open Set Filter MeasureTheory TauCeti TopComb.LengthStructures
open scoped Topology ENNReal

namespace MetricGeometry

section Length

variable {X : Type*} [PseudoEMetricSpace X] {γ : ℝ → X} {a b c : ℝ}

/-- **Definition 2.3.1** (p. 34): the length of `γ` on `[a, b]` is the supremum of the sums
`∑ d(γ(y i), γ(y (i + 1)))` over all partitions `a = y 0 ≤ y 1 ≤ ⋯ ≤ y n = b`. -/
theorem definition_2_3_1 : eVariationOn γ (Icc a b) =
    ⨆ (n : ℕ) (y : ℕ → ℝ) (_ : y 0 = a ∧ y n = b ∧ ∀ i < n, y i ≤ y (i + 1)),
      ∑ i ∈ Finset.range n, edist (γ (y i)) (γ (y (i + 1))) := by
  rw [eVariationOn_Icc_eq_iSup_partition]
  refine iSup_congr fun n => iSup_congr fun y => iSup_congr_Prop ?_ fun _ => rfl
  exact ⟨fun h => ⟨h.zero, h.last, h.le_succ⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩

/-- **Definition 2.3.1** (p. 34), the length structure induced by the metric: all continuous paths
are admissible, and the length is the length of the curve. -/
theorem definition_2_3_1_lengthStructure :
    ((ofMetric X).Adm γ a b ↔ a ≤ b ∧ ContinuousOn γ (Icc a b)) ∧
      (ofMetric X).len γ a b = eVariationOn γ (Icc a b) :=
  ⟨ofMetric_adm_iff, ofMetric_len γ a b⟩

/-- **Exercise 2.3.2** (p. 34): the sums along partitions of `[a, b]` converge to the length of the
path `γ` if the maximal distance of neighbouring points of the partition tends to `0`. -/
theorem exercise_2_3_2 (hγ : ContinuousOn γ (Icc a b)) {r : ℝ≥0∞}
    (hr : r < eVariationOn γ (Icc a b)) : ∃ δ > 0, ∀ (n : ℕ) (y : ℕ → ℝ),
      (y 0 = a ∧ y n = b ∧ ∀ i < n, y i ≤ y (i + 1)) → (∀ i < n, y (i + 1) - y i < δ) →
        r < ∑ i ∈ Finset.range n, edist (γ (y i)) (γ (y (i + 1))) ∧
          ∑ i ∈ Finset.range n, edist (γ (y i)) (γ (y (i + 1))) ≤ eVariationOn γ (Icc a b) := by
  obtain ⟨δ, hδ, h⟩ := exists_mesh_lt_sum hγ hr
  exact ⟨δ, hδ, fun n y hy hmesh => ⟨h n y ⟨hy.1, hy.2.1, hy.2.2⟩ hmesh,
    partitionSum_le ⟨hy.1, hy.2.1, hy.2.2⟩⟩⟩

/-- **Exercise 2.3.3** (p. 34): the length of a differentiable map `γ` from `[a, b]` to a
finite-dimensional normed space is the integral of `|γ'(t)|`, as an integral with values in
`[0, ∞]`. -/
theorem exercise_2_3_3 {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {γ : ℝ → V} (hγ : DifferentiableOn ℝ γ (Icc a b)) :
    eVariationOn γ (Icc a b) = ∫⁻ t in Icc a b, ‖derivWithin γ (Icc a b) t‖ₑ :=
  eVariationOn_eq_lintegral_of_differentiableOn hγ

/-- **Proposition 2.3.4** (i) (p. 35), the generalized triangle inequality: the length of a curve is
at least the distance of its ends. -/
theorem proposition_2_3_4_i (hab : a ≤ b) : edist (γ a) (γ b) ≤ eVariationOn γ (Icc a b) :=
  eVariationOn.edist_le γ (left_mem_Icc.2 hab) (right_mem_Icc.2 hab)

/-- **Proposition 2.3.4** (ii) (p. 35), additivity: `L(γ, a, c) + L(γ, c, b) = L(γ, a, b)` for
`a ≤ c ≤ b`, and `L(γ, a, c)` is a nondecreasing function of `c`. -/
theorem proposition_2_3_4_ii :
    (∀ c, a ≤ c → c ≤ b →
      eVariationOn γ (Icc a c) + eVariationOn γ (Icc c b) = eVariationOn γ (Icc a b)) ∧
        Monotone fun c => eVariationOn γ (Icc a c) := by
  refine ⟨fun c hac hcb => ?_, fun c d hcd => eVariationOn.mono γ (Icc_subset_Icc_right hcd)⟩
  have h := eVariationOn.Icc_add_Icc γ hac hcb (mem_univ c)
  simpa only [univ_inter] using h

/-- **Proposition 2.3.4** (iii) (p. 35): for a rectifiable curve `γ` the length `L(γ, c, d)` of the
restriction to `[c, d]` is a continuous function of `c` and `d`. -/
theorem proposition_2_3_4_iii (hγ : ContinuousOn γ (Icc a b))
    (hfin : eVariationOn γ (Icc a b) ≠ ∞) :
    ContinuousOn (fun p : ℝ × ℝ => eVariationOn γ (Icc p.1 p.2))
      {p | a ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ b} := by
  rcases lt_or_ge b a with hba | hab
  · have h : {p : ℝ × ℝ | a ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ b} = ∅ :=
      eq_empty_of_forall_notMem fun p hp => absurd (hp.1.trans (hp.2.1.trans hp.2.2)) hba.not_ge
    rw [h]
    exact continuousOn_empty _
  have h1 := (ofMetric X).continuousOn_len ⟨hab, hγ⟩ hfin
  have hne (t : ℝ) (ht : t ≤ b) : eVariationOn γ (Icc a t) ≠ ∞ :=
    ne_top_of_le_ne_top hfin (eVariationOn.mono γ (Icc_subset_Icc_right ht))
  have h2 : ContinuousOn (fun p : ℝ × ℝ => eVariationOn γ (Icc a p.2) - eVariationOn γ (Icc a p.1))
      {p | a ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ b} := by
    have h3 : MapsTo Prod.snd {p : ℝ × ℝ | a ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ b} (Icc a b) :=
      fun p hp => ⟨hp.1.trans hp.2.1, hp.2.2⟩
    have h4 : MapsTo Prod.fst {p : ℝ × ℝ | a ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ b} (Icc a b) :=
      fun p hp => ⟨hp.1, hp.2.1.trans hp.2.2⟩
    exact fun p hp => ENNReal.Tendsto.sub (h1.comp continuous_snd.continuousOn h3 p hp)
      (h1.comp continuous_fst.continuousOn h4 p hp) (.inl (hne _ hp.2.2))
  refine h2.congr fun p hp => ?_
  beta_reduce
  rw [← (proposition_2_3_4_ii (γ := γ) (a := a) (b := p.2)).1 p.1 hp.1 hp.2.1,
    ENNReal.add_sub_cancel_left (hne _ (hp.2.1.trans hp.2.2))]

/-- **Proposition 2.3.4** (iv) (p. 35), lower semi-continuity: if the paths `σ n` converge to `γ` at
each point of `[a, b]`, then `L(γ) ≤ lim inf L(σ n)`. The paths need not be rectifiable or
continuous. -/
theorem proposition_2_3_4_iv {σ : ℕ → ℝ → X}
    (h : ∀ t ∈ Icc a b, Tendsto (fun n => σ n t) atTop (𝓝 (γ t))) :
    eVariationOn γ (Icc a b) ≤ liminf (fun n => eVariationOn (σ n) (Icc a b)) atTop :=
  eVariationOn_le_liminf_of_eventually_le (.of_forall fun _ => le_rfl) h

/-- **Proposition 2.3.12** (1) (p. 37): a curve in `X` has the same length for the metric `d` and
for the intrinsic metric induced by `d`. This holds for all continuous curves, rectifiable or not.
-/
theorem proposition_2_3_12_1 (hab : a ≤ b) (hγ : ContinuousOn γ (Icc a b)) :
    eVariationOn ((ofMetric X).toSpace ∘ γ) (Icc a b) = eVariationOn γ (Icc a b) :=
  eVariationOn_comp_of_edist_eq_intrinsicEDist (fun x y => pathEDist_ofMetric x y) hab hγ

/-- **Proposition 2.3.12** (2) (p. 37): the intrinsic metric induced by the intrinsic metric that
`d` induces is the intrinsic metric induced by `d`. -/
theorem proposition_2_3_12_2 (x y : X) :
    intrinsicEDist ((ofMetric X).toSpace x) ((ofMetric X).toSpace y) = intrinsicEDist x y := by
  rw [← isLengthSpace_iff_edist_eq_intrinsicEDist.1 inferInstance]
  exact pathEDist_ofMetric x y

/-- **Remark 2.3.13** (p. 38): a curve that is continuous for the intrinsic metric induced by `d` is
continuous for `d`, and a curve that is continuous and rectifiable for `d` is continuous for the
intrinsic metric. -/
theorem remark_2_3_13 :
    (ContinuousOn ((ofMetric X).toSpace ∘ γ) (Icc a b) → ContinuousOn γ (Icc a b)) ∧
      (a ≤ b → ContinuousOn γ (Icc a b) → eVariationOn γ (Icc a b) ≠ ∞ →
        ContinuousOn ((ofMetric X).toSpace ∘ γ) (Icc a b)) :=
  ⟨fun h => isCompatible_ofMetric.continuous.comp_continuousOn h,
    fun hab hγ hfin => LengthStructure.continuousOn_toSpace (L := ofMetric X) ⟨hab, hγ⟩ hfin⟩

end Length

end MetricGeometry

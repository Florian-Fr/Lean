module

public import TopComb.MetricGluing.Overview

/-!
# Chapter 3, Section 1: locality of intrinsic metrics

D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, Section 3.1.1, pp. 59–60.

A length structure on `X` is `TopComb.LengthStructures.LengthStructure X`; its relation to the
topology is the separate condition `IsCompatible`. Two length structures agree
(`TopComb.MetricGluing.Agree`) if they have the same admissible paths with the same lengths.
Metrics may have the value `∞`.
-/

@[expose] public section

open Set Filter TauCeti TopComb.LengthStructures TopComb.MetricGluing
open scoped Topology ENNReal

namespace MetricGeometry

/-- **Lemma 3.1.1** (p. 59): let the space `X` be covered by open sets `U i` with length structures
`L i` that agree on the paths in the intersections. Then there is a length structure `L₀` on `X`
that restricts to all `L i`, and each other one with this property agrees with `L₀`. If `X` is
connected and the distances of all `L i` are finite, then so is the distance of `L₀`. If `X` is
regular and all `L i` are compatible with the topology, then so is `L₀`. -/
theorem lemma_3_1_1 {X ι : Type*} [TopologicalSpace X] {U : ι → Set X}
    (hU : ∀ i, IsOpen (U i)) (hcover : ⋃ i, U i = univ) (L : ∀ i, LengthStructure (U i))
    (hL : ∀ i j (δ : ℝ → U i) (δ' : ℝ → U j) (a b : ℝ),
      EqOn (fun t => (δ t : X)) (fun t => δ' t) (Icc a b) → (L i).Adm δ a b →
        (L j).Adm δ' a b ∧ (L i).len δ a b = (L j).len δ' a b) :
    ∃ L₀ : LengthStructure X, RestrictsTo L₀ L ∧ (∀ L₁, RestrictsTo L₁ L → Agree L₁ L₀) ∧
      (ConnectedSpace X → (∀ i (x y : U i), (L i).pathEDist x y ≠ ∞) →
        ∀ x y, L₀.pathEDist x y ≠ ∞) ∧
      (RegularSpace X → (∀ i, (L i).IsCompatible) → L₀.IsCompatible) :=
  ⟨glue hL hcover, restrictsTo_glue hL hcover, fun _ h => h.agree_glue hU,
    fun _ hfin => pathEDist_glue_ne_top hU hfin, fun _ => isCompatible_glue hU⟩

/-- **Corollary 3.1.2** (p. 60): two intrinsic metrics on a set that induce the same topology and
coincide on a neighbourhood of each point are equal. -/
theorem corollary_3_1_2 {X : Type*} (d₁ d₂ : EMetricSpace X)
    (h₁ : @IsLengthSpace X d₁.toPseudoEMetricSpace) (h₂ : @IsLengthSpace X d₂.toPseudoEMetricSpace)
    (htop : d₁.toUniformSpace.toTopologicalSpace = d₂.toUniformSpace.toTopologicalSpace)
    (h : ∀ x, ∃ U ∈ @nhds X d₁.toUniformSpace.toTopologicalSpace x, ∀ p ∈ U, ∀ q ∈ U,
      d₁.edist p q = d₂.edist p q) : d₁ = d₂ := by
  let f : @Homeomorph X X d₁.toUniformSpace.toTopologicalSpace
      d₂.toUniformSpace.toTopologicalSpace :=
    @Homeomorph.mk X X d₁.toUniformSpace.toTopologicalSpace d₂.toUniformSpace.toTopologicalSpace
      (Equiv.refl X) (continuous_iff_le_induced.2 (by rw [htop]; exact induced_id.ge))
      (continuous_iff_le_induced.2 (by rw [htop]; exact induced_id.ge))
  have key := @isometry_of_eventually_edist_eq X X d₁.toPseudoEMetricSpace
    d₂.toPseudoEMetricSpace h₁ h₂ f fun x => by
      obtain ⟨U, hU, h⟩ := h x
      have hx := @mem_of_mem_nhds X d₁.toUniformSpace.toTopologicalSpace _ _ hU
      exact mem_of_superset hU fun y hy => (h x hx y hy).symm
  exact EMetricSpace.ext (EDist.ext (funext fun x => funext fun y => (key x y).symm))

/-- **Exercise 3.1.3** (p. 60), in the form for two spaces: a homeomorphism of length spaces that
preserves the distances from each point to the points near it is an isometry. -/
theorem exercise_3_1_3 {X Y : Type*} [EMetricSpace X] [EMetricSpace Y] [IsLengthSpace X]
    [IsLengthSpace Y] (f : X ≃ₜ Y) (hf : ∀ x, ∀ᶠ y in 𝓝 x, edist (f x) (f y) = edist x y) :
    Isometry f :=
  isometry_of_eventually_edist_eq f hf

/-- The metric `min (|x - y|, 1)` on the real line. -/
@[instance_reducible]
private noncomputable def truncatedMetric : MetricSpace ℝ where
  dist x y := min |x - y| 1
  dist_self x := by simp
  dist_comm x y := by rw [abs_sub_comm]
  dist_triangle x y z := by
    have h := abs_sub_le x y z
    rcases le_total |x - y| 1 with h1 | h1 <;> rcases le_total |y - z| 1 with h2 | h2 <;>
      simp only [min_eq_left, min_eq_right, h1, h2]
    · exact (min_le_left _ _).trans h
    · exact (min_le_right _ _).trans (by linarith [abs_nonneg (x - y)])
    · exact (min_le_right _ _).trans (by linarith [abs_nonneg (y - z)])
    · exact (min_le_right _ _).trans (by norm_num)
  eq_of_dist_eq_zero {x y} h := by
    rcases min_choice |x - y| 1 with h1 | h1
    · exact sub_eq_zero.1 (abs_eq_zero.1 (h1.symm.trans h))
    · exact absurd (h1.symm.trans h) one_ne_zero

/-- **Exercise 3.1.4** (p. 60): Corollary 3.1.2 fails for metrics that are not intrinsic. There are
two different metrics on the real line that induce the same topology and coincide on a neighbourhood
of each point. -/
theorem exercise_3_1_4 : ∃ d₁ d₂ : MetricSpace ℝ,
    d₁.toUniformSpace.toTopologicalSpace = d₂.toUniformSpace.toTopologicalSpace ∧
    (∀ x, ∃ U ∈ @nhds ℝ d₁.toUniformSpace.toTopologicalSpace x, ∀ p ∈ U, ∀ q ∈ U,
      d₁.dist p q = d₂.dist p q) ∧ d₁ ≠ d₂ := by
  refine ⟨inferInstance, truncatedMetric, ?_, fun x => ?_, fun h => ?_⟩
  · refine TopologicalSpace.ext_nhds fun x => ?_
    refine (@Metric.nhds_basis_ball ℝ _ x).ext
      (@Metric.nhds_basis_ball ℝ truncatedMetric.toPseudoMetricSpace x) (fun ε hε => ?_)
      fun ε hε => ⟨ε, hε, fun y hy => ?_⟩
    · refine ⟨min ε 1, lt_min hε one_pos, fun y hy => ?_⟩
      have h1 : min |y - x| 1 < min ε 1 := hy
      rw [Metric.mem_ball, Real.dist_eq]
      rcases min_lt_iff.1 (h1.trans_le (min_le_right _ _)) with h2 | h2
      · exact (min_eq_left h2.le).symm.trans_lt (h1.trans_le (min_le_left _ _))
      · exact absurd h2 (lt_irrefl _)
    · exact (min_le_left |y - x| 1).trans_lt hy
  · refine ⟨Metric.ball x (1 / 2), Metric.ball_mem_nhds x (by norm_num), fun p hp q hq => ?_⟩
    change |p - q| = min |p - q| 1
    refine (min_eq_left ?_).symm
    have h1 := dist_triangle_right p q x
    rw [Metric.mem_ball] at hp hq
    rw [← Real.dist_eq]
    linarith
  · have h1 : |(0 : ℝ) - 2| = min |(0 : ℝ) - 2| 1 := congrArg (fun d => d.dist 0 2) h
    norm_num at h1

/-- **Proposition 3.1.5** (p. 60): if a complete metric `d` is not intrinsic, then there is another
metric that coincides with `d` on a neighbourhood of each point. Distances that are finite for `d`
are finite for the new metric as well. -/
theorem proposition_3_1_5 {X : Type*} (d : EMetricSpace X) (hc : @CompleteSpace X d.toUniformSpace)
    (hX : ¬@IsLengthSpace X d.toPseudoEMetricSpace) : ∃ d₁ : EMetricSpace X, d ≠ d₁ ∧
      (∀ x, ∃ U ∈ @nhds X d.toUniformSpace.toTopologicalSpace x, ∀ p ∈ U, ∀ q ∈ U,
        d₁.edist p q = d.edist p q) ∧ ∀ x y, d.edist x y ≠ ∞ → d₁.edist x y ≠ ∞ := by
  obtain ⟨Y, hY, f, ⟨ε, hε, h⟩, hfin, x, y, hxy⟩ :=
    exists_locally_edist_eq_of_not_isLengthSpace hX
  refine ⟨EMetricSpace.induced f f.injective hY, fun hd => hxy ?_, fun x => ?_, hfin⟩
  · exact (congrArg (fun d : EMetricSpace X => d.edist x y) hd).symm
  · refine ⟨Metric.eball x (ε / 2), Metric.eball_mem_nhds x (ENNReal.half_pos hε.ne'),
      fun p hp q hq => h p q ?_⟩
    refine (edist_triangle_right p q x).trans ?_
    exact (add_le_add (le_of_lt hp) (le_of_lt hq)).trans_eq (ENNReal.add_halves ε)

end MetricGeometry

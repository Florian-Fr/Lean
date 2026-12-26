module

public import TopComb.LengthStructures.Overview

/-!
# Chapter 2, Section 4: characterization of intrinsic metrics

D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, Section 2.4, pp. 38–43.

A length space is `TauCeti.IsLengthSpace X`, and a space with a strictly intrinsic metric is
`TopComb.LengthStructures.IsStrictlyIntrinsic X`: points at finite distance are joined by a curve
whose length is their distance. Distances may be infinite; where a statement needs a finite
distance, this is a hypothesis for the two points. The open and closed balls are `Metric.eball x r`
and `Metric.closedEBall x r`.
-/

@[expose] public section

open Set Filter TauCeti TopComb.LengthStructures
open scoped Topology ENNReal NNReal

namespace MetricGeometry

/-! ### Recovering a length structure -/

/-- **Proposition 2.4.1** (p. 38): the intrinsic metric induced by the metric `d` of a length space
is `d`. -/
theorem proposition_2_4_1 {X : Type*} [EMetricSpace X] [IsLengthSpace X] (x y : X) :
    intrinsicEDist x y = edist x y :=
  (isLengthSpace_iff_edist_eq_intrinsicEDist.1 inferInstance x y).symm

/-- **Proposition 2.4.1** (p. 38), the reformulation after the proof: a metric space is a length
space if and only if for all points `x`, `y` at finite distance and every `ε > 0` there is a curve
from `x` to `y` of length less than `d(x, y) + ε`. -/
theorem proposition_2_4_1_iff {X : Type*} [EMetricSpace X] : IsLengthSpace X ↔
    ∀ x y : X, edist x y ≠ ∞ → ∀ ε : ℝ≥0∞, 0 < ε → ∃ (γ : ℝ → X) (a b : ℝ), a ≤ b ∧
      ContinuousOn γ (Icc a b) ∧ γ a = x ∧ γ b = y ∧ eVariationOn γ (Icc a b) < edist x y + ε := by
  constructor
  · intro _ x y h ε hε
    obtain ⟨γ, hγ, hlen⟩ := IsLengthSpace.exists_eVariationOn_lt (ENNReal.lt_add_right h hε.ne')
    exact ⟨γ, 0, 1, zero_le_one, hγ.continuousOn, hγ.source, hγ.target, hlen⟩
  · refine fun h => IsLengthSpace.of_exists_eVariationOn_lt fun x y c hc => ?_
    obtain ⟨γ, a, b, hab, hγ, hx, hy, hlen⟩ :=
      h x y (hc.trans_le le_top).ne (c - edist x y) (tsub_pos_of_lt hc)
    obtain ⟨δ, hδ, hδl⟩ := exists_isCurveJoining_of_continuousOn hab hγ hx hy
    refine ⟨δ, hδ, hδl.trans_lt (hlen.trans_eq ?_)⟩
    rw [add_tsub_cancel_of_le hc.le]

/-- **Exercise 2.4.2** (p. 39): there is a length structure on the plane for which all continuous
curves are admissible and whose distance is the Euclidean distance, but for which the length of some
curve is not its Euclidean length. -/
theorem exercise_2_4_2 : ∃ L : LengthStructure (EuclideanSpace ℝ (Fin 2)), L.IsCompatible ∧
    (∀ γ a b, L.Adm γ a b ↔ a ≤ b ∧ ContinuousOn γ (Icc a b)) ∧
    (∀ x y, L.pathEDist x y = edist x y) ∧
      ∃ γ a b, L.Adm γ a b ∧ L.len γ a b ≠ eVariationOn γ (Icc a b) := by
  have h := brokenLine_len_parabola zero_lt_one
  refine ⟨brokenLine _, isCompatible_brokenLine, fun _ _ _ => brokenLine_adm_iff,
    pathEDist_brokenLine, parabola, 0, 1, brokenLine_adm_iff.2 ⟨zero_le_one, ?_⟩, ?_⟩
  · refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 fun i => ?_)
    fin_cases i <;> simp <;> fun_prop
  · rw [h.1]
    exact h.2.symm

/-- **Theorem 2.4.3** (p. 39): if the length of the length structure `L` is lower semi-continuous
for pointwise convergence of admissible paths, then the length `L(γ)` of every admissible path `γ`
is its length for the distance `d_L`. The path may have infinite length. -/
theorem theorem_2_4_3 {X : Type*} [TopologicalSpace X] {L : LengthStructure X}
    (hL : L.IsCompatible)
    (hs : ∀ (a b : ℝ) (γ : ℝ → X) (σ : ℕ → ℝ → X), L.Adm γ a b → (∀ n, L.Adm (σ n) a b) →
      (∀ t ∈ Icc a b, Tendsto (fun n => σ n t) atTop (𝓝 (γ t))) →
        L.len γ a b ≤ liminf (fun n => L.len (σ n) a b) atTop)
    {γ : ℝ → X} {a b : ℝ} (hγ : L.Adm γ a b) :
    L.len γ a b = eVariationOn (L.toSpace ∘ γ) (Icc a b) :=
  LengthStructure.len_eq_eVariationOn_toSpace hL hs hγ

/-! ### Midpoints -/

section Midpoints

variable {X : Type*} [EMetricSpace X] {x y : X}

/-- **Definition 2.4.7** (p. 41): the point `z` is a midpoint between `x` and `y`. -/
def IsMidpoint (x y z : X) : Prop := edist x z = edist x y / 2 ∧ edist z y = edist x y / 2

/-- **Definition 2.4.7** (p. 41): `z` is a midpoint between `x` and `y` if
`d(x, z) = d(z, y) = d(x, y) / 2`. -/
theorem definition_2_4_7 {z : X} :
    IsMidpoint x y z ↔ edist x z = edist z y ∧ edist z y = edist x y / 2 :=
  ⟨fun h => ⟨h.1.trans h.2.symm, h.2⟩, fun h => ⟨h.1.trans h.2, h.2⟩⟩

/-- An `ε`-midpoint `z` between `x` and `y` (Lemma 2.4.10, p. 41): the numbers `2 d(x, z)` and
`2 d(z, y)` differ from `d(x, y)` by at most `ε`. -/
def IsApproxMidpoint (ε : ℝ≥0∞) (x y z : X) : Prop :=
  (2 * edist x z ≤ edist x y + ε ∧ edist x y ≤ 2 * edist x z + ε) ∧
    2 * edist z y ≤ edist x y + ε ∧ edist x y ≤ 2 * edist z y + ε

/-- **Lemma 2.4.8** (p. 41): if the metric is strictly intrinsic, then two points at finite distance
have a midpoint. -/
theorem lemma_2_4_8 [IsStrictlyIntrinsic X] (h : edist x y ≠ ∞) : ∃ z, IsMidpoint x y z :=
  exists_edist_eq_half h

/-- **Exercise 2.4.9** (p. 41): if the metric is strictly intrinsic and `r₁ + r₂ = d(x, y)`, then
the closed balls of radius `r₁` about `x` and of radius `r₂` about `y` meet. -/
theorem exercise_2_4_9 [IsStrictlyIntrinsic X] (hfin : edist x y ≠ ∞) {r₁ r₂ : ℝ≥0∞}
    (h : r₁ + r₂ = edist x y) : (Metric.closedEBall x r₁ ∩ Metric.closedEBall y r₂).Nonempty := by
  obtain ⟨z, h1, h2⟩ := exists_edist_eq_and_edist_eq h.symm hfin
  exact ⟨z, by rw [Metric.mem_closedEBall, edist_comm]; exact h1.le, h2.le⟩

/-- **Lemma 2.4.10** (p. 41): if the metric is intrinsic, then two points at finite distance have an
`ε`-midpoint for every `ε > 0`. -/
theorem lemma_2_4_10 [IsLengthSpace X] (h : edist x y ≠ ∞) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ z, IsApproxMidpoint ε x y z :=
  exists_edist_approx_half h hε

/-- **Exercise 2.4.11** (p. 41): if the metric is intrinsic and `r₁ + r₂ > d(x, y)` for positive
`r₁` and `r₂`, then the open balls of radius `r₁` about `x` and of radius `r₂` about `y` meet. -/
theorem exercise_2_4_11 [IsLengthSpace X] {r₁ r₂ : ℝ≥0∞} (h₁ : 0 < r₁) (h₂ : 0 < r₂)
    (h : edist x y < r₁ + r₂) : (Metric.eball x r₁ ∩ Metric.eball y r₂).Nonempty := by
  obtain ⟨z, h1, h2⟩ := exists_edist_lt_and_edist_lt h₁ h₂ h
  exact ⟨z, by rw [Metric.mem_eball, edist_comm]; exact h1, h2⟩

/-- **Corollary 2.4.12** (p. 42), strictly intrinsic metrics: for `ε > 0` two points at finite
distance are joined by a finite sequence of points with distances at most `ε` between neighbours,
whose sum is `d(x, y)`. -/
theorem corollary_2_4_12 [IsStrictlyIntrinsic X] (h : edist x y ≠ ∞) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ (n : ℕ) (z : ℕ → X), z 0 = x ∧ z n = y ∧ (∀ i < n, edist (z i) (z (i + 1)) ≤ ε) ∧
      ∑ i ∈ Finset.range n, edist (z i) (z (i + 1)) = edist x y :=
  exists_chain_sum_eq h hε

/-- **Corollary 2.4.12** (p. 42), intrinsic metrics: the same as `corollary_2_4_12`, where the sum
of the distances is at most `d(x, y) + ε`. -/
theorem corollary_2_4_12_isLengthSpace [IsLengthSpace X] (h : edist x y ≠ ∞) {ε : ℝ≥0∞}
    (hε : 0 < ε) :
    ∃ (n : ℕ) (z : ℕ → X), z 0 = x ∧ z n = y ∧ (∀ i < n, edist (z i) (z (i + 1)) ≤ ε) ∧
      ∑ i ∈ Finset.range n, edist (z i) (z (i + 1)) ≤ edist x y + ε := by
  obtain ⟨n, z, h0, h1, h2, h3⟩ := exists_chain_sum_lt h hε
  exact ⟨n, z, h0, h1, h2, h3.le⟩

/-- **Exercise 2.4.13** (p. 42): in a length space the distance of `y` from the open ball of radius
`r` about `x` is `d(x, y) - r`, for `0 < r < d(x, y)`. -/
theorem exercise_2_4_13 [IsLengthSpace X] {r : ℝ≥0∞} (hr : 0 < r) (h : r < edist x y) :
    Metric.infEDist y (Metric.eball x r) = edist x y - r :=
  infEDist_eball hr h

end Midpoints

/-- **Exercise 2.4.14** (p. 42): a map from a length space to a metric space that is Lipschitz with
the constant `C > 0` in a neighbourhood of each point is Lipschitz with the constant `C`. -/
theorem exercise_2_4_14 {X Y : Type*} [EMetricSpace X] [IsLengthSpace X] [EMetricSpace Y]
    {f : X → Y} {C : ℝ≥0} (hC : C ≠ 0) (hf : ∀ x, ∃ U ∈ 𝓝 x, LipschitzOnWith C f U) :
    LipschitzWith C f :=
  lipschitzWith_of_locally hC hf

/-- **Exercise 2.4.14** (p. 42) for length spaces with finite distances, where `C = 0` is allowed.
-/
theorem exercise_2_4_14_metricSpace {X Y : Type*} [MetricSpace X] [IsLengthSpace X] [EMetricSpace Y]
    {f : X → Y} {C : ℝ≥0} (hf : ∀ x, ∃ U ∈ 𝓝 x, LipschitzOnWith C f U) : LipschitzWith C f :=
  lipschitzWith_of_locally' hf

/-- **Exercise 2.4.15** (p. 42): let `A` be a connected open subset of a length space. The intrinsic
metric `d_A` that the metric induces on `A` is finite, and each point of `A` has a neighbourhood in
`A` on which `d_A` is the metric of the space. -/
theorem exercise_2_4_15 {X : Type*} [EMetricSpace X] [IsLengthSpace X] {A : Set X} (hA : IsOpen A)
    (hc : IsConnected A) : (∀ p q : A, intrinsicEDist p q ≠ ∞) ∧
      ∀ p : A, ∃ U ∈ 𝓝 p, ∀ x ∈ U, ∀ y ∈ U, intrinsicEDist x y = edist x y := by
  refine ⟨intrinsicEDist_ne_top_of_isOpen hA hc.isPreconnected, fun p => ?_⟩
  obtain ⟨r, hr, h⟩ := exists_intrinsicEDist_eq_edist hA p
  refine ⟨Metric.eball p r, Metric.eball_mem_nhds p hr, fun x hx y hy => h x y ?_ ?_⟩
  · rwa [Metric.mem_eball, edist_comm] at hx
  · rwa [Metric.mem_eball, edist_comm] at hy

/-! ### Complete intrinsic metrics -/

section Complete

variable {X : Type*} [EMetricSpace X] [CompleteSpace X]

/-- **Theorem 2.4.16**, 1 (p. 42): a complete metric space in which any two points at finite
distance have a midpoint is strictly intrinsic. -/
theorem theorem_2_4_16_1 (h : ∀ x y : X, edist x y ≠ ∞ → ∃ z, IsMidpoint x y z) :
    IsStrictlyIntrinsic X :=
  isStrictlyIntrinsic_iff_exists_midpoint.2 h

/-- **Theorem 2.4.16**, 2 (p. 42): a complete metric space in which any two points at finite
distance have an `ε`-midpoint for every `ε > 0` is a length space. -/
theorem theorem_2_4_16_2
    (h : ∀ x y : X, edist x y ≠ ∞ → ∀ ε : ℝ≥0∞, 0 < ε → ∃ z, IsApproxMidpoint ε x y z) :
    IsLengthSpace X :=
  isLengthSpace_of_exists_edist_approx_half fun x y hxy ε hε =>
    (h x y hxy ε hε).imp fun _ hz => ⟨hz.1.1, hz.2.1⟩

/-- **Corollary 2.4.17** (p. 42): a complete metric space is a length space if and only if for every
`ε > 0` any two points `x`, `y` at finite distance are joined by a finite sequence of points with
distances at most `ε` between neighbours, whose sum is less than `d(x, y) + ε`. -/
theorem corollary_2_4_17 : IsLengthSpace X ↔ ∀ x y : X, edist x y ≠ ∞ → ∀ ε : ℝ≥0∞, 0 < ε →
    ∃ (n : ℕ) (z : ℕ → X), z 0 = x ∧ z n = y ∧ (∀ i < n, edist (z i) (z (i + 1)) ≤ ε) ∧
      ∑ i ∈ Finset.range n, edist (z i) (z (i + 1)) < edist x y + ε :=
  isLengthSpace_iff_exists_edist_chain

end Complete

/-- **Exercise 2.4.18** (p. 43): the completion of a length space is a length space. A completion of
`X` is a complete metric space `Y` with an isometric embedding of `X` onto a dense subset. -/
theorem exercise_2_4_18 {X Y : Type*} [EMetricSpace X] [IsLengthSpace X] [EMetricSpace Y]
    [CompleteSpace Y] {f : X → Y} (hf : Isometry f) (hd : DenseRange f) : IsLengthSpace Y :=
  isLengthSpace_of_isometry_of_denseRange hf hd

/-- **Exercise 2.4.19** (p. 43): let `d n` be intrinsic metrics on a compact topological space `X`
that induce its topology and converge uniformly to a metric `d`. Then `d` is intrinsic. The metrics
may have infinite values. -/
theorem exercise_2_4_19 {X : Type*} [τ : TopologicalSpace X] [CompactSpace X] (d : EMetricSpace X)
    (d' : ℕ → EMetricSpace X) (hτ : ∀ n, (d' n).toUniformSpace.toTopologicalSpace = τ)
    (hd' : ∀ n, @IsLengthSpace X (d' n).toPseudoEMetricSpace)
    (h : ∀ ε : ℝ≥0∞, 0 < ε → ∀ᶠ n in atTop, ∀ x y,
      (d' n).edist x y ≤ d.edist x y + ε ∧ d.edist x y ≤ (d' n).edist x y + ε) :
    @IsLengthSpace X d.toPseudoEMetricSpace :=
  isLengthSpace_of_compactSpace d fun ε hε =>
    let ⟨n, hn⟩ := (h ε hε).exists
    ⟨d' n, hτ n, hd' n, hn⟩

/-- **Exercise 2.4.19** (p. 43) for finite metrics, with uniform convergence of the metrics as
functions on `X × X`. -/
theorem exercise_2_4_19_metricSpace {X : Type*} [τ : TopologicalSpace X] [CompactSpace X]
    (d : MetricSpace X) (d' : ℕ → MetricSpace X)
    (hτ : ∀ n, (d' n).toUniformSpace.toTopologicalSpace = τ)
    (hd' : ∀ n, @IsLengthSpace X (d' n).toPseudoMetricSpace.toPseudoEMetricSpace)
    (h : TendstoUniformly (fun n (p : X × X) => (d' n).dist p.1 p.2) (fun p => d.dist p.1 p.2)
      atTop) : @IsLengthSpace X d.toPseudoMetricSpace.toPseudoEMetricSpace :=
  exercise_2_4_19 d.toEMetricSpace (fun n => (d' n).toEMetricSpace) hτ hd' fun _ hε =>
    eventually_edist_le_of_tendstoUniformly d d' h hε

end MetricGeometry

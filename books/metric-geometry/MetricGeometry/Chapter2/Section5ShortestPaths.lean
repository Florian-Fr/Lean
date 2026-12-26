module

public import TopComb.MetricCurves.ShortestPaths
public import TopComb.MetricCurves.Geodesics
public import TopComb.LengthSpaces.HopfRinow

/-!
# Chapter 2, Section 5: shortest paths and geodesics

D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, Sections 2.5.2 and 2.5.3,
pp. 48–52.

A path that joins `x` and `y` by a curve of finite length exists if and only if the intrinsic
distance `TauCeti.intrinsicEDist x y` is finite.
-/

@[expose] public section

open Set Filter TauCeti TopComb.MetricCurves TopComb.LengthSpaces
open scoped Topology ENNReal

namespace MetricGeometry

section

variable {X : Type*} [PseudoEMetricSpace X] {γ : ℝ → X} {a b : ℝ}

/-- **Definition 2.5.15** (p. 48): a path on `[a, b]` is a shortest path if no path with the same
end points is shorter. -/
theorem definition_2_5_15 (hab : a ≤ b) (hγ : ContinuousOn γ (Icc a b)) :
    IsShortestPath γ a b ↔ ∀ (δ : ℝ → X) (c d : ℝ), c ≤ d → ContinuousOn δ (Icc c d) →
      δ c = γ a → δ d = γ b → eVariationOn γ (Icc a b) ≤ eVariationOn δ (Icc c d) :=
  ⟨fun h => h.eVariationOn_le, fun h => ⟨hab, hγ, h⟩⟩

/-- **Section 2.5.2** (p. 48): every piece of a shortest path of finite length is a shortest path.
-/
theorem section_2_5_2_piece (h : IsShortestPath γ a b) (hfin : eVariationOn γ (Icc a b) ≠ ∞)
    {c d : ℝ} (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b) : IsShortestPath γ c d :=
  h.mono hfin hac hcd hdb

/-- **Remark 2.5.16** (p. 48): in a length space a path is a shortest path if and only if its length
is the distance of its end points. -/
theorem remark_2_5_16 [IsLengthSpace X] (hab : a ≤ b) (hγ : ContinuousOn γ (Icc a b)) :
    IsShortestPath γ a b ↔ eVariationOn γ (Icc a b) = edist (γ a) (γ b) :=
  isShortestPath_iff_eq_edist hab hγ

/-- **Proposition 2.5.17** (p. 48): in a length space a path that is the limit of shortest paths is
a shortest path. -/
theorem proposition_2_5_17 [IsLengthSpace X] {f : ℕ → ℝ → X} (hab : a ≤ b)
    (hf : ∀ n, IsShortestPath (f n) a b) (hγ : ContinuousOn γ (Icc a b))
    (h : ∀ t ∈ Icc a b, Tendsto (fun n => f n t) atTop (𝓝 (γ t))) : IsShortestPath γ a b :=
  isShortestPath_of_tendsto hab (.of_forall hf) hγ h

end

section Existence

variable {X : Type*} [EMetricSpace X] {x y : X}

/-- Two points are joined by a path of finite length if and only if their intrinsic distance is
finite. -/
theorem intrinsicEDist_ne_top_iff : intrinsicEDist x y ≠ ∞ ↔ ∃ (γ : ℝ → X) (a b : ℝ), a ≤ b ∧
    ContinuousOn γ (Icc a b) ∧ γ a = x ∧ γ b = y ∧ eVariationOn γ (Icc a b) ≠ ∞ := by
  constructor
  · intro h
    rw [← lt_top_iff_ne_top, intrinsicEDist_eq_iInf_isCurveJoining] at h
    simp only [iInf_lt_iff, exists_prop] at h
    obtain ⟨γ, hγ, h⟩ := h
    exact ⟨γ, 0, 1, zero_le_one, hγ.continuousOn, hγ.source, hγ.target, h.ne⟩
  · rintro ⟨γ, a, b, hab, hγ, rfl, rfl, h⟩
    exact ne_top_of_le_ne_top h (intrinsicEDist_le_eVariationOn_Icc hab hγ)

/-- **Exercise 2.5.25** (p. 51): in a complete locally compact metric space two points that are
joined by a path of finite length are joined by a shortest path. -/
theorem exercise_2_5_25 [CompleteSpace X] [LocallyCompactSpace X]
    (h : ∃ (γ : ℝ → X) (a b : ℝ), a ≤ b ∧ ContinuousOn γ (Icc a b) ∧ γ a = x ∧ γ b = y ∧
      eVariationOn γ (Icc a b) ≠ ∞) :
    ∃ γ : ℝ → X, γ 0 = x ∧ γ 1 = y ∧ IsShortestPath γ 0 1 ∧ eVariationOn γ (Icc 0 1) ≠ ∞ := by
  have h' := intrinsicEDist_ne_top_iff.2 h
  obtain ⟨γ, h0, h1, h2, -⟩ := exists_isShortestPath h'
  exact ⟨γ, h0, h1, h2, by rwa [h2.eVariationOn_eq, h0, h1]⟩

/-- **Exercise 2.5.25** (p. 51), the hint: the points that are joined to `x` by a path of length
less than `R` form a set with compact closure. -/
theorem exercise_2_5_25_hint [CompleteSpace X] [LocallyCompactSpace X] (x : X) (R : ℝ) :
    IsCompact (closure {y | ∃ (γ : ℝ → X) (a b : ℝ), a ≤ b ∧ ContinuousOn γ (Icc a b) ∧ γ a = x ∧
      γ b = y ∧ eVariationOn γ (Icc a b) < ENNReal.ofReal R}) := by
  refine (isCompact_closure_setOf_intrinsicEDist_le x R.toNNReal).of_isClosed_subset
    isClosed_closure (closure_mono ?_)
  rintro _ ⟨γ, a, b, hab, hγ, rfl, rfl, h⟩
  exact (intrinsicEDist_le_eVariationOn_Icc hab hγ).trans h.le

/-- **Proposition 2.5.19** (p. 49): in a compact metric space two points that are joined by a path
of finite length are joined by a shortest path. -/
theorem proposition_2_5_19 [CompactSpace X]
    (h : ∃ (γ : ℝ → X) (a b : ℝ), a ≤ b ∧ ContinuousOn γ (Icc a b) ∧ γ a = x ∧ γ b = y ∧
      eVariationOn γ (Icc a b) ≠ ∞) :
    ∃ γ : ℝ → X, γ 0 = x ∧ γ 1 = y ∧ IsShortestPath γ 0 1 ∧ eVariationOn γ (Icc 0 1) ≠ ∞ :=
  exercise_2_5_25 h

/-- **Corollary 2.5.20** (p. 49): the same holds in a metric space whose closed balls are compact.
-/
theorem corollary_2_5_20 {X : Type*} [MetricSpace X] {x y : X}
    (hX : ∀ (x : X) (r : ℝ), IsCompact (Metric.closedBall x r))
    (h : ∃ (γ : ℝ → X) (a b : ℝ), a ≤ b ∧ ContinuousOn γ (Icc a b) ∧ γ a = x ∧ γ b = y ∧
      eVariationOn γ (Icc a b) ≠ ∞) :
    ∃ γ : ℝ → X, γ 0 = x ∧ γ 1 = y ∧ IsShortestPath γ 0 1 ∧ eVariationOn γ (Icc 0 1) ≠ ∞ :=
  have : ProperSpace X := ⟨hX⟩
  exercise_2_5_25 h

end Existence

/-- **Definition 2.5.21** (p. 49): a metric space is locally compact if and only if every point has
a neighbourhood with compact closure. -/
theorem definition_2_5_21 {X : Type*} [PseudoEMetricSpace X] :
    LocallyCompactSpace X ↔ ∀ x : X, ∃ U ∈ 𝓝 x, IsCompact (closure U) := by
  constructor
  · intro _ x
    obtain ⟨K, hK, hx⟩ := exists_compact_mem_nhds x
    exact ⟨K, hx, hK.closure⟩
  · intro h
    have : WeaklyLocallyCompactSpace X := ⟨fun x => by
      obtain ⟨U, hU, hK⟩ := h x
      exact ⟨closure U, hK, mem_of_superset hU subset_closure⟩⟩
    infer_instance

/-- **Definition 2.5.27** (p. 51): a path on the interval `I` is a geodesic if each `t ∈ I` has a
neighbourhood `[c, d]` in `I` on which the path is a shortest path. -/
theorem definition_2_5_27 {X : Type*} [PseudoEMetricSpace X] {γ : ℝ → X} {I : Set ℝ} :
    IsGeodesicOn γ I ↔ ∀ t ∈ I, ∃ c d, t ∈ Icc c d ∧ Icc c d ⊆ I ∧ Icc c d ∈ 𝓝[I] t ∧
      IsShortestPath γ c d := Iff.rfl

/-- **Definition 2.5.27** (p. 51) for natural parametrizations: in a length space a path that is
parametrized by arc length on the interval `I` is a geodesic if and only if every `t ∈ I` has a
neighbourhood in `I` on which `d(γ(u), γ(v)) = |u - v|`. -/
theorem definition_2_5_27_natural {X : Type*} [MetricSpace X] [IsLengthSpace X] {γ : ℝ → X}
    {I : Set ℝ} (hI : I.OrdConnected) (hγ : HasUnitSpeedOn γ I) :
    IsGeodesicOn γ I ↔ ∀ t ∈ I, ∃ ε > 0, ∀ u ∈ I ∩ Metric.ball t ε, ∀ v ∈ I ∩ Metric.ball t ε,
      dist (γ u) (γ v) = |u - v| :=
  isGeodesicOn_iff_isLocalGeodesicOn hI hγ

/-- **Section 2.5.3** (p. 51): in a length space a geodesic that is never locally constant is
`δ ∘ φ` for a geodesic `δ` parametrized by arc length and an increasing change of variable `φ`. -/
theorem section_2_5_3_natural {X : Type*} [MetricSpace X] [IsLengthSpace X] {γ : ℝ → X} {I : Set ℝ}
    (hI : I.OrdConnected) (h : IsGeodesicOn γ I) (hn : NeverLocallyConstantOn γ I) :
    ∃ (φ : ℝ → ℝ) (δ : ℝ → X), ContinuousOn φ I ∧ StrictMonoOn φ I ∧ (∀ t ∈ I, γ t = δ (φ t)) ∧
      HasUnitSpeedOn δ (φ '' I) ∧ IsGeodesicOn δ (φ '' I) := by
  obtain ⟨φ, δ, h1, h2, h3, h4⟩ := h.exists_isLocalGeodesicOn hI hn
  have hJ := (hI.isPreconnected.image φ h1).ordConnected
  have h5 := h4.hasUnitSpeedOn hJ
  exact ⟨φ, δ, h1, h2, h3, h5, (isGeodesicOn_iff_isLocalGeodesicOn hJ h5).2 h4⟩

/-- **Section 2.5.3** (p. 51), the assumption on constant pieces: the path in `ℝ` that goes from
`-1` to `0`, stops for some time and returns to `-1` is a geodesic for Definition 2.5.27, and no
natural parametrization of it is a geodesic. -/
theorem section_2_5_3_stop : IsGeodesicOn stopAndReturn (Icc (-1) 2) ∧
    ∀ (δ : ℝ → ℝ) (J : Set ℝ), IsReparam stopAndReturn (Icc (-1) 2) δ J → HasUnitSpeedOn δ J →
      ¬ IsGeodesicOn δ J := by
  refine ⟨isGeodesicOn_stopAndReturn, fun δ J h hδ hg => ?_⟩
  have hJ : J.OrdConnected := by
    obtain ⟨φ, hφ, -, rfl, -⟩ := h
    exact (ordConnected_Icc.isPreconnected.image φ hφ).ordConnected
  exact not_isLocalGeodesicOn_of_isReparam_stopAndReturn h
    ((isGeodesicOn_iff_isLocalGeodesicOn hJ hδ).1 hg)

/-- **Remark 2.5.29** (p. 52): let `X` be a locally compact length space with one of the properties
of Theorem 2.5.28: (i) `X` is complete, (ii) closed balls are compact, (iii) geodesics on `[0, a)`
have a limit at `a`, (iv) for some point `p` the shortest paths on `[0, a)` that start at `p` have a
limit at `a`. Then every two points are joined by a shortest path. Geodesics and shortest paths in
(iii) and (iv) are parametrized by arc length. -/
theorem remark_2_5_29 {X : Type*} [MetricSpace X] [IsLengthSpace X] [LocallyCompactSpace X]
    (h : CompleteSpace X ∨ (∀ (x : X) (r : ℝ), IsCompact (Metric.closedBall x r)) ∨
      (∀ (a : ℝ) (γ : ℝ → X), 0 < a → IsLocalGeodesicOn γ (Ico 0 a) →
        ∃ y, Tendsto γ (𝓝[<] a) (𝓝 y)) ∨
      ∃ p : X, ∀ (a : ℝ) (γ : ℝ → X), 0 < a → γ 0 = p → IsShortestOn γ (Ico 0 a) →
        ∃ y, Tendsto γ (𝓝[<] a) (𝓝 y)) (x y : X) :
    ∃ γ : ℝ → X, γ 0 = x ∧ γ 1 = y ∧ IsShortestPath γ 0 1 ∧
      eVariationOn γ (Icc 0 1) = edist x y := by
  have : Nonempty X := ⟨x⟩
  have : CompleteSpace X := by
    rcases h with h | h | h | h
    · exact h
    · have : ProperSpace X := ⟨h⟩
      infer_instance
    · exact ((hopfRinow_cohnVossen (X := X)).out 3 1).1 h
    · exact ((hopfRinow_cohnVossen (X := X)).out 4 1).1 h
  have hi := isLengthSpace_iff_edist_eq_intrinsicEDist.1 ‹IsLengthSpace X› x y
  obtain ⟨γ, h0, h1, h2, -⟩ := exists_isShortestPath (x := x) (y := y) (hi ▸ edist_ne_top x y)
  exact ⟨γ, h0, h1, h2, by rw [h2.eVariationOn_eq, h0, h1, hi]⟩

end MetricGeometry

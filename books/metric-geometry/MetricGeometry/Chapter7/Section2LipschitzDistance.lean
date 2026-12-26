module

public import TopComb.MetricConvergence.Overview

/-!
# Chapter 7, Section 2: the Lipschitz distance

D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, Section 7.2, pp. 249–251.

The dilatation of a map is `TopComb.MetricConvergence.dilatation`, the smallest Lipschitz constant,
with values in `[0, ∞]`. The Lipschitz distance `lipschitzEDist X Y` is the infimum of
`log max {1, dil f, dil f⁻¹}` over the homeomorphisms `f : X → Y`. For spaces with more than one
point the maximum of the two dilatations is at least one, and the number `1` can be left out.
-/

@[expose] public section

open Filter Metric Set Topology TopComb.MetricConvergence
open scoped Cardinal ContDiff ENNReal Manifold NNReal

namespace MetricGeometry

private theorem toENNReal_log_max_one (a b : ℝ≥0) :
    (ENNReal.log (max 1 (max (a : ℝ≥0∞) b))).toENNReal =
      ENNReal.ofReal (Real.log (max (a : ℝ≥0∞).toReal (b : ℝ≥0∞).toReal)) := by
  have h1 : max 1 (max (a : ℝ≥0∞) b) = ENNReal.ofReal (max 1 (max (a : ℝ) b)) := by
    rw [show max 1 (max (a : ℝ) b) = ((max 1 (max a b) : ℝ≥0) : ℝ) by push_cast; rfl,
      ENNReal.ofReal_coe_nnreal]
    push_cast
    rfl
  rw [h1, ENNReal.log_ofReal_of_pos (by positivity),
    EReal.toENNReal_of_ne_top (EReal.coe_ne_top _), EReal.toReal_coe, ENNReal.coe_toReal,
    ENNReal.coe_toReal]
  rcases le_total 1 (max (a : ℝ) b) with h | h
  · rw [max_eq_right h]
  · rw [max_eq_left h, Real.log_one, ENNReal.ofReal_zero,
      ENNReal.ofReal_of_nonpos (Real.log_nonpos (by positivity) h)]

section Distance

variable {X Y Z : Type*} [MetricSpace X] [MetricSpace Y] [MetricSpace Z]

/-- **Definition 7.2.1** (p. 250): the Lipschitz distance is the infimum of
`log max {dil f, dil f⁻¹}` over the bi-Lipschitz homeomorphisms `f : X → Y`, and `∞` if there are
none. -/
theorem definition_7_2_1 : lipschitzEDist X Y =
    ⨅ (f : X ≃ₜ Y) (_ : (∃ K, LipschitzWith K f) ∧ ∃ K, LipschitzWith K f.symm),
      ENNReal.ofReal (Real.log (max (dilatation f).toReal (dilatation f.symm).toReal)) := by
  refine iInf_congr fun f ↦ ?_
  by_cases h : (∃ K, LipschitzWith K f) ∧ ∃ K, LipschitzWith K f.symm
  · simp only [h, and_self, iInf_pos]
    have h1 := dilatation_ne_top_iff.2 h.1
    have h2 := dilatation_ne_top_iff.2 h.2
    generalize dilatation f = a at h1 ⊢
    generalize dilatation f.symm = b at h2 ⊢
    lift a to ℝ≥0 using h1
    lift b to ℝ≥0 using h2
    exact toENNReal_log_max_one a b
  · simp only [h, iInf_false]
    rw [← dilatation_ne_top_iff, ← dilatation_ne_top_iff, not_and_or, not_not, not_not] at h
    rcases h with h | h <;> simp [h]

/-- The remark in the proof of **Theorem 7.2.4** (p. 250): for a space with more than one point, one
of the dilatations of a homeomorphism and its inverse is at least one, so that
`log max {dil f, dil f⁻¹}` is nonnegative. -/
theorem theorem_7_2_4_one_le [Nontrivial X] (f : X ≃ₜ Y) :
    1 ≤ max (dilatation f) (dilatation f.symm) := by
  obtain ⟨x, x', hx⟩ := exists_pair_ne X
  by_contra! h
  obtain ⟨h1, h2⟩ := max_lt_iff.1 h
  have h3 : edist (f x) (f x') / edist x x' ≤ dilatation f := le_iSup₂_of_le x x' le_rfl
  have h4 : edist (f.symm (f x)) (f.symm (f x')) / edist (f x) (f x') ≤ dilatation f.symm :=
    le_iSup₂_of_le (f x) (f x') le_rfl
  rw [f.symm_apply_apply, f.symm_apply_apply] at h4
  have hpos : edist x x' ≠ 0 := (edist_pos.2 hx).ne'
  have hpos' : edist (f x) (f x') ≠ 0 := (edist_pos.2 (f.injective.ne hx)).ne'
  have h5 := (ENNReal.div_lt_iff (.inl hpos) (.inl (edist_ne_top _ _))).1 (h3.trans_lt h1)
  have h6 := (ENNReal.div_lt_iff (.inl hpos') (.inl (edist_ne_top _ _))).1 (h4.trans_lt h2)
  rw [one_mul] at h5 h6
  exact lt_asymm h5 h6

/-- **Theorem 7.2.4** (p. 250), first part: the Lipschitz distance is symmetric and satisfies the
triangle inequality. It has values in `[0, ∞]` by definition. -/
theorem theorem_7_2_4 : lipschitzEDist X Y = lipschitzEDist Y X ∧
    lipschitzEDist X Z ≤ lipschitzEDist X Y + lipschitzEDist Y Z :=
  ⟨lipschitzEDist_comm X Y, lipschitzEDist_triangle X Y Z⟩

/-- **Theorem 7.2.4** (p. 250), second part: compact spaces have Lipschitz distance zero if and only
if they are isometric. -/
theorem theorem_7_2_4_compact [CompactSpace X] [CompactSpace Y] :
    lipschitzEDist X Y = 0 ↔ Nonempty (X ≃ᵢ Y) :=
  lipschitzEDist_eq_zero_iff

end Distance

/-- **Example 7.2.2** (p. 250): let `F n` and `F` be Finsler structures on a manifold `M` such that
the quotients `F n (v) / F (v)` converge to one, uniformly for all nonzero tangent vectors `v`. Then
the spaces `(M, d n)` converge to `(M, d)` for the Lipschitz distance, where `d n` and `d` are the
Finsler distances. Of a Finsler structure only the positivity for `v ≠ 0` and the value `0` for
`v = 0` are used. The spaces are given as metric spaces `X n` and `Y` with bijections to `M`. -/
theorem example_7_2_2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {F : ℕ → ∀ x : M, TangentSpace I x → ℝ} {G : ∀ x : M, TangentSpace I x → ℝ}
    (hF0 : ∀ n x, F n x 0 = 0) (hG0 : ∀ x, G x 0 = 0) (hG : ∀ x v, v ≠ 0 → 0 < G x v)
    (h : ∀ ε > 0, ∀ᶠ n in atTop, ∀ x v, v ≠ 0 → |F n x v / G x v - 1| < ε)
    {X : ℕ → Type*} [∀ n, MetricSpace (X n)] {Y : Type*} [MetricSpace Y] (e : ∀ n, X n ≃ M)
    (e' : Y ≃ M) (he : ∀ n x y, edist x y =
      finslerEDist I (fun p v ↦ ENNReal.ofReal (F n p v)) (e n x) (e n y))
    (he' : ∀ x y, edist x y = finslerEDist I (fun p v ↦ ENNReal.ofReal (G p v)) (e' x) (e' y)) :
    Tendsto (fun n ↦ lipschitzEDist (X n) Y) atTop (𝓝 0) :=
  tendsto_lipschitzEDist_of_finsler e e' he he' (eventually_le_mul_of_quotient hF0 hG0 hG h)

/-- **Example 7.2.3** (p. 250): let `f t : U → ℝ³` be a family of maps of an open subset `U` of the
plane that is continuously differentiable in `(t, x)`, and let `Ω` be an open set contained in a
compact subset `K` of `U` such that `f 0` is an immersion at the points of `K`. Then the surfaces
`M t` parametrized by `f t` on `Ω`, with their intrinsic metrics, converge to `M 0` for the
Lipschitz distance. The surface `M t` is given as a metric space with a bijection to `Ω`. The
compact set `K` is an assumption that is added here. -/
theorem example_7_2_3 {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2))}
    {K U : Set (EuclideanSpace ℝ (Fin 2))} (hK : IsCompact K) (hU : IsOpen U)
    (hΩK : (Ω : Set (EuclideanSpace ℝ (Fin 2))) ⊆ K) (hKU : K ⊆ U)
    {f : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    (hf : ContDiffOn ℝ 1 (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ f p.1 p.2) (univ ×ˢ U))
    (hinj : ∀ x ∈ K, Function.Injective (fderiv ℝ (f 0) x)) {M : ℝ → Type*}
    [∀ t, MetricSpace (M t)] (e : ∀ t, M t ≃ Ω)
    (he : ∀ t x y, edist x y = finslerEDist 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (fun (x : Ω) v ↦ ‖mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (fun x : Ω ↦ f t x) x v‖ₑ)
        (e t x) (e t y)) :
    Tendsto (fun t ↦ lipschitzEDist (M t) (M 0)) (𝓝 0) (𝓝 0) :=
  tendsto_lipschitzEDist_of_surfaces hK hU hΩK hKU hf hinj e he

/-- **Remark 7.2.5** (p. 251): a family of compact metric spaces no two of which are isometric has
at most the cardinality of the continuum. -/
theorem remark_7_2_5 {ι : Type*} (X : ι → Type*) [∀ i, MetricSpace (X i)] [∀ i, CompactSpace (X i)]
    (h : ∀ i j, Nonempty (X i ≃ᵢ X j) → i = j) : #ι ≤ 𝔠 :=
  mk_le_continuum_of_pairwise_not_isometric X h

/-- **Remark 7.2.5** (p. 251), the cardinality: the set of isometry classes of nonempty compact
metric spaces has the cardinality of the continuum. -/
theorem remark_7_2_5_card : #GromovHausdorff.GHSpace = 𝔠 :=
  mk_GHSpace

section Convergence

variable {X : ℕ → Type*} [∀ n, MetricSpace (X n)] {Y : Type*} [MetricSpace Y]

/-- **Exercise 7.2.6** (p. 251): Lipschitz convergence of compact metric spaces implies uniform
convergence. -/
theorem exercise_7_2_6 [∀ n, CompactSpace (X n)] [CompactSpace Y]
    (h : Tendsto (fun n ↦ lipschitzEDist (X n) Y) atTop (𝓝 0)) :
    Tendsto (fun n ↦ uniformEDist (X n) Y) atTop (𝓝 0) :=
  tendsto_uniformEDist_of_lipschitzEDist h

/-- **Exercise 7.2.7** (p. 251): for finite metric spaces, Lipschitz convergence and uniform
convergence are equivalent. -/
theorem exercise_7_2_7 [∀ n, Finite (X n)] [Finite Y] :
    Tendsto (fun n ↦ lipschitzEDist (X n) Y) atTop (𝓝 0) ↔
      Tendsto (fun n ↦ uniformEDist (X n) Y) atTop (𝓝 0) :=
  tendsto_lipschitzEDist_iff_uniformEDist

/-- **Remark 7.2.8** (p. 251): there is a sequence of compact metric spaces that converges uniformly
to a compact space and does not converge for the Lipschitz distance. The spaces are `[0, 1]` with
the metrics `|x - y| + √|x - y| / (n + 1)`, and all Lipschitz distances from `[0, 1]` are infinite.
-/
theorem remark_7_2_8 : ∃ (X : ℕ → Type) (_ : ∀ n, MetricSpace (X n)) (Y : Type) (_ : MetricSpace Y),
    (∀ n, CompactSpace (X n)) ∧ CompactSpace Y ∧
      Tendsto (fun n ↦ uniformEDist (X n) Y) atTop (𝓝 0) ∧ ∀ n, lipschitzEDist (X n) Y = ⊤ :=
  ⟨RootInterval, inferInstance, unitInterval, inferInstance,
    fun n ↦ (RootInterval.homeomorph n).compactSpace, inferInstance,
    tendsto_uniformEDist_rootInterval, lipschitzEDist_rootInterval⟩

end Convergence

end MetricGeometry

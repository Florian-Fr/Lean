module

public import TopComb.MetricConvergence.Overview

/-!
# Chapter 7, Section 4: Gromov–Hausdorff convergence

D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, Section 7.4, pp. 260–265.

A sequence `X n` of metric spaces converges to `Y` for the Gromov–Hausdorff distance if
`correspondenceEGHDist (X n) Y` tends to zero. For nonempty compact spaces this is the convergence
in the Gromov–Hausdorff space `GromovHausdorff.GHSpace` of Mathlib. An `ε`-net is a set such that
every point has distance at most `ε` from a point of the set; for finite sets this is the same as
distance at most `ε` from the set.
-/

@[expose] public section

open Bundle Filter Metric Set TopologicalSpace Topology TopComb.MetricConvergence
open scoped ContDiff ENNReal Manifold NNReal

namespace MetricGeometry

variable {X : ℕ → Type*} [∀ n, MetricSpace (X n)] {Y : Type*} [MetricSpace Y]

/-- The convergence of **Section 7.4** (p. 260): for nonempty compact spaces, `d_GH(X n, Y) → 0` if
and only if the classes of `X n` converge to the class of `Y` in the Gromov–Hausdorff space. -/
theorem section_7_4_convergence [∀ n, CompactSpace (X n)] [∀ n, Nonempty (X n)] [CompactSpace Y]
    [Nonempty Y] : Tendsto (fun n ↦ correspondenceEGHDist (X n) Y) atTop (𝓝 0) ↔
      Tendsto (fun n ↦ GromovHausdorff.toGHSpace (X n)) atTop (𝓝 (GromovHausdorff.toGHSpace Y)) :=
  tendsto_toGHSpace_iff.symm

/-- **Example 7.4.1** (p. 260): Hausdorff convergence of subsets of a metric space implies
Gromov–Hausdorff convergence. -/
theorem example_7_4_1 {A : ℕ → Set Y} {B : Set Y}
    (h : Tendsto (fun n ↦ hausdorffEDist (A n) B) atTop (𝓝 0)) :
    Tendsto (fun n ↦ correspondenceEGHDist (A n) B) atTop (𝓝 0) :=
  tendsto_correspondenceEGHDist_of_hausdorffEDist h

/-- **Example 7.4.1** (p. 260), the converse does not hold: the points `{1}` have Gromov–Hausdorff
distance zero from `{0}`, and the Hausdorff distance is one. -/
theorem example_7_4_1_converse : ∃ (A : ℕ → Set ℝ) (B : Set ℝ),
    Tendsto (fun n ↦ correspondenceEGHDist (A n) B) atTop (𝓝 0) ∧
      ¬ Tendsto (fun n ↦ hausdorffEDist (A n) B) atTop (𝓝 0) := by
  refine ⟨fun _ ↦ {1}, {0}, ?_, fun h ↦ ?_⟩
  · have h : correspondenceEGHDist ({1} : Set ℝ) ({0} : Set ℝ) = 0 := by
      rw [correspondenceEGHDist_unique, ediam_subsingleton subsingleton_univ, ENNReal.zero_div]
    simp [h]
  · have h1 := tendsto_nhds_unique h tendsto_const_nhds
    simp at h1

/-- **Example 7.4.2** (p. 260): uniform convergence implies Gromov–Hausdorff convergence. -/
theorem example_7_4_2
    (h : ∃ f : ∀ n, X n ≃ₜ Y, Tendsto (fun n ↦ mapEDistortion (f n)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ correspondenceEGHDist (X n) Y) atTop (𝓝 0) :=
  tendsto_correspondenceEGHDist_of_uniformEDist
    ((tendsto_uniformEDist_atTop_iff fun n ↦ ⟨h.choose n⟩).2 h)

/-- **Example 7.4.3** (p. 260): Lipschitz convergence of compact spaces implies Gromov–Hausdorff
convergence. -/
theorem example_7_4_3 [CompactSpace Y] (h : Tendsto (fun n ↦ lipschitzEDist (X n) Y) atTop (𝓝 0)) :
    Tendsto (fun n ↦ correspondenceEGHDist (X n) Y) atTop (𝓝 0) :=
  tendsto_correspondenceEGHDist_of_uniformEDist (tendsto_uniformEDist_of_lipschitzEDist h)

/-- **Example 7.4.4** (p. 260): if metrics `d n` on a set `S` converge uniformly to a function `d`,
then `d` is a semi-metric and `(S, d n)` converges to the quotient metric space `S / d`. -/
theorem example_7_4_4 {S : Type*} (m : ℕ → MetricSpace S) (d : S → S → ℝ)
    (h : ∀ ε > 0, ∀ᶠ n in atTop, ∀ x y, |(m n).dist x y - d x y| ≤ ε) :
    ∃ p : PseudoMetricSpace S, (∀ x y, p.dist x y = d x y) ∧
      Tendsto (fun n ↦ @correspondenceEGHDist S (SeparationQuotient S) (m n).toPseudoMetricSpace _)
        atTop (𝓝 0) :=
  exists_pseudoMetricSpace_of_tendsto m d h

/-- **Example 7.4.4** (p. 261), finite sets: here pointwise convergence of the metrics implies
uniform convergence. -/
theorem example_7_4_4_finite {S : Type*} [Finite S] (m : ℕ → MetricSpace S) (d : S → S → ℝ)
    (h : ∀ x y, Tendsto (fun n ↦ (m n).dist x y) atTop (𝓝 (d x y))) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ x y, |(m n).dist x y - d x y| ≤ ε :=
  eventually_abs_sub_le_of_finite h

/-- **Exercise 7.4.5** (p. 261), for a subsequence: let the spaces `X n` have `N` points and
converge to `Y`. Then there are a subsequence `X (φ n)` and bijections of a set with `N` points with
the spaces `X (φ n)` such that the transported metrics converge to a semi-metric `d`. The
semi-metric is `d(i, j) = d(q i, q j)` for a surjective map `q` to `Y`, so that `Y` is the quotient
metric space. -/
theorem exercise_7_4_5 {N : ℕ} [∀ n, Finite (X n)] (hX : ∀ n, Nat.card (X n) = N)
    (h : Tendsto (fun n ↦ correspondenceEGHDist (X n) Y) atTop (𝓝 0)) :
    ∃ (φ : ℕ → ℕ) (e : ∀ n, Fin N ≃ X (φ n)) (q : Fin N → Y), StrictMono φ ∧
      Function.Surjective q ∧
        ∀ i j, Tendsto (fun n ↦ dist (e n i) (e n j)) atTop (𝓝 (dist (q i) (q j))) :=
  exists_subseq_tendsto_dist hX h

/-- **Exercise 7.4.5** (p. 261), second part: a limit of spaces with `N` points is a finite space
with at most `N` points. -/
theorem exercise_7_4_5_card {N : ℕ} [∀ n, Finite (X n)] (hX : ∀ n, Nat.card (X n) = N)
    (h : Tendsto (fun n ↦ correspondenceEGHDist (X n) Y) atTop (𝓝 0)) :
    Finite Y ∧ Nat.card Y ≤ N :=
  finite_and_card_le_of_tendsto h
    (Eventually.frequently (.of_forall fun n ↦ ⟨inferInstance, (hX n).le⟩))

/-- **Exercise 7.4.6** (p. 261): nonempty metric spaces converge to a one-point space if and only if
their diameters converge to zero. -/
theorem exercise_7_4_6 [∀ n, Nonempty (X n)] [Unique Y] :
    Tendsto (fun n ↦ correspondenceEGHDist (X n) Y) atTop (𝓝 0) ↔
      Tendsto (fun n ↦ ediam (univ : Set (X n))) atTop (𝓝 0) :=
  tendsto_correspondenceEGHDist_unique_iff

/-- **Exercise 7.4.7 (1)** (p. 261): if `X n` converges to a finite space `Y`, then `X n` has at
least as many points as `Y` for all large `n`. -/
theorem exercise_7_4_7_1 [Finite Y]
    (h : Tendsto (fun n ↦ correspondenceEGHDist (X n) Y) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, ∃ g : Y → X n, Function.Injective g :=
  eventually_exists_injective h

/-- **Exercise 7.4.7 (2)** (p. 261): `X n` converges to a finite space `Y` if and only if for all
large `n` the space `X n` is a disjoint union of nonempty sets `S n y`, `y ∈ Y`, whose diameters
converge to zero and whose distances converge to the distances in `Y`. The distance of two sets is
the infimum of the distances of their points. -/
theorem exercise_7_4_7_2 [Finite Y] :
    Tendsto (fun n ↦ correspondenceEGHDist (X n) Y) atTop (𝓝 0) ↔
      ∃ S : ∀ n, Y → Set (X n),
        (∀ᶠ n in atTop, (∀ y, (S n y).Nonempty) ∧ Pairwise (Function.onFun Disjoint (S n)) ∧
          ⋃ y, S n y = univ) ∧
        (∀ y, Tendsto (fun n ↦ ediam (S n y)) atTop (𝓝 0)) ∧
        ∀ y y', y ≠ y' →
          Tendsto (fun n ↦ ⨅ x ∈ S n y, infEDist x (S n y')) atTop (𝓝 (edist y y')) :=
  tendsto_iff_exists_clusters

/-- **Exercise 7.4.8** (p. 261): for metric spaces with `N` points, Lipschitz, uniform and
Gromov–Hausdorff convergence agree. They mean that for every `ε > 0` there are for all large `n`
bijections `X n → Y` that change distances by at most `ε`. -/
theorem exercise_7_4_8 {N : ℕ} [∀ n, Finite (X n)] [Finite Y] (hX : ∀ n, Nat.card (X n) = N)
    (hY : Nat.card Y = N) :
    (Tendsto (fun n ↦ lipschitzEDist (X n) Y) atTop (𝓝 0) ↔
      Tendsto (fun n ↦ correspondenceEGHDist (X n) Y) atTop (𝓝 0)) ∧
    (Tendsto (fun n ↦ uniformEDist (X n) Y) atTop (𝓝 0) ↔
      Tendsto (fun n ↦ correspondenceEGHDist (X n) Y) atTop (𝓝 0)) ∧
    (Tendsto (fun n ↦ correspondenceEGHDist (X n) Y) atTop (𝓝 0) ↔
      ∀ ε > 0, ∀ᶠ n in atTop, ∃ e : X n ≃ Y, ∀ x x', |dist (e x) (e x') - dist x x'| ≤ ε) :=
  have h (n : ℕ) : Nat.card (X n) = Nat.card Y := (hX n).trans hY.symm
  ⟨tendsto_lipschitzEDist_iff_correspondenceEGHDist h,
    tendsto_uniformEDist_iff_correspondenceEGHDist h,
    tendsto_correspondenceEGHDist_iff_exists_equiv h⟩

/-- **Example 7.4.9** (p. 261): every compact metric space is a limit of finite subspaces. -/
theorem example_7_4_9 [CompactSpace Y] : ∃ S : ℕ → Set Y, (∀ n, (S n).Finite) ∧
    Tendsto (fun n ↦ correspondenceEGHDist (S n) Y) atTop (𝓝 0) := by
  choose N x hx using fun n : ℕ ↦ exists_fin_net (isCompact_univ (X := Y)).totallyBounded
    (ε := 1 / ((n : ℝ) + 1)) (by positivity)
  refine ⟨fun n ↦ range (x n), fun n ↦ finite_range _, ?_⟩
  have h0 : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun _ ↦ zero_le)
    fun n ↦ correspondenceEGHDist_subtype_le (by positivity) fun p ↦
      let ⟨i, hi⟩ := hx n p; ⟨x n i, mem_range_self i, hi⟩

section Approximation

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y] {ε δ : ℝ}

/-- **Definition 7.4.10** (p. 262): `X` and `Y` are `(ε, δ)`-approximations of each other
(`NetApproximation`) if there are points `x i ∈ X` and `y i ∈ Y`, `i = 1, …, N`, that form `ε`-nets
and satisfy `|d(x i, x j) - d(y i, y j)| < δ` for all `i`, `j`. -/
theorem definition_7_4_10 : NetApproximation ε δ X Y ↔
    ∃ (N : ℕ) (x : Fin N → X) (y : Fin N → Y), (∀ p, ∃ i, dist (x i) p ≤ ε) ∧
      (∀ q, ∃ i, dist (y i) q ≤ ε) ∧ ∀ i j, |dist (x i) (x j) - dist (y i) (y j)| < δ :=
  Iff.rfl

/-- **Proposition 7.4.11 (1)** (p. 262): if `Y` is an `(ε, δ)`-approximation of `X`, then
`d_GH(X, Y) < 2ε + δ`. -/
theorem proposition_7_4_11_1 (hε : 0 < ε) (hδ : 0 < δ) (h : NetApproximation ε δ X Y) :
    correspondenceEGHDist X Y < ENNReal.ofReal (2 * ε + δ) :=
  h.correspondenceEGHDist_lt hε hδ

/-- **Proposition 7.4.11 (2)** (p. 262): if `d_GH(X, Y) < ε`, then `Y` is a `5ε`-approximation of
`X`. -/
theorem proposition_7_4_11_2 [CompactSpace X] (h : correspondenceEGHDist X Y < ENNReal.ofReal ε) :
    NetApproximation (5 * ε) (5 * ε) X Y :=
  netApproximation_of_correspondenceEGHDist_lt isCompact_univ.totallyBounded h

end Approximation

/-- **Proposition 7.4.12** (p. 262): compact spaces `X n` converge to a compact space `Y` if and
only if for every `ε > 0` there are a finite `ε`-net `S` in `Y` and `ε`-nets `T n` in `X n` that
converge to `S`. -/
theorem proposition_7_4_12 [CompactSpace Y] :
    Tendsto (fun n ↦ correspondenceEGHDist (X n) Y) atTop (𝓝 0) ↔
      ∀ ε > 0, ∃ (S : Set Y) (T : ∀ n, Set (X n)), S.Finite ∧ (∀ y, ∃ z ∈ S, dist z y ≤ ε) ∧
        (∀ n x, ∃ z ∈ T n, dist z x ≤ ε) ∧
          Tendsto (fun n ↦ correspondenceEGHDist (T n) S) atTop (𝓝 0) :=
  tendsto_iff_forall_exists_nets isCompact_univ.totallyBounded

/-- **Proposition 7.4.12** (p. 263), the number of points: if compact spaces `X n` converge to a
compact space `Y`, then the `ε`-nets can be chosen such that `T n` has as many points as `S` for all
large `n`. -/
theorem proposition_7_4_12_card [CompactSpace Y]
    (h : Tendsto (fun n ↦ correspondenceEGHDist (X n) Y) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (S : Set Y) (T : ∀ n, Set (X n)), S.Finite ∧ (∀ y, ∃ z ∈ S, dist z y ≤ ε) ∧
      (∀ n x, ∃ z ∈ T n, dist z x ≤ ε) ∧
        Tendsto (fun n ↦ correspondenceEGHDist (T n) S) atTop (𝓝 0) ∧
          ∀ᶠ n in atTop, (T n).Finite ∧ (T n).ncard = S.ncard := by
  obtain ⟨N, y, hy⟩ := exists_fin_net (isCompact_univ (X := Y)).totallyBounded (half_pos hε)
  have hd (p : Y) : ∃ z ∈ range y, dist z p ≤ ε / 2 := let ⟨i, hi⟩ := hy p; ⟨_, ⟨i, rfl⟩, hi⟩
  obtain ⟨T, h1, h2, h3⟩ := exists_nets_of_tendsto h (finite_range y) hd (half_lt_self hε) hε.le
  exact ⟨range y, T, finite_range y, fun p ↦ (hd p).imp fun z hz ↦ ⟨hz.1, by linarith [hz.2]⟩,
    h1, h2, h3⟩

/-! ### Precompactness -/

/-- **Definition 7.4.13** (p. 263): a family of metric spaces is uniformly totally bounded
(`UniformlyTotallyBounded`) if the diameters are bounded by one number `D`, and for every `ε > 0`
there is a number `N` such that every space of the family has an `ε`-net of at most `N` points. -/
theorem definition_7_4_13 {ι : Type*} {X : ι → Type*} [∀ i, MetricSpace (X i)] :
    UniformlyTotallyBounded X ↔ (∃ D : ℝ, ∀ i, ∀ x y : X i, dist x y ≤ D) ∧
      ∀ ε > 0, ∃ N : ℕ, ∀ i, ∃ s : Finset (X i), s.card ≤ N ∧ ∀ x, ∃ y ∈ s, dist x y ≤ ε :=
  Iff.rfl

/-- **Exercise 7.4.14** (p. 264): for length spaces the bound of the diameters follows from the
condition on the nets. -/
theorem exercise_7_4_14 {ι : Type*} {X : ι → Type*} [∀ i, MetricSpace (X i)]
    [∀ i, TauCeti.IsLengthSpace (X i)]
    (h : ∀ ε > 0, ∃ N : ℕ, ∀ i, ∃ s : Finset (X i), s.card ≤ N ∧ ∀ x, ∃ y ∈ s, dist x y ≤ ε) :
    ∃ D : ℝ, ∀ i, ∀ x y : X i, dist x y ≤ D :=
  (uniformlyTotallyBounded_of_nets_of_isLengthSpace h).1

/-- **Theorem 7.4.15** (p. 264), Gromov's compactness theorem: every sequence of a uniformly totally
bounded family of compact metric spaces has a subsequence that converges to a compact metric space.
-/
theorem theorem_7_4_15 {ι : Type*} {X : ι → Type*} [∀ i, MetricSpace (X i)]
    [∀ i, CompactSpace (X i)]
    (h : UniformlyTotallyBounded X) (s : ℕ → ι) :
    ∃ (φ : ℕ → ℕ) (Y : Type) (_ : MetricSpace Y), StrictMono φ ∧ CompactSpace Y ∧
      Tendsto (fun n ↦ correspondenceEGHDist (X (s (φ n))) Y) atTop (𝓝 0) :=
  (h.comp s).exists_subseq_tendsto

/-- **Theorem 7.4.15** (p. 264) with its converse: a family of nonempty compact metric spaces is
uniformly totally bounded if and only if its classes have compact closure in the Gromov–Hausdorff
space. -/
theorem theorem_7_4_15_iff {ι : Type*} {X : ι → Type*} [∀ i, MetricSpace (X i)]
    [∀ i, CompactSpace (X i)] [∀ i, Nonempty (X i)] : UniformlyTotallyBounded X ↔
      IsCompact (closure (range fun i ↦ GromovHausdorff.toGHSpace (X i))) :=
  uniformlyTotallyBounded_iff_isCompact_closure

/-- **Exercise 7.4.17** (p. 265): the flat tori `ThinTorus k = ℝ² / Λ`, where `Λ` is generated by
`(k + 1, 0)` and `(0, 1 / (k + 1))`, are compact two-dimensional Riemannian manifolds of area one,
and no subsequence converges to a compact metric space. -/
theorem exercise_7_4_17 :
    (∀ k, CompactSpace (ThinTorus k) ∧
      IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ (ThinTorus k) ∧
      IsContMDiffRiemannianBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ (EuclideanSpace ℝ (Fin 2))
        (fun x : ThinTorus k ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x) ∧
      IsRiemannianManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (ThinTorus k) ∧
      ∀ [MeasurableSpace (ThinTorus k)] [BorelSpace (ThinTorus k)],
        TauCeti.riemannianVolume 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (ThinTorus k) univ = 1) ∧
    ∀ φ : ℕ → ℕ, StrictMono φ → ∀ (Y : Type) [MetricSpace Y] [CompactSpace Y],
      ¬ Tendsto (fun n ↦ correspondenceEGHDist (ThinTorus (φ n)) Y) atTop (𝓝 0) :=
  ⟨fun _ ↦ ⟨inferInstance, inferInstance, inferInstance, inferInstance,
    ThinTorus.riemannianVolume_univ⟩, fun _ hφ _ _ _ ↦ ThinTorus.not_tendsto hφ⟩

end MetricGeometry

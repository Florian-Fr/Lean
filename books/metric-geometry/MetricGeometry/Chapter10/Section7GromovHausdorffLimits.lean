module

public import TopComb.AlexandrovLimits.Overview

/-!
# Chapter 10, Section 7: Gromov–Hausdorff limits

D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, pp. 376–378: 10.7.1–10.7.4 and
10.7.6.

Alexandrov spaces of curvature at least `k` are the spaces with `IsAlexandrov k X`: complete spaces
with shortest paths between all points and curvature at least `k` in the large. For complete locally
compact length spaces this means curvature at least `k` together with the convention on p. 351, see
`MetricGeometry.definition_alexandrov_space_local`.

`X i → Y` in the sense of Gromov and Hausdorff means that `Metric.correspondenceEGHDist (X i) Y`
tends to `0`, and convergence of pointed spaces (Definition 8.1.1) is `TendstoPointed p l q`. The
space of isometry classes of nonempty compact spaces is Mathlib's `GHSpace`; `p.Rep` is a space in
the class `p`.
-/

@[expose] public section

open Real Set Filter Metric TauCeti GromovHausdorff TopComb.LengthSpaces TopComb.AlexandrovSpaces
  TopComb.MetricConvergence TopComb.PointedConvergence TopComb.AlexandrovLimits MeasureTheory
  Measure
open scoped Topology ENNReal

namespace MetricGeometry

universe u

variable {k D : ℝ} {n : ℕ}

/-! ### Limits (p. 376) -/

section Limits

variable {X : ℕ → Type u} [∀ i, MetricSpace (X i)] {Y : Type*} [MetricSpace Y] [CompleteSpace Y]

/-- **Proposition 10.7.1** (p. 376): a Gromov–Hausdorff limit of Alexandrov spaces of curvature at
least `k` is an Alexandrov space of curvature at least `k`. The limit `Y` is complete and locally
compact. -/
theorem proposition_10_7_1 [LocallyCompactSpace Y] [hX : ∀ i, IsAlexandrov k (X i)]
    (h : Tendsto (fun i => correspondenceEGHDist (X i) Y) atTop (𝓝 0)) : IsAlexandrov k Y :=
  isAlexandrov_of_tendsto (k := fun _ => k) h tendsto_const_nhds (.of_forall hX)

/-- **Proposition 10.7.1** (p. 376) for compact spaces: a complete Gromov–Hausdorff limit of compact
Alexandrov spaces of curvature at least `k` is a compact Alexandrov space of curvature at least
`k`. -/
theorem proposition_10_7_1_compact [∀ i, CompactSpace (X i)] [hX : ∀ i, IsAlexandrov k (X i)]
    (h : Tendsto (fun i => correspondenceEGHDist (X i) Y) atTop (𝓝 0)) :
    CompactSpace Y ∧ IsAlexandrov k Y :=
  compactSpace_and_isAlexandrov_of_tendsto (k := fun _ => k) h tendsto_const_nhds
    (.of_forall fun i => ⟨inferInstance, hX i⟩)

/-- **Proposition 10.7.1** (p. 376) for the local definition of the curvature bound: a complete and
locally compact limit of complete length spaces of curvature at least `k` has curvature at least
`k`. Here the one-dimensional spaces that are excluded on p. 351 are admitted. -/
theorem proposition_10_7_1_local [LocallyCompactSpace Y] [h1 : ∀ i, CompleteSpace (X i)]
    [h2 : ∀ i, IsLengthSpace (X i)] [h3 : ∀ i, CurvatureGE k (X i)]
    (h : Tendsto (fun i => correspondenceEGHDist (X i) Y) atTop (𝓝 0)) :
    IsLengthSpace Y ∧ CurvatureGE k Y :=
  ⟨TopComb.LengthSpaceLimits.isLengthSpace_of_tendsto h (.of_forall h2),
    curvatureGE_of_tendsto (k := fun _ => k) h tendsto_const_nhds
      (.of_forall fun i => ⟨h1 i, h2 i, h3 i⟩)⟩

/-- **Proposition 10.7.1** (p. 376) without local compactness: a complete limit is a length space
that satisfies the quadruple condition (10.1) for all points, as in the proof in the book. -/
theorem proposition_10_7_1_quadruple [hX : ∀ i, IsAlexandrov k (X i)]
    (h : Tendsto (fun i => correspondenceEGHDist (X i) Y) atTop (𝓝 0)) :
    IsLengthSpace Y ∧ QuadrupleOn k (univ : Set Y) :=
  have := isLengthSpace_and_quadrupleOn_of_tendsto (k := fun _ => k) h tendsto_const_nhds
    (.of_forall hX)
  ⟨this.1, this.2.1⟩

/-- **Proposition 10.7.1** (p. 376) for pointed spaces: a complete limit of proper pointed
Alexandrov spaces of curvature at least `k` is a proper Alexandrov space of curvature at least `k`.
-/
theorem proposition_10_7_1_pointed [∀ i, ProperSpace (X i)] [hX : ∀ i, IsAlexandrov k (X i)]
    {p : ∀ i, X i} {q : Y} (h : TendstoPointed p atTop q) : ProperSpace Y ∧ IsAlexandrov k Y :=
  isAlexandrov_of_tendstoPointed (k := fun _ => k) h tendsto_const_nhds
    (.of_forall fun i => ⟨inferInstance, hX i⟩)

/-- **Proposition 10.7.1** (p. 376) for pointed spaces without local compactness: a complete limit
is a length space that satisfies the quadruple condition (10.1) for all points. -/
theorem proposition_10_7_1_pointed_quadruple [hX : ∀ i, IsAlexandrov k (X i)] {p : ∀ i, X i}
    {q : Y} (h : TendstoPointed p atTop q) : IsLengthSpace Y ∧ QuadrupleOn k (univ : Set Y) :=
  have := isLengthSpace_and_quadrupleOn_of_tendstoPointed (k := fun _ => k) h tendsto_const_nhds
    (.of_forall hX)
  ⟨this.1, this.2.1⟩

/-- **Proposition 10.7.1** (p. 376) in the Gromov–Hausdorff space: the Alexandrov spaces of
curvature at least `k` form a closed set. -/
theorem proposition_10_7_1_isClosed (k : ℝ) : IsClosed {p : GHSpace | IsAlexandrov k p.Rep} :=
  isClosed_setOf_isAlexandrov k

end Limits

/-! ### The compactness theorem (p. 376) -/

/-- The classes `𝔐(n, k)` and `𝔐(n, k, D)` of p. 376 as sets in the Gromov–Hausdorff space: the
isometry class of a nonempty compact space `X` belongs to `𝔐(n, k)` if `X` is an Alexandrov space of
curvature at least `k` and dimension at most `n`, and to `𝔐(n, k, D)` if its diameter is in addition
at most `D`. -/
theorem definition_alexandrov_classes (X : Type u) [MetricSpace X] [CompactSpace X] [Nonempty X] :
    (toGHSpace X ∈ alexandrovClass k n ↔ IsAlexandrov k X ∧ dimH (univ : Set X) ≤ n) ∧
      (toGHSpace X ∈ alexandrovClassDiam k n D ↔
        (IsAlexandrov k X ∧ dimH (univ : Set X) ≤ n) ∧ diam (univ : Set X) ≤ D) :=
  ⟨toGHSpace_mem_alexandrovClass_iff X, toGHSpace_mem_alexandrovClassDiam_iff X⟩

/-- Text on p. 376: bounded finite-dimensional Alexandrov spaces are compact, so that they have a
class in the Gromov–Hausdorff space. -/
theorem bounded_alexandrov_space_compact (k : ℝ) (X : Type u) [MetricSpace X] [BoundedSpace X]
    [IsAlexandrov k X] (h : dimH (univ : Set X) ≤ n) : CompactSpace X :=
  compactSpace_of_dimH_ne_top k X (h.trans_lt (ENNReal.natCast_lt_top n)).ne

/-- **Theorem 10.7.2, Gromov's compactness theorem** (p. 376): the class `𝔐(n, k, D)` of the
Alexandrov spaces of curvature at least `k`, dimension at most `n` and diameter at most `D` is
compact with respect to the Gromov–Hausdorff distance. -/
theorem theorem_10_7_2 (k : ℝ) (n : ℕ) (D : ℝ) : IsCompact (alexandrovClassDiam k n D) :=
  isCompact_alexandrovClassDiam k n D

/-- **Theorem 10.7.2** (p. 376), second part: for `k > 0` the class `𝔐(n, k)` is compact. -/
theorem theorem_10_7_2_pos (hk : 0 < k) (n : ℕ) : IsCompact (alexandrovClass k n) :=
  isCompact_alexandrovClass hk n

/-- The alternative formulation of Theorem 10.7.2 (p. 376): for all `k` the class `𝔐(n, k)` is
boundedly compact, that is, all its closed bounded subsets are compact. -/
theorem theorem_10_7_2_boundedly_compact {S : Set GHSpace} (hS : S ⊆ alexandrovClass k n)
    (hc : IsClosed S) (hb : Bornology.IsBounded S) : IsCompact S :=
  isCompact_of_subset_alexandrovClass hS hc hb

/-- **Theorem 10.7.2** (p. 376) for sequences of spaces: a sequence of Alexandrov spaces of
curvature at least `k`, dimension at most `n` and diameter at most `D` has a subsequence that
converges to a compact Alexandrov space with the same bounds. -/
theorem theorem_10_7_2_sequences {X : ℕ → Type u} [∀ i, MetricSpace (X i)]
    [∀ i, IsAlexandrov k (X i)] (hn : ∀ i, dimH (univ : Set (X i)) ≤ n)
    (hD : ∀ i, ∀ x y : X i, dist x y ≤ D) :
    ∃ (φ : ℕ → ℕ) (Y : Type) (_ : MetricSpace Y), StrictMono φ ∧ CompactSpace Y ∧
      IsAlexandrov k Y ∧ dimH (univ : Set Y) ≤ n ∧ (∀ x y : Y, dist x y ≤ D) ∧
      Tendsto (fun i => correspondenceEGHDist (X (φ i)) Y) atTop (𝓝 0) :=
  exists_subseq_tendsto_isAlexandrov hn hD

/-- Text on p. 377: the diameter is a continuous function on the Gromov–Hausdorff space, and
`𝔐(n, k)` is a closed set. -/
theorem alexandrov_class_isClosed (k : ℝ) (n : ℕ) :
    Continuous (fun p : GHSpace => diam (univ : Set p.Rep)) ∧ IsClosed (alexandrovClass k n) :=
  ⟨lipschitzWith_diam_rep.continuous, isClosed_alexandrovClass k n⟩

/-! ### Precompactness (p. 377) -/

/-- **Proposition 10.7.3** (p. 377): the class of all Alexandrov spaces of curvature at least `k`
with dimension `n` and diameter at most `D` is precompact. -/
theorem proposition_10_7_3 (k : ℝ) (n : ℕ) (D : ℝ) :
    IsCompact (closure {p : GHSpace | IsAlexandrov k p.Rep ∧ dimH (univ : Set p.Rep) = n ∧
      diam (univ : Set p.Rep) ≤ D}) :=
  isCompact_closure_setOf_dimH_eq k n D

/-- **Remark 10.7.4** (p. 377): the volume `μ_n` of a nonempty bounded `n`-dimensional Alexandrov
space is positive and finite. -/
theorem remark_10_7_4_volume (k : ℝ) {X : Type u} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] [BoundedSpace X] [Nonempty X] [H : IsAlexandrov k X]
    (hn : dimH (univ : Set X) = n) : 0 < μHE[n] (univ : Set X) ∧ μHE[n] (univ : Set X) < ∞ :=
  ⟨(H.measure_ball_pos k hn (Classical.arbitrary X) one_pos).trans_le
      (measure_mono (subset_univ _)),
    H.measure_lt_top_of_isBounded k hn (Bornology.IsBounded.all _)⟩

/-- **Remark 10.7.4** (p. 377): there is a number `c > 0` that depends only on `n`, `k`, `D` and `ε`
such that `μ_n (B_ε(p)) ≥ c μ_n (X)` for all points `p` of all `n`-dimensional Alexandrov spaces `X`
of curvature at least `k` and diameter at most `D`. -/
theorem remark_10_7_4 (k : ℝ) (n : ℕ) (D : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ c > 0, ∀ (X : Type u) [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [IsAlexandrov k X],
      dimH (univ : Set X) = n → (∀ x y : X, dist x y ≤ D) → ∀ p : X,
        ENNReal.ofReal c * μHE[n] (univ : Set X) ≤ μHE[n] (ball p ε) :=
  exists_pos_forall_mul_measure_univ_le k n D hε

/-- **Remark 10.7.4** (p. 377), the conclusion: the number of disjoint balls of radius `ε` in these
spaces is bounded by a number that depends only on `n`, `k`, `D` and `ε`. -/
theorem remark_10_7_4_balls (k : ℝ) (n : ℕ) (D : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ (X : Type u) [MetricSpace X] [IsAlexandrov k X], dimH (univ : Set X) = n →
      (∀ x y : X, dist x y ≤ D) → ∀ s : Finset X,
        (s : Set X).PairwiseDisjoint (fun x => ball x ε) → s.card ≤ N :=
  exists_forall_card_le_of_pairwiseDisjoint_ball k n D hε

/-! ### Collapsing sequences (p. 377 f.) -/

/-- **Remark 10.7.6** (p. 377 f.): if `X` is a compact space of curvature at least `0`, then the
spaces `cX`, `c > 0`, have curvature at least `0` and the dimension of `X`, and they converge to a
point for `c → 0`. -/
theorem remark_10_7_6 (X : Type u) [MetricSpace X] [CompactSpace X] [Nonempty X]
    [IsAlexandrov 0 X] :
    (∀ (c : ℝ) [NeZero c], IsAlexandrov 0 (ScaledSpace c X) ∧
      dimH (univ : Set (ScaledSpace c X)) = dimH (univ : Set X)) ∧
      Tendsto (fun c : ℝ => correspondenceEGHDist (ScaledSpace c X) PUnit) (𝓝[>] 0) (𝓝 0) :=
  have := isAlexandrov_and_tendsto_scaledSpace X
  ⟨this.1, this.2.mono_left nhdsWithin_le_nhds⟩

/-- **Remark 10.7.6** (p. 378): the thin flat tori `S × cS`, `c > 0`, for a circle `S` have
dimension `2` and curvature at least `0` and at most `0`, and they converge to `S`, which has
dimension `1`, for `c → 0`. -/
theorem remark_10_7_6_tori (a : ℝ) [Fact (0 < a)] :
    (∀ (c : ℝ) [NeZero c],
      IsAlexandrov 0 (WithLp 2 (AddCircle a × ScaledSpace c (AddCircle a))) ∧
      CurvatureLE 0 (WithLp 2 (AddCircle a × ScaledSpace c (AddCircle a))) ∧
      dimH (univ : Set (WithLp 2 (AddCircle a × ScaledSpace c (AddCircle a)))) = 2) ∧
      dimH (univ : Set (AddCircle a)) = 1 ∧
      Tendsto (fun c : ℝ => correspondenceEGHDist
        (WithLp 2 (AddCircle a × ScaledSpace c (AddCircle a))) (AddCircle a)) (𝓝[>] 0) (𝓝 0) :=
  ⟨fun c _ => ⟨CollapsingTorus.isAlexandrov a c, CollapsingTorus.curvatureLE a c,
    CollapsingTorus.dimH_eq a c⟩, dimH_univ_addCircle a,
    (CollapsingTorus.tendsto a).mono_left nhdsWithin_le_nhds⟩

end MetricGeometry

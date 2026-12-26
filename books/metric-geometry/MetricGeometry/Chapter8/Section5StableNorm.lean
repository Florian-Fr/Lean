module

public import TopComb.PeriodicMetrics.Overview

/-!
# Chapter 8, Section 5: the stable norm

D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, Section 8.5.1, pp. 298–301.

The group `G ≃ ℤ^N` is a lattice `L` in a real vector space `V` of dimension `N`, written as a
submodule `L : Submodule ℤ V` with `[DiscreteTopology L] [IsZLattice ℝ L]`. The norm of `V` is an
auxiliary one. An invariant metric is given by `d : MetricSpace L` with the hypothesis `h`, the
function `d (v)` of the book is `d.dist 0 v`, and the stable norm is
`stableNorm (ofInvariantDist d.toPseudoMetricSpace h)`. `IsStableNorm d N` says that the seminorm
`N` on `V` has the property of Proposition 8.5.3; there is exactly one such seminorm.

The space `(G, λ d)` is `ScaledSpace c X`, where `X` is a copy of `G` with the metric `d`. The
pointed convergence of Definition 8.1.1 is written out for a parameter `c → 0`.
-/

@[expose] public section

open Filter Module Set Metric Topology TauCeti TopComb.PeriodicMetrics TopComb.MetricConvergence
open scoped Pointwise

namespace MetricGeometry

/-- **Proposition 8.5.1** (p. 299): for an invariant metric `d` on an abelian group, the limit of
`d (0, n v) / n` exists for every `v`. -/
theorem proposition_8_5_1 {G : Type*} [AddCommGroup G] (d : MetricSpace G)
    (h : ∀ a b c : G, d.dist (a + b) (a + c) = d.dist b c) (v : G) :
    ∃ l : ℝ, Tendsto (fun n : ℕ ↦ d.dist 0 (n • v) / n) atTop (𝓝 l) :=
  ⟨_, tendsto_stableLimit (ofInvariantDist d.toPseudoMetricSpace h) v⟩

/-- **Lemma 8.5.2** (p. 299): if `x (m + n) ≤ x m + x n` for a sequence of nonnegative numbers, then
the limit of `x n / n` exists. -/
theorem lemma_8_5_2 {x : ℕ → ℝ} (h0 : ∀ n, 0 ≤ x n) (h : ∀ m n, x (m + n) ≤ x m + x n) :
    ∃ l : ℝ, Tendsto (fun n : ℕ ↦ x n / n) atTop (𝓝 l) :=
  ⟨_, Subadditive.tendsto_lim (u := x) h
    ⟨0, by rintro _ ⟨n, rfl⟩; exact div_nonneg (h0 n) n.cast_nonneg⟩⟩

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {L : Submodule ℤ V}

/-- The seminorm `N` on `V` is the stable norm of the metric `d` on the lattice `L`:
`N v = lim d (0, n v) / n` for `v ∈ L`. -/
def IsStableNorm (d : MetricSpace L) (N : Seminorm ℝ V) : Prop :=
  ∀ v : L, Tendsto (fun n : ℕ ↦ d.dist 0 (n • v) / n) atTop (𝓝 (N v))

variable [FiniteDimensional ℝ V] [DiscreteTopology L] [IsZLattice ℝ L]

/-- **Proposition 8.5.3** (p. 299): there is a unique seminorm on `V` with
`‖v‖ = lim d (0, n v) / n` for all `v ∈ G`. -/
theorem proposition_8_5_3 (d : MetricSpace L)
    (h : ∀ a b c : L, d.dist (a + b) (a + c) = d.dist b c) :
    ∃! N : Seminorm ℝ V, IsStableNorm d N :=
  existsUnique_stableNorm (ofInvariantDist d.toPseudoMetricSpace h)

/-- The seminorm of Proposition 8.5.3 is `TopComb.PeriodicMetrics.stableNorm`. -/
theorem isStableNorm_iff (d : MetricSpace L) (h : ∀ a b c : L, d.dist (a + b) (a + c) = d.dist b c)
    {N : Seminorm ℝ V} :
    IsStableNorm d N ↔ N = stableNorm (ofInvariantDist d.toPseudoMetricSpace h) :=
  ⟨fun hN ↦ eq_stableNorm _ hN, fun hN ↦ hN ▸ tendsto_stableNorm _⟩

/-- **Theorem 8.5.4, part 1** (p. 300): if the stable norm `N` is a norm, then `d (0, v) / N v → 1`
for `N v → ∞`, uniformly in `v ∈ G`. -/
theorem theorem_8_5_4_1 (d : MetricSpace L) (h : ∀ a b c : L, d.dist (a + b) (a + c) = d.dist b c)
    {N : Seminorm ℝ V} (hN : IsStableNorm d N) (hN0 : ∀ x, N x = 0 → x = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, ∀ v : L, R ≤ N v → |d.dist 0 v / N v - 1| ≤ ε := by
  obtain rfl := (isStableNorm_iff d h).1 hN
  exact exists_abs_div_stableNorm_sub_one_le _ hN0 hε

/-- **Theorem 8.5.4, part 2** (p. 300): if the stable norm `N` is a norm, then `(V, N)` is the
asymptotic cone of `(G, d)`. Let `X` be a copy of `G` with the metric `d`. For every radius `R` and
every `ε > 0`, if `c > 0` is small, then the map `v ↦ c v` from the ball of radius `R` about `0` in
the scaled space `c X` to `(V, N)` changes distances by at most `ε`, and its image meets the
`ε`-neighbourhood of every point of the ball of radius `R - ε`. These are the conditions of
Definition 8.1.1; the map sends `0` to `0`. -/
theorem theorem_8_5_4_2 (d : MetricSpace L) (h : ∀ a b c : L, d.dist (a + b) (a + c) = d.dist b c)
    {N : Seminorm ℝ V} (hN : IsStableNorm d N) (hN0 : ∀ x, N x = 0 → x = 0)
    {X : Type*} [MetricSpace X] (e : X ≃ L) (he : ∀ x y, dist x y = d.dist (e x) (e y))
    {R ε : ℝ} (hR : 0 ≤ R) (hε : 0 < ε) :
    ∀ᶠ c : ℝ in 𝓝[>] 0,
      (∀ x ∈ closedBall (toScaled c (e.symm 0)) R, ∀ y ∈ closedBall (toScaled c (e.symm 0)) R,
        |N (c • (e ((toScaled c).symm x) : V) - c • (e ((toScaled c).symm y) : V)) -
          dist x y| ≤ ε) ∧
      ∀ v, N v ≤ R - ε → ∃ x ∈ closedBall (toScaled c (e.symm 0)) R,
        N (c • (e ((toScaled c).symm x) : V) - v) ≤ ε := by
  obtain rfl := (isStableNorm_iff d h).1 hN
  set p := ofInvariantDist d.toPseudoMetricSpace h with hp
  filter_upwards [eventually_smul_approx p hN0 hR hε, self_mem_nhdsWithin] with c h1 hc
  have hc : 0 < c := hc
  have hdist (x y : ScaledSpace c X) :
      dist x y = c * p (e ((toScaled c).symm x) - e ((toScaled c).symm y)) := by
    rw [dist_scaledSpace, abs_of_pos hc, he, hp, ofInvariantDist_sub, d.dist_comm]
  have hball {x : ScaledSpace c X} :
      x ∈ closedBall (toScaled c (e.symm 0)) R ↔ c * p (e ((toScaled c).symm x)) ≤ R := by
    rw [mem_closedBall, hdist, Equiv.symm_apply_apply, Equiv.apply_symm_apply, sub_zero]
  refine ⟨fun x hx y hy ↦ ?_, fun v hv ↦ ?_⟩
  · rw [hdist]
    exact h1.1 _ _ (hball.1 hx) (hball.1 hy)
  · obtain ⟨g, hg, hg'⟩ := h1.2 v hv
    exact ⟨toScaled c (e.symm g), hball.2 (by simpa using hg), by simpa using hg'⟩

/-- The remark before **Theorem 8.5.4** (p. 300): the stable norm of an orbit of a cocompact
properly discontinuous isometric action of `G` on a length space is a norm. -/
theorem stableNorm_orbit_isNorm {X : Type*} [MetricSpace X] [IsLengthSpace X] [AddAction L X]
    [IsIsometricVAdd L X] [ProperlyDiscontinuousVAdd L X]
    [CompactSpace (AddAction.orbitRel.Quotient L X)] (x : X) :
    ∃ a : ℝ, 0 < a ∧ ∀ v : V, a * ‖v‖ ≤ stableNorm (orbitSeminorm L x) v :=
  exists_mul_norm_le_stableNorm_orbit (exists_forall_exists_dist_vadd_le x) (finite_dist_vadd_le x)

/-- **Remark 8.5.5** (pp. 300–301), stable norms: the metrics of all orbits of an isometric action
of `G` have the same stable norm. -/
theorem remark_8_5_5_1 {X : Type*} [MetricSpace X] [AddAction L X] [IsIsometricVAdd L X] (x y : X) :
    stableNorm (orbitSeminorm L x) = stableNorm (orbitSeminorm L y) :=
  stableNorm_orbitSeminorm_eq L x y

/-- **Remark 8.5.5** (p. 301), asymptotic cones: for a cocompact properly discontinuous isometric
action of `G` on a length space `X`, the space `V` with the stable norm `N` is the asymptotic cone
of `X`. There is one map `f : X → V` such that the maps `c • f` have the properties of Definition
8.1.1 for the spaces `c X` and `c → 0`. -/
theorem remark_8_5_5_2 {X : Type*} [MetricSpace X] [IsLengthSpace X] [AddAction L X]
    [IsIsometricVAdd L X] [ProperlyDiscontinuousVAdd L X]
    [CompactSpace (AddAction.orbitRel.Quotient L X)] (x : X) :
    ∃ f : X → V, f x = 0 ∧ ∀ R > 0, ∀ ε > 0, ∀ᶠ c : ℝ in 𝓝[>] 0,
      (∀ y z, c * dist x y ≤ R → c * dist x z ≤ R →
        |stableNorm (orbitSeminorm L x) (c • f y - c • f z) - c * dist y z| ≤ ε) ∧
      ∀ v, stableNorm (orbitSeminorm L x) v ≤ R - ε →
        ∃ y, c * dist x y ≤ R ∧ stableNorm (orbitSeminorm L x) (c • f y - v) ≤ ε := by
  obtain ⟨a, ha, h⟩ := stableNorm_orbit_isNorm (L := L) x
  obtain ⟨f, h1, -, h2⟩ := exists_asymptoticCone (exists_forall_exists_dist_vadd_le (G := L) x)
    fun v hv ↦ norm_le_zero_iff.1 (nonpos_of_mul_nonpos_right ((h v).trans_eq hv) ha)
  exact ⟨f, h1, h2⟩

/-- **Remark 8.5.6** (p. 301), first statement, for a stable norm `N` that can be any seminorm: the
difference of `d (0, v)` and `N v` is at most `ε * ‖v‖` outside a ball, where `‖v‖` is the norm of
`V`. For a norm `N` this is equivalent to `d (0, v) / N v → 1`; for the quotient `d (0, v) / N v` of
a seminorm see `remark_8_5_6_quotient`. -/
theorem remark_8_5_6 (d : MetricSpace L) (h : ∀ a b c : L, d.dist (a + b) (a + c) = d.dist b c)
    {N : Seminorm ℝ V} (hN : IsStableNorm d N) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, ∀ v : L, R ≤ ‖v‖ → |d.dist 0 v - N v| ≤ ε * ‖v‖ := by
  obtain rfl := (isStableNorm_iff d h).1 hN
  obtain ⟨R, -, hR⟩ := exists_abs_sub_stableNorm_le (ofInvariantDist d.toPseudoMetricSpace h) hε
  exact ⟨R, hR⟩

/-- **Remark 8.5.6** (p. 301), the quotient `d (0, v) / N v` for a seminorm: there is an invariant
metric `p` on `ℤ²` whose stable norm `N` is the seminorm `|x|` on `ℝ²`, and points `v` with
arbitrarily large `N v` and `p v = 2 N v`. The metric is `|x - x'| + √|y - y'|`. -/
theorem remark_8_5_6_quotient : ∃ p : AddGroupSeminorm (integerLattice 2),
    (∀ v, p v = 0 → v = 0) ∧ (∀ x, stableNorm p x = |x 0|) ∧
      ∀ k : ℕ, ∃ v : integerLattice 2, stableNorm p v = k ∧ p v = 2 * stableNorm p v := by
  refine ⟨sqrtSeminorm, fun v hv ↦ ?_, stableNorm_sqrtSeminorm, exists_sqrtSeminorm_eq_two_mul⟩
  rw [sqrtSeminorm_apply] at hv
  obtain ⟨h0, h1⟩ := (add_eq_zero_iff_of_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)).1 hv
  ext i
  fin_cases i
  · exact abs_eq_zero.1 h0
  · exact abs_eq_zero.1 ((Real.sqrt_eq_zero (abs_nonneg _)).1 h1)

/-- **Remark 8.5.6** (p. 301), the second statement for a seminorm: for the same metric `p` on `ℤ²`,
and for every `k ≥ 1`, no map from the unit ball of `(ℤ², p / k)` to `ℝ²` with the seminorm `N`
changes all distances by at most `1 / 10`. The same is true for maps to the quotient of `(ℝ², N)` by
the vectors with `N v = 0`, because they lift to `ℝ²`. Hence the quotient is not the asymptotic cone
of `(ℤ², p)`. -/
theorem remark_8_5_6_cone {k : ℕ} (hk : 0 < k) :
    ¬ ∃ f : integerLattice 2 → Fin 2 → ℝ, ∀ g h : integerLattice 2,
      sqrtSeminorm g / k ≤ 1 → sqrtSeminorm h / k ≤ 1 →
        |stableNorm sqrtSeminorm (f g - f h) - sqrtSeminorm (g - h) / k| ≤ 1 / 10 :=
  not_exists_approx_isometry hk

/-- **Exercise 8.5.7** (p. 301): for the word metric of a finite nonempty set `S` of generators of
`G`, the unit ball of the stable norm is the convex hull of `S ∪ (-S)` in `V`. -/
theorem exercise_8_5_7 {S : Set L} (hS : AddSubgroup.closure S = ⊤) (hfin : S.Finite)
    (hne : S.Nonempty) :
    {v : V | stableNorm (wordSeminorm S hS) v ≤ 1} = convexHull ℝ ((↑) '' (S ∪ -S)) :=
  closedBall_stableNorm_wordSeminorm hS hfin hne

/-- **Exercise 8.5.8** (p. 301): for the word metric of a finite set of generators there is a
constant `C` such that `‖v‖ ≤ d (0, v) ≤ ‖v‖ + C` for all `v ∈ G`, where `‖v‖` is the stable norm.
-/
theorem exercise_8_5_8 {S : Set L} (hS : AddSubgroup.closure S = ⊤) (hfin : S.Finite) :
    ∃ C : ℝ, ∀ v : L, stableNorm (wordSeminorm S hS) v ≤ wordSeminorm S hS v ∧
      wordSeminorm S hS v ≤ stableNorm (wordSeminorm S hS) v + C :=
  let ⟨C, _, h⟩ := exists_wordSeminorm_le_stableNorm_add_const hS hfin
  ⟨C, fun v ↦ ⟨stableNorm_le _ v, h v⟩⟩

/-- **Remark 8.5.9** (p. 301), word metrics: let `X` be the group `G` with the word metric of a
finite set of generators, and let `W` be `V` with the stable norm. Then the Gromov–Hausdorff
distance of `X` and `W` is finite. -/
theorem remark_8_5_9_word {S : Set L} (hS : AddSubgroup.closure S = ⊤) (hfin : S.Finite)
    {X : Type*} [MetricSpace X] (e : X ≃ L) (he : ∀ x y, dist x y = wordSeminorm S hS (e x - e y))
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] (f : V ≃ₗ[ℝ] W)
    (hf : ∀ v, ‖f v‖ = stableNorm (wordSeminorm S hS) v) : correspondenceEGHDist X W ≠ ⊤ :=
  let ⟨_, _, h⟩ := exists_wordSeminorm_le_stableNorm_add_const hS hfin
  correspondenceEGHDist_ne_top_of_le_stableNorm_add h e he f hf

/-- **Remark 8.5.9** (p. 301), the general case, a theorem of D. Burago: let `G` act on a length
space `X` by isometries, cocompactly and properly discontinuously, and let `W` be `V` with the
stable norm of `X`. Then the Gromov–Hausdorff distance of `X` and `W` is finite. -/
theorem remark_8_5_9 {X : Type*} [MetricSpace X] [IsLengthSpace X] [AddAction L X]
    [IsIsometricVAdd L X] [ProperlyDiscontinuousVAdd L X]
    [CompactSpace (AddAction.orbitRel.Quotient L X)] (x : X)
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] (f : V ≃ₗ[ℝ] W)
    (hf : ∀ v, ‖f v‖ = stableNorm (orbitSeminorm L x) v) : correspondenceEGHDist X W ≠ ⊤ :=
  correspondenceEGHDist_ne_top_of_orbit (exists_forall_exists_dist_vadd_le x)
    (finite_dist_vadd_le x) f hf

end MetricGeometry

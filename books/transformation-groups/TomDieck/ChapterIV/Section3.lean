module

public import TopComb.TransformationGroups.SubgroupSpace.HausdorffMetric
public import TopComb.TransformationGroups.SubgroupSpace.FixedPoints
public import TopComb.TransformationGroups.SubgroupSpace.BiinvariantMetric

/-!
# Chapter IV, Section 3: the space of subgroups

T. tom Dieck, *Transformation Groups*, IV §3, pp. 248–251. The set `F(E)` of the book is
`TopComb.NonemptyCloseds E`, the nonempty closed subsets of a bounded metric space `E`, with the
Hausdorff metric. The space `S(G)` of closed subgroups of a compact group `G` is
`TopComb.SubgroupSpace G`, a subspace of the space of nonempty compact subsets of `G` with the
Vietoris topology; `subgroupSpace_IV_3_tendsto_iff` and `proposition_IV_3_2_i` identify the
topology with the one of the Hausdorff metric, for every metric on `G` that defines the topology of
`G`. The space `ψ(G) = S(G)/G` is `TopComb.SubgroupClassSpace G`, and `φ(G)`, the set of classes
`(H)` with finite `WH = NH/H`, is `TopComb.finiteWeylClasses G`. A compact Lie group is a compact
`G` with Mathlib's `LieGroup I ∞ G` for a model with corners `I` on a finite-dimensional real
space.
-/

@[expose] public section

open Set Topology Filter MulAction Manifold TopComb

open scoped ContDiff

namespace TomDieck

/-! ### The Hausdorff metric (p. 248) -/

section Hausdorff

variable {E : Type*} [MetricSpace E] [BoundedSpace E]

/-- **The Hausdorff metric** (p. 248): on the nonempty closed subsets of a bounded metric space,
the distance is `h(A, B) = max (r(A, B), r(B, A))` with `r(A, B) = sup {d(x, B) | x ∈ A}`. -/
theorem hausdorffMetric_IV_3 (A B : NonemptyCloseds E) :
    dist A B = max (sSup ((fun x => Metric.infDist x (B : Set E)) '' A))
      (sSup ((fun x => Metric.infDist x (A : Set E)) '' B)) :=
  hausdorffDist_eq_max_sSup A.nonempty B.nonempty

/-- For arbitrary nonempty subsets `A` and `B` of a bounded metric space, `h(A, B) = 0` exactly
when `A` and `B` have the same closure (p. 248). -/
theorem hausdorffMetric_IV_3_eq_zero_iff {A B : Set E} (hA : A.Nonempty) (hB : B.Nonempty) :
    max (sSup ((fun x => Metric.infDist x B) '' A)) (sSup ((fun x => Metric.infDist x A) '' B)) = 0
      ↔ closure A = closure B := by
  rw [← hausdorffDist_eq_max_sSup hA hB]
  exact Metric.hausdorffDist_zero_iff_closure_eq_closure
    (Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded hA hB (Bornology.IsBounded.all _)
      (Bornology.IsBounded.all _))

/-- If `E` is complete, then `F(E)` is complete (p. 248). -/
theorem hausdorffMetric_IV_3_complete [CompleteSpace E] : CompleteSpace (NonemptyCloseds E) :=
  inferInstance

/-- If `E` is compact, then `F(E)` is compact (p. 248). -/
theorem hausdorffMetric_IV_3_compact [CompactSpace E] : CompactSpace (NonemptyCloseds E) :=
  inferInstance

/-- **IV(3.1)** (p. 248): `X_n → X` in `F(E)` if and only if for each `ε > 0` there is `n₀` such
that for `n > n₀` (i) for `x ∈ X_n` there is `y ∈ X` with `d(x, y) < ε`, and (ii) for `x ∈ X`
there is `y ∈ X_n` with `d(x, y) < ε`. -/
theorem display_IV_3_1 {Y : ℕ → NonemptyCloseds E} {X : NonemptyCloseds E} :
    Tendsto Y atTop (𝓝 X) ↔ ∀ ε > 0, ∃ n₀, ∀ n > n₀,
      (∀ x ∈ Y n, ∃ y ∈ X, dist x y < ε) ∧ ∀ x ∈ X, ∃ y ∈ Y n, dist x y < ε := by
  rw [NonemptyCloseds.tendsto_iff_forall_exists_dist_lt]
  refine forall₂_congr fun ε _ => ?_
  rw [eventually_atTop]
  exact ⟨fun ⟨a, h⟩ => ⟨a, fun n hn => h n hn.le⟩, fun ⟨a, h⟩ => ⟨a + 1, fun n hn => h n hn⟩⟩

/-- If `X_n → X` in `F(E)` and `Y_n` is the closure of `⋃_{p ≥ 0} X_{n+p}`, then `X` is the
intersection of the `Y_n` (p. 248). -/
theorem display_IV_3_1_iInter {Y : ℕ → NonemptyCloseds E} {X : NonemptyCloseds E}
    (h : Tendsto Y atTop (𝓝 X)) : (X : Set E) = ⋂ n, closure (⋃ p, (Y (n + p) : Set E)) :=
  NonemptyCloseds.eq_iInter_closure_iUnion h

end Hausdorff

/-! ### The space of closed subgroups -/

section Metric

variable {G : Type*} [Group G] [MetricSpace G] [CompactSpace G]

/-- **The topology of `S(G)`** (p. 248): for every metric on the compact group `G` that defines its
topology, `H_n → H` in `S(G)` exactly when the Hausdorff distances of `H_n` and `H` converge to
`0`. -/
theorem subgroupSpace_IV_3_tendsto_iff {H : ℕ → SubgroupSpace G} {K : SubgroupSpace G} :
    Tendsto H atTop (𝓝 K) ↔
      Tendsto (fun n => Metric.hausdorffDist (H n : Set G) K) atTop (𝓝 0) :=
  SubgroupSpace.tendsto_iff_hausdorffDist

/-- **Proposition IV(3.2)(i)** (p. 249): `S(G)` is a closed subset of `F(G)`, hence compact. Here
`G` is any compact group with a metric that defines its topology, and `F(G)` has the Hausdorff
metric. -/
theorem proposition_IV_3_2_i [IsTopologicalGroup G] :
    IsClosedEmbedding (fun H : SubgroupSpace G =>
      (NonemptyCloseds.ofNonemptyCompacts H.toNonemptyCompacts : NonemptyCloseds G)) ∧
      CompactSpace (SubgroupSpace G) :=
  ⟨(NonemptyCloseds.isometry_ofNonemptyCompacts.continuous.isClosedEmbedding
      NonemptyCloseds.isometry_ofNonemptyCompacts.injective).comp
    SubgroupSpace.isClosedEmbedding_toNonemptyCompacts, inferInstance⟩

end Metric

/-- **Proposition IV(3.2)(ii)** (p. 249), first part: the action `G × S(G) → S(G)`,
`(g, H) ↦ g H g⁻¹`, is continuous, for every compact group `G`. -/
theorem proposition_IV_3_2_ii_continuous {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] :
    Continuous fun p : G × SubgroupSpace G => p.1 • p.2 :=
  continuous_smul

section Lie

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {MG : Type*} [TopologicalSpace MG] (I : ModelWithCorners ℝ E MG)
  {G : Type*} [TopologicalSpace G] [ChartedSpace MG G] [Group G] [LieGroup I ∞ G]
  [IsTopologicalGroup G] [CompactSpace G]

include I

/-- **Proposition IV(3.2)(ii)** (p. 249), second part: for a compact Lie group `G` the orbit space
`ψ(G) = S(G)/G` is a countable, totally disconnected compact Hausdorff space. -/
theorem proposition_IV_3_2_ii :
    Countable (SubgroupClassSpace G) ∧ TotallyDisconnectedSpace (SubgroupClassSpace G) ∧
      CompactSpace (SubgroupClassSpace G) ∧ T2Space (SubgroupClassSpace G) := by
  have hG := isFiniteDimRealLieGroup_of_lieGroup I G
  have := hG.t2Space
  exact ⟨countable_subgroupClassSpace hG, totallyDisconnectedSpace_subgroupClassSpace hG,
    inferInstance, inferInstance⟩

/-- **Proposition IV(3.2)(iii)** (p. 249): for a compact Lie group `G`, the set `φ(G)` of the
classes `(H)` with finite `WH` is closed in `ψ(G)`. -/
theorem proposition_IV_3_2_iii :
    IsClosed (finiteWeylClasses G) ∧
      ∀ H : SubgroupSpace G, SubgroupClassSpace.mk H ∈ finiteWeylClasses G ↔
        Finite (Subgroup.normalizer (H : Set G) ⧸
          H.toSubgroup.subgroupOf (Subgroup.normalizer (H : Set G))) :=
  ⟨isClosed_finiteWeylClasses (isFiniteDimRealLieGroup_of_lieGroup I G),
    fun _ => mk_mem_finiteWeylClasses_iff⟩

/-- **Proposition IV(3.3)** (p. 249). Let `G` be a compact Lie group and `(H) = lim (H_n)` in
`ψ(G)`. Then there are `n₀` and `K_n ∈ S(G)` with `(K_n) = (H_n)` and `K_n ⊆ H` for `n ≥ n₀`, and
`lim K_n = H` in `S(G)`. -/
theorem proposition_IV_3_3 {H : SubgroupSpace G} {L : ℕ → SubgroupSpace G}
    (h : Tendsto (fun n => SubgroupClassSpace.mk (L n)) atTop (𝓝 (SubgroupClassSpace.mk H))) :
    ∃ (n₀ : ℕ) (K : ℕ → SubgroupSpace G),
      (∀ n ≥ n₀, SubgroupClassSpace.mk (K n) = SubgroupClassSpace.mk (L n) ∧ K n ≤ H) ∧
        Tendsto K atTop (𝓝 H) := by
  have hG := isFiniteDimRealLieGroup_of_lieGroup I G
  have := hG.t2Space
  have := secondCountableTopology_of_isFiniteDimRealLieGroup hG
  obtain ⟨K, hK, hKH⟩ := SubgroupClassSpace.exists_tendsto_le (H.subconjugateNear hG) h
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 hK
  exact ⟨n₀, K, fun n hn => (hn₀ n hn).symm, hKH⟩

/-- **Exercise IV(3.8) 1** (p. 251): a compact Lie group has a metric that defines its topology and
satisfies `d(x, y) = d(g x, g y) = d(x g, y g)`. -/
theorem exercise_IV_3_8_1 :
    ∃ m : MetricSpace G,
      m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace = ‹TopologicalSpace G› ∧
      (∀ g x y : G, m.dist (g * x) (g * y) = m.dist x y) ∧
      ∀ g x y : G, m.dist (x * g) (y * g) = m.dist x y := by
  have hG := isFiniteDimRealLieGroup_of_lieGroup I G
  have := hG.t2Space
  have := secondCountableTopology_of_isFiniteDimRealLieGroup hG
  have := TopologicalSpace.metrizableSpace_of_t3_secondCountable G
  exact exists_biinvariant_metricSpace G

end Lie

/-- **Proposition IV(3.4)** (pp. 249–250). Let the compact group `G` act on the `T₁` space `X` with
finitely many orbit types. If `lim H(i) = G` in `S(G)`, then `X^{H(i)} = X^G` for almost all
`i`. -/
theorem proposition_IV_3_4 {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] {X : Type*} [TopologicalSpace X] [T1Space X] [MulAction G X]
    [ContinuousSMul G X] (hX : (range (orbitTypeOf G (X := X))).Finite) {H : ℕ → SubgroupSpace G}
    (hH : Tendsto H atTop (𝓝 ⊤)) :
    ∀ᶠ i in atTop, fixedPoints (H i).toSubgroup X = fixedPoints G X :=
  eventually_fixedPoints_eq_fixedPoints hX hH

end TomDieck

module

public import TopComb.CompactLie.LieBridge
public import TopComb.TransformationGroups.ToralOrbitTypes
public import TopComb.TransformationGroups.ToralAcyclic

/-!
# Toral actions on acyclic manifolds: Theorem IV.1.3, Lemma IV.1.4, Corollary IV.1.5

Statements of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press,
1972): Theorem IV.1.3, Lemma IV.1.4 and Corollary IV.1.5, over the integers and mod `p`
(pp. 173–174), with the convergence of subgroups used in their proofs.

Encodings. A compact Lie group is a compact group with a smooth structure `LieGroup I ∞ G`
modelled on a finite-dimensional real space `E`; a toral group is a compact connected commutative
Lie group (a torus, by Theorem 0.5.4). `M` is a paracompact Hausdorff manifold modelled on `ℝⁿ`
with a locally smooth action of `G` (`TopComb.IsLocallySmooth`). "`M` has acyclic mod `p`
cohomology" is `TopComb.Cech.IsModCohomologyDisk p M ∅ 0` (Čech cohomology with coefficients in
`𝔽_p`). "`M` is acyclic over the integers" is `TopComb.Cech.IsAcyclic M`: `M` is nonempty and
`M → pt` induces isomorphisms in integral Čech cohomology; equivalently
(`TopComb.Cech.isAcyclic_iff_isIntCohomologyDisk`), `M` is an integral Čech cohomology `0`-disk
relative to `∅`. The fixed set `F(K, M)` of a subgroup `K` is `MulAction.fixedPoints K M`; the orbit types
are the values of `TopComb.orbitTypeOf G`. "The subgroups `G_i` converge to `G`" (in the
Hausdorff metric) is stated as: every nonempty open subset of `G` meets `G_i` for all large `i`;
for a compact metric group this is convergence to `G` in the Hausdorff metric
(`remark_IV_1_4_hausdorff`).
-/

@[expose] public section

open Set Filter MulAction TopComb

open scoped ContDiff Manifold Topology

namespace CompactTransformationGroups

universe u

/-- **Remark in the proof of Theorem IV.1.3: convergence in the Hausdorff metric** (p. 173). For
subgroups `G_i` of a compact metric group `K`, every nonempty open subset of `K` meets `G_i` for
all large `i` if and only if `G_i` converges to `K` in the Hausdorff metric. -/
theorem remark_IV_1_4_hausdorff {K : Type*} [Group K] [MetricSpace K] [CompactSpace K]
    (Gi : ℕ → Subgroup K) :
    (∀ U : Set K, IsOpen U → U.Nonempty → ∀ᶠ i in atTop, ((Gi i : Set K) ∩ U).Nonempty) ↔
      Tendsto (fun i => Metric.hausdorffEDist (univ : Set K) (Gi i)) atTop (𝓝 0) :=
  (lowerConverges_univ_iff Gi).symm.trans (lowerConverges_univ_iff_tendsto_hausdorffEDist Gi)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [CommGroup G] [LieGroup I ∞ G]
  [CompactSpace G]
  {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [T2Space M] [ParacompactSpace M] [MulAction G M] [ContinuousSMul G M]

include I n

/-- **Theorem IV.1.3** (p. 173). Let `M` be a paracompact manifold with acyclic mod `p`
cohomology for all primes `p`. Then any locally smooth action of a toral group `G` on `M` has
only a finite number of orbit types. -/
theorem theorem_IV_1_3 [ConnectedSpace G] (hM : IsLocallySmooth G M)
    (hacyc : ∀ p, p.Prime → Cech.IsModCohomologyDisk p M ∅ 0) :
    (orbitTypeOf G '' (univ : Set M)).Finite :=
  finite_image_orbitTypeOf_of_isModCohomologyDisk (isFiniteDimRealLieGroup_of_lieGroup I G) hM
    (n := n) hacyc

/-- **Lemma IV.1.4** (p. 173). Let `M` be as in Theorem IV.1.3, let a compact abelian Lie group
`G` act locally smoothly on `M`, and let `G_i` be subgroups of `G` converging to `G`. Then
`F(G_i, M) = F(G_j, M)` for all sufficiently large `i` and `j`. -/
theorem lemma_IV_1_4 (hM : IsLocallySmooth G M)
    (hacyc : ∀ p, p.Prime → Cech.IsModCohomologyDisk p M ∅ 0) (Gi : ℕ → Subgroup G)
    (hGi : ∀ U : Set G, IsOpen U → U.Nonempty → ∀ᶠ i in atTop, ((Gi i : Set G) ∩ U).Nonempty) :
    ∃ N, ∀ i ≥ N, ∀ j ≥ N, fixedPoints (Gi i) M = fixedPoints (Gi j) M := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (eventually_fixedPoints_eq
    (isFiniteDimRealLieGroup_of_lieGroup I G) hM (n := n) hacyc
      ((lowerConverges_univ_iff Gi).2 hGi))
  exact ⟨N, fun i hi j hj => (hN i hi).trans (hN j hj).symm⟩

/-- **Remark in the proof of Lemma IV.1.4** (p. 174: "`F(G, M) = ⋂ F(G_i, M)`"). Under the
hypotheses of Lemma IV.1.4, `F(G_i, M) = F(G, M)` for all sufficiently large `i`. -/
theorem remark_IV_1_4_fixedPoints (hM : IsLocallySmooth G M)
    (hacyc : ∀ p, p.Prime → Cech.IsModCohomologyDisk p M ∅ 0) (Gi : ℕ → Subgroup G)
    (hGi : ∀ U : Set G, IsOpen U → U.Nonempty → ∀ᶠ i in atTop, ((Gi i : Set G) ∩ U).Nonempty) :
    ∀ᶠ i in atTop, fixedPoints (Gi i) M = fixedPoints G M :=
  eventually_fixedPoints_eq (isFiniteDimRealLieGroup_of_lieGroup I G) hM (n := n) hacyc
    ((lowerConverges_univ_iff Gi).2 hGi)

/-- **Corollary IV.1.5, mod `p` form** (p. 174). If `M` is a paracompact manifold with acyclic
mod `p` cohomology and the toral group `G` acts locally smoothly on `M`, then `M^G` also has
acyclic mod `p` cohomology. -/
theorem corollary_IV_1_5_mod [ConnectedSpace G] (hM : IsLocallySmooth G M) {p : ℕ}
    [Fact p.Prime] (h : Cech.IsModCohomologyDisk p M ∅ 0) :
    Cech.IsModCohomologyDisk p (fixedPoints G M) ∅ 0 :=
  isModCohomologyDisk_fixedPoints_of_connectedSpace (isFiniteDimRealLieGroup_of_lieGroup I G) hM
    (n := n) h

/-- **Corollary IV.1.5** (p. 174). If `M` is a paracompact manifold which is acyclic over the
integers and the toral group `G` acts locally smoothly on `M`, then `M^G` is also acyclic over
the integers. -/
theorem corollary_IV_1_5 [ConnectedSpace G] (hM : IsLocallySmooth G M) (h : Cech.IsAcyclic M) :
    Cech.IsAcyclic (fixedPoints G M) :=
  isAcyclic_fixedPoints_of_connectedSpace (isFiniteDimRealLieGroup_of_lieGroup I G) hM (n := n) h

end CompactTransformationGroups

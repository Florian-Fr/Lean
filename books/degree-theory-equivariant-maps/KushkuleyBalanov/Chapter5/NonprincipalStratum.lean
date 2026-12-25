module

public import KushkuleyBalanov.Chapter5.Genus
public import TopComb.TransformationGroups.NonprincipalImages.Resolution

/-!
# Chapter 5, Remark 5.3. The nonprincipal orbits of a smooth action on a sphere

A. Kushkuley and Z. Balanov, *Geometric Methods in Degree Theory for Equivariant Maps*, p. 94.
Theorem 5.2 assumes that the closed invariant set `A ⊆ Sⁿ`, outside of which the group acts freely,
is the image of a compact manifold of a dimension `k < n` under a smooth map. Remark 5.3 states that
the union `A` of all nonprincipal orbits of a smooth action satisfies this condition.

* `remark_5_3_dim`: `A` is the image of a closed manifold of dimension `k` under a smooth map, for
  each `k ≥ dim A`. The manifold is a disjoint union of finitely many spheres `Sᵏ`;
* `remark_5_3`: the condition of Theorem 5.2 for `A`, with some `k < n`, for `n ≥ 1`;
* `remark_5_3_genus`: Theorem 5.2 for this set. If some isotropy group is trivial, the action on
  `Sⁿ ∖ A` is free and `gen(Sⁿ ∖ A) ≥ (n - k) / (1 + m)` for `k ≥ dim A` and `m = dim G`.

For `n = 0` all orbits are principal, and `A` is empty. The proof is
`TopComb.exists_contMDiff_range_eq_nonprincipal`, which holds for smooth actions on closed manifolds
with connected orbit space.
-/

@[expose] public section

noncomputable section

open Set Metric Module MulAction TopComb Topology
open scoped Manifold ContDiff

namespace KushkuleyBalanov

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (n : ℕ) [Fact (finrank ℝ V = n + 1)]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (J : ModelWithCorners ℝ E H) [J.Boundaryless]
  {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [ChartedSpace H G] [LieGroup J ∞ G]
  [MulAction G (sphere (0 : V) 1)] [ContMDiffSMul J (𝓡 n) ∞ G (sphere (0 : V) 1)]

/-- The union of the nonprincipal orbits of an action, as an invariant set. -/
def nonprincipalOrbits (G X : Type*) [Group G] [MulAction G X] :
    SubMulAction G X where
  carrier := {x | ¬ IsPrincipalOrbit G x}
  smul_mem' g _ hx h := hx ((isPrincipalOrbit_smul_iff g).mp h)

omit [TopologicalSpace G] [CompactSpace G] in
/-- The orbit space of an action on a sphere of positive dimension is connected. -/
private theorem preconnectedSpace_quotient (hn : 1 ≤ n) :
    PreconnectedSpace (orbitRel.Quotient G (sphere (0 : V) 1)) := by
  have hV : finrank ℝ V = n + 1 := Fact.out
  have : FiniteDimensional ℝ V := .of_fact_finrank_eq_succ n
  have : PreconnectedSpace (sphere (0 : V) 1) := isPreconnected_iff_preconnectedSpace.mp
    (isPreconnected_sphere (one_lt_rank_of_one_lt_finrank (by omega)) 0 1)
  exact Quotient.mk_surjective.denseRange.preconnectedSpace continuous_quotient_mk'

include J in
/-- **Remark 5.3, with the dimension.** Let a compact Lie group act smoothly on `Sⁿ`, `n ≥ 1`. The
union `A` of the nonprincipal orbits is the image of a closed manifold of dimension `k` under a
smooth map, for each `k ≥ dim A`: the manifold is a disjoint union of finitely many spheres `Sᵏ`. -/
theorem remark_5_3_dim (hn : 1 ≤ n) {k : ℕ}
    (hk : coveringDim (nonprincipalOrbits G (sphere (0 : V) 1)) ≤ k) :
    ∃ (p : ℕ) (f : Fin p × StandardSphere k → sphere (0 : V) 1),
      letI : ChartedSpace (EuclideanSpace ℝ (Fin 0)) (Fin p) := ChartedSpace.ofDiscreteTopology
      ContMDiff ((𝓡 0).prod (𝓡 k)) (𝓡 n) ∞ f ∧
        range f = (nonprincipalOrbits G (sphere (0 : V) 1) : Set (sphere (0 : V) 1)) :=
  have : FiniteDimensional ℝ V := .of_fact_finrank_eq_succ n
  have := preconnectedSpace_quotient (V := V) (G := G) n hn
  exists_contMDiff_range_eq_nonprincipal J G (𝓡 n) (sphere (0 : V) 1) hk

omit [J.Boundaryless] in
include J in
/-- The union of the nonprincipal orbits of a smooth action of a compact Lie group on `Sⁿ`, `n ≥ 1`,
has dimension less than `n`. -/
theorem coveringDim_nonprincipalOrbits_le (hn : 1 ≤ n) :
    coveringDim (nonprincipalOrbits G (sphere (0 : V) 1)) ≤ (n - 1 : ℕ) := by
  have : FiniteDimensional ℝ V := .of_fact_finrank_eq_succ n
  have := preconnectedSpace_quotient (V := V) (G := G) n hn
  exact coveringDim_le_iff.mpr (hasCoveringDimLE_nonprincipal J G (𝓡 n) (sphere (0 : V) 1)
    (by rw [finrank_euclideanSpace_fin]; omega))

include J in
/-- **Remark 5.3.** For a smooth action of a compact Lie group on `Sⁿ`, `n ≥ 1`, the union of all
nonprincipal orbits is closed and satisfies the condition of Theorem 5.2: it is the image of a
closed manifold of a dimension `k < n` under a smooth map. -/
theorem remark_5_3 (hn : 1 ≤ n) :
    IsClosed (nonprincipalOrbits G (sphere (0 : V) 1) : Set (sphere (0 : V) 1)) ∧
    ∃ k < n, ∃ (p : ℕ) (f : Fin p × StandardSphere k → sphere (0 : V) 1),
      letI : ChartedSpace (EuclideanSpace ℝ (Fin 0)) (Fin p) := ChartedSpace.ofDiscreteTopology
      ContMDiff ((𝓡 0).prod (𝓡 k)) (𝓡 n) ∞ f ∧
        range f = (nonprincipalOrbits G (sphere (0 : V) 1) : Set (sphere (0 : V) 1)) := by
  have : FiniteDimensional ℝ V := .of_fact_finrank_eq_succ n
  have := preconnectedSpace_quotient (V := V) (G := G) n hn
  exact ⟨isClosed_nonprincipal J G (𝓡 n) (sphere (0 : V) 1), n - 1, by omega,
    remark_5_3_dim n J hn (coveringDim_nonprincipalOrbits_le n J hn)⟩

include J in
/-- **Theorem 5.2 for the set of Remark 5.3.** Let a nontrivial compact Lie group `G` of dimension
`m` act smoothly on `Sⁿ`, `n ≥ 1`, such that some isotropy group is trivial, and let `A` be the
union of the nonprincipal orbits. Then `G` acts freely on `Sⁿ ∖ A`, and
`gen(Sⁿ ∖ A) ≥ (n - k) / (1 + m)` for each `k ≥ dim A`. -/
theorem remark_5_3_genus [Nontrivial G] (hn : 1 ≤ n) {x : sphere (0 : V) 1}
    (hx : stabilizer G x = ⊥) {k : ℕ}
    (hk : coveringDim (nonprincipalOrbits G (sphere (0 : V) 1)) ≤ k) :
    IsFreeAction G ↥(nonprincipalOrbits G (sphere (0 : V) 1))ᶜ ∧
      (⌈((n : ℚ) - k) / (1 + finrank ℝ E)⌉₊ : ℕ∞) ≤
        gen G ↥(nonprincipalOrbits G (sphere (0 : V) 1))ᶜ := by
  have : FiniteDimensional ℝ V := .of_fact_finrank_eq_succ n
  have := preconnectedSpace_quotient (V := V) (G := G) n hn
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup J ∞
  have : ContinuousSMul G (sphere (0 : V) 1) :=
    ContMDiffSMul.continuousSMul (I := J) (I' := 𝓡 n) (n := ∞)
  have hfree : IsFreeAction G ↥(nonprincipalOrbits G (sphere (0 : V) 1))ᶜ := by
    intro g y hy
    have hyp : IsPrincipalOrbit G (y : sphere (0 : V) 1) := not_not.mp y.2
    have h := (isPrincipalOrbit_iff_eq (hyp.of_stabilizer_le (hx.trans_le bot_le))
      (hx.trans_le bot_le)).mp hyp
    have hg : g ∈ stabilizer G (y : sphere (0 : V) 1) := congrArg Subtype.val hy
    rw [← h, hx] at hg
    exact hg
  refine ⟨hfree, ?_⟩
  obtain ⟨p, f, hf, hr⟩ := remark_5_3_dim n J hn hk
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 0)) (Fin p) := ChartedSpace.ofDiscreteTopology
  have : IsManifold (𝓡 0) ∞ (Fin p) := .of_discreteTopology _
  have h := theorem_5_2 n J hf _ hr.symm hfree
  simpa [finrank_prod] using h

end KushkuleyBalanov

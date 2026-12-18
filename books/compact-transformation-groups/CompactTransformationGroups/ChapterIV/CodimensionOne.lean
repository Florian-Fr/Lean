module

public import TopComb.CompactLie.LieBridge
public import TopComb.TransformationGroups.CodimensionOneNoncompact

/-!
# Actions with orbits of codimension one: Section IV.8

Statements of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press,
1972), Section IV.8 (pp. 204–206): the discussion of the case `d = n - 1` opening the section
and Theorem IV.8.1.

Encodings. As in Sections IV.3 and IV.4: a compact Lie group `G` (`LieGroup I ∞ G`) acts
continuously and locally smoothly on a topological `n`-manifold `M` (Hausdorff, second countable,
with charts to `ℝⁿ`), with connected orbit space `M* = M/G`; `H` is a principal isotropy group and
`d = dim G/H` is the dimension of the principal orbits, so that `d = n - 1` is `n = d + 1`. `M*`
is a manifold with boundary in the sense of `TopComb.IsManifoldWithBoundaryOfDim`, with boundary
`TopComb.manifoldBoundary`. Equivalence of `G`-spaces is `EquivariantHomeomorph`, `G ×_K V` is
`TopComb.TwistedProduct K V`, and a euclidean space `V` with an orthogonal action of `K` is `ℝᵐ`
with the action `orthogonalOp ρ` of a continuous `ρ : K →* O(m)`. The trivial action of `G` on
`ℝ` in `G/H × ℝ` is written out as the formula `Φ (g q, t) = g Φ (q, t)`. The last assertion of
Theorem IV.8.1 is proved through mod 2 singular homology, whose fundamental class is available
in the lowest universe: the theorem is stated for `G : Type`.
-/

@[expose] public section

open Set MulAction TopComb Topology

open scoped ContDiff

namespace CompactTransformationGroups

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [T2Space M] [SecondCountableTopology M]

section Boundary

variable {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [CompactSpace G] [MulAction G M] [ContinuousSMul G M]

include I

/-- The points of `M*` with a neighbourhood homeomorphic to `ℝ` are dense when `n = d + 1`. -/
private theorem dense_isLocallyEuclideanAt_one (hM : IsLocallySmooth G M)
    [ConnectedSpace (orbitRel.Quotient G M)] {H : Subgroup G} (hH : IsPrincipalIsotropy G M H)
    {d : ℕ} (hd : coveringDim (G ⧸ H) = d) (hn : n = d + 1) :
    Dense {q : orbitRel.Quotient G M | IsLocallyEuclideanAt q 1} := by
  have hG := isFiniteDimRealLieGroup_of_lieGroup I G
  have : Nonempty M := let ⟨q⟩ := (inferInstance : Nonempty (orbitRel.Quotient G M)); ⟨q.out⟩
  have hn' : ∀ x : M, IsLocallyEuclideanAt x n := fun x => by
    simpa using isLocallyEuclideanAt_of_chartedSpace (E := EuclideanSpace ℝ (Fin n)) x
  have := dense_isLocallyEuclideanAt_orbitSpace hG hM hn' hH hd
  rwa [show n - d = 1 by omega] at this

/-- **The orbit space in codimension one** (p. 205, the discussion before Theorem IV.8.1). If
`d = n - 1`, then `M*` is a `1`-manifold, possibly with boundary, and the set `U*` of principal
orbits is exactly the interior of `M*`. -/
theorem remark_IV_8_boundary (hM : IsLocallySmooth G M) [ConnectedSpace (orbitRel.Quotient G M)]
    {H : Subgroup G} (hH : IsPrincipalIsotropy G M H) {d : ℕ} (hd : coveringDim (G ⧸ H) = d)
    (hn : n = d + 1) :
    IsManifoldWithBoundaryOfDim (orbitRel.Quotient G M) 0 ∧
      (manifoldBoundary (orbitRel.Quotient G M) 0)ᶜ =
        Quotient.mk (orbitRel G M) '' {x | IsPrincipalOrbit G x} := by
  have hG := isFiniteDimRealLieGroup_of_lieGroup I G
  obtain ⟨hMB, hB⟩ := isManifoldWithBoundaryOfDim_and_mk_mem_manifoldBoundary_iff hG hM
    (dense_isLocallyEuclideanAt_one I hM hH hd hn)
  refine ⟨hMB, Set.ext fun q => ?_⟩
  induction q using Quotient.inductionOn with | h x => ?_
  rw [mem_compl_iff, hB x, not_not]
  refine ⟨fun hx => ⟨x, hx, rfl⟩, fun ⟨y, hy, hyx⟩ => ?_⟩
  rw [← not_not (a := IsPrincipalOrbit G x), ← hB x, ← hyx, hB y, not_not]
  exact hy

end Boundary

section Theorem

variable {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [CompactSpace G] [MulAction G M] [ContinuousSMul G M]

include I

/-- **Theorem IV.8.1** (p. 205). Suppose that `M` is noncompact and `d = n - 1`. If every orbit
is principal, then `M ≈ G/H × ℝ` with trivial action on `ℝ`. Otherwise, `M` is equivalent to
`G ×_K V`, where `V` is a euclidean space and `K` acts orthogonally on `V` and transitively on the
unit sphere in `V` (here `K = G_{x₀}` for a nonprincipal orbit `G(x₀)`). If `M` is euclidean
space, then `K = G` and `M ≈ V`. -/
theorem theorem_IV_8_1 (hM : IsLocallySmooth G M) [ConnectedSpace (orbitRel.Quotient G M)]
    {H : Subgroup G} (hH : IsPrincipalIsotropy G M H) {d : ℕ} (hd : coveringDim (G ⧸ H) = d)
    (hn : n = d + 1) [NoncompactSpace M] :
    ((∀ x : M, IsPrincipalOrbit G x) →
      ∃ Φ : (G ⧸ H) × ℝ ≃ₜ M, ∀ (g : G) (q : G ⧸ H) (t : ℝ), Φ (g • q, t) = g • Φ (q, t)) ∧
    ((∃ x : M, ¬IsPrincipalOrbit G x) →
      ∃ (x₀ : M) (m : ℕ) (ρ : stabilizer G x₀ →* Matrix.orthogonalGroup (Fin m) ℝ),
        Continuous ρ ∧
        (∀ u w : EuclideanSpace ℝ (Fin m), ‖u‖ = 1 → ‖w‖ = 1 →
          ∃ k : stabilizer G x₀, orthogonalOp ρ k u = w) ∧
        letI := orthogonalMulAction ρ
        Nonempty (EquivariantHomeomorph G
          (TwistedProduct (stabilizer G x₀) (EuclideanSpace ℝ (Fin m))) M) ∧
        (Nonempty (M ≃ₜ EuclideanSpace ℝ (Fin n)) →
          stabilizer G x₀ = ⊤ ∧ ∃ Ψ : M ≃ₜ EuclideanSpace ℝ (Fin m),
            ∀ (g : G) (hg : g ∈ stabilizer G x₀) (x : M),
              Ψ (g • x) = orthogonalOp ρ ⟨g, hg⟩ (Ψ x))) := by
  have hG := isFiniteDimRealLieGroup_of_lieGroup I G
  have := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) M
  have hD := dense_isLocallyEuclideanAt_one I hM hH hd hn
  refine ⟨exists_prod_homeomorph_of_forall_isPrincipalOrbit hG hM hD hH, fun ⟨x₀, hx₀⟩ => ?_⟩
  obtain ⟨m, ρ, hρ, htrans, ⟨Φ⟩⟩ := exists_twistedProduct_of_not_isPrincipalOrbit hG hM hD hH hx₀
  refine ⟨x₀, m, ρ, hρ, htrans, ⟨Φ⟩, fun ⟨Ψ₀⟩ => ?_⟩
  exact eq_top_and_exists_homeomorph_of_euclideanSpace hG
    (isClosed_stabilizer_of_continuousSMul x₀) ρ hρ Φ Ψ₀

end Theorem

end CompactTransformationGroups

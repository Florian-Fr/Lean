module

public import TopComb.CompactLie.LieBridge
public import TopComb.TransformationGroups.LocallySmoothTube
public import TopComb.TransformationGroups.LocallySmoothDifferentiable
public import TopComb.TransformationGroups.LocallySmoothRestrict
public import TopComb.TransformationGroups.LocallySmoothOrbitTypes
public import TopComb.TransformationGroups.LocallySmoothFixed
public import TopComb.TransformationGroups.StationaryFundamentalGroup

/-!
# Locally smooth actions: Section IV.1, Lemma IV.5.1 and Proposition IV.9.1

Statements of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press,
1972): Propositions IV.1.1 and IV.1.2 (pp. 171–173) with the remarks of p. 171 and the remark
after Proposition IV.1.1, Lemma IV.5.1 (p. 190) and Proposition IV.9.1 (p. 215).

Encodings. A compact Lie group is a compact group with a smooth structure `LieGroup I ∞ G`
modelled on a finite-dimensional real space `E`. A `G`-space `X` is locally smooth
(`TopComb.IsLocallySmooth`) if every point `x` has a linear slice: a slice `S` at `x`
(`TopComb.IsSlice`, Definition II.4.1) with a homeomorphism `S ≃ₜ ℝᵐ` carrying the action of `G_x`
to a continuous orthogonal representation `G_x →* O(m)`; the book's definition through linear
tubes is equivalent (`remark_IV_1_linearTube`). Subgroups are closed subgroups. The orbit types
occurring in a set `C` are the values of `TopComb.orbitTypeOf G` on `C`; the fixed set `X^K` with
the action of the normalizer `N(K)` is `TopComb.fixedSubMulAction K X`.
-/

@[expose] public section

open Set MulAction TopComb

open scoped ContDiff Manifold

namespace CompactTransformationGroups

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [CompactSpace G]
  {X : Type*} [TopologicalSpace X] [T1Space X] [MulAction G X] [ContinuousSMul G X]

include I

/-! ### Section IV.1 -/

omit [FiniteDimensional ℝ E] in
/-- **Remark on p. 170–171: linear tubes.** A `G`-space `X` is locally smooth if and only if there
is a linear tube about each orbit: a tube `G ×_K ℝᵐ → X` about the orbit (`TopComb.IsTube`) for a
subgroup `K` acting orthogonally on `ℝᵐ` by a continuous homomorphism `ρ : K →* O(m)`. -/
theorem remark_IV_1_linearTube :
    IsLocallySmooth G X ↔ ∀ x : X, ∃ (K : Subgroup G) (m : ℕ)
      (ρ : K →* Matrix.orthogonalGroup (Fin m) ℝ), Continuous ρ ∧
      letI := orthogonalMulAction ρ
      ∃ φ : TwistedProduct K (EuclideanSpace ℝ (Fin m)) → X, IsTube φ (orbit G x) := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  exact isLocallySmooth_iff_forall_exists_linearTube

/-- **Remark on p. 171: orthogonal actions.** An orthogonal action of a compact Lie group on `ℝⁿ`
is locally smooth (from Corollary II.5.2). -/
theorem remark_IV_1_orthogonal {n : ℕ} (ρ : G →* Matrix.orthogonalGroup (Fin n) ℝ)
    (hρ : Continuous ρ) :
    letI := orthogonalMulAction ρ
    IsLocallySmooth G (EuclideanSpace ℝ (Fin n)) :=
  isLocallySmooth_orthogonalMulAction I ρ hρ

/-- **Remark on p. 171: locally smooth spaces are manifolds.** A locally smooth `G`-space is
locally Euclidean: every point has an open neighborhood homeomorphic to some `ℝⁿ`. -/
theorem remark_IV_1_locallyEuclidean (hX : IsLocallySmooth G X) (x : X) :
    ∃ (U : Set X) (n : ℕ), IsOpen U ∧ x ∈ U ∧ Nonempty (U ≃ₜ EuclideanSpace ℝ (Fin n)) :=
  hX.exists_isOpen_homeomorph (isFiniteDimRealLieGroup_of_lieGroup I G) x

omit [FiniteDimensional ℝ E] [CompactSpace G] [T1Space X] [ContinuousSMul G X] in
/-- **Remark on p. 171: stationary points.** If `X` is locally smooth and `x` is a stationary
point, then a neighborhood of `x` is equivalent to an orthogonal action: there are an open set
`U ∋ x`, a continuous `ρ : G →* O(m)` and a homeomorphism `f : U ≃ₜ ℝᵐ` with `f(x) = 0` carrying
the action of `G` to `ρ` (so `U` is invariant). Under `f`, the fixed set `X^G` corresponds to the
linear subspace of `ρ`-fixed vectors, so `X^G` is a topological submanifold of `X`. -/
theorem remark_IV_1_fixedPoints (hX : IsLocallySmooth G X) {x : X} (hx : ∀ g : G, g • x = x) :
    ∃ (U : Set X) (m : ℕ) (ρ : G →* Matrix.orthogonalGroup (Fin m) ℝ)
      (f : U ≃ₜ EuclideanSpace ℝ (Fin m)), IsOpen U ∧ Continuous ρ ∧
      (∀ (g : G) (v : EuclideanSpace ℝ (Fin m)),
        ((f.symm (orthogonalOp ρ g v) : U) : X) = g • (f.symm v : X)) ∧
      (∃ hxU : x ∈ U, f ⟨x, hxU⟩ = 0) ∧
      ∀ y : U, (∀ g : G, g • (y : X) = y) ↔ ∀ g : G, orthogonalOp ρ g (f y) = f y := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  exact hX.exists_fixedPoints_chart hx

/-- **Proposition IV.1.1** (p. 171). If `X` is a locally smooth `G`-space and `K ⊆ G` is a closed
subgroup, then `X` is locally smooth as a `K`-space. -/
theorem proposition_IV_1_1 (hX : IsLocallySmooth G X) (K : Subgroup G)
    (hK : IsClosed (K : Set G)) : IsLocallySmooth K X :=
  hX.subgroup (isFiniteDimRealLieGroup_of_lieGroup I G) K hK

/-- **Remark after Proposition IV.1.1** (p. 172, proved in Chapter VI). A smooth action of a
compact Lie group on a smooth manifold `M` (Hausdorff, second countable, without boundary) is
locally smooth. -/
theorem remark_IV_1_1 {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
    [FiniteDimensional ℝ EM] {HM : Type*} [TopologicalSpace HM] (IM : ModelWithCorners ℝ EM HM)
    [IM.Boundaryless] (M : Type*) [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
    [T2Space M] [SecondCountableTopology M] [MulAction G M] [ContMDiffSMul I IM ∞ G M] :
    IsLocallySmooth G M :=
  isLocallySmooth_of_contMDiffSMul I IM G M

/-- **Proposition IV.1.2** (p. 173). Let `X` be a locally smooth `G`-space and let `C` be a
compact subset of `X`. Then the orbit types of orbits meeting `C` are finite in number. -/
theorem proposition_IV_1_2 (hX : IsLocallySmooth G X) {C : Set X} (hC : IsCompact C) :
    (orbitTypeOf G '' C).Finite :=
  hX.finite_image_orbitTypeOf (isFiniteDimRealLieGroup_of_lieGroup I G) hC

/-! ### Section IV.5 -/

/-- **Lemma IV.5.1** (p. 190). If `X` is a locally smooth `G`-space and `K ⊆ G` is a closed
subgroup, then the normalizer `N(K)` acts locally smoothly on the fixed set `X^K`. -/
theorem lemma_IV_5_1 (hX : IsLocallySmooth G X) (K : Subgroup G) (hK : IsClosed (K : Set G)) :
    IsLocallySmooth (Subgroup.normalizer (K : Set G)) (fixedSubMulAction K X) :=
  isLocallySmooth_fixedSubMulAction (isFiniteDimRealLieGroup_of_lieGroup I G) hX K hK

omit [FiniteDimensional ℝ E] [ChartedSpace H G] [LieGroup I ∞ G] [CompactSpace G] [T1Space X]

omit I

/-! ### Section IV.9 -/

/-- **Proposition IV.9.1** (p. 215). Let `G` be an arcwise connected group acting on a space `X`
and let `K ⊆ G` have a stationary point `x ∈ X`. Then the action of `K` on `π₁(X, x)` is an
action by inner automorphisms: each `k ∈ K` induces on `π₁(X, x)` the conjugation by some
`c ∈ π₁(X, x)`. -/
theorem proposition_IV_9_1 [PathConnectedSpace G] (K : Subgroup G) {x : X}
    (hx : ∀ k ∈ K, k • x = x) (k : G) (hk : k ∈ K) :
    ∃ c : FundamentalGroup X x, ∀ γ : FundamentalGroup X x,
      FundamentalGroup.mapOfEq ⟨(k • ·), continuous_const_smul k⟩ (hx k hk) γ = c * γ * c⁻¹ :=
  exists_mapOfEq_smul_eq_conj (hx k hk)

end CompactTransformationGroups

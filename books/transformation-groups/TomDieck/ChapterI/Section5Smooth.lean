module

public import TopComb.TransformationGroups.SmoothActions.DimensionBound
public import TopComb.TransformationGroups.SmoothActions.OrbitDimension
public import TopComb.TransformationGroups.SmoothActions.SingularStrata

/-!
# Chapter I, Section 5: the smooth slice theorem and its consequences

Statements of Section 5 of Chapter I of T. tom Dieck, *Transformation Groups* (pp. 39–44), about
smooth actions of compact Lie groups: orbits are submanifolds (5.4), the slice theorem (5.6), the
orbit bundles `M_(H)` (5.13), singular orbits (5.15), and the dimension of a group that acts
effectively (5.17).

A Lie group is Mathlib's `LieGroup I ∞ G` for a model with corners `I` on a finite-dimensional real
space `E`, with `I` boundaryless, so that `dim G = finrank ℝ E`; a compact Lie group adds
`CompactSpace G`. A differentiable `G`-manifold is a boundaryless Hausdorff second countable smooth
manifold `M` (`IsManifold IM ∞ M`) of dimension `finrank ℝ EM` with a smooth action
(`ContMDiffSMul I IM ∞ G M`).

* Representations `V` of a closed subgroup `H` are finite-dimensional real spaces with a continuous
  linear action. `G ×_H V` is `TopComb.TwistedProduct H V` with the smooth structure
  `TopComb.TwistedProduct.smoothChartedSpace` of the quotient of `G × V` by the free action of `H`,
  for which `G × V → G ×_H V` is a submersion (p. 40, by (5.2)).
* `TopComb.pointsOfType G H` is the set `M_(H)` of the points whose isotropy group is conjugate to
  `H`; `TopComb.IsSmoothSubmanifold` is the notion of a submanifold whose components may have
  different dimensions: near each of its points the set is a linear subspace in a suitable smooth
  chart, and `TopComb.IsSubmanifoldAt IM A x d` says that near `x` it has dimension `d`.
* `TopComb.IsPrincipalOrbit G x` says that `G_x` is subconjugate to all isotropy groups, that is,
  `(G_x)` is the isotropy type of (5.14).
-/

@[expose] public section

noncomputable section

open Set Topology MulAction TopComb Manifold Module

open scoped ContDiff Manifold

namespace TomDieck

open TopComb.TwistedProduct

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {HG : Type*} [TopologicalSpace HG] (I : ModelWithCorners ℝ E HG) [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace HG G] [Group G] [LieGroup I ∞ G]
  [CompactSpace G]

section TwistedProducts

variable [T2Space G] {H : Subgroup G} (hH : IsClosed (H : Set G))
  (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [DistribMulAction H V] [SMulCommClass H ℝ V] [ContinuousSMul H V]

/-- **The manifold `G ×_H V`** (p. 40). Let `H` be a closed subgroup of the compact Lie group `G`
and `V` an `H`-representation space. Then `G ×_H V` is a smooth manifold for which
`G × V → G ×_H V` is a submersion, `G` acts smoothly on it, and `G ×_H V → G/H` is a smooth
`G`-map, whose fibre over `eH` is `{[e, v] | v ∈ V}`. Its dimension is `dim G + dim V - dim H`. -/
theorem twistedProduct_smooth :
    letI := smoothChartedSpace I (isSmoothSubgroupAction_linear I hH V)
    letI := Subgroup.quotientChartedSpaceOfIsClosed I hH
    IsManifold 𝓘(ℝ, SmoothModelSpace I H V) ∞ (TwistedProduct H V) ∧
      IsSubmersion (I.prod 𝓘(ℝ, V)) 𝓘(ℝ, SmoothModelSpace I H V) ∞
        (mk' : G × V → TwistedProduct H V) ∧
      ContMDiffSMul I 𝓘(ℝ, SmoothModelSpace I H V) ∞ G (TwistedProduct H V) ∧
      ContMDiff 𝓘(ℝ, SmoothModelSpace I H V) 𝓘(ℝ, Subgroup.QuotientModelSpace I H) ∞
        (twistedProj : TwistedProduct H V → G ⧸ H) ∧
      (∀ (g : G) (z : TwistedProduct H V), twistedProj (g • z) = g • twistedProj z) ∧
      (∀ z : TwistedProduct H V, twistedProj z = ((1 : G) : G ⧸ H) ↔ ∃ v, z = mk 1 v) ∧
      finrank ℝ (SmoothModelSpace I H V) + finrank ℝ (SubgroupModelSpace I H) =
        finrank ℝ E + finrank ℝ V :=
  letI := smoothChartedSpace I (isSmoothSubgroupAction_linear I hH V)
  letI := Subgroup.quotientChartedSpaceOfIsClosed I hH
  have hV := isSmoothSubgroupAction_linear I hH V
  ⟨isManifold_smooth I hV, isSubmersion_mk' I hV, contMDiffSMul_smooth I hV,
    (isSubmersion_twistedProj I hV).contMDiff, twistedProj_smul, twistedProj_eq_one_iff,
    finrank_smoothModelSpace_add I hH⟩

end TwistedProducts

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] (IM : ModelWithCorners ℝ EM HM) [IM.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  [T2Space M] [MulAction G M] [ContMDiffSMul I IM ∞ G M]

/-- **Proposition I.(5.4)** (p. 39). Let `G` be a compact Lie group and `M` a `G`-manifold. For each
`x ∈ M` the map `α_x : G/G_x → M`, `g G_x ↦ g x`, is an embedding of smooth manifolds. It is
equivariant and its image is the orbit `G x`, so the orbit is a submanifold that is
`G`-diffeomorphic to `G/G_x`. -/
theorem proposition_I_5_4 (x : M) :
    letI := Subgroup.quotientChartedSpaceOfIsClosed I
      (isClosed_stabilizer_of_contMDiffSMul I IM (G := G) x)
    IsSmoothEmbedding 𝓘(ℝ, Subgroup.QuotientModelSpace I (stabilizer G x)) IM ∞
        (ofQuotientStabilizer G x) ∧
      (∀ (g : G) (q : G ⧸ stabilizer G x),
        ofQuotientStabilizer G x (g • q) = g • ofQuotientStabilizer G x q) ∧
      range (ofQuotientStabilizer G x) = orbit G x :=
  ⟨isSmoothEmbedding_ofQuotientStabilizer I IM x, (ofQuotientStabilizer_smul_and_range x).1,
    (ofQuotientStabilizer_smul_and_range x).2⟩

section Slices

variable [T2Space G]

variable (G) in
/-- A `G`-diffeomorphism of `G ×_H V`, `H = G_m`, onto an open subset of `M` with `[g, 0] ↦ g m`,
for a representation `V` of `H`: the data of Theorem I.(5.6) (p. 40). -/
def IsSliceRepresentation (m : M) (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [DistribMulAction (stabilizer G m) V]
    [SMulCommClass (stabilizer G m) ℝ V] [ContinuousSMul (stabilizer G m) V] : Prop :=
  letI := smoothChartedSpace I (isSmoothSubgroupAction_linear I
    (isClosed_stabilizer_of_contMDiffSMul I IM (G := G) m) V)
  ∃ (U : TopologicalSpace.Opens M)
    (φ : TwistedProduct (stabilizer G m) V ≃ₘ^∞⟮𝓘(ℝ, SmoothModelSpace I (stabilizer G m) V), IM⟯ U),
    (∀ (g : G) (z : TwistedProduct (stabilizer G m) V), (φ (g • z) : M) = g • (φ z : M)) ∧
      ∀ g : G, (φ (mk g 0) : M) = g • m

variable [SecondCountableTopology M]

variable (G) in
/-- **Theorem I.(5.6)** (p. 40), existence. Let `G` be a compact Lie group and `M` a differentiable
`G`-manifold. For `m ∈ M` and `H = G_m` there are an `H`-representation `V`, which may be taken to
be an orthogonal representation `ρ` on some `ℝᵈ`, and a `G`-diffeomorphism `φ : G ×_H V → M` onto
an open neighbourhood of `G m` such that `φ[g, 0] = g m`. -/
theorem theorem_I_5_6 (m : M) :
    ∃ (d : ℕ) (ρ : stabilizer G m →* Matrix.orthogonalGroup (Fin d) ℝ) (hρ : Continuous ρ),
      letI := orthogonalDistribMulAction ρ
      haveI := smulCommClass_orthogonalDistribMulAction ρ
      haveI : ContinuousSMul (stabilizer G m) (EuclideanSpace ℝ (Fin d)) :=
        continuousSMul_orthogonalMulAction ρ hρ
      IsSliceRepresentation I G IM m (EuclideanSpace ℝ (Fin d)) := by
  obtain ⟨d, ρ, hρ, φ, hφ, h0⟩ := exists_isSmoothTube I IM (G := G) m
  refine ⟨d, ρ, hρ, ?_⟩
  let _ := orthogonalDistribMulAction ρ
  obtain ⟨Φ, hΦ⟩ := hφ.exists_diffeomorph
  refine ⟨hφ.image, Φ, fun g z ↦ ?_, fun g ↦ ?_⟩
  · rw [hΦ, hΦ, hφ.equivariant]
  · rw [hΦ, hφ.apply_mk, h0]

variable {I IM}

omit [SecondCountableTopology M] in
/-- **Theorem I.(5.6)** (p. 40), uniqueness. If `V` and `W` are representations of `H = G_m` for
which there are `G`-diffeomorphisms `G ×_H V → M` and `G ×_H W → M` onto open neighbourhoods of
`G m` with `[g, 0] ↦ g m`, then `V` and `W` are isomorphic representations. -/
theorem theorem_I_5_6_unique {m : M} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [DistribMulAction (stabilizer G m) V]
    [SMulCommClass (stabilizer G m) ℝ V] [ContinuousSMul (stabilizer G m) V]
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] [DistribMulAction (stabilizer G m) W]
    [SMulCommClass (stabilizer G m) ℝ W] [ContinuousSMul (stabilizer G m) W]
    (hV : IsSliceRepresentation I G IM m V) (hW : IsSliceRepresentation I G IM m W) :
    ∃ e : V ≃L[ℝ] W, ∀ (h : stabilizer G m) (v : V), e (h • v) = h • e v := by
  obtain ⟨U, φ, hφ, hφ0⟩ := hV
  obtain ⟨U', ψ, hψ, hψ0⟩ := hW
  exact (isSmoothTube_of_diffeomorph I IM U φ hφ).exists_equivariant_equiv
    ((hφ0 1).trans (one_smul G m)) (isSmoothTube_of_diffeomorph I IM U' ψ hψ)
    ((hψ0 1).trans (one_smul G m))

omit [SecondCountableTopology M] in
/-- **The slice representation** (p. 40; p. 70: `S_x = T_x M / T_x(G x)`). The representation `V` of
Theorem I.(5.6) is isomorphic to the representation of `H = G_m` on the quotient
`T_m M / T_m(G m)` (`Manifold.OrbitNormalSpace`) by the differentials of `y ↦ h y`. -/
theorem theorem_I_5_6_sliceRepresentation {m : M} {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] [DistribMulAction (stabilizer G m) V]
    [SMulCommClass (stabilizer G m) ℝ V] [ContinuousSMul (stabilizer G m) V]
    (hV : IsSliceRepresentation I G IM m V) :
    ∃ e : V ≃L[ℝ] OrbitNormalSpace I IM G m,
      ∀ (h : stabilizer G m) (v : V), e (h • v) = h • e v := by
  obtain ⟨U, φ, hφ, hφ0⟩ := hV
  obtain ⟨e, -, he⟩ := (isSmoothTube_of_diffeomorph I IM U φ hφ).exists_equiv_orbitNormalSpace
    ((hφ0 1).trans (one_smul G m))
  exact ⟨e, he⟩

omit [SecondCountableTopology M] in
/-- **The tangential representation** (p. 40, after Theorem I.(5.6)). If `m ∈ M^G`, then the slice
representation `V` is isomorphic to `T_m M`, on which `g ∈ G = G_m` acts by the differential of
`y ↦ g y`. -/
theorem theorem_I_5_6_tangentialRepresentation {m : M} (hm : m ∈ fixedPoints G M) {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [DistribMulAction (stabilizer G m) V] [SMulCommClass (stabilizer G m) ℝ V]
    [ContinuousSMul (stabilizer G m) V] (hV : IsSliceRepresentation I G IM m V) :
    ∃ e : V ≃L[ℝ] TangentSpace IM m, ∀ (h : stabilizer G m) (v : V),
      (e (h • v) : EM) = mfderiv IM IM (fun y : M ↦ (h : G) • y) m (e v) := by
  obtain ⟨U, φ, hφ, hφ0⟩ := hV
  obtain ⟨e, -, he⟩ := (isSmoothTube_of_diffeomorph I IM U φ hφ).exists_equiv_tangentSpace hm
    ((hφ0 1).trans (one_smul G m))
  exact ⟨e, fun h v ↦ (he h v).trans (isotropyTangentRepresentation_apply_eq_mfderiv I IM G m h _)⟩

end Slices

section Strata

variable [SecondCountableTopology M]

include I

/-- **Proposition I.(5.13)** (p. 42). Let `G` be a compact Lie group and `M` a differentiable
`G`-manifold. For every subgroup `H` of `G`, in particular for every isotropy group of `M`, the set
`M_(H)` of the `x ∈ M` for which `G_x` is conjugate to `H` is a submanifold of `M`, which may have
components of different dimension. -/
theorem proposition_I_5_13 (H : Subgroup G) :
    IsSmoothSubmanifold IM
      {x : M | ∃ a : G, H.map (MulAut.conj a).toMonoidHom = stabilizer G x} := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  have h : {x : M | ∃ a : G, H.map (MulAut.conj a).toMonoidHom = stabilizer G x} =
      pointsOfType G H := by
    ext x
    exact orbitType_mk_eq_mk_iff.symm.trans eq_comm
  rw [h]
  exact isSmoothSubmanifold_pointsOfType I IM H

/-- **After Proposition I.(5.13)** (p. 42). The fixed point set `M^G` is a closed submanifold. -/
theorem proposition_I_5_13_fixedPoints :
    IsClosed (fixedPoints G M) ∧ IsSmoothSubmanifold IM (fixedPoints G M) :=
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  ⟨isClosed_fixedPoints_of_contMDiffSMul I IM, isSmoothSubmanifold_fixedPoints I IM⟩

include IM

/-- **Proposition I.(5.15)** (p. 43). Suppose `M/G` is connected. If the orbit `G y ≅ G/U`,
`U = G_y`, is singular, that is, if its dimension `dim G/U` is less than the dimension of a
principal orbit `G z`, then `M_(U)` has codimension at least two in `M`: at each of its points `x`,
the dimension `d` of the submanifold `M_(U)` satisfies `d + 2 ≤ dim M`. -/
theorem proposition_I_5_15 [ConnectedSpace (orbitRel.Quotient G M)] {y z : M}
    (hz : IsPrincipalOrbit G z)
    (hy : finrank ℝ (Subgroup.QuotientModelSpace I (stabilizer G y)) <
      finrank ℝ (Subgroup.QuotientModelSpace I (stabilizer G z)))
    {x : M} (hx : x ∈ pointsOfType G (stabilizer G y)) {d : ℕ}
    (hd : IsSubmanifoldAt IM (pointsOfType G (stabilizer G y)) x d) : d + 2 ≤ finrank ℝ EM := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  have hs : IsSingularOrbit G x :=
    ((isSingularOrbit_iff_finrank_lt I IM hz).2 hy).of_mem_pointsOfType I IM hx
  rw [pointsOfType_eq_of_mem hx] at hd
  exact add_two_le_of_isSingularOrbit I IM hs hd

omit [I.Boundaryless] in
/-- **Proposition I.(5.17)** (p. 44). Let the compact Lie group `G` act differentiably and
effectively on the connected `n`-dimensional manifold `M`. Then `dim G ≤ n (n + 1) / 2`. -/
theorem proposition_I_5_17 [ConnectedSpace M] [FaithfulSMul G M] {n : ℕ} (hn : finrank ℝ EM = n) :
    finrank ℝ E ≤ n * (n + 1) / 2 := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  subst hn
  exact finrank_le_of_faithfulSMul I IM (G := G) (M := M)

end Strata

end TomDieck

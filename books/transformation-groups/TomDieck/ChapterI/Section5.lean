module

public import TauCeti.Geometry.Lie.Subgroup.Quotient
public import TauCeti.Geometry.Manifold.GroupAction.Quotient
public import TauCeti.Geometry.Manifold.Submersion.Basic
public import TopComb.CompactLie.LieBridge
public import TopComb.CompactLie.Stabilizer
public import TopComb.TransformationGroups.SliceTheorem
public import TopComb.TransformationGroups.LocallySmoothDifferentiable
public import TopComb.TransformationGroups.LocallySmoothOrbitTypes
public import TopComb.TransformationGroups.PrincipalOrbit

/-!
# Chapter I, Section 5: differentiable manifolds, tubes and slices

Statements of Section 5 of Chapter I of T. tom Dieck, *Transformation Groups* (pp. 38–43) that
follow from the smooth and locally smooth theory in TauCeti and the shared library. A Lie group is
Mathlib's `LieGroup I ∞ G` for a model with corners `I` on a finite-dimensional real space; a
compact Lie group adds `CompactSpace G`. A smooth `G`-manifold is a boundaryless Hausdorff second
countable smooth manifold `M` (`IsManifold IM ∞ M`) with a smooth action
(`ContMDiffSMul I IM ∞ G M`). The orbit type of `x` is `TopComb.orbitTypeOf G x`, the conjugacy
class of `G_x`; `TopComb.pointsOfType G H` is the orbit bundle `M_(H)`.

A tube about the orbit `G x` (p. 40) is `TopComb.IsTube`: an equivariant open embedding of a twisted
product `G ×_{G_x} S` onto an invariant neighbourhood of the orbit, which sends `[e, s]` to `s`.
The book's tube, an open invariant set `U ∋ x` with a `G`-map `U → G/G_x`, comes from it by
composing the inverse with the projection `G ×_{G_x} S → G/G_x`.
-/

@[expose] public section

open Set Topology MulAction TopComb Manifold Pointwise

open scoped ContDiff Manifold

namespace TomDieck

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {MG : Type*} [TopologicalSpace MG] (I : ModelWithCorners ℝ E MG)
  {G : Type*} [TopologicalSpace G] [ChartedSpace MG G] [Group G] [LieGroup I ∞ G]

include I

section FreeQuotient

variable
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] (IM : ModelWithCorners ℝ EM HM) [IM.Boundaryless]
  (M : Type*) [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M] [MulAction G M]
  [ContMDiffSMul I IM ∞ G M] [ProperSMul G M] [IsCancelSMul G M]

/-- **Proposition I.(5.2)** (pp. 38–39), existence. Let the Lie group `G` act smoothly, freely
and properly on the (boundaryless) manifold `M`. The orbit space `M/G` has a smooth manifold
structure (`ProperSMul.orbitRelQuotientChartedSpace`, by slice charts) for which the orbit map
`M → M/G` is a submersion. -/
theorem proposition_I_5_2 :
    letI := ProperSMul.orbitRelQuotientChartedSpace I G IM M
    IsManifold 𝓘(ℝ, ProperSMul.QuotientModelSpace E EM) ∞ (orbitRel.Quotient G M) ∧
      IsSubmersion IM 𝓘(ℝ, ProperSMul.QuotientModelSpace E EM) ∞
        (Quotient.mk (orbitRel G M)) :=
  letI := ProperSMul.orbitRelQuotientChartedSpace I G IM M
  ⟨ProperSMul.instIsManifoldOrbitRelQuotient, ProperSMul.isSubmersion_quotientMk⟩

/-- **Proposition I.(5.2)** (pp. 38–39), uniqueness. Any smooth manifold structure on `M/G` for
which `M → M/G` is a submersion agrees with the one of `proposition_I_5_2`: the identity of `M/G`
is smooth in both directions. -/
theorem proposition_I_5_2_unique {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E'']
    {H'' : Type*} [TopologicalSpace H''] (J : ModelWithCorners ℝ E'' H'')
    [ChartedSpace H'' (orbitRel.Quotient G M)] [IsManifold J ∞ (orbitRel.Quotient G M)]
    (hJ : IsSubmersion IM J ∞ (Quotient.mk (orbitRel G M))) :
    letI := ProperSMul.orbitRelQuotientChartedSpace I G IM M
    ContMDiff 𝓘(ℝ, ProperSMul.QuotientModelSpace E EM) J ∞ (id : orbitRel.Quotient G M → _) ∧
      ContMDiff J 𝓘(ℝ, ProperSMul.QuotientModelSpace E EM) ∞
        (id : orbitRel.Quotient G M → _) := by
  let := ProperSMul.orbitRelQuotientChartedSpace I G IM M
  have hsurj : Function.Surjective (Quotient.mk (orbitRel G M)) := Quotient.mk_surjective
  have h1 : IsSubmersion IM 𝓘(ℝ, ProperSMul.QuotientModelSpace E EM) ∞
      (Quotient.mk (orbitRel G M)) := ProperSMul.isSubmersion_quotientMk
  exact ⟨(h1.contMDiff_comp_iff hsurj le_rfl).1 hJ.contMDiff,
    (hJ.contMDiff_comp_iff hsurj le_rfl).1 h1.contMDiff⟩

end FreeQuotient

/-- **Proposition I.(5.3)** (p. 39). For a closed subgroup `K` of a Lie group `G`, the homogeneous
space `G ⧸ K` has a smooth structure for which `G → G ⧸ K` is a submersion and the action of `G`
is smooth. (The book uses the right coset space `K \ G`; here `G ⧸ K` with its left action.) -/
theorem proposition_I_5_3 [I.Boundaryless] (K : Subgroup G) (hK : IsClosed (K : Set G)) :
    letI := Subgroup.quotientChartedSpaceOfIsClosed I hK
    IsManifold 𝓘(ℝ, Subgroup.QuotientModelSpace I K) ∞ (G ⧸ K) ∧
      IsSubmersion I 𝓘(ℝ, Subgroup.QuotientModelSpace I K) ∞ (QuotientGroup.mk : G → G ⧸ K) ∧
      ContMDiffSMul I 𝓘(ℝ, Subgroup.QuotientModelSpace I K) ∞ G (G ⧸ K) :=
  ⟨Subgroup.isManifold_quotientOfIsClosed hK, Subgroup.isSubmersion_quotientMk hK,
    Subgroup.contMDiffSMul_quotientOfIsClosed hK⟩

/-- **Theorem I.(5.5)** (p. 40). For a compact Lie group `G` and a closed subgroup `H`, there is a
(orthogonal) representation `ρ : G → O(m)` and a vector `v` whose isotropy group is `H`. -/
theorem theorem_I_5_5 [CompactSpace G] (H : Subgroup G) (hH : IsClosed (H : Set G)) :
    ∃ (m : ℕ) (ρ : G →* Matrix.orthogonalGroup (Fin m) ℝ) (v : EuclideanSpace ℝ (Fin m)),
      Continuous ρ ∧
        {g : G | Matrix.toEuclideanLin (ρ g : Matrix (Fin m) (Fin m) ℝ) v = v} = H :=
  exists_orthogonalHom_stabilizer_eq_of_lieGroup I H hH

/-- **Theorem I.(5.7)** (p. 40). Let `G` be a compact Lie group and `X` a completely regular
(Hausdorff) `G`-space. Then there is a tube about every orbit `G x`, with slice an invariant set
of the isotropy group `G_x`. -/
theorem theorem_I_5_7 [CompactSpace G] {X : Type*} [TopologicalSpace X] [CompletelyRegularSpace X]
    [T2Space X] [MulAction G X] [ContinuousSMul G X] (x : X) :
    ∃ T : SubMulAction (stabilizer G x) X, IsTube (TwistedProduct.twistedSMul T) (orbit G x) :=
  exists_isTube_of_lieGroup I x

/-- **Theorem I.(5.9)** (p. 41). Let `H` be a closed subgroup of the compact Lie group `G` and `U`
a neighbourhood of `e`. There is a neighbourhood `V ⊆ U` of `e` such that every subgroup
`K ⊆ V H` is conjugate by some `u ∈ U` into `H`: `u⁻¹ K u ⊆ H`. -/
theorem theorem_I_5_9 [CompactSpace G] (H : Subgroup G) (hH : IsClosed (H : Set G)) :
    ∀ U ∈ 𝓝 (1 : G), ∃ V ∈ 𝓝 (1 : G), V ⊆ U ∧ ∀ K : Subgroup G,
      (K : Set G) ⊆ V * (H : Set G) → ∃ u ∈ U, K.map (MulAut.conj u⁻¹).toMonoidHom ≤ H :=
  subconjugateNear_of_lieGroup I H hH

/-- **Proposition I.(5.10)** (p. 41). For closed subgroups `K ⊆ H` of the compact Lie group `G`,
the normalizer `N K` has finitely many orbits on `(G/H)^K` (these are the orbits of `N K / K`). -/
theorem proposition_I_5_10 [CompactSpace G] {K H : Subgroup G} (hK : IsClosed (K : Set G))
    (hH : IsClosed (H : Set G)) (_hKH : K ≤ H) :
    Finite (orbitRel.Quotient (Subgroup.normalizer (K : Set G)) (fixedPointsNormalizer K H)) :=
  finite_orbitRel_fixedPointsNormalizer_of_lieGroup I hK hH

section Manifolds

variable [CompactSpace G]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] (IM : ModelWithCorners ℝ EM HM) [IM.Boundaryless]
  (M : Type*) [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  [T2Space M] [SecondCountableTopology M] [MulAction G M] [ContMDiffSMul I IM ∞ G M]

include IM

/-- **Theorem I.(5.11)** (p. 42). A compact smooth `G`-manifold, `G` a compact Lie group, has
finitely many orbit types. -/
theorem theorem_I_5_11 [CompactSpace M] : (orbitTypeOf G '' (univ : Set M)).Finite := by
  have : ContinuousSMul G M := ContMDiffSMul.continuousSMul (I := I) (I' := IM) ∞
  exact (isLocallySmooth_of_contMDiffSMul I IM G M).finite_image_orbitTypeOf
    (isFiniteDimRealLieGroup_of_lieGroup I G) isCompact_univ

/-- **Theorem I.(5.14)** (p. 42). Let `M` be a nonempty smooth `G`-manifold, `G` a compact Lie
group, with `M/G` connected. There is a principal orbit type `(H)`: `H` is an isotropy group and
a conjugate of `H` lies in every isotropy group (so `M^H` meets every orbit); the orbit bundle
`M_(H)` is open and dense in `M`, and `M_(H)/G` is connected. -/
theorem theorem_I_5_14 [Nonempty M] [PreconnectedSpace (orbitRel.Quotient G M)] :
    ∃ H : Subgroup G, IsPrincipalIsotropy G M H ∧ IsOpen (pointsOfType G H : Set M) ∧
      Dense (pointsOfType G H : Set M) ∧
      IsConnected (Quotient.mk (orbitRel G M) '' pointsOfType G H) := by
  have : ContinuousSMul G M := ContMDiffSMul.continuousSMul (I := I) (I' := IM) ∞
  exact exists_isPrincipalIsotropy_of_isLocallySmooth (isFiniteDimRealLieGroup_of_lieGroup I G)
    (isLocallySmooth_of_contMDiffSMul I IM G M)

end Manifolds

end TomDieck

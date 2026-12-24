module

public import CompactTransformationGroups.Basic
public import TopComb.TransformationGroups.SmoothSpecial.RigidOrthogonal
public import TopComb.TransformationGroups.SmoothSpecial.SmoothClassification
public import TopComb.TransformationGroups.SmoothSpecial.SmoothTranslation

/-!
# Smooth special `G`-manifolds

Statements of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press,
1972), Section VI.6: the smooth structure of the orbit space (p. 327), Theorem VI.6.2 (p. 331),
Theorem VI.6.3 (p. 331) and Theorem VI.6.4 (p. 332).

Encodings. A compact Lie group is a compact Hausdorff group with a smooth structure
`LieGroup I ∞ G` modelled without boundary on a finite-dimensional real space, and a smooth action
on a smooth manifold `M` (Hausdorff with a countable base, without boundary) is
`ContMDiffSMul I IM ∞ G M`. The manifold `X` with boundary has dimension `m + 1` and is modelled on
the half space `EuclideanHalfSpace (m + 1)`.

* `TopComb.IsSpecialManifold I G IM M m`: near every orbit there is only one orbit type, or the
  orbit has a smooth tube `G ×_K (ℝⁿ × ℝᵐ)`, where `K` acts trivially on `ℝᵐ` and by a
  representation `ρ : K → O(n)`, `n ≥ 1`, that is transitive on the unit sphere of `ℝⁿ`.
* `TopComb.IsLinearSpecialManifold`: moreover the maps `ρ(k) v ↦ ρ(s⁻¹ k s) v` of the unit spheres,
  for `s ∈ N(H) ∩ N(K)` and `H = K_v`, are linear. By `condition_VI_6_iff` this is the assumption of
  p. 326 that `N(H) ∩ N(K)` acts smoothly from the right on `G ×_K ℝⁿ`.
* `TopComb.IsRigidSpecialManifold`: moreover the pairs `(K, H)` are rigid
  (`TopComb.IsRigidPair`): if `ρ, ρ'` are representations of `K` that are transitive on the unit
  spheres, and `v, v'` are unit vectors with `K_v = K_{v'} = H`, then `ρ(k) v ↦ ρ'(k) v'` is linear.
* `TopComb.IsSmoothOrbitMap G IM (𝓡∂ (m + 1)) φ`: the map `φ : M → X` induces a homeomorphism
  `M/G ≅ X`, and a function on an open subset of `X` is smooth if and only if its composite with `φ`
  is smooth, that is, `M/G → X` is a diffeomorphism.
* `TopComb.IsRigidTopologicalSpecial I G φ m`: special topological `G`-manifolds over `X` (p. 331),
  whose local smooth models have rigid pairs.
-/

@[expose] public section

noncomputable section

open Set Function MulAction TopComb Manifold Topology

open scoped ContDiff Manifold

namespace CompactTransformationGroups

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {HG : Type*} [TopologicalSpace HG] (I : ModelWithCorners ℝ E HG) [I.Boundaryless]
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup I ∞ G]
  [T2Space G] [CompactSpace G]

/-- **The assumption of p. 326.** Let `ρ : K → O(n)` be transitive on the unit sphere, let `v` be a
unit vector and `H = K_v`. All right translations of the disk bundle `G ×_K Dⁿ` by elements of
`N(H) ∩ N(K)` are smooth if and only if the maps `ρ(k) v ↦ ρ(s⁻¹ k s) v` of the unit sphere are
linear. -/
theorem condition_VI_6_iff {H K : Subgroup G} (hK : IsClosed (K : Set G)) {n : ℕ}
    (ρ : K →* Matrix.orthogonalGroup (Fin n) ℝ) (hρ : Continuous ρ)
    {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ = 1)
    (hH : ∀ k : K, orthogonalOp ρ k v = v ↔ (k : G) ∈ H) (ht : IsSphereTransitive ρ)
    (hHK : H ≤ K) :
    letI := orthogonalDistribMulAction ρ
    haveI := smulCommClass_orthogonalDistribMulAction ρ
    (∀ s : ↥(Subgroup.normalizer (H : Set G) ⊓ Subgroup.normalizer (K : Set G)),
        IsSmoothDiskBundleMap I hK ρ hρ (diskTranslation s (norm_orthogonalMulAction_smul ρ) hv hH
          fun u hu ↦ ht v u hv hu)) ↔ HasLinearConjugations K H v :=
  (hasLinearConjugations_iff I hK ρ hρ hv hH ht hHK).symm

section Smooth

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM} [IM.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M] [T2Space M]
  [SecondCountableTopology M] [MulAction G M] [ContMDiffSMul I IM ∞ G M]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN} [IN.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [IsManifold IN ∞ N] [T2Space N]
  [SecondCountableTopology N] [MulAction G N] [ContMDiffSMul I IN ∞ G N]
  {X : Type*} [TopologicalSpace X] {φ : M → X} {ψ : N → X} {m : ℕ}

variable {I} in
/-- **The orbit space of a special `G`-manifold** (p. 327). If `φ : M → X` induces a homeomorphism
of `M/G` with `X`, then `X` has a structure of a smooth `(m + 1)`-manifold with boundary whose
smooth functions are the functions with smooth composite with `φ`. -/
theorem orbitSpace_VI_6 (hM : IsSpecialManifold I G IM M m) (hφ : IsOrbitMap G φ) :
    ∃ _ : ChartedSpace (EuclideanHalfSpace (m + 1)) X,
      IsManifold (𝓡∂ (m + 1)) ∞ X ∧ IsSmoothOrbitMap G IM (𝓡∂ (m + 1)) φ :=
  hM.exists_isSmoothOrbitMap hφ

variable [T2Space X] [ChartedSpace (EuclideanHalfSpace (m + 1)) X] [IsManifold (𝓡∂ (m + 1)) ∞ X]

variable {I} in
/-- **Theorem VI.6.3** (p. 331), uniqueness. Let `M` and `N` be smooth special `G`-manifolds over
the smooth manifold `X` with boundary, where the pairs `(K, H)` of `M` are rigid. If there is an
equivariant homeomorphism `h : M → N` over `X`, then there is an equivariant diffeomorphism
`h' : M → N` over `X`, which is isotopic over `X` to `h`. For two smooth structures on the same
topological `G`-space over `X`, with `h` the identity, this is the uniqueness of the smooth
structure up to equivariant diffeomorphism over `X`. -/
theorem theorem_VI_6_3_unique (hM : IsRigidSpecialManifold I G IM M m)
    (hN : IsSpecialManifold I G IN N m) (hφ : IsSmoothOrbitMap G IM (𝓡∂ (m + 1)) φ)
    (hψ : IsSmoothOrbitMap G IN (𝓡∂ (m + 1)) ψ) {h : M → N} (hh : IsHomeoOver G φ ψ h) :
    ∃ h' : M → N, IsDiffeoOver G IM IN φ ψ h' ∧ IsIsotopicOver G φ ψ h' h :=
  hM.exists_isDiffeoOver hN hφ hψ hh

variable {I} in
/-- **Theorem VI.6.4** (p. 332). If `M` is a smooth special `G`-manifold over `X`, with the
assumption of p. 326, then the forgetful map `π₀Diffeo_X^G(M) → π₀Homeo_X^G(M)`, from the smooth
isotopy classes over `X` of smooth self-equivalences of `M` over `X` to the isotopy classes over `X`
of self-equivalences of `M` over `X`, is a one-one correspondence. -/
theorem theorem_VI_6_4 (hM : IsLinearSpecialManifold I G IM M m)
    (hφ : IsSmoothOrbitMap G IM (𝓡∂ (m + 1)) φ) : Bijective (forgetSmooth G IM φ) :=
  hM.bijective_forgetSmooth hφ

end Smooth

section Topological

variable {X : Type*} [TopologicalSpace X] [T2Space X] {m : ℕ}
  [ChartedSpace (EuclideanHalfSpace (m + 1)) X] [IsManifold (𝓡∂ (m + 1)) ∞ X]

variable (G X m) in
/-- **Theorem VI.6.2** (p. 331). For rigid pairs `(K, H)`, the forgetful map
`ℳ^∞(G, X) → ℳ⁰(G, X)`, from the smooth equivalence classes over `X` of smooth special
`G`-manifolds over `X` to the topological equivalence classes over `X` of special topological
`G`-manifolds over `X`, is a one-one correspondence. -/
theorem theorem_VI_6_2 : Bijective (forgetSmoothSpecial.{u} I G X m) :=
  bijective_forgetSmoothSpecial I G X m

variable {I} in
/-- **Theorem VI.6.3** (p. 331), existence. Let `M` be a special topological `G`-manifold over `X`
with rigid pairs `(K, H)`. For every smooth structure on the manifold `X` with boundary there is a
smooth structure on `M` for which `G` acts smoothly, `M` is a smooth special `G`-manifold, and which
induces the given structure on `X`. -/
theorem theorem_VI_6_3 {M : Type u} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [MulAction G M] [ContinuousSMul G M] {φ : M → X} (hM : IsRigidTopologicalSpecial I G φ m) :
    ∃ (D : ℕ) (_ : ChartedSpace (EuclideanSpace ℝ (Fin D)) M) (_ : ContMDiffSMul I (𝓡 D) ∞ G M),
      IsManifold (𝓡 D) ∞ M ∧ IsRigidSpecialManifold I G (𝓡 D) M m ∧
        IsSmoothOrbitMap G (𝓡 D) (𝓡∂ (m + 1)) φ :=
  hM.exists_smoothStructure

end Topological

/-- **The pairs of Section VI.7.** For `G = O(n + 1)`, `n ≥ 1`, the pair `(K, H) = (O(n), O(n - 1))`
is rigid, so that Theorems VI.6.2-VI.6.4 apply to the `O(n + 1)`-manifolds with principal isotropy
group `O(n - 1)` and singular isotropy group `O(n)`. -/
theorem isRigidPair_VI_7 {n : ℕ} (hn : 1 ≤ n) :
    IsRigidPair ((orthogonalStabilizer (n + 1) 2).subgroupOf (orthogonalStabilizer (n + 1) 1)) :=
  isRigidPair_orthogonalStabilizer hn

end CompactTransformationGroups

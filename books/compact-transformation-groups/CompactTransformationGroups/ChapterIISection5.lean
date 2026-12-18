module

public import TopComb.TransformationGroups.SliceTheorem
public import TopComb.TransformationGroups.SectionNaturality

/-!
# Chapter II, Section 5: the existence of tubes

Statements of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press,
1972), Chapter II, Section 5: slices for orthogonal actions on `ℝⁿ` (Lemma II.5.1, Corollaries
II.5.2 and II.5.3), the existence of tubes for compact Lie groups (Theorem II.5.4) with
Corollaries II.5.5–II.5.7, and `G`-spaces with one orbit type (Theorems II.5.8, II.5.9, II.5.13,
Corollaries II.5.10–II.5.12).

Encodings. A Lie group is, as in Section 0.6, a group with a smooth structure `LieGroup I ∞ G`
modelled on a finite-dimensional real space `E` (such a group is Hausdorff and a topological
group). A completely regular `G`-space is a space with `[CompletelyRegularSpace X] [T2Space X]`
and a continuous action `[ContinuousSMul G X]`; tubes and slices are those of Section II.4
(`TopComb.IsTube`, `TopComb.IsSlice`), and a closed subgroup is a `Subgroup G` with closed carrier.

"`G` acts orthogonally on `ℝⁿ`" is a continuous homomorphism `ρ : G →* O(n)`
(`Matrix.orthogonalGroup (Fin n) ℝ`); `ℝⁿ` is `EuclideanSpace ℝ (Fin n)`, on which `g` acts by
the matrix `ρ(g)` (`TopComb.orthogonalMulAction ρ`, installed with `letI`). The isotropy group `H`
of `v₀` is `stabilizer G v₀`. The tangent space of the orbit `G(v₀)` at `v₀` is the range of the
differential at `e` of `g ↦ ρ(g) v₀` (`TopComb.orthogonalOrbitTangent`), the normal space `V` at
`v₀` is its orthogonal complement (`TopComb.orthogonalNormal`), and `V_ε = V ∩ B(v₀, ε)`
(`TopComb.orthogonalNormalBall`). A local cross section over an open neighborhood `U` of
`eH = ((1 : G) : G ⧸ H)` is a map `σ : U → G` with `σ(u) H = u`, and the restriction of the action
to `σ(U) × V_ε` is the map on the product `range σ × V_ε` of subspaces. `G ×_H V_ε` is
`TopComb.TwistedProduct` of the `H`-invariant set `V_ε`, `[g, v] ↦ g(v)` is
`TopComb.TwistedProduct.twistedSMul`, `G(V_ε)` is `(univ : Set G) • V_ε`, and `saturation G V_ε`
is the same set as a `G`-invariant subset.

The orbit `Q = G(y)` has `type(Q) ≥ type(P)` for `P = G(x)` when `G_y` is conjugate to a subgroup
of `G_x`: `g G_y g⁻¹ ⊆ G_x` is `(stabilizer G y).map (MulAut.conj g).toMonoidHom ≤ stabilizer G x`.
In Corollary II.5.7, `N(K)` is `Subgroup.normalizer (K : Set G)` and `(G/H)^K`, with the action of
`N(K)` by left translation, is `TopComb.fixedPointsNormalizer K H`.

For one orbit type (Theorems II.5.8–II.5.13), all orbits of `X` have type `G/H`
(`∀ x, IsOrbitOfType (orbit G x) H`: every isotropy group is conjugate to `H`), as in Sections
II.2–II.4. `N = N(H)` is `Subgroup.normalizer (H : Set G)` and `K = N(H)/H` is
`TopComb.NormalizerQuotient H`. The fixed set `X^H` is `TopComb.fixedSubMulAction H X`, an
`N`-invariant set; `K` acts on it through `N`. The book's right action of `K` on `G/H`,
`gH · nH = gnH`, is read as the left action `k • q = q k⁻¹` (`TopComb.rightTranslate k q` is
`q k`). The twisted product `G ×_N X^H` is `TopComb.TwistedProduct N X^H`, and `(G/H) ×_K X^H` is
`TauCeti.BalancedProduct K (G ⧸ H) X^H` with classes `BalancedProduct.mk K q x = [q, x]` and the
action `g • [q, x] = [g q, x]` of `G` (`TopComb.balancedProductSMulLeft`). Orbit spaces are
`MulAction.orbitRel.Quotient` and `π : X → X/G` is `Quotient.mk (orbitRel G X)`.

Naturality in Theorem II.5.13: the correspondence `f ↦ f̄` is any bijection `e` with `(e f)(K(x)) =
[f(x), x]` for `x ∈ X^H` (this characterization determines `e`, `TopComb.section_eq_of_mk_eq`). For
an equivariant map `φ : Y → Y'`, `φ^H : Y^H → Y'^H` is `TopComb.fixedMap H φ`; for `K`-equivariant
maps `u` and `v`, `u ×_K v : [y, x] ↦ [u(y), v(x)]` is `TopComb.balancedProductMap u v`; and for an
equivariant map `ψ : X' → X`, the induced map `ψ̄ : X'^H / K → X^H / K` is
`TopComb.orbitRelQuotientMap (TopComb.fixedMap H ψ)`. The composite of an equivariant map with `f`
is `ContinuousMap.comp` with its equivariance.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction Pointwise TauCeti TopComb

open scoped ContDiff

universe u

namespace CompactTransformationGroups

section Lie

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] (I : ModelWithCorners ℝ E M)
  {G : Type*} [TopologicalSpace G] [ChartedSpace M G] [Group G] [LieGroup I ∞ G]
  {n : ℕ}

include I

/-- **Lemma II.5.1** (p. 84). Let the compact Lie group `G` act orthogonally on `ℝⁿ` and let `v₀`
be a point with isotropy group `H`. The normal space `V` to the orbit `G(v₀)` at `v₀` passes
through the origin. There are a neighborhood `U` of `eH` in `G/H`, a local cross section
`σ : U → G` and a number `ε > 0` such that the restriction of `G × ℝⁿ → ℝⁿ` to `σ(U) × V_ε` is a
homeomorphism onto an open neighborhood of `v₀`, where `V_ε` is the open `ε`-ball in `V` about
`v₀`. -/
theorem lemma_II_5_1 [CompactSpace G] (ρ : G →* Matrix.orthogonalGroup (Fin n) ℝ)
    (hρ : Continuous ρ) (v₀ : EuclideanSpace ℝ (Fin n)) :
    letI := orthogonalMulAction ρ
    v₀ ∈ orthogonalNormal I ρ v₀ ∧
      ∃ U : Set (G ⧸ stabilizer G v₀), IsOpen U ∧ ((1 : G) : G ⧸ stabilizer G v₀) ∈ U ∧
        ∃ σ : U → G, Continuous σ ∧ (∀ u, (σ u : G ⧸ stabilizer G v₀) = u) ∧
          ∃ ε > 0, IsOpenEmbedding (fun p : range σ × orthogonalNormalBall I ρ v₀ ε =>
            (p.1 : G) • (p.2 : EuclideanSpace ℝ (Fin n))) ∧
            v₀ ∈ range (fun p : range σ × orthogonalNormalBall I ρ v₀ ε =>
              (p.1 : G) • (p.2 : EuclideanSpace ℝ (Fin n))) :=
  ⟨mem_orthogonalNormal_self I ρ hρ v₀, exists_localCrossSection_isOpenEmbedding I ρ hρ v₀⟩

/-- **Corollary II.5.2** (p. 85). In the situation of Lemma II.5.1, the map `G ×_H V → ℝⁿ`,
`[g, v] ↦ g(v)`, induces a homeomorphism of `G ×_H V_ε` onto the open neighborhood `G(V_ε)` of
`G(v₀)` in `ℝⁿ` for `ε` sufficiently small. -/
theorem corollary_II_5_2 [CompactSpace G] (ρ : G →* Matrix.orthogonalGroup (Fin n) ℝ)
    (hρ : Continuous ρ) (v₀ : EuclideanSpace ℝ (Fin n)) :
    letI := orthogonalMulAction ρ
    ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ →
      IsOpenEmbedding (TwistedProduct.twistedSMul (subMulActionOfSMulSubset (stabilizer G v₀)
        (orthogonalNormalBall I ρ v₀ ε) (smul_orthogonalNormalBall_subset I ρ hρ v₀ ε))) ∧
      range (TwistedProduct.twistedSMul (subMulActionOfSMulSubset (stabilizer G v₀)
        (orthogonalNormalBall I ρ v₀ ε) (smul_orthogonalNormalBall_subset I ρ hρ v₀ ε))) =
        (univ : Set G) • orthogonalNormalBall I ρ v₀ ε ∧
      IsOpen ((univ : Set G) • orthogonalNormalBall I ρ v₀ ε) ∧
      orbit G v₀ ⊆ (univ : Set G) • orthogonalNormalBall I ρ v₀ ε :=
  exists_isOpenEmbedding_twistedSMul_orthogonalNormalBall I ρ hρ v₀

/-- **Corollary II.5.3** (p. 86). In the situation of Corollary II.5.2, the map
`G(V_ε) → G(v₀)` defined by `g(v) ↦ g(v₀)` is a well-defined equivariant retraction for `ε`
small. -/
theorem corollary_II_5_3 [CompactSpace G] (ρ : G →* Matrix.orthogonalGroup (Fin n) ℝ)
    (hρ : Continuous ρ) (v₀ : EuclideanSpace ℝ (Fin n)) :
    letI := orthogonalMulAction ρ
    ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ →
      ∃ r : C(saturation G (orthogonalNormalBall I ρ v₀ ε), orbit G v₀),
        (∀ (g : G) (y : saturation G (orthogonalNormalBall I ρ v₀ ε)), r (g • y) = g • r y) ∧
        (∀ (y : saturation G (orthogonalNormalBall I ρ v₀ ε)) (g : G)
          (w : EuclideanSpace ℝ (Fin n)), w ∈ orthogonalNormalBall I ρ v₀ ε →
            (y : EuclideanSpace ℝ (Fin n)) = g • w → (r y : EuclideanSpace ℝ (Fin n)) = g • v₀) ∧
        ∀ (y : saturation G (orthogonalNormalBall I ρ v₀ ε))
          (hy : (y : EuclideanSpace ℝ (Fin n)) ∈ orbit G v₀), r y = ⟨y, hy⟩ :=
  exists_retraction_orthogonalNormalBall I ρ hρ v₀

/-- **Theorem II.5.4** (p. 86). There is a tube about any orbit of a completely regular `G`-space,
where `G` is a compact Lie group: for every `x ∈ X` there are a `G_x`-space `A` and a tube
`φ : G ×_{G_x} A → X` about `G(x)`. -/
theorem theorem_II_5_4 [CompactSpace G] {X : Type u} [TopologicalSpace X]
    [CompletelyRegularSpace X] [T2Space X] [MulAction G X] [ContinuousSMul G X] (x : X) :
    ∃ (A : Type u) (_ : TopologicalSpace A) (_ : T2Space A) (_ : MulAction (stabilizer G x) A)
      (_ : ContinuousSMul (stabilizer G x) A) (φ : TwistedProduct (stabilizer G x) A → X),
      IsTube φ (orbit G x) := by
  obtain ⟨T, hT⟩ := exists_isTube_of_lieGroup (G := G) I x
  exact ⟨T, inferInstance, inferInstance, inferInstance, inferInstance, _, hT⟩

/-- **Corollary II.5.5** (p. 86). If `P = G(x)` is any orbit in a completely regular `G`-space,
`G` compact Lie, then there is a neighborhood of `P` such that `type(Q) ≥ type(P)` for any orbit
`Q` in this neighborhood. More precisely, for any neighborhood `U` of `e` in `G` and any point
`x ∈ X`, there is a neighborhood `V` of `x` such that for any `y ∈ V` there is `u ∈ U` with
`u⁻¹ G_y u ⊆ G_x`. -/
theorem corollary_II_5_5 [CompactSpace G] {X : Type*} [TopologicalSpace X]
    [CompletelyRegularSpace X] [T2Space X] [MulAction G X] [ContinuousSMul G X] (x : X) :
    (∃ N : Set X, IsOpen N ∧ orbit G x ⊆ N ∧ ∀ y ∈ N, ∃ g : G,
      (stabilizer G y).map (MulAut.conj g).toMonoidHom ≤ stabilizer G x) ∧
    ∀ U ∈ 𝓝 (1 : G), ∃ V ∈ 𝓝 x, ∀ y ∈ V, ∃ u ∈ U,
      (stabilizer G y).map (MulAut.conj u⁻¹).toMonoidHom ≤ stabilizer G x :=
  ⟨exists_isOpen_conj_le_of_lieGroup I x, fun _ hU => exists_nhds_conj_le_of_lieGroup I x hU⟩

/-- **Corollary II.5.6** (p. 87). Let `G` be a compact Lie group and let `H` be a closed subgroup
of `G`. Then for any neighborhood `U` of `e` in `G` there is a neighborhood `W ⊆ U` of `e` such
that if `K` is any subgroup of `G` with `K ⊆ W H`, then there is an element `u` of `U` such that
`u⁻¹ K u ⊆ H`. -/
theorem corollary_II_5_6 [CompactSpace G] (H : Subgroup G) (hH : IsClosed (H : Set G)) :
    ∀ U ∈ 𝓝 (1 : G), ∃ W ∈ 𝓝 (1 : G), W ⊆ U ∧ ∀ K : Subgroup G,
      (K : Set G) ⊆ W * (H : Set G) → ∃ u ∈ U, K.map (MulAut.conj u⁻¹).toMonoidHom ≤ H :=
  subconjugateNear_of_lieGroup I H hH

/-- **Corollary II.5.7** (p. 87). Let `K ⊆ H ⊆ G` be compact Lie (closed subgroups of the compact
Lie group `G`). Then the orbit space `(G/H)^K / N(K)` of the left translation action of `N(K)` on
`(G/H)^K` is finite. -/
theorem corollary_II_5_7 [CompactSpace G] {K H : Subgroup G} (hK : IsClosed (K : Set G))
    (hH : IsClosed (H : Set G)) (_hKH : K ≤ H) :
    Finite (orbitRel.Quotient (Subgroup.normalizer (K : Set G)) (fixedPointsNormalizer K H)) :=
  finite_orbitRel_fixedPointsNormalizer_of_lieGroup I hK hH

/-- **Theorem II.5.8** (p. 88), first part. Suppose `X` is a completely regular `G`-space, `G`
compact Lie, and that all orbits have type `G/H`. Then the orbit map `π : X → X/G` is the
projection of a fiber bundle with fiber `G/H` and structure group `N(H)/H` (acting by right
translation on `G/H`): `X/G` is covered by open sets `A` with `G`-equivariant homeomorphisms
`φ_A : (G/H) × A ≅ π⁻¹(A)` over `A`, and two of them differ over `A ∩ B` by right translation by a
map `θ : A ∩ B → N(H)/H`, `φ_A(gH, b) = φ_B(gH θ(b), b)`. The bundle form of this statement and its
converse (every such bundle comes from such an action) are
`CompactTransformationGroups.theorem_II_5_8_structureBundle` and
`CompactTransformationGroups.theorem_II_5_8_converse`. -/
theorem theorem_II_5_8 [CompactSpace G] {X : Type*} [TopologicalSpace X]
    [CompletelyRegularSpace X] [T2Space X] [MulAction G X] [ContinuousSMul G X] {H : Subgroup G}
    (hX : ∀ x : X, IsOrbitOfType (orbit G x) H) :
    (∀ q : orbitRel.Quotient G X, ∃ (A : Set (orbitRel.Quotient G X))
        (φ : (G ⧸ H) × A ≃ₜ ↥(Quotient.mk (orbitRel G X) ⁻¹' A)),
        IsOpen A ∧ q ∈ A ∧ (∀ p, Quotient.mk (orbitRel G X) (φ p : X) = p.2) ∧
          ∀ (g : G) (p : (G ⧸ H) × A), (φ (g • p.1, p.2) : X) = g • (φ p : X)) ∧
    ∀ (A B : Set (orbitRel.Quotient G X))
      (φA : (G ⧸ H) × A ≃ₜ ↥(Quotient.mk (orbitRel G X) ⁻¹' A))
      (φB : (G ⧸ H) × B ≃ₜ ↥(Quotient.mk (orbitRel G X) ⁻¹' B)),
      (∀ p, Quotient.mk (orbitRel G X) (φA p : X) = p.2) →
      (∀ (g : G) (p : (G ⧸ H) × A), (φA (g • p.1, p.2) : X) = g • (φA p : X)) →
      (∀ p, Quotient.mk (orbitRel G X) (φB p : X) = p.2) →
      (∀ (g : G) (p : (G ⧸ H) × B), (φB (g • p.1, p.2) : X) = g • (φB p : X)) →
      ∃ θ : C(↥(A ∩ B), NormalizerQuotient H), ∀ (q : G ⧸ H) (b : ↥(A ∩ B)),
        (φA (q, ⟨b, b.2.1⟩) : X) = φB (rightTranslate (θ b) q, ⟨b, b.2.2⟩) := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  exact ⟨exists_localTrivialization_of_lieGroup I hX,
    fun _ _ φA φB hA hAG hB hBG => exists_transition_of_isOrbitOfType hX φA φB hA hAG hB hBG⟩

end Lie

/-- **Theorem II.5.9** (p. 89). Let `G` be compact and let `X` be a `G`-space all of whose orbits
have type `G/H`. Then the map `G ×_N X^H → X`, `[g, x] ↦ g(x)`, where `N = N(H)`, is a homeomorphism
(it is equivariant). -/
theorem theorem_II_5_9 {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [CompactSpace G] {H : Subgroup G} {X : Type*} [TopologicalSpace X] [T2Space X]
    [MulAction G X] [ContinuousSMul G X] (hX : ∀ x : X, IsOrbitOfType (orbit G x) H) :
    ∃ e : TwistedProduct (Subgroup.normalizer (H : Set G)) (fixedSubMulAction H X) ≃ₜ X,
      (∀ (g : G) z, e (g • z) = g • e z) ∧
        ∀ (g : G) (x : fixedSubMulAction H X), e (TwistedProduct.mk g x) = g • (x : X) :=
  ⟨fixedTwistedHomeomorph hX, fixedTwistedHomeomorph_smul hX, fixedTwistedHomeomorph_mk hX⟩

/-- **Corollary II.5.10** (p. 89). With the hypotheses of Theorem II.5.9, the inclusion
`X^H ⊆ X` induces a homeomorphism `X^H / N → X / G`, `N(x) ↦ G(x)`. -/
theorem corollary_II_5_10 {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [CompactSpace G] {H : Subgroup G} {X : Type*} [TopologicalSpace X] [T2Space X]
    [MulAction G X] [ContinuousSMul G X] (hX : ∀ x : X, IsOrbitOfType (orbit G x) H) :
    ∃ e : orbitRel.Quotient (Subgroup.normalizer (H : Set G)) (fixedSubMulAction H X) ≃ₜ
        orbitRel.Quotient G X,
      ∀ x : fixedSubMulAction H X, e (Quotient.mk _ x) = Quotient.mk _ (x : X) :=
  ⟨fixedOrbitQuotientHomeomorph hX, fixedOrbitQuotientHomeomorph_mk hX⟩

/-- **Corollary II.5.11** (p. 89). With the hypotheses of Theorem II.5.9 and `K = N(H)/H`, the map
`(G/H) ×_K X^H → X`, `[gH, x] ↦ g(x)`, is an equivalence of `G`-spaces. -/
theorem corollary_II_5_11 {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [CompactSpace G] {H : Subgroup G} {X : Type*} [TopologicalSpace X] [T2Space X]
    [MulAction G X] [ContinuousSMul G X] (hX : ∀ x : X, IsOrbitOfType (orbit G x) H) :
    letI := balancedProductSMulLeft (NormalizerQuotient H) (G ⧸ H) (fixedSubMulAction H X) G
    ∃ e : BalancedProduct (NormalizerQuotient H) (G ⧸ H) (fixedSubMulAction H X) ≃ₜ X,
      (∀ (g : G) z, e (g • z) = g • e z) ∧
        ∀ (g : G) (x : fixedSubMulAction H X),
          e (BalancedProduct.mk _ (g : G ⧸ H) x) = g • (x : X) :=
  ⟨fixedBalancedHomeomorph hX, fixedBalancedHomeomorph_smul hX, fixedBalancedHomeomorph_mk hX⟩

/-- **Corollary II.5.12** (p. 89). With the hypotheses of Corollary II.5.11, let `Y` be any
`G`-space. Then restriction to `X^H` gives a one-one correspondence between equivariant maps
`X → Y` and `K`-equivariant maps `X^H → Y^H`. -/
theorem corollary_II_5_12 {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [CompactSpace G] {H : Subgroup G} {X : Type*} [TopologicalSpace X] [T2Space X]
    [MulAction G X] [ContinuousSMul G X] (hX : ∀ x : X, IsOrbitOfType (orbit G x) H)
    (Y : Type*) [TopologicalSpace Y] [T2Space Y] [MulAction G Y] [ContinuousSMul G Y] :
    ∃ e : {f : C(X, Y) // ∀ (g : G) (x : X), f (g • x) = g • f x} ≃
        {f : C(fixedSubMulAction H X, fixedSubMulAction H Y) //
          ∀ (k : NormalizerQuotient H) (x : fixedSubMulAction H X), f (k • x) = k • f x},
      ∀ f (x : fixedSubMulAction H X), ((e f).1 x : Y) = f.1 x :=
  ⟨fixedRestrictEquiv hX Y, fixedRestrictEquiv_apply_coe hX Y⟩

section Lie

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] (I : ModelWithCorners ℝ E M)
  {G : Type*} [TopologicalSpace G] [ChartedSpace M G] [Group G] [LieGroup I ∞ G]

include I

/-- **Theorem II.5.13** (p. 90). Let `X` be a completely regular `G`-space with all orbits of type
`G/H`, and with `G` compact Lie. Let `K = N(H)/H`. If `Y` is any other `G`-space, then there is a
natural one-one correspondence between the `G`-equivariant maps `f : X → Y` and the cross sections
`f̄` of the `Y^H`-bundle `Y^H ×_K X^H → X/G` associated with the principal `K`-bundle
`π_X : X^H → X/G`, characterized by `f̄(π_X(x)) = [f(x), x]` for `x ∈ X^H`. Here `X/G` is read
as `X^H / K` (Corollary II.5.10), the cross sections are the maps
`f̄ : X^H / K → Y^H ×_K X^H` with `[y, x] ↦ K(x)` a left inverse, and the bundle structure is not
part of the statement. -/
theorem theorem_II_5_13 [CompactSpace G] {X : Type*} [TopologicalSpace X]
    [CompletelyRegularSpace X] [T2Space X] [MulAction G X] [ContinuousSMul G X] {H : Subgroup G}
    (hX : ∀ x : X, IsOrbitOfType (orbit G x) H)
    (Y : Type*) [TopologicalSpace Y] [T2Space Y] [MulAction G Y] [ContinuousSMul G Y] :
    ∃ e : {f : C(X, Y) // ∀ (g : G) (x : X), f (g • x) = g • f x} ≃
      {s : C(orbitRel.Quotient (NormalizerQuotient H) (fixedSubMulAction H X),
        BalancedProduct (NormalizerQuotient H) (fixedSubMulAction H Y) (fixedSubMulAction H X)) //
        ∀ q, balancedFixedProj Y (s q) = q},
      ∀ f (x : fixedSubMulAction H X) (y : fixedSubMulAction H Y), (y : Y) = f.1 x →
        (e f).1 (Quotient.mk _ x) = BalancedProduct.mk _ y x :=
  exists_equivariantMap_equiv_section_of_lieGroup I Y hX

end Lie

section Naturality

/-- **Theorem II.5.13, naturality in `Y`** (p. 90). Let `X`, `Y` and `Y'` be `G`-spaces and let
`f ↦ f̄` be correspondences between the equivariant maps `X → Y` (resp. `X → Y'`) and the cross
sections of `Y^H ×_K X^H → X^H / K` (resp. `Y'^H ×_K X^H → X^H / K`) characterized by
`f̄(K(x)) = [f(x), x]` for `x ∈ X^H`, as in `theorem_II_5_13`. Then for every equivariant map
`φ : Y → Y'`, the section corresponding to `φ ∘ f` is `(φ^H ×_K id) ∘ f̄`. -/
theorem theorem_II_5_13_natural_Y {G : Type*} [Group G] {H : Subgroup G} {X : Type*}
    [TopologicalSpace X] [MulAction G X] {Y Y' : Type*} [TopologicalSpace Y] [MulAction G Y]
    [TopologicalSpace Y'] [MulAction G Y']
    (eY : {f : C(X, Y) // ∀ (g : G) (x : X), f (g • x) = g • f x} ≃
      {s : C(orbitRel.Quotient (NormalizerQuotient H) (fixedSubMulAction H X),
        BalancedProduct (NormalizerQuotient H) (fixedSubMulAction H Y) (fixedSubMulAction H X)) //
        ∀ q, balancedFixedProj Y (s q) = q})
    (heY : ∀ f (x : fixedSubMulAction H X) (y : fixedSubMulAction H Y), (y : Y) = f.1 x →
      (eY f).1 (Quotient.mk _ x) = BalancedProduct.mk _ y x)
    (eY' : {f : C(X, Y') // ∀ (g : G) (x : X), f (g • x) = g • f x} ≃
      {s : C(orbitRel.Quotient (NormalizerQuotient H) (fixedSubMulAction H X),
        BalancedProduct (NormalizerQuotient H) (fixedSubMulAction H Y') (fixedSubMulAction H X)) //
        ∀ q, balancedFixedProj Y' (s q) = q})
    (heY' : ∀ f (x : fixedSubMulAction H X) (y : fixedSubMulAction H Y'), (y : Y') = f.1 x →
      (eY' f).1 (Quotient.mk _ x) = BalancedProduct.mk _ y x)
    (φ : C(Y, Y')) (hφ : ∀ (g : G) (y : Y), φ (g • y) = g • φ y)
    (f : {f : C(X, Y) // ∀ (g : G) (x : X), f (g • x) = g • f x}) :
    ⇑(eY' ⟨φ.comp f.1, fun g x => by rw [ContinuousMap.comp_apply, f.2, hφ]; rfl⟩).1 =
      balancedProductMap (fixedMap H φ hφ) (fixedMap_smul H φ hφ) id (fun _ _ => rfl) ∘
        (eY f).1 :=
  section_comp_left (fun f => (eY f).1) heY (fun f => (eY' f).1) heY' φ hφ f

/-- **Theorem II.5.13, naturality in `X`** (p. 90). Let `X`, `X'` and `Y` be `G`-spaces and let
`f ↦ f̄` be correspondences between the equivariant maps `X → Y` (resp. `X' → Y`) and the cross
sections of `Y^H ×_K X^H → X^H / K` (resp. `Y^H ×_K X'^H → X'^H / K`) characterized by
`f̄(K(x)) = [f(x), x]` for `x` in the fixed set, as in `theorem_II_5_13`. Then for every
equivariant map `ψ : X' → X`, with `s` the section corresponding to `f ∘ ψ`,
`(id ×_K ψ^H) ∘ s = f̄ ∘ ψ̄`, where `ψ̄ : X'^H / K → X^H / K` is induced by `ψ`. -/
theorem theorem_II_5_13_natural_X {G : Type*} [Group G] {H : Subgroup G} {X X' : Type*}
    [TopologicalSpace X] [MulAction G X] [TopologicalSpace X'] [MulAction G X'] {Y : Type*}
    [TopologicalSpace Y] [MulAction G Y]
    (eX : {f : C(X, Y) // ∀ (g : G) (x : X), f (g • x) = g • f x} ≃
      {s : C(orbitRel.Quotient (NormalizerQuotient H) (fixedSubMulAction H X),
        BalancedProduct (NormalizerQuotient H) (fixedSubMulAction H Y) (fixedSubMulAction H X)) //
        ∀ q, balancedFixedProj Y (s q) = q})
    (heX : ∀ f (x : fixedSubMulAction H X) (y : fixedSubMulAction H Y), (y : Y) = f.1 x →
      (eX f).1 (Quotient.mk _ x) = BalancedProduct.mk _ y x)
    (eX' : {f : C(X', Y) // ∀ (g : G) (x : X'), f (g • x) = g • f x} ≃
      {s : C(orbitRel.Quotient (NormalizerQuotient H) (fixedSubMulAction H X'),
        BalancedProduct (NormalizerQuotient H) (fixedSubMulAction H Y) (fixedSubMulAction H X')) //
        ∀ q, balancedFixedProj Y (s q) = q})
    (heX' : ∀ f (x : fixedSubMulAction H X') (y : fixedSubMulAction H Y), (y : Y) = f.1 x →
      (eX' f).1 (Quotient.mk _ x) = BalancedProduct.mk _ y x)
    (ψ : C(X', X)) (hψ : ∀ (g : G) (x : X'), ψ (g • x) = g • ψ x)
    (f : {f : C(X, Y) // ∀ (g : G) (x : X), f (g • x) = g • f x}) :
    balancedProductMap id (fun _ _ => rfl) (fixedMap H ψ hψ) (fixedMap_smul H ψ hψ) ∘
        (eX' ⟨f.1.comp ψ, fun g x => by rw [ContinuousMap.comp_apply, hψ, f.2]; rfl⟩).1 =
      (eX f).1 ∘ orbitRelQuotientMap (fixedMap H ψ hψ) (fixedMap_smul H ψ hψ) :=
  section_comp_right (fun f => (eX f).1) heX (fun f => (eX' f).1) heX' ψ hψ f

end Naturality

end CompactTransformationGroups

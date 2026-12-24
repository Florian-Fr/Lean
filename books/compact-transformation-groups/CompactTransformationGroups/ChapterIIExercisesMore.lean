module

public import TopComb.TransformationGroups.ExercisesIIBundles
public import TopComb.TransformationGroups.ExercisesIIFundamentalGroup
public import TopComb.TransformationGroups.ExercisesIIMaximalTorus
public import TopComb.TransformationGroups.ExercisesIIMapBundle
public import TopComb.TransformationGroups.ExercisesIIEmbeddingInvolution
public import TopComb.CompactLie.LieBridge
public import TopComb.TransformationGroups.StructureReduction

/-!
# Exercises for Chapter II: fundamental groups, maximal tori, associated bundles, involutions

Statements of Exercises 1, 4–9 of Chapter II of G. E. Bredon, *Introduction to Compact
Transformation Groups* (Academic Press, 1972), pp. 112–113.

Encodings. As in `ChapterIISection6.lean`, a compact Lie group is a compact group with a smooth
structure `LieGroup I ∞ G` modelled on a finite-dimensional real space `E`, the orbit space `X/G`
is `MulAction.orbitRel.Quotient G X` with orbit map `TopComb.orbitMap G X`, and the fundamental
group of `X/G` at `y` is `FundamentalGroup (orbitRel.Quotient G X) y`. An orbit `G(x)` with `n`
components is one with `Nat.card (ConnectedComponents (orbit G x)) = n`.

As in `ChapterIIBundles.lean`, a principal `G`-bundle `p : X → B` is a free action with
`TopComb.HasEquivariantCharts G p`, a right `G`-space `F` is a left `G`-space through
`f g = g⁻¹ f`, the twisted product `F ×_G X` is `TauCeti.BalancedProduct G F X` with classes
`[f, x] = BalancedProduct.mk G f x`, its projection `[f, x] ↦ p x` is `TopComb.balancedProj G F p`,
and a bundle with fiber `F` and structure group `G` is `TopComb.IsStructureBundle`. The space
`H\G` of right cosets with the right translation action of `G` is read through inverses as the
space `G ⧸ H` of left cosets with the left action of `G` (`H g ↦ g⁻¹ H`), as in
`TopComb.orbitBalancedHomeomorph`. In Exercise II.8, `G` acts on `A × W` by
`g (a, w) = (g a, g w)` (the book's `(a g⁻¹, g w)`), so that `A ×_G W` is its orbit space, and the
space `Map(A, A')` with the compact-open topology and the action `(g f)(a) = g f(g⁻¹ a)` (the
book's `(g f)(a) = f(a g) g⁻¹`) is `TopComb.MapG G A A'`, with underlying map `f.toMap`. The
twisted product `G ×_H X` of Exercise II.9 is `TopComb.TwistedProduct H X`, with classes
`TopComb.TwistedProduct.mk g x = [g, x]`.

In Exercise II.4, "all orbits of type `G/H`" is `∀ x, TopComb.IsOrbitOfType (orbit G x) H`, a
maximal torus `T` of `H` is `TopComb.IsMaximalTorusOf H T` (`T ≤ H` and `T` is a maximal torus of
`H`), `N = N(T)` is `Subgroup.normalizer (T : Set G)`, the fixed set `X^T` with the action of `N`
is `TopComb.fixedSubMulAction T X`, the map `G ×_N X^T → X` is
`TopComb.TwistedProduct.twistedSMul`, `N ∩ H` is `N.subgroupOf H`, and a fiber bundle with fiber
`F` is a surjection every point of whose base lies in the domain of a chart
`TopComb.BundleChart F`. In Exercise II.5, `N(H)/H` is `TopComb.NormalizerQuotient H`, acting on
`G ⧸ H` by right translation read through inverses; the bundles `ξ` and `η` are the bundles
`(G/H) ×_{N(H)/H} P → B` and `(G/K) ×_{N(K)/K} Q → B` associated with principal bundles
`P → B` and `Q → B`, with the actions `g [a, x] = [g a, x]` of `G`
(`TopComb.balancedProductSMulLeft`); `Δ` is the fibered product `TopComb.FiberProd` of `P` and
`Q`, and `(G/K)^H` is `MulAction.fixedPoints H (G ⧸ K)` with the action
`TopComb.fixedCosetMulAction` of `N(H)/H × N(K)/K`.

In Exercise II.6, `ℤ₂` is the group `ℤˣ = {1, -1}`, the dimension is the covering dimension, and the
representation is `TopComb.involutionRepresentation n`.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction Function TauCeti TopComb

open scoped ContDiff

namespace CompactTransformationGroups

section Lie

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] (I : ModelWithCorners ℝ E M)
  {G : Type*} [TopologicalSpace G] [ChartedSpace M G] [Group G] [LieGroup I ∞ G]

include I

/-- **Exercise II.1** (p. 112). For a compact Lie group `G` and a simply connected `G`-space `X`
having an orbit with `n` connected components, every element of the fundamental group of `X/G`, at
any base point, has finite order `≤ n`. -/
theorem exercise_II_1 [CompactSpace G] {X : Type*} [TopologicalSpace X] [T2Space X]
    [MulAction G X] [ContinuousSMul G X] [SimplyConnectedSpace X] {x₀ : X} {n : ℕ}
    (hn : Nat.card (ConnectedComponents (orbit G x₀)) = n) (y : orbitRel.Quotient G X)
    (c : FundamentalGroup (orbitRel.Quotient G X) y) : 0 < orderOf c ∧ orderOf c ≤ n :=
  orderOf_le_of_card_connectedComponents_orbit (isFiniteDimRealLieGroup_of_lieGroup I G) hn y c

/-- **Exercise II.4** (p. 112). `G` is a compact Lie group acting on a completely regular space `X`
with the single orbit type `G/H`, `T` is a maximal torus of `H`, and `N = N(T)` is its normalizer in
`G`. The map `G ×_N X^T → X`, `[g, x] ↦ g(x)`, is a fiber bundle with fiber `H/(N ∩ H)`, and
`X^T/N ≅ X/G` through the inclusion `X^T ⊆ X`. -/
theorem exercise_II_4 [CompactSpace G] {X : Type*} [TopologicalSpace X] [CompletelyRegularSpace X]
    [T2Space X] [MulAction G X] [ContinuousSMul G X] {H T : Subgroup G}
    (hX : ∀ x : X, IsOrbitOfType (orbit G x) H) (hT : IsMaximalTorusOf H T) :
    Surjective (TwistedProduct.twistedSMul (fixedSubMulAction T X)) ∧
      (∀ x : X, ∃ φ : BundleChart (H ⧸ (Subgroup.normalizer (T : Set G)).subgroupOf H)
        (TwistedProduct.twistedSMul (fixedSubMulAction T X)), x ∈ φ.base) ∧
      ∃ e : orbitRel.Quotient (Subgroup.normalizer (T : Set G)) (fixedSubMulAction T X) ≃ₜ
          orbitRel.Quotient G X,
        ∀ a : fixedSubMulAction T X, e (Quotient.mk _ a) = Quotient.mk _ (a : X) := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have hG := isFiniteDimRealLieGroup_of_lieGroup I G
  exact ⟨surjective_twistedSMul_fixedTorus hX hT.le,
    exists_bundleChart_twistedSMul_fixedTorus hG hX hT,
    fixedTorusOrbitHomeomorph hG hX hT, fixedTorusOrbitHomeomorph_mk hG hX hT⟩

end Lie

/-- **Exercise II.5** (p. 113). `G` is compact, `H` and `K` are subgroups, and `P → B`, `Q → B` are
principal bundles for `N(H)/H` and `N(K)/K`, with associated bundles `ξ` of fiber `G/H` and `η` of
fiber `G/K`. The group `N(H)/H × N(K)/K` acts on `(G/K)^H` by `(n H, m K) q = m K • (n q)` (that is,
`g K ↦ n g m⁻¹ K`) and on the fibre product `Δ` of `P` and `Q`. The space
`M_ap^G(ξ, η) = (G/K)^H ×_{N(H)/H × N(K)/K} Δ` is a bundle over `B` with fiber `(G/K)^H` and this
group, and the equivariant maps `φ : ξ → η` over `B` correspond to its cross sections: the section
of `φ` takes the image of `(x, y) ∈ Δ` to `[q, (x, y)]`, where `φ [eH, x] = [q, y]`. -/
theorem exercise_II_5 {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [CompactSpace G] (H K : Subgroup G) {P Q B : Type*} [TopologicalSpace P]
    [TopologicalSpace Q] [TopologicalSpace B] [MulAction (NormalizerQuotient H) P]
    [MulAction (NormalizerQuotient K) Q] {pP : P → B} {pQ : Q → B}
    (hP : HasEquivariantCharts (NormalizerQuotient H) pP)
    (hQ : HasEquivariantCharts (NormalizerQuotient K) pQ) :
    letI := fixedCosetMulAction H K
    letI := balancedProductSMulLeft (NormalizerQuotient H) (G ⧸ H) P G
    letI := balancedProductSMulLeft (NormalizerQuotient K) (G ⧸ K) Q G
    (∀ (n : Subgroup.normalizer (H : Set G)) (m : Subgroup.normalizer (K : Set G))
        (q : fixedPoints H (G ⧸ K)),
        (((((n : NormalizerQuotient H), (m : NormalizerQuotient K)) • q :
          fixedPoints H (G ⧸ K))) : G ⧸ K) = (m : NormalizerQuotient K) • ((n : G) • (q : G ⧸ K)))
      ∧ IsStructureBundle
        (fun (q : fixedPoints H (G ⧸ K)) (st : NormalizerQuotient H × NormalizerQuotient K) =>
          st⁻¹ • q)
        (balancedProj (NormalizerQuotient H × NormalizerQuotient K) (fixedPoints H (G ⧸ K))
          (FiberProd.proj : FiberProd hP hQ → B))
        (HasEquivariantCharts.balancedCharts (K := NormalizerQuotient H × NormalizerQuotient K)
          (p := (FiberProd.proj : FiberProd hP hQ → B)) (fixedPoints H (G ⧸ K)))
      ∧ ∃ e : {φ : C(BalancedProduct (NormalizerQuotient H) (G ⧸ H) P,
            BalancedProduct (NormalizerQuotient K) (G ⧸ K) Q) //
          (∀ z, balancedProj (NormalizerQuotient K) (G ⧸ K) pQ (φ z) =
            balancedProj (NormalizerQuotient H) (G ⧸ H) pP z) ∧
            ∀ (g : G) z, φ (g • z) = g • φ z} ≃
          {s : C(B, BalancedProduct (NormalizerQuotient H × NormalizerQuotient K)
              (fixedPoints H (G ⧸ K)) (FiberProd hP hQ)) //
            ∀ b, balancedProj (NormalizerQuotient H × NormalizerQuotient K)
              (fixedPoints H (G ⧸ K)) FiberProd.proj (s b) = b},
        ∀ φ (δ : FiberProd hP hQ), ∃ q : fixedPoints H (G ⧸ K),
          (e φ).1 (FiberProd.proj δ) = BalancedProduct.mk _ q δ ∧
            φ.1 (BalancedProduct.mk _ ((1 : G) : G ⧸ H) δ.fst) =
              BalancedProduct.mk _ (q : G ⧸ K) δ.snd :=
  ⟨coe_fixedCosetMulAction_smul H K, isStructureBundle_mapBundle hP hQ,
    mapBundleSectionEquiv hP hQ, mapBundleSectionEquiv_apply hP hQ⟩

/-- **Exercise II.7** (p. 113). For a principal `G`-bundle `p : X → B`, with a free left action of
`G`, and a subgroup `H` of `G`, the map `H x ↦ [eH, x]` is a homeomorphism `H\X ≅ H\G ×_G X`. It
carries the map `H\X → B`, `H x ↦ p x`, to the projection of the associated bundle with fiber `H\G`,
on which `G` acts by right translation. Hence `H\X → B` is a bundle with structure group `G` and
fiber `G/H`. -/
theorem exercise_II_7 {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    {X B : Type*} [TopologicalSpace X] [T2Space X] [MulAction G X]
    [TopologicalSpace B] [T2Space B] {p : X → B} (h : HasEquivariantCharts G p)
    (H : Subgroup G) :
    ∃ Ψ : Set (BundleChart (G ⧸ H) (balancedProj G (G ⧸ H) p)),
      IsStructureBundle (fun (q : G ⧸ H) (k : G) => k⁻¹ • q) (balancedProj G (G ⧸ H) p) Ψ ∧
      ∃ e : orbitRel.Quotient H X ≃ₜ BalancedProduct G (G ⧸ H) X,
        ∀ x : X, e (Quotient.mk _ x) = BalancedProduct.mk G ((1 : G) : G ⧸ H) x ∧
          balancedProj G (G ⧸ H) p (e (Quotient.mk _ x)) = p x := by
  have := h.continuousSMul
  exact ⟨_, h.isStructureBundle_balanced, orbitBalancedHomeomorph H, fun x =>
    ⟨orbitBalancedHomeomorph_mk H x, h.proj_balancedProj_mk _ x⟩⟩

/-- **Exercise II.8** (p. 113), first part. `p : W → B` is a principal `G`-bundle, `A` and `A'` are
right `G`-spaces, and `G` acts on `A × W` and `A' × W` as for twisted products. An equivariant map
`ψ : A × W → A' × W` over `W` induces the map `ψ' : A ×_G W → A' ×_G W` over `B` with
`ψ' [a, w] = [ψ(a, w)]`, and `ψ ↦ ψ'` is a bijection. -/
theorem exercise_II_8_part1
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    {A A' W B : Type*} [TopologicalSpace A] [T2Space A] [MulAction G A] [ContinuousSMul G A]
    [TopologicalSpace A'] [T2Space A'] [MulAction G A'] [ContinuousSMul G A']
    [TopologicalSpace W] [T2Space W] [MulAction G W] [TopologicalSpace B] [T2Space B]
    {p : W → B} (h : HasEquivariantCharts G p) :
    ∃ e : {ψ : C(A × W, A' × W) // (∀ (g : G) z, ψ (g • z) = g • ψ z) ∧ ∀ z, (ψ z).2 = z.2} ≃
        {φ : C(BalancedProduct G A W, BalancedProduct G A' W) //
          ∀ z, balancedProj G A' p (φ z) = balancedProj G A p z},
      ∀ ψ (a : A) (w : W),
        (e ψ).1 (BalancedProduct.mk G a w) = BalancedProduct.mk G (ψ.1 (a, w)).1 w :=
  ⟨h.productMapEquivMapOver, h.productMapEquivMapOver_apply⟩

/-- **Exercise II.8** (p. 113), second part. Let `A` be locally compact, and let `G` act on
`Map(A, A')` by `(g f)(a) = f(a g) g⁻¹`. The maps `ψ` of the first part correspond, by the
exponential law, to the equivariant maps `ψ'' : W → Map(A, A')`: `ψ(a, w) = (ψ''(w)(a), w)`. -/
theorem exercise_II_8_part2
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    {A A' W : Type*} [TopologicalSpace A] [T2Space A] [MulAction G A] [ContinuousSMul G A]
    [TopologicalSpace A'] [T2Space A'] [MulAction G A'] [ContinuousSMul G A']
    [TopologicalSpace W] [T2Space W] [MulAction G W] [LocallyCompactSpace A] :
    ∃ e : {ψ : C(A × W, A' × W) // (∀ (g : G) z, ψ (g • z) = g • ψ z) ∧ ∀ z, (ψ z).2 = z.2} ≃
        {F : C(W, MapG G A A') // ∀ (g : G) w, F (g • w) = g • F w},
      ∀ ψ (w : W) (a : A), ((e ψ).1 w).toMap a = (ψ.1 (a, w)).1 :=
  ⟨productMapEquivFamily, productMapEquivFamily_apply⟩

/-- **Exercise II.8** (p. 113), third part. Let `A` be locally compact. By Theorem II.2.6 the
equivariant maps `ψ'' : W → Map(A, A')` correspond to the sections `ψ̄` of
`Map(A, A') ×_G W → B`: `ψ̄ (p w) = [ψ''(w), w]`. -/
theorem exercise_II_8_part3
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    {A A' W B : Type*} [TopologicalSpace A] [T2Space A] [MulAction G A] [ContinuousSMul G A]
    [TopologicalSpace A'] [T2Space A'] [MulAction G A'] [ContinuousSMul G A']
    [TopologicalSpace W] [T2Space W] [MulAction G W] [TopologicalSpace B] [T2Space B]
    {p : W → B} [LocallyCompactSpace A]
    (h : HasEquivariantCharts G p) :
    ∃ e : {F : C(W, MapG G A A') // ∀ (g : G) w, F (g • w) = g • F w} ≃
        {s : C(B, BalancedProduct G (MapG G A A') W) //
          ∀ b, balancedProj G (MapG G A A') p (s b) = b},
      ∀ F (w : W), (e F).1 (p w) = BalancedProduct.mk G (F.1 w) w :=
  ⟨h.equivariantMapEquivSection (MapG G A A'), h.equivariantMapEquivSection_apply _⟩

/-- **Exercise II.9** (p. 113). Let `X` be a `G`-space and let `H` be a subgroup of `G`. The
`G`-space `G ×_H X` is equivalent to the `G`-space `(G/H) × X` with the diagonal action, by
`[g, x] ↦ (gH, g x)`. -/
theorem exercise_II_9 {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    {X : Type*} [TopologicalSpace X] [T2Space X] [MulAction G X]
    [ContinuousSMul G X] (H : Subgroup G) :
    ∃ e : TwistedProduct H X ≃ₜ (G ⧸ H) × X, (∀ (g : G) z, e (g • z) = g • e z) ∧
      ∀ (g : G) (x : X), e (TwistedProduct.mk g x) = ((g : G ⧸ H), g • x) :=
  ⟨twistedProdHomeomorph H X, twistedProdHomeomorph_smul H X, twistedProdHomeomorph_mk H X⟩

/-- **Exercise II.6** (Bredon, *Introduction to Compact Transformation Groups*, p. 113). Let `ℤ₂`
act on a separable metric space `X` of dimension (at most) `n`. Then `X` embeds equivariantly in
`ℝ³ⁿ⁺²` with the representation of `ℤ₂` which is `-1` on the first `n + 1` coordinates and `1` on
the last `2n + 1` coordinates. -/
theorem exercise_II_6 {X : Type*} [TopologicalSpace X] [TopologicalSpace.MetrizableSpace X]
    [TopologicalSpace.SeparableSpace X] [MulAction ℤˣ X] [ContinuousConstSMul ℤˣ X] {n : ℕ}
    (hX : HasCoveringDimLE X n) :
    (∀ (c : ℤˣ) (v : EuclideanSpace ℝ (Fin (3 * n + 2))) (i : Fin (3 * n + 2)),
      involutionRepresentation n c v i = if (i : ℕ) < n + 1 then ((c : ℤ) : ℝ) * v i else v i) ∧
    ∃ f : X → EuclideanSpace ℝ (Fin (3 * n + 2)), Topology.IsEmbedding f ∧
      ∀ (c : ℤˣ) (x : X), f (c • x) = involutionRepresentation n c (f x) :=
  ⟨involutionRepresentation_apply n, exists_equivariant_isEmbedding_involutionRepresentation hX⟩

end CompactTransformationGroups

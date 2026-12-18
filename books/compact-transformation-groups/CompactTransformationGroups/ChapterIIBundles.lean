module

public import TopComb.TransformationGroups.FreeActionBundle
public import TopComb.TransformationGroups.BundleMaps

/-!
# Chapter II: fiber bundles and associated bundles

Statements of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press,
1972), Chapter II, Section 1 (fiber bundles: Theorem II.1.1, Corollary II.1.2 and the remark on
free actions of compact Lie groups after it), Section 2 (associated bundles: Theorem II.2.4 to
Corollary II.2.8) and the bundle statements of Theorems II.5.8 and II.5.9.

Encodings. Groups and spaces are Hausdorff, as everywhere in the book, and "map" means continuous
map. A right `K`-space `F` is a left `K`-space through `f k = k⁻¹ • f`, as in `ChapterII.lean`.

A chart of `p : X → B` with fiber `F` over an open set `U ⊆ B` is a `TopComb.BundleChart F p`: a
homeomorphism `φ : F × U ≅ p⁻¹(U)` with `p (φ (f, u)) = u` (condition (1)); `φ.base` is `U`. A
fiber bundle with fiber `F` and structure group `K` is a set `Φ` of charts with
`TopComb.IsStructureBundle (fun f k => k⁻¹ • f) p Φ`: `p` is continuous, every point of `B` lies in
the domain of a chart of `Φ` (2), restrictions of charts of `Φ` to open subsets are in `Φ` (3),
and two charts `φ, ψ ∈ Φ` over the same `U` differ by a map `θ : U → K`,
`ψ (f, u) = φ (f θ(u), u)` (4). The maximality condition (5) is not imposed and the action of `K`
on `F` is not assumed effective. A principal `K`-bundle is `TopComb.IsPrincipalBundle p Φ`: the
case `F = K` with the right translation `k k'` as the right action.

From Section 2 on, a principal `K`-bundle is taken with its canonical action of Corollary II.1.2:
an action of `K` on `X` with `TopComb.HasEquivariantCharts K p`, that is, `p` is continuous and
every point of `B` lies in the domain of a chart `φ : K × U ≅ p⁻¹(U)` with
`φ (g k, u) = g φ (k, u)` (`BundleChart.IsEquivariant`). By Corollary II.1.2 every principal
bundle carries such an action, and the equivariant charts of such an action form a principal
bundle (`HasEquivariantCharts.isPrincipalBundle`).

The twisted product `F ×_K X` is `TauCeti.BalancedProduct K F X` with classes
`BalancedProduct.mk K f x = [f, x]`, and its projection `[f, x] ↦ p x` to `B` is
`TopComb.balancedProj K F p`. A cross section of `π : Z → B` is a map `s : B → Z` with
`π (s b) = b`, and a map over `B` is a map commuting with the projections to `B`. In Theorem II.2.7,
`Map(A, A')` with the compact-open topology and the action `((s, t) f)(a) = f(a s) t⁻¹` is
`TopComb.MapST S T A A'` (with `((s, t) • f).toMap a = t • f.toMap (s⁻¹ • a)`), the fibered
product `Δ = {(x, y) | p_X x = p_Y y}` with the action `(s, t)(x, y) = (s x, t y)` is
`TopComb.FiberProd hX hY` (points `δ` with coordinates `δ.fst`, `δ.snd`), and its projection to
`B` is `TopComb.FiberProd.proj`. In Corollary II.2.8, `Map_G(A, A')` is the `S × T`-invariant
subspace `TopComb.equivariantMaps G`, and `G` acts on `A ×_S X` by `g [a, x] = [g a, x]`
(`TopComb.balancedProductSMulLeft`).

For Section 5 the encodings are those of `ChapterIISection5.lean`: a compact Lie group is a group
with `LieGroup I ∞ G` and `CompactSpace G`, all orbits of `X` have type `G/H` when
`∀ x, IsOrbitOfType (orbit G x) H`, `N(H)/H` is `TopComb.NormalizerQuotient H`, acting on the
right of `G/H` by `TopComb.rightTranslate k q = q k`, and `X^H` is `TopComb.fixedSubMulAction H X`.
For a subgroup `N`, the projection `G → G/N` is `QuotientGroup.mk`, with the right action of `N`
on `G` (read as `g ↦ g n⁻¹`) and the charts `TopComb.cosetCharts N`
(`φ (m n, u) = φ (n, u) m⁻¹`), and `G ×_N A → G/N`, `[g, a] ↦ g N`, is `TopComb.twistedProj N A`
on `TopComb.TwistedProduct N A`, with the associated charts `TopComb.twistedCharts N A`.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction TauCeti TopComb

open scoped ContDiff

namespace CompactTransformationGroups

/-! ## Section II.1: fiber bundles -/

/-- **Theorem II.1.1** (p. 71). Let `p : X → B` be a bundle with fiber `F` and structure group `K`,
and let `F` also be a left `G`-space with the actions of `G` and `K` commuting. Then there is a
unique `G`-action on `X` covering the trivial action on `B` such that each chart
`φ : F × U ≅ p⁻¹(U)` is equivariant (`G` acting on `F × U` by `g (f, u) = (g f, u)`). -/
theorem theorem_II_1_1 {K F X B G : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [T2Space K] [TopologicalSpace F] [T2Space F] [MulAction K F] [ContinuousSMul K F]
    [TopologicalSpace X] [T2Space X] [TopologicalSpace B] [T2Space B] {p : X → B}
    {Φ : Set (BundleChart F p)} (hΦ : IsStructureBundle (fun (f : F) (k : K) => k⁻¹ • f) p Φ)
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [MulAction G F]
    [ContinuousSMul G F] [SMulCommClass G K F] :
    ∃ a : G → X → X, (∀ x : X, a 1 x = x) ∧ (∀ (g h : G) (x : X), a (g * h) x = a g (a h x)) ∧
      Continuous (fun q : G × X => a q.1 q.2) ∧ (∀ (g : G) (x : X), p (a g x) = p x) ∧
      (∀ φ ∈ Φ, ∀ (g : G) (f : F) (u : φ.base), a g (φ (f, u)) = φ (g • f, u)) ∧
      ∀ a' : G → X → X,
        (∀ φ ∈ Φ, ∀ (g : G) (f : F) (u : φ.base), a' g (φ (f, u)) = φ (g • f, u)) → a' = a := by
  have hcomm : ∀ (g : G) (f : F) (k : K), k⁻¹ • g • f = g • k⁻¹ • f :=
    fun g f k => (smul_comm g k⁻¹ f).symm
  exact ⟨hΦ.chartSMul, hΦ.one_chartSMul, hΦ.mul_chartSMul hcomm, hΦ.continuous_chartSMul hcomm,
    hΦ.proj_chartSMul, fun φ hφ g f u => hΦ.chartSMul_chart hcomm hφ g f u,
    fun a' ha' => hΦ.chartSMul_unique a' ha'⟩

/-- **Corollary II.1.2** (p. 72). If `p : X → B` is a principal `K`-bundle, then there is a
canonical free `K`-action on `X` which covers the identity on `B` and is left translation in the
fibers (each chart satisfies `φ (g k, u) = g φ (k, u)`). The map `p` induces a homeomorphism
`X / K ≅ B`. -/
theorem corollary_II_1_2 {K X B : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [T2Space K] [TopologicalSpace X] [T2Space X] [TopologicalSpace B] [T2Space B] {p : X → B}
    {Φ : Set (BundleChart K p)} (hΦ : IsPrincipalBundle p Φ) :
    ∃ _ : MulAction K X, ContinuousSMul K X ∧ (∀ φ ∈ Φ, φ.IsEquivariant) ∧
      (∀ (g : K) (x : X), p (g • x) = p x) ∧ (∀ (g : K) (x : X), g • x = x → g = 1) ∧
      ∃ e : orbitRel.Quotient K X ≃ₜ B, ∀ x : X, e (Quotient.mk _ x) = p x := by
  let _ := hΦ.principalMulAction
  have hX := hΦ.hasEquivariantCharts fun _ hφ => hΦ.isEquivariant_principalMulAction hφ
  exact ⟨hΦ.principalMulAction, hΦ.continuousSMul_mulAction fun g f k => mul_assoc g f k,
    fun _ hφ => hΦ.isEquivariant_principalMulAction hφ, hX.proj_smul,
    fun _ _ => hX.eq_one_of_smul_eq, hX.orbitHomeomorph, hX.orbitHomeomorph_mk⟩

section Lie

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] (I : ModelWithCorners ℝ E M)

include I

/-- **Remark after Corollary II.1.2** (p. 72, a theorem of Gleason proved in Section II.5). Every
free action of a compact Lie group `K` on a completely regular space `X` comes from a principal
bundle: the orbit map `X → X / K` is a principal `K`-bundle whose canonical action of Corollary
II.1.2 is the given one (its charts satisfy `φ (g k, u) = g φ (k, u)`). -/
theorem remark_II_1_2 {K : Type*} [TopologicalSpace K] [ChartedSpace M K] [Group K]
    [LieGroup I ∞ K] [CompactSpace K] {X : Type*} [TopologicalSpace X] [CompletelyRegularSpace X]
    [T2Space X] [MulAction K X] [ContinuousSMul K X]
    (hfree : ∀ (g : K) (x : X), g • x = x → g = 1) :
    ∃ Φ : Set (BundleChart K (Quotient.mk (orbitRel K X))),
      IsPrincipalBundle (Quotient.mk (orbitRel K X)) Φ ∧ ∀ φ ∈ Φ, φ.IsEquivariant := by
  have : IsTopologicalGroup K := topologicalGroup_of_lieGroup I ∞
  exact ⟨_, (hasEquivariantCharts_of_lieGroup I hfree).isPrincipalBundle, fun _ hφ => hφ⟩

end Lie

/-! ## Section II.2: associated bundles -/

/-- **Theorem II.2.4** (p. 74). Let `p : X → B` be a principal `K`-bundle and let `F` be a right
`K`-space. Then `π : F ×_K X → B`, `π [f, x] = p x`, is a bundle with fiber `F` and structure group
`K`, in which the composition `ψ : F × U → π⁻¹(U)`, `ψ (f, u) = [f, φ (e, u)]`, is a chart for
each chart `φ : K × U → p⁻¹(U)` of the principal bundle. -/
theorem theorem_II_2_4 {K F X B : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [T2Space K] [TopologicalSpace F] [T2Space F] [MulAction K F] [ContinuousSMul K F]
    [TopologicalSpace X] [T2Space X] [MulAction K X] [TopologicalSpace B] [T2Space B]
    {p : X → B} (h : HasEquivariantCharts K p) :
    ∃ Ψ : Set (BundleChart F (balancedProj K F p)),
      IsStructureBundle (fun (f : F) (k : K) => k⁻¹ • f) (balancedProj K F p) Ψ ∧
      ∀ φ : BundleChart K p, φ.IsEquivariant → ∃ ψ ∈ Ψ, ∃ hb : ψ.base = φ.base,
        ∀ (f : F) (u : ψ.base), ψ (f, u) = BalancedProduct.mk K f (φ (1, inclusion hb.le u)) :=
  ⟨_, h.isStructureBundle_balanced, fun φ hφ => ⟨h.balancedChart φ hφ, h.balancedChart_mem φ hφ,
    h.balancedChart_base φ hφ, fun f u => h.balancedChart_apply φ hφ (f, u)⟩⟩

/-- **Lemma II.2.5** (p. 75). In the situation of Theorem II.2.4, the square formed by
`F × X → X`, `F × X → F ×_K X`, `(f, x) ↦ [f, x]`, `p` and `π` is a pull-back diagram: the induced
map `F × X → X ×_B (F ×_K X)`, `(f, x) ↦ (x, [f, x])`, is a homeomorphism. -/
theorem lemma_II_2_5 {K F X B : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [T2Space K] [TopologicalSpace F] [T2Space F] [MulAction K F] [ContinuousSMul K F]
    [TopologicalSpace X] [T2Space X] [MulAction K X] [TopologicalSpace B] [T2Space B]
    {p : X → B} (h : HasEquivariantCharts K p) :
    ∃ e : F × X ≃ₜ {w : X × BalancedProduct K F X // p w.1 = balancedProj K F p w.2},
      ∀ (f : F) (x : X), (e (f, x) : X × BalancedProduct K F X) = (x, BalancedProduct.mk K f x) :=
  ⟨h.pullbackHomeomorph, h.pullbackHomeomorph_apply⟩

/-- **Theorem II.2.6** (p. 76). Let `p : X → B` be a principal `K`-bundle and let `Y` be a left
`K`-space, on which `K` acts on the right by `y k = k⁻¹ y`. Then there is a natural one-one
correspondence between the `K`-equivariant maps `f : X → Y` and the cross sections `f̄` of the
associated `Y`-bundle `Y ×_K X → B`, characterized by `f̄ (p x) = [f x, x]`. -/
theorem theorem_II_2_6 {K X B : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [T2Space K] [TopologicalSpace X] [T2Space X] [MulAction K X] [TopologicalSpace B]
    [T2Space B] {p : X → B} (h : HasEquivariantCharts K p) (Y : Type*) [TopologicalSpace Y]
    [T2Space Y] [MulAction K Y] [ContinuousSMul K Y] :
    ∃ e : {f : C(X, Y) // ∀ (g : K) (x : X), f (g • x) = g • f x} ≃
        {s : C(B, BalancedProduct K Y X) // ∀ b, balancedProj K Y p (s b) = b},
      ∀ f (x : X), (e f).1 (p x) = BalancedProduct.mk K (f.1 x) x :=
  ⟨h.equivariantMapEquivSection Y, h.equivariantMapEquivSection_apply Y⟩

/-- **Theorem II.2.7** (p. 77). Let `S` and `T` be topological groups, `A` a locally compact right
`S`-space and `A'` a right `T`-space, `p_X : X → B` a principal `S`-bundle and `p_Y : Y → B` a
principal `T`-bundle, and `Δ = {(x, y) | p_X x = p_Y y}` the principal `S × T`-bundle over `B`.
There is a canonical one-one correspondence between the maps `φ : A ×_S X → A' ×_T Y` over `B` and
the `S × T`-equivariant maps `Φ : Δ → Map(A, A')`, characterized by `φ [a, x] = [Φ(x, y)(a), y]`.
Thus these are also in one-one correspondence with the cross sections `φ̄` of the associated bundle
`Map(A, A') ×_{S × T} Δ → B`, given by `φ̄ (p (x, y)) = [Φ(x, y), (x, y)]`. -/
theorem theorem_II_2_7 {S T A A' X Y B : Type*} [Group S] [TopologicalSpace S]
    [IsTopologicalGroup S] [T2Space S] [Group T] [TopologicalSpace T] [IsTopologicalGroup T]
    [T2Space T] [TopologicalSpace A] [T2Space A] [LocallyCompactSpace A] [MulAction S A]
    [ContinuousSMul S A] [TopologicalSpace A'] [T2Space A'] [MulAction T A'] [ContinuousSMul T A']
    [TopologicalSpace X] [T2Space X] [MulAction S X] [TopologicalSpace Y] [T2Space Y]
    [MulAction T Y] [TopologicalSpace B] [T2Space B] {pX : X → B} {pY : Y → B}
    (hX : HasEquivariantCharts S pX) (hY : HasEquivariantCharts T pY) :
    ∃ e : {φ : C(BalancedProduct S A X, BalancedProduct T A' Y) //
        ∀ z, balancedProj T A' pY (φ z) = balancedProj S A pX z} ≃
        {Φ : C(FiberProd hX hY, MapST S T A A') // ∀ (st : S × T) δ, Φ (st • δ) = st • Φ δ},
      (∀ φ (δ : FiberProd hX hY) (a : A), φ.1 (BalancedProduct.mk S a δ.fst) =
        BalancedProduct.mk T (((e φ).1 δ).toMap a) δ.snd) ∧
      ∃ e' : {φ : C(BalancedProduct S A X, BalancedProduct T A' Y) //
          ∀ z, balancedProj T A' pY (φ z) = balancedProj S A pX z} ≃
          {s : C(B, BalancedProduct (S × T) (MapST S T A A') (FiberProd hX hY)) //
            ∀ b, balancedProj (S × T) (MapST S T A A') FiberProd.proj (s b) = b},
        ∀ φ (δ : FiberProd hX hY),
          (e' φ).1 (FiberProd.proj δ) = BalancedProduct.mk (S × T) ((e φ).1 δ) δ :=
  ⟨mapOverEquivFamily hX hY, fun φ δ a => (mk_mapOverEquivFamily hX hY φ δ a).symm,
    mapOverEquivSection hX hY, mapOverEquivSection_apply hX hY⟩

/-- **Corollary II.2.8** (p. 79). If, in Theorem II.2.7, `A` and `A'` are left `G`-spaces with the
`G`-actions commuting with the right `S`- and `T`-actions, then Theorem II.2.7 gives a one-one
correspondence between the `G`-equivariant maps `φ : A ×_S X → A' ×_T Y` over `B` and the cross
sections `φ̄` of the associated bundle `Map_G(A, A') ×_{S × T} Δ → B`: `φ̄ (p (x, y))` is
`[Φ(x, y), (x, y)]` for the `G`-equivariant map `Φ(x, y) : A → A'` with
`φ [a, x] = [Φ(x, y)(a), y]`. -/
theorem corollary_II_2_8 {S T A A' X Y B : Type*} [Group S] [TopologicalSpace S]
    [IsTopologicalGroup S] [T2Space S] [Group T] [TopologicalSpace T] [IsTopologicalGroup T]
    [T2Space T] [TopologicalSpace A] [T2Space A] [LocallyCompactSpace A] [MulAction S A]
    [ContinuousSMul S A] [TopologicalSpace A'] [T2Space A'] [MulAction T A'] [ContinuousSMul T A']
    [TopologicalSpace X] [T2Space X] [MulAction S X] [TopologicalSpace Y] [T2Space Y]
    [MulAction T Y] [TopologicalSpace B] [T2Space B] {pX : X → B} {pY : Y → B}
    (hX : HasEquivariantCharts S pX) (hY : HasEquivariantCharts T pY) (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [MulAction G A] [ContinuousSMul G A]
    [MulAction G A'] [ContinuousSMul G A'] [SMulCommClass G S A] [SMulCommClass G T A'] :
    letI := balancedProductSMulLeft S A X G
    letI := balancedProductSMulLeft T A' Y G
    ∃ e : {φ : C(BalancedProduct S A X, BalancedProduct T A' Y) //
        (∀ z, balancedProj T A' pY (φ z) = balancedProj S A pX z) ∧
          ∀ (g : G) z, φ (g • z) = g • φ z} ≃
        {s : C(B, BalancedProduct (S × T)
            (equivariantMaps (S := S) (T := T) (A := A) (A' := A') G) (FiberProd hX hY)) //
          ∀ b, balancedProj (S × T) _ FiberProd.proj (s b) = b},
      ∀ φ (δ : FiberProd hX hY),
        ∃ f : equivariantMaps (S := S) (T := T) (A := A) (A' := A') G,
          (e φ).1 (FiberProd.proj δ) = BalancedProduct.mk (S × T) f δ ∧
            ∀ a : A, φ.1 (BalancedProduct.mk S a δ.fst) =
              BalancedProduct.mk T ((f : MapST S T A A').toMap a) δ.snd :=
  ⟨equivariantMapOverEquivSection hX hY G, fun φ δ =>
    ⟨(equivariantMapOverEquivFamily hX hY G φ).1 δ,
      equivariantMapOverEquivSection_apply hX hY G φ δ,
      fun a => (mk_familyOfMap hX hY ⟨φ.1, φ.2.1⟩ δ a).symm⟩⟩

/-! ## Section II.5: one orbit type -/

section Lie

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] (I : ModelWithCorners ℝ E M)
  {G : Type*} [TopologicalSpace G] [ChartedSpace M G] [Group G] [LieGroup I ∞ G]

include I

/-- **Theorem II.5.8** (p. 88), first part, in the language of Section II.1. Suppose `X` is a
completely regular `G`-space, `G` compact Lie, and that all orbits have type `G/H`. Then the orbit
map `X → X/G` is the projection in a fiber bundle with fiber `G/H` and structure group `N(H)/H`
(acting by right translation on `G/H`), whose charts are `G`-equivariant. -/
theorem theorem_II_5_8_structureBundle [CompactSpace G] {X : Type*} [TopologicalSpace X]
    [CompletelyRegularSpace X] [T2Space X] [MulAction G X] [ContinuousSMul G X] {H : Subgroup G}
    (hX : ∀ x : X, IsOrbitOfType (orbit G x) H) :
    ∃ Φ : Set (BundleChart (G ⧸ H) (Quotient.mk (orbitRel G X))),
      IsStructureBundle (fun (q : G ⧸ H) (k : NormalizerQuotient H) => rightTranslate k q)
        (Quotient.mk (orbitRel G X)) Φ ∧
      ∀ φ ∈ Φ, ∀ (g : G) (q : G ⧸ H) (u : φ.base), φ (g • q, u) = g • φ (q, u) :=
  ⟨orbitCharts G X H, isStructureBundle_orbitMap_of_lieGroup I hX, fun _ hφ => hφ⟩

omit [FiniteDimensional ℝ E] in
/-- **Theorem II.5.8** (p. 88), converse. Every fiber bundle `p : X → B` with fiber `G/H` and
structure group `N(H)/H` (acting by right translation on `G/H`), `G` compact Lie, comes from an
action of `G` on `X` with all orbits of type `G/H`: the action of Theorem II.1.1 obtained from
left translation on `G/H` is continuous, all its orbits have type `G/H`, the charts are
equivariant, and `p` induces a homeomorphism `X/G ≅ B`. -/
theorem theorem_II_5_8_converse [CompactSpace G] {H : Subgroup G} {X B : Type*}
    [TopologicalSpace X] [T2Space X] [TopologicalSpace B] [T2Space B] {p : X → B}
    {Φ : Set (BundleChart (G ⧸ H) p)}
    (hΦ : IsStructureBundle (fun (q : G ⧸ H) (k : NormalizerQuotient H) => rightTranslate k q)
      p Φ) :
    ∃ _ : MulAction G X, ContinuousSMul G X ∧ (∀ x : X, IsOrbitOfType (orbit G x) H) ∧
      (∀ φ ∈ Φ, ∀ (g : G) (q : G ⧸ H) (u : φ.base), φ (g • q, u) = g • φ (q, u)) ∧
      ∃ e : orbitRel.Quotient G X ≃ₜ B, ∀ x : X, e (Quotient.mk _ x) = p x := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  let _ := hΦ.cosetMulAction
  exact ⟨hΦ.cosetMulAction, hΦ.continuousSMul_mulAction fun g q k => rightTranslate_smul_comm g q k,
    hΦ.isOrbitOfType_cosetMulAction, fun _ hφ g q u => hΦ.cosetMulAction_chart hφ g q u,
    hΦ.cosetOrbitHomeomorph, hΦ.cosetOrbitHomeomorph_mk⟩

/-- **Theorem II.5.9** (p. 89), second sentence. Let `G` be compact Lie and let `X` be a `G`-space
all of whose orbits have type `G/H`, with `N = N(H)`. Then `G → G/N` is a principal `N`-bundle,
`G ×_N X^H → G/N` is the associated bundle with fiber `X^H`, and `X` is equivalent to it: the map
`G ×_N X^H → X`, `[g, x] ↦ g(x)`, is an equivariant homeomorphism. -/
theorem theorem_II_5_9_associatedBundle [CompactSpace G] {H : Subgroup G}
    (hH : IsClosed (H : Set G)) {X : Type*} [TopologicalSpace X] [T2Space X] [MulAction G X]
    [ContinuousSMul G X] (hX : ∀ x : X, IsOrbitOfType (orbit G x) H) :
    IsPrincipalBundle (QuotientGroup.mk : G → G ⧸ Subgroup.normalizer (H : Set G))
        (cosetCharts (Subgroup.normalizer (H : Set G))) ∧
      IsStructureBundle
        (fun (x : fixedSubMulAction H X) (n : Subgroup.normalizer (H : Set G)) => n⁻¹ • x)
        (twistedProj (Subgroup.normalizer (H : Set G)) (fixedSubMulAction H X))
        (twistedCharts (Subgroup.normalizer (H : Set G)) (fixedSubMulAction H X)) ∧
      ∃ e : TwistedProduct (Subgroup.normalizer (H : Set G)) (fixedSubMulAction H X) ≃ₜ X,
        (∀ (g : G) z, e (g • z) = g • e z) ∧
          ∀ (g : G) (x : fixedSubMulAction H X), e (TwistedProduct.mk g x) = g • (x : X) := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have hsec := exists_localSection_of_lieGroup I _ (isClosed_normalizer hH)
  exact ⟨isPrincipalBundle_cosetCharts hsec, isStructureBundle_twistedCharts _ hsec,
    fixedTwistedHomeomorph hX, fixedTwistedHomeomorph_smul hX, fixedTwistedHomeomorph_mk hX⟩

end Lie

end CompactTransformationGroups

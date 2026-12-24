module

public import TomDieck.ChapterI.Section9
public import TopComb.TransformationGroups.VectorBundleSum.FixedPoints
public import TopComb.TransformationGroups.VectorBundleSum.Grassmannian

/-!
# Chapter I, Section 9: inverse bundles

T. tom Dieck, *Transformation Groups*, I.9, Proposition (9.7) (p. 69), with Exercises (9.10.2) and
(9.10.3) (p. 72), which are used in its proof, and Exercise (9.10.4) (p. 72) on fixed point sets.

The Whitney sum of `G`-vector bundles is `EquivariantVectorBundle.whitneySum`. The bundle `F` is
inverse to `E` if `E ⊕ F ≅ X × V` for a finite-dimensional representation `V` of `G`
(`EquivariantVectorBundle.IsInverse`). As in the book, `G` is a compact Lie group; `𝕜` is `ℝ`
or `ℂ`.

**Numerable of finite type.** We read this condition as a condition on one covering: `E` is trivial
over the sets of a finite `G`-numerable covering of `X`
(`EquivariantVectorBundle.IsNumerableFiniteType`). This is what the proof of (9.7) uses and what it
gives. Such a bundle is numerable and of finite type in the sense of (9.1); over paracompact
Hausdorff spaces the condition is equivalent to finite type (`numerableFiniteType_I_9_7`).
-/

@[expose] public section

open Set Topology MulAction CategoryTheory TopComb TopComb.LinearBundle
  TopComb.EquivariantVectorBundle

open scoped Manifold ContDiff

namespace TomDieck

universe u v w t

/-! ### Whitney sums and inverse bundles, p. 69 -/

section Definitions

variable {𝕜 : Type w} [RCLike 𝕜] {G : Type t} [Group G] [TopologicalSpace G] {X : Type u}
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]

/-- **Whitney sums** (p. 69). The points of `E ⊕ F` over `x` are the pairs `(v, w)` with `v ∈ E_x`
and `w ∈ F_x`; the total space is a subspace of `E × F`, and `G` acts by `g (v, w) = (g v, g w)`. -/
theorem whitneySum_I_9 (E F : EquivariantVectorBundle.{u, v, w, t} 𝕜 G X) :
    IsEmbedding (fun e : (E.whitneySum F).Total => (E.sumFst F e, E.sumSnd F e)) ∧
      range (fun e : (E.whitneySum F).Total => (E.sumFst F e, E.sumSnd F e)) =
        {p | p.1.proj = p.2.proj} ∧
      ∀ (g : G) e, E.sumFst F (g • e) = g • E.sumFst F e ∧
        E.sumSnd F (g • e) = g • E.sumSnd F e := by
  refine ⟨⟨⟨?_⟩, fun e e' h => ?_⟩, ?_, fun g e => ⟨E.sumFst_smul F g e, E.sumSnd_smul F g e⟩⟩
  · refine le_antisymm ?_ ?_
    · exact continuous_iff_le_induced.1 ((E.continuous_sumFst F).prodMk (E.continuous_sumSnd F))
    · let _ : TopologicalSpace (E.whitneySum F).Total :=
        .induced (fun e => (E.sumFst F e, E.sumSnd F e)) inferInstance
      have h : Continuous fun e : (E.whitneySum F).Total => (E.sumFst F e, E.sumSnd F e) :=
        continuous_induced_dom
      exact continuous_id_iff_le.1 (continuous_sum_iff.2 ⟨E.continuous_proj.comp
        (continuous_fst.comp h), continuous_fst.comp h, continuous_snd.comp h⟩)
  · exact sum_ext (congrArg (fun p => p.1.proj) h) (congrArg Prod.fst h) (congrArg Prod.snd h)
  · ext ⟨⟨x, v⟩, ⟨y, w⟩⟩
    constructor
    · rintro ⟨e, h⟩
      rw [← h]
      rfl
    · intro h
      obtain rfl : x = y := h
      exact ⟨⟨x, (v, w)⟩, rfl⟩

/-- **Inverse bundles** (p. 69). A bundle `F` is inverse to `E` if the Whitney sum `E ⊕ F` is
isomorphic to a trivial bundle `X × V`, `V` a representation of `G`. -/
theorem definition_I_9_inverse (E F : EquivariantVectorBundle.{u, v, w, t} 𝕜 G X) :
    E.IsInverse F ↔ ∃ (V : Type v) (_ : AddCommGroup V) (_ : Module 𝕜 V) (_ : TopologicalSpace V)
      (_ : IsTopologicalAddGroup V) (_ : ContinuousSMul 𝕜 V) (_ : T2Space V)
      (_ : FiniteDimensional 𝕜 V) (_ : DistribMulAction G V) (_ : SMulCommClass G 𝕜 V)
      (_ : ContinuousSMul G V), Nonempty (E.whitneySum F ≅ trivial 𝕜 G X V) :=
  Iff.rfl

/-- **Numerable of finite type** (pp. 67 and 69): `E` is trivial over the sets of a finite
`G`-numerable covering of `X`. -/
theorem definition_I_9_7_numerableFiniteType (E : EquivariantVectorBundle.{u, v, w, t} 𝕜 G X) :
    E.IsNumerableFiniteType ↔
      ∃ (n : ℕ) (U : Fin n → SubMulAction G X) (s : PartitionOfUnity (Fin n) X),
        (∀ j, IsOpen (U j : Set X)) ∧ (∀ j, Function.support (s j) ⊆ U j) ∧
          (∀ j (g : G) (x : X), s j (g • x) = s j x) ∧ ∀ j, E.IsTrivialOver (U j) :=
  Iff.rfl

/-- A bundle which is numerable of finite type is numerable and of finite type (9.1). For a compact
group `G` and a paracompact Hausdorff space `X`, every bundle of finite type is numerable of finite
type. -/
theorem numerableFiniteType_I_9_7 (E : EquivariantVectorBundle.{u, v, w, t} 𝕜 G X) :
    (E.IsNumerableFiniteType → E.IsNumerable ∧ E.IsFiniteType) ∧
      ([IsTopologicalGroup G] → [CompactSpace G] → [T2Space X] → [ParacompactSpace X] →
        E.IsFiniteType → E.IsNumerableFiniteType) :=
  ⟨fun h => ⟨h.isNumerable, h.isFiniteType⟩, fun h => h.isNumerableFiniteType⟩

end Definitions

section Lie

variable {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  {HG : Type*} [TopologicalSpace HG] (I : ModelWithCorners ℝ EG HG) [I.Boundaryless]
  {G : Type t} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [ChartedSpace HG G]
  [LieGroup I ∞ G] [CompactSpace G] [T2Space G] {X : Type u} [TopologicalSpace X] [MulAction G X]
  [ContinuousSMul G X]

include I

/-! ### Exercise (9.10.2) -/

section InnerProducts

variable {𝕜 : Type w} [RCLike 𝕜]

/-- **Exercise I.(9.10.2)** (p. 72), first half. A numerable `G`-vector bundle has a `G`-invariant
inner product: a continuous inner product on the fibres with `⟨g v, g w⟩_{gx} = ⟨v, w⟩_x`. -/
theorem exercise_I_9_10_2 {E : EquivariantVectorBundle.{u, v, w, t} 𝕜 G X} (hE : E.IsNumerable) :
    ∃ m : E.InvariantInnerProduct, ∀ (g : G) (x : X) (v w : E.Fiber x) (v' w' : E.Fiber (g • x)),
      g • (⟨x, v⟩ : E.Total) = ⟨g • x, v'⟩ → g • (⟨x, w⟩ : E.Total) = ⟨g • x, w'⟩ →
        m.inner v' w' = m.inner v w := by
  obtain ⟨m⟩ := hE.exists_invariantInnerProduct (hasLocalSection_I_9 I)
  exact ⟨m, fun _ _ _ _ _ _ hv hw => m.inner_of_smul_eq hv hw⟩

/-- **Exercise I.(9.10.2)** (p. 72), second half. A short exact sequence
`0 → E' → E → E'' → 0` of `G`-vector bundles, `E` numerable, splits: there is a right inverse `r` of
`q : E → E''`, and `(i, r) : E' ⊕ E'' → E` is an isomorphism. Only `E` has to be numerable. -/
theorem exercise_I_9_10_2_splitting {E E' E'' : EquivariantVectorBundle.{u, v, w, t} 𝕜 G X}
    (hE : E.IsNumerable) (i : E' ⟶ E) (hi : ∀ x, Function.Injective (fiberMap i x)) (q : E ⟶ E'')
    (hq : ∀ x, Function.Surjective (fiberMap q x))
    (hiq : ∀ x, LinearMap.range (fiberMap i x) = LinearMap.ker (fiberMap q x)) :
    ∃ (r : E'' ⟶ E) (φ : E'.whitneySum E'' ≅ E), r ≫ q = 𝟙 E'' ∧
      ∀ x (p : E'.Fiber x × E''.Fiber x),
        fiberMap φ.hom x p = fiberMap i x p.1 + fiberMap r x p.2 :=
  hE.exists_section (hasLocalSection_I_9 I) i hi q hq hiq

end InnerProducts

/-! ### Exercise (9.10.3) -/

section Canonical

variable {𝕜 : Type} [RCLike 𝕜]

omit [IsTopologicalGroup G] [ChartedSpace HG G] [LieGroup I ∞ G] [CompactSpace G] [T2Space G]
  [I.Boundaryless] [FiniteDimensional ℝ EG] in
omit I in
/-- **Exercise I.(9.10.3)** (p. 72). Let `V = 𝕜ⁿ` with a unitary representation `π` of `G`. The
canonical bundle `E_k(V)` over the Grassmann manifold `G_k(V)` of `k`-dimensional subspaces of `V`
is a `k`-dimensional `G`-vector bundle with total space `{(x, v) | x ∈ G_k(V), v ∈ x}`, a subspace
of `G_k(V) × V`; the action is `g (x, v) = (g x, g v)`, and `g x = π(g)(x)` for subspaces `x`. -/
theorem exercise_I_9_10_3 [ContinuousInv G] {n : ℕ}
    {π : ContRepresentation 𝕜 G (EuclideanSpace 𝕜 (Fin n))} (hπ : Continuous π)
    (hu : ContRepresentation.IsUnitary π) (k : ℕ) :
    ∃ (Φ : TauCeti.finiteGrassmannian 𝕜 k n ≃ₜ planes hπ hu k)
      (E : EquivariantVectorBundle.{0, v, 0, t} 𝕜 G (planes hπ hu k)) (T : E.RepresentationMap π),
      (∀ V, (Φ V).1.subspace = V.toEuclidean) ∧
      (∀ (g : G) (x : planes hπ hu k), (g • x).1.subspace = x.1.subspace.map (π g).toLinearMap) ∧
      (∀ x, Module.finrank 𝕜 (E.Fiber x) = k) ∧
      IsEmbedding (fun e : E.Total => (e.proj, T.toFun e)) ∧
      range (fun e : E.Total => (e.proj, T.toFun e)) = {p | p.2 ∈ p.1.1.subspace} ∧
      ∀ (g : G) e, ((g • e).proj, T.toFun (g • e)) = (g • e.proj, π g (T.toFun e)) :=
  ⟨planesHomeomorph hπ hu k, canonicalPlanes hπ hu k, canonicalPlanesMap hπ hu k,
    subspace_planesHomeomorph hπ hu k, fun g x => x.1.subspace_smul g,
    finrank_canonicalPlanes hπ hu, isEmbedding_canonicalPlanes hπ hu k,
    range_canonicalPlanes hπ hu k, fun g e => Prod.ext (proj_smul _ g e)
      ((canonicalPlanesMap hπ hu k).map_smul g e)⟩

end Canonical

/-! ### Proposition (9.7) -/

section Inverse

variable {𝕜 : Type} [RCLike 𝕜]

/-- **Proposition I.(9.7)** (p. 69). A `G`-vector bundle `E` over `X` has an inverse bundle if and
only if it is numerable of finite type. -/
theorem proposition_I_9_7 {E : EquivariantVectorBundle.{u, v, 0, t} 𝕜 G X} :
    (∃ F, E.IsInverse F) ↔ E.IsNumerableFiniteType :=
  exists_isInverse_iff_isNumerableFiniteType I

/-- **Proposition I.(9.7)** (p. 69), over paracompact Hausdorff spaces: `E` has an inverse bundle if
and only if it is of finite type. -/
theorem proposition_I_9_7_paracompact [ParacompactSpace X] [T2Space X]
    {E : EquivariantVectorBundle.{u, v, 0, t} 𝕜 G X} :
    (∃ F, E.IsInverse F) ↔ E.IsFiniteType :=
  (proposition_I_9_7 I).trans isNumerableFiniteType_iff_isFiniteType

/-- Over a compact Hausdorff space every `G`-vector bundle has an inverse bundle. -/
theorem proposition_I_9_7_compact [CompactSpace X] [T2Space X]
    (E : EquivariantVectorBundle.{u, v, 0, t} 𝕜 G X) : ∃ F, E.IsInverse F :=
  E.exists_isInverse_of_compactSpace I

omit [T2Space G] [LieGroup I ∞ G] [ChartedSpace HG G] [FiniteDimensional ℝ EG]
  [I.Boundaryless] in
omit I in
/-- The first step of the proof of (9.7) (p. 69): if `E` has an inverse bundle, then there is a
`G`-map `f` from `X` to the space of subspaces of a unitary representation `V` of `G` such that `E`
is induced by `f` from the canonical bundle. -/
theorem classifyingMap_I_9_7 {E F : EquivariantVectorBundle.{u, v, 0, t} 𝕜 G X}
    (h : E.IsInverse F) :
    ∃ (n : ℕ) (π : ContRepresentation 𝕜 G (EuclideanSpace 𝕜 (Fin n))) (hπ : Continuous π)
      (hu : ContRepresentation.IsUnitary π)
      (f : EquivariantMap G X (RepresentationGrassmannian hπ hu)),
        Nonempty (E ≅ (canonicalBundle.{v} hπ hu).induced f) := by
  obtain ⟨n, π, T, hπ, hu, hT⟩ := h.exists_representationMap
  exact ⟨n, π, hπ, hu, hT.classifyingMap hπ hu, ⟨hT.isoInducedCanonical hπ hu⟩⟩

/-- The second step of the proof of (9.7) (p. 69): if `E` is numerable of finite type, then there is
a `G`-map from the total space of `E` to a representation `U` of `G` which is linear and injective
on the fibres. -/
theorem fibrewiseInjective_I_9_7 {E : EquivariantVectorBundle.{u, v, 0, t} 𝕜 G X}
    (hE : E.IsNumerableFiniteType) :
    ∃ (n : ℕ) (π : ContRepresentation 𝕜 G (EuclideanSpace 𝕜 (Fin n)))
      (T : E.RepresentationMap π), Continuous π ∧ ContRepresentation.IsUnitary π ∧
        T.IsFibrewiseInjective :=
  hE.exists_representationMap (hasLocalSection_I_9 I)

end Inverse

end Lie

/-! ### Fixed point sets, p. 72 -/

section Fixed

variable {𝕜 : Type w} [RCLike 𝕜] {G : Type t} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {X : Type u} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  (E : EquivariantVectorBundle.{u, v, w, t} 𝕜 G X) (H : Subgroup G) [CompactSpace H]

/-- **Exercise (9.10.4)** (p. 72), first part. Let `p : E → X` be a `G`-vector bundle and `H` a
compact subgroup of `G`. Then `p^H : E^H → X^H` is an `NH/H`-vector bundle: there is an
`NH/H`-vector bundle `F` over `X^H` with an embedding of its total space onto the subspace `E^H` of
`E`, which covers the inclusion `X^H ⊂ X`, is linear on the fibres and commutes with the action. -/
theorem exercise_I_9_10_4 :
    ∃ (F : EquivariantVectorBundle.{u, v, w, t} 𝕜 (NormalizerQuotient H) (fixedSubMulAction H X))
      (j : F.Total → E.Total), IsEmbedding j ∧ range j = fixedPoints H E.Total ∧
        (∀ e, (j e).proj = e.proj) ∧ (∀ x, LinearAt 𝕜 j x x) ∧
          ∀ (n : Subgroup.normalizer (H : Set G)) e,
            j ((n : NormalizerQuotient H) • e) = (n : G) • j e :=
  ⟨E.fixedBundle H, E.fixedBundleTo H, E.isEmbedding_fixedBundleTo H, E.range_fixedBundleTo H,
    fun _ => rfl, E.linearAt_fixedBundleTo H, E.fixedBundleTo_smul H⟩

/-- **Exercise (9.10.4)** (p. 72), second part: `E^H` is a direct summand of the restriction
`E|X^H`. There are `NH`-vector bundles `F`, `C` over `X^H` and an isomorphism `F ⊕ C ≅ E|X^H` which
maps `F` onto the subspace `E^H` of `E`. -/
theorem exercise_I_9_10_4_summand :
    ∃ (F C : EquivariantVectorBundle.{u, v, w, t} 𝕜 (Subgroup.normalizer (H : Set G))
        (fixedSubMulAction H X)) (i : F.whitneySum C ≅ E.restrictFixed H),
      range (fun e : F.Total => E.restrictFixedTo H (total i.hom (total (F.whitneySumInl C) e))) =
        fixedPoints H E.Total := by
  refine ⟨E.fixedNormalizerBundle H, E.fixedComplement H, E.fixedSummandIso H, ?_⟩
  refine Eq.trans (congrArg range (funext fun e => ?_)) (E.range_fixedBundleTo H)
  exact congrArg (fun f => E.restrictFixedTo H (total f e)) (E.whitneySumInl_comp_fixedSummandIso H)

end Fixed

end TomDieck

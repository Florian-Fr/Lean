module

public import TopComb.CompactLie.SemisimpleCover
public import TauCeti.AlgebraicTopology.UniversalCover.Group
public import TauCeti.AlgebraicTopology.UniversalCover.Covering
public import TauCeti.Geometry.Manifold.Topology
public import TauCeti.Geometry.Lie.AutomaticSmoothness
public import TauCeti.Geometry.Lie.Functor
public import TauCeti.Geometry.Lie.Exponential.Generation
public import TauCeti.Geometry.Lie.Exponential.Classification
public import TauCeti.Geometry.Lie.Adjoint.InvariantForm
public import TauCeti.Geometry.Lie.Adjoint.Exponential.Formula
public import TauCeti.Geometry.Lie.Subgroup.Commutative
public import TauCeti.Geometry.Lie.Subgroup.LieAlgebra
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal

/-!
# Weyl's theorem: the universal covering group of a compact semisimple Lie group is compact

Bredon, *Introduction to Compact Transformation Groups*, Theorem 0.6.10 (p. 30). A compact
connected Lie group `G` is semisimple when the identity component of its centre is trivial (p. 30),
that is, when its centre is finite. The proof here is not the book's (de Rham's theorem and
invariant one-forms): it goes through the extension of additive maps of `π₁(G)` by Haar averaging
(`TopComb.SemisimpleCover.finite_ker_of_forall_eq_one`), and needs only that a compact connected
Lie group with finite centre has no nontrivial continuous homomorphism to the circle.

* `TopComb.SemisimpleCover.eq_zero_of_forall_lie_eq_zero`: for a connected Lie group with finite
  centre, the centre of the Lie algebra is `0` (a central `Y` generates a one-parameter subgroup of
  the centre, which is constant).
* `TopComb.SemisimpleCover.lieHom_eq_zero`: for a compact Lie group whose Lie algebra has trivial
  centre, every Lie algebra homomorphism to an abelian Lie algebra is `0`. With an `Ad`-invariant
  inner product `B`, an element `Y ≠ 0` orthogonal to the kernel `W` would be central, because
  `B ⁅X, Y⁆ ⁅X, Y⁆ = -B Y ⁅X, ⁅X, Y⁆⁆` and `⁅X, ⁅X, Y⁆⁆ ∈ W`.
* `TopComb.SemisimpleCover.eq_one_of_finite_center`: a compact connected Lie group with finite
  centre has no nontrivial continuous homomorphism to the circle.
* `TopComb.SemisimpleCover.finite_fundamentalGroup_of_finite_center` and
  `TopComb.SemisimpleCover.compactSpace_universalCover_of_finite_center`: Theorem 0.6.10.
-/

@[expose] public section

open Set Topology Function TauCeti TauCeti.Lie
open scoped ContDiff Manifold

namespace TopComb.SemisimpleCover

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

/-- **Charted spaces are first countable**: a space with charts in a first countable model space
is first countable. -/
theorem firstCountableTopology_of_chartedSpace {H M : Type*} [TopologicalSpace H]
    [FirstCountableTopology H] [TopologicalSpace M] [ChartedSpace H M] :
    FirstCountableTopology M := by
  refine ⟨fun x ↦ ?_⟩
  let e := chartAt H x
  have : FirstCountableTopology e.source :=
    (e.isOpenEmbedding_restrict.isEmbedding).firstCountableTopology
  have h := (e.open_source.isOpenEmbedding_subtypeVal).map_nhds_eq ⟨x, mem_chart_source H x⟩
  rw [← h]
  infer_instance

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]

omit [FiniteDimensional ℝ E] [Group G] [LieGroup I ∞ G] in
include I in
/-- **Lie groups are first countable**: a Lie group modelled on a real normed space is first
countable. -/
theorem firstCountableTopology_of_lieGroup : FirstCountableTopology G := by
  have : FirstCountableTopology H := I.isClosedEmbedding.isEmbedding.firstCountableTopology
  exact firstCountableTopology_of_chartedSpace (H := H)

include I in
/-- **The centre of the Lie algebra of a Lie group with finite centre is trivial.** For `Y`
central in the Lie algebra of a connected Lie group `G` with finite centre, `t ↦ exp (t Y)` is a
continuous map from `ℝ` to the finite centre of `G`, hence constant, so `Y = 0`. -/
theorem eq_zero_of_forall_lie_eq_zero [ConnectedSpace G] [Finite (Subgroup.center G)]
    (Y : LeftInvariantDerivation I G) (hY : ∀ X : LeftInvariantDerivation I G, ⁅X, Y⁆ = 0) :
    Y = 0 := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have hcen : ∀ t : ℝ, lieExp (I := I) (t • Y) ∈ Subgroup.center G := by
    intro t
    have h := (mem_centralizer_iff_forall_Ad_apply_eq_self (I := I) (K := ⊤)
      (by simp) (by simpa using isPreconnected_univ) (lieExp (I := I) (t • Y))).2
      fun X _ ↦ Ad_lieExp_smul_apply_eq_self_of_lie_eq_zero (by rw [← lie_skew, hY, neg_zero]) t
    simpa [Subgroup.centralizer_univ] using h
  let c : ℝ → Subgroup.center G := fun t ↦
    ⟨oneParameterSubgroup (I := I) Y (Multiplicative.ofAdd t), by
      rw [oneParameterSubgroup_apply]; exact hcen t⟩
  have hc : Continuous c :=
    (contMDiff_oneParameterSubgroup (I := I) Y).continuous.subtype_mk _
  have hconst : ∀ t, oneParameterSubgroup (I := I) Y (Multiplicative.ofAdd t) = 1 := fun t ↦ by
    have := congrArg Subtype.val (hc.isConst_of_preconnectedSpace t 0)
    simpa [c, oneParameterSubgroup_apply, lieExp_zero] using this
  apply oneParameterSubgroup_injective (I := I) (G := G)
  ext t
  obtain ⟨t, rfl⟩ := Multiplicative.ofAdd.surjective t
  rw [hconst, oneParameterSubgroup_apply, smul_zero, lieExp_zero]

include I in
/-- **Lie algebra homomorphisms to abelian Lie algebras vanish** on the Lie algebra of a compact
Lie group whose Lie algebra has trivial centre. With an `Ad`-invariant inner product `B`, write an
element `X₀` with `L X₀ ≠ 0` as `w + Y`, `w ∈ ker L`, `Y ⊥ ker L`. For every `X`, with
`Z = ⁅X, Y⁆`, invariance gives `B Z Z = -B Y ⁅X, Z⁆ = 0`, since `⁅X, Z⁆ ∈ ker L`; so `Y` is
central, `Y = 0` and `L X₀ = 0`. -/
theorem lieHom_eq_zero [T2Space G] [CompactSpace G]
    (hZ : ∀ Y : LeftInvariantDerivation I G, (∀ X : LeftInvariantDerivation I G, ⁅X, Y⁆ = 0) →
      Y = 0)
    {A : Type*} [LieRing A] [LieAlgebra ℝ A] (hA : ∀ a b : A, ⁅a, b⁆ = 0)
    (L : LeftInvariantDerivation I G →ₗ⁅ℝ⁆ A) (X₀ : LeftInvariantDerivation I G) : L X₀ = 0 := by
  have : FiniteDimensional ℝ (LeftInvariantDerivation I G) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  obtain ⟨B, hBs, hBpos, hBinv⟩ := exists_isSymm_bilinForm_Ad_invariant (I := I) (G := G)
  have hlie := lieInvariant_of_isInvariantForm hBinv
  let W : Submodule ℝ (LeftInvariantDerivation I G) := (L : _ →ₗ[ℝ] A).ker
  have hpos : ∀ w : W, (∀ v : W, B.restrict W v w = 0 ∨ B.restrict W w v = 0) → w = 0 := by
    intro w hw
    by_contra hne
    have hw0 : (w : LeftInvariantDerivation I G) ≠ 0 := fun h ↦ hne (Subtype.ext h)
    have := hw w
    simp only [LinearMap.BilinForm.restrict_apply, LinearMap.domRestrict_apply, or_self] at this
    exact (hBpos _ hw0).ne' this
  have hnd : (B.restrict W).Nondegenerate :=
    ⟨fun w hw ↦ hpos w fun v ↦ .inr (hw v), fun w hw ↦ hpos w fun v ↦ .inl (hw v)⟩
  have hcompl := B.isCompl_orthogonal_of_restrict_nondegenerate hBs.isRefl hnd
  obtain ⟨w, hw, Y, hY, rfl⟩ := Submodule.mem_sup.1
    (hcompl.sup_eq_top ▸ Submodule.mem_top (x := X₀))
  have hW : ∀ v ∈ W, B v Y = 0 := fun v hv ↦ (LinearMap.BilinForm.mem_orthogonal_iff.1 hY) v hv
  have hYc : ∀ X : LeftInvariantDerivation I G, ⁅X, Y⁆ = 0 := by
    intro X
    by_contra hne
    have hmem : ⁅X, ⁅X, Y⁆⁆ ∈ W := by
      change L ⁅X, ⁅X, Y⁆⁆ = 0
      rw [LieHom.map_lie, hA]
    have h1 := hlie X Y ⁅X, Y⁆
    have h2 : B Y ⁅X, ⁅X, Y⁆⁆ = 0 := by rw [← hBs.eq]; exact hW _ hmem
    rw [h2, neg_zero] at h1
    exact (hBpos _ hne).ne' h1
  rw [hZ Y hYc, add_zero]
  exact hw

/-- **The circle is a smooth Lie group**: the circle as a Lie group of class `C^∞`, a scoped
instance of `TopComb.SemisimpleCover`. -/
scoped instance lieGroupCircle : LieGroup (𝓡 1) ∞ Circle := LieGroup.of_le (n := ω) le_top

/-- **The Lie algebra of the circle is abelian.** -/
theorem lie_circle_eq_zero (a b : LeftInvariantDerivation (𝓡 1) Circle) : ⁅a, b⁆ = 0 := by
  have h := lieSubalgebraOfSubgroup_top (I := 𝓡 1) (G := Circle)
  exact lie_eq_zero_of_mem_lieSubalgebraOfSubgroup (K := ⊤) (by rw [h]; trivial)
    (by rw [h]; trivial)

include I in
/-- **A compact connected Lie group with finite centre has no characters.** Every continuous
homomorphism `φ` from a compact connected Lie group with finite centre to the circle is trivial:
its Lie map vanishes (`lieHom_eq_zero`), so `φ` is trivial on the image of the exponential map,
which generates the group. -/
theorem eq_one_of_finite_center [CompactSpace G] [ConnectedSpace G] [Finite (Subgroup.center G)]
    (φ : G →ₜ* Circle) : φ = 1 := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  have hL := lieHom_eq_zero I (eq_zero_of_forall_lie_eq_zero I) lie_circle_eq_zero
    (lieMap (φ.toContMDiffMonoidMorphism I (𝓡 1)))
  have hexp : range (lieExp (I := I) (G := G)) ⊆ ((φ : G →* Circle).ker : Set G) := by
    rintro _ ⟨X, rfl⟩
    have := map_lieExp (φ.toContMDiffMonoidMorphism I (𝓡 1)) X
    simp only [ContinuousMonoidHom.coe_toContMDiffMonoidMorphism] at this
    rw [SetLike.mem_coe, MonoidHom.mem_ker]
    change φ (lieExp X) = 1
    rw [this, hL, lieExp_zero]
  have htop := closure_range_lieExp_eq_top (I := I) (G := G)
  have hle : Subgroup.closure (range (lieExp (I := I) (G := G))) ≤ (φ : G →* Circle).ker :=
    (Subgroup.closure_le _).2 hexp
  rw [htop] at hle
  refine DFunLike.ext _ _ fun g ↦ ?_
  exact MonoidHom.mem_ker.1 (hle (Subgroup.mem_top g))

include I in
/-- **Weyl's theorem, kernel form.** For a compact connected Lie group `G` with finite centre,
the kernel of the universal covering homomorphism `G̃ → G` is finite, and `G̃` is compact. -/
theorem finite_ker_and_compactSpace_of_finite_center [CompactSpace G] [ConnectedSpace G]
    [Finite (Subgroup.center G)] :
    let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
    let _ := I.locallyPathConnectedSpace_of_chartedSpace G
    let _ := I.semilocallySimplyConnectedSpace G
    Finite (UniversalCover.projHom (G := G) : UniversalCover (1 : G) →* G).ker ∧
      CompactSpace (UniversalCover (1 : G)) := by
  intro _ _ _
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  have := firstCountableTopology_of_lieGroup I (G := G)
  let p : UniversalCover (1 : G) →* G := UniversalCover.projHom (G := G)
  have hp : IsCoveringMap p := UniversalCover.isCoveringMap_projHom
  have hfin : Finite p.ker := finite_ker_of_forall_eq_one hp (eq_one_of_finite_center I)
  have := locallyCompactSpace hp
  exact ⟨hfin, compactSpace_of_finite_ker hp hfin⟩

include I in
/-- **Weyl's theorem, `π₁` form** (Bredon, *Introduction to Compact Transformation Groups*, proof
of Theorem 0.6.10, p. 30). A compact connected Lie group with finite centre has finite fundamental
group. -/
theorem finite_fundamentalGroup_of_finite_center [CompactSpace G] [ConnectedSpace G]
    [Finite (Subgroup.center G)] : Finite (FundamentalGroup G 1) := by
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  let _ := I.locallyPathConnectedSpace_of_chartedSpace G
  let _ := I.semilocallySimplyConnectedSpace G
  have := (finite_ker_and_compactSpace_of_finite_center I (G := G)).1
  exact Finite.of_equiv _ UniversalCover.kerProjHomEquivFundamentalGroup.toEquiv

include I in
/-- **Weyl's theorem** (Bredon, *Introduction to Compact Transformation Groups*, Theorem 0.6.10,
p. 30). The universal covering group of a compact connected Lie group with finite centre is
compact. -/
theorem compactSpace_universalCover_of_finite_center [CompactSpace G] [ConnectedSpace G]
    [Finite (Subgroup.center G)] : CompactSpace (UniversalCover (1 : G)) :=
  (finite_ker_and_compactSpace_of_finite_center I (G := G)).2

end TopComb.SemisimpleCover

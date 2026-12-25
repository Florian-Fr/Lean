module

public import TopComb.TransformationGroups.SmoothActions.Strata
public import TopComb.TransformationGroups.SmoothKnots.SubmanifoldStructure
public import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic

/-!
# Fixed sets of smooth circle actions as families of embedded manifolds

Let the circle act smoothly on the closed manifold `M`. A closed invariant subset that is a
submanifold, with components of possibly different dimensions, is the disjoint union of finitely
many connected closed manifolds with smooth circle actions and equivariant smooth embeddings in `M`.
This applies to the fixed set of the circle and to the fixed set of a finite subgroup of the circle.

* `TopComb.StageLocalization.exists_component_embeddings`: the components of an invariant
  submanifold;
* `TopComb.StageLocalization.fixedPoints_circle`,
  `TopComb.StageLocalization.fixedPoints_finite_subgroup`: the fixed sets are closed invariant
  submanifolds.
-/

@[expose] public section

noncomputable section

open Set Function Manifold MulAction Module TauCeti Filter

open scoped Topology ContDiff Manifold

namespace TopComb.StageLocalization

variable {EC : Type} [NormedAddCommGroup EC] [NormedSpace ℝ EC] {HC : Type} [TopologicalSpace HC]
  (I : ModelWithCorners ℝ EC HC) [ChartedSpace HC Circle]
  {EM : Type} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM] {HM : Type}
  [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM} {M : Type} [TopologicalSpace M]
  [ChartedSpace HM M]

section Components

/-- Every point of a submanifold has a neighbourhood that is homeomorphic to an open subset of a
Euclidean space, so a submanifold is locally connected. -/
theorem locallyConnectedSpace_of_isSmoothSubmanifold {A : Set M}
    (hA : IsSmoothSubmanifold IM A) : LocallyConnectedSpace A := by
  refine locallyConnectedSpace_iff_subsets_isOpen_isConnected.2 fun x U hU ↦ ?_
  obtain ⟨d, hd⟩ := hA x x.2
  obtain ⟨c, hx, -⟩ := hd.exists_isEmbeddedChart
  have h1 : c.symm ⁻¹' U ∈ 𝓝 (c x) :=
    (c.continuousAt_symm (c.map_source hx)).preimage_mem_nhds (by rwa [c.left_inv hx])
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1
    (inter_mem h1 (c.open_target.mem_nhds (c.map_source hx)))
  refine ⟨c.symm '' Metric.ball (c x) ε, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact (hb hy).1
  · exact c.isOpen_image_symm_of_subset_target Metric.isOpen_ball fun y hy ↦ (hb hy).2
  · exact ⟨c x, Metric.mem_ball_self hε, c.left_inv hx⟩
  · exact ((convex_ball _ _).isConnected ⟨_, Metric.mem_ball_self hε⟩).image _
      (c.continuousOn_symm.mono fun y hy ↦ (hb hy).2)

variable [IM.Boundaryless] [IsManifold IM ∞ M] [T2Space M] [CompactSpace M] [MulAction Circle M]
  [ContMDiffSMul I IM ∞ Circle M]

omit [T2Space M] in
include I in
/-- **The components of an invariant submanifold.** Let the circle act smoothly on the closed
manifold `M`, and let `A` be a closed invariant subset that is a submanifold, with components of
possibly different dimensions. Then `A` is the disjoint union of finitely many invariant closed
subsets `B_j`, each of which is a connected smooth manifold with a smooth circle action, smoothly
embedded in `M`. -/
theorem exists_component_embeddings {A : Set M} (hA : IsSmoothSubmanifold IM A)
    (hc : IsClosed A) (hinv : ∀ (g : Circle), ∀ x ∈ A, g • x ∈ A) :
    ∃ (J : Type) (_ : Fintype J) (d : J → ℕ) (B : J → SubMulAction Circle M)
      (_ : ∀ j, ChartedSpace (EuclideanSpace ℝ (Fin (d j))) (B j))
      (_ : ∀ j, IsManifold (𝓡 (d j)) ∞ (B j)) (_ : ∀ j, ContMDiffSMul I (𝓡 (d j)) ∞ Circle (B j))
      (f : ∀ j, SmoothEmbedding (𝓡 (d j)) IM ∞ (B j) M),
      (∀ j x, f j x = x) ∧ (∀ j, IsClosed (B j : Set M)) ∧ (∀ j, ConnectedSpace (B j)) ∧
        Pairwise (Function.onFun Disjoint fun j ↦ (B j : Set M)) ∧ ⋃ j, (B j : Set M) = A := by
  have := locallyConnectedSpace_of_isSmoothSubmanifold hA
  have : CompactSpace A := isCompact_iff_compactSpace.1 hc.isCompact
  have : ContinuousSMul Circle M := ContMDiffSMul.continuousSMul (I := I) (I' := IM) ∞
  -- the dimension is constant on the components
  choose δ hδ using fun x : A ↦ hA x x.2
  have hloc : IsLocallyConstant δ := by
    refine (IsLocallyConstant.iff_eventually_eq δ).2 fun x ↦ ?_
    filter_upwards [continuous_subtype_val.continuousAt.eventually (hδ x).eventually] with y hy
    exact (hδ y).dim_unique y.2 hy
  let rep (j : ConnectedComponents A) : A := j.out
  have hrep (j : ConnectedComponents A) : ConnectedComponents.mk (rep j) = j := Quotient.out_eq j
  let C (j : ConnectedComponents A) : Set A := connectedComponent (rep j)
  have hδC (j) (x : A) (hx : x ∈ C j) : δ x = δ (rep j) :=
    hloc.apply_eq_of_isPreconnected isPreconnected_connectedComponent hx mem_connectedComponent
  have hCinv (j) (g : Circle) (x : A) (hx : x ∈ C j) : (⟨g • x, hinv g x x.2⟩ : A) ∈ C j := by
    have hcont : Continuous fun g : Circle ↦ (⟨g • (x : M), hinv g x x.2⟩ : A) :=
      Continuous.subtype_mk (by fun_prop) _
    have h1 : range (fun g : Circle ↦ (⟨g • (x : M), hinv g x x.2⟩ : A)) ⊆
        connectedComponent x := by
      refine (isPreconnected_range hcont).subset_connectedComponent ⟨1, Subtype.ext ?_⟩
      exact one_smul Circle (x : M)
    change _ ∈ connectedComponent (rep j)
    rw [connectedComponent_eq hx]
    exact h1 (mem_range_self g)
  let B (j : ConnectedComponents A) : SubMulAction Circle M :=
    { carrier := Subtype.val '' C j
      smul_mem' := by
        rintro g _ ⟨x, hx, rfl⟩
        exact ⟨_, hCinv j g x hx, rfl⟩ }
  have hBc (j) : IsClosed (B j : Set M) :=
    hc.isClosedEmbedding_subtypeVal.isClosedMap _ isClosed_connectedComponent
  have hBsub (j) : ∀ x ∈ (B j : Set M), IsSubmanifoldAt IM (B j : Set M) x (δ (rep j)) := by
    rintro _ ⟨x, hx, rfl⟩
    refine (hδC j x hx ▸ hδ x).congr ?_
    obtain ⟨O, hO, hOC⟩ := isOpen_induced_iff.1 (isOpen_connectedComponent (x := rep j))
    filter_upwards [hO.mem_nhds (show (x : M) ∈ O from hOC.ge hx)] with z hz
    exact ⟨fun h ↦ ⟨⟨z, h⟩, hOC.le hz, rfl⟩, fun ⟨y, _, hy⟩ ↦ hy ▸ y.2⟩
  choose cs hman hemb using fun j ↦ exists_chartedSpace_of_isSubmanifoldAt (hBsub j)
  refine ⟨ConnectedComponents A, Fintype.ofFinite _, fun j ↦ δ (rep j), B, cs, hman, fun j ↦ ⟨?_⟩,
    fun j ↦ .ofIsSmoothEmbedding _ ((hemb j).isSmoothEmbedding Subtype.val_injective),
    fun j x ↦ congrFun (SmoothEmbedding.coe_ofIsSmoothEmbedding _ _) x, hBc, fun j ↦ ?_,
    fun i j hij ↦ ?_, ?_⟩
  · refine (hemb j).contMDiff_iff.2 ?_
    exact (contMDiff_smul (I := I) (I' := IM) (n := ∞) (G := Circle) (M := M)).comp
      (contMDiff_fst.prodMk ((hemb j).contMDiff.comp contMDiff_snd))
  · exact isConnected_iff_connectedSpace.1
      (isConnected_connectedComponent.image _ continuous_subtype_val.continuousOn)
  · refine disjoint_left.2 ?_
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
    obtain rfl : y = x := Subtype.ext hxy
    refine hij ((hrep i).symm.trans (Eq.trans ?_ (hrep j)))
    exact ConnectedComponents.coe_eq_coe.2
      ((connectedComponent_eq hx).trans (connectedComponent_eq hy).symm)
  · ext z
    refine mem_iUnion.trans ⟨fun ⟨j, x, _, hx⟩ ↦ hx ▸ x.2, fun hz ↦ ?_⟩
    refine ⟨ConnectedComponents.mk ⟨z, hz⟩, ⟨z, hz⟩, ?_, rfl⟩
    have h1 := ConnectedComponents.coe_eq_coe.1 (hrep (ConnectedComponents.mk ⟨z, hz⟩))
    change _ ∈ connectedComponent (rep _)
    rw [h1]
    exact mem_connectedComponent

end Components

/-! ### Fixed sets -/

section FixedSets

variable [IM.Boundaryless] [IsManifold IM ∞ M] [T2Space M] [SecondCountableTopology M]

/-- **The fixed set of a smooth action of a finite group is a submanifold.** -/
theorem isSmoothSubmanifold_fixedPoints_finite (G : Type) [Group G] [Finite G] [MulAction G M]
    (hG : ∀ g : G, ContMDiff IM IM ∞ fun x : M ↦ g • x) :
    IsSmoothSubmanifold IM (fixedPoints G M) := by
  let _ : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 0)) G := ChartedSpace.ofDiscreteTopology
  have : IsManifold (𝓡 0) ∞ G := IsManifold.of_discreteTopology _
  have : LieGroup (𝓡 0) ∞ G :=
    { contMDiff_mul := contMDiff_of_discreteTopology
      contMDiff_inv := contMDiff_of_discreteTopology }
  have : ContMDiffSMul (𝓡 0) IM ∞ G M := ⟨fun z ↦ by
    refine (((hG z.1).comp contMDiff_snd).contMDiffAt (x := z)).congr_of_eventuallyEq ?_
    filter_upwards [continuous_fst.continuousAt.eventually
      ((isOpen_discrete ({z.1} : Set G)).mem_nhds rfl)] with w hw
    exact congrArg (· • w.2) hw⟩
  exact isSmoothSubmanifold_fixedPoints (𝓡 0) IM

variable [MulAction Circle M] [ContMDiffSMul I IM ∞ Circle M]

include I in
/-- The fixed set of a finite subgroup of the circle is a closed invariant submanifold. -/
theorem fixedPoints_finite_subgroup (H : Subgroup Circle) [Finite H] :
    IsSmoothSubmanifold IM (fixedPoints H M) ∧ IsClosed (fixedPoints H M) ∧
      ∀ (g : Circle), ∀ x ∈ fixedPoints H M, g • x ∈ fixedPoints H M := by
  have hs (g : Circle) : ContMDiff IM IM ∞ fun x : M ↦ g • x :=
    ContMDiffSMul.contMDiff_const_smul (I := I) (I' := IM) (n := ∞) g
  refine ⟨isSmoothSubmanifold_fixedPoints_finite H fun g ↦ hs g, ?_, fun g x hx h ↦ ?_⟩
  · have e : fixedPoints H M = ⋂ g : H, {x : M | g • x = x} := by
      ext x
      simp
    rw [e]
    exact isClosed_iInter fun g ↦ isClosed_eq (hs g).continuous continuous_id
  · have hx' : (h : Circle) • x = x := hx h
    change (h : Circle) • g • x = g • x
    rw [smul_comm, hx']

variable [LieGroup I ∞ Circle] [FiniteDimensional ℝ EC] [I.Boundaryless]

include I in
/-- The fixed set of the circle is a closed invariant submanifold. -/
theorem fixedPoints_circle :
    IsSmoothSubmanifold IM (fixedPoints Circle M) ∧ IsClosed (fixedPoints Circle M) ∧
      ∀ (g : Circle), ∀ x ∈ fixedPoints Circle M, g • x ∈ fixedPoints Circle M :=
  ⟨isSmoothSubmanifold_fixedPoints I IM, isClosed_fixedPoints_of_contMDiffSMul I IM,
    fun g x hx ↦ by rwa [hx g]⟩

end FixedSets

end TopComb.StageLocalization

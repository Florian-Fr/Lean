module

public import TopComb.EquivariantRetracts.LocallyConnected
public import TopComb.EquivariantRetracts.SmoothManifolds
public import TopComb.Cech.ManifoldFinitistic
public import TopComb.Nerve.HomotopyNerveMap
public import TauCeti.AlgebraicTopology.Homotopy.CWApproximation.Sigma
public import TauCeti.Geometry.Manifold.LocallyContractible
public import TauCeti.Topology.ConnectedComponents
public import TauCeti.Topology.Homotopy.Sigma

/-!
# Paracompact manifolds have the homotopy type of a CW complex

G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972), Theorem
V.1.6 (p. 229): a paracompact manifold, with or without boundary, has the homotopy type of a CW
complex. "Homotopy type of a CW complex" is TauCeti's class `TauCeti.CWType`.

As in the book, a connected manifold is a retract of an open subset of a Euclidean space, and a
retract up to homotopy of a space of CW type has CW type. That an open subset of `ℝᴺ` has CW type is
taken here from the nerve of its cover by balls in place of a triangulation.

* `TopComb.cwType_of_comp_homotopic_id`: a space dominated by a space of CW type has CW type;
* `TopComb.cwType_sigma`: disjoint unions of spaces of CW type have CW type;
* `TopComb.cwType_of_good_cover`: a paracompact normal space with an open cover whose
  nonempty finite intersections are contractible has CW type;
* `TopComb.cwType_of_isOpen`: open subsets of a real normed space have CW type;
* `TopComb.IsEuclideanNeighborhoodRetract.cwType`: Euclidean neighbourhood retracts have CW type;
* `TopComb.cwType_of_chartedSpace`: **Theorem V.1.6**, for a paracompact Hausdorff space with
  charts in the model of a finite-dimensional real model with corners, which includes the
  half-space.
-/

@[expose] public section

noncomputable section

open Set Topology ContinuousMap TauCeti

universe u v

namespace TopComb

/-- **A space dominated by a space of CW type has CW type**: if `i : X → W` and `r : W → X` are maps
with `r ∘ i` homotopic to the identity and `W` has CW type, then `X` has CW type. -/
theorem cwType_of_comp_homotopic_id {X : Type u} [TopologicalSpace X] {W : Type v}
    [TopologicalSpace W] [CWType W] (i : C(X, W)) (r : C(W, X))
    (h : (r.comp i).Homotopic (ContinuousMap.id X)) : CWType X := by
  -- `a : A → X` is a weak homotopy equivalence out of a CW complex
  let a : C(sigmaCWApproximation (TopCat.of X), X) := (sigmaCWApproximationMap (TopCat.of X)).hom
  have ha : a.IsWeakHomotopyEquivalence :=
    isWeakHomotopyEquivalence_sigmaCWApproximationMap (TopCat.of X)
  -- lift `r` to `r' : W → A`; then `s = r' ∘ i` is a homotopy inverse of `a`
  obtain ⟨r', hr'⟩ := ha.exists_comp_homotopic r
  let s : C(X, sigmaCWApproximation (TopCat.of X)) := r'.comp i
  have h1 : (a.comp s).Homotopic (ContinuousMap.id X) :=
    (hr'.comp (Homotopic.refl i)).trans h
  have h2 : (s.comp a).Homotopic (ContinuousMap.id _) := by
    refine ha.homotopic_of_comp_homotopic ?_
    have := h1.comp (Homotopic.refl a)
    rwa [ContinuousMap.id_comp, ContinuousMap.comp_assoc] at this
  exact HomotopyEquiv.cwType ⟨s, a, h1, h2⟩

/-- **Disjoint unions of spaces of CW type have CW type.** -/
theorem cwType_sigma {ι : Type u} {X : ι → Type u} [∀ i, TopologicalSpace (X i)]
    (h : ∀ i, CWType (X i)) : CWType (Σ i, X i) := by
  let A : ι → TopCat.{u} := fun i ↦ sigmaCWApproximation (TopCat.of (X i))
  let a : ∀ i, C(A i, X i) := fun i ↦ (sigmaCWApproximationMap (TopCat.of (X i))).hom
  have ha : ∀ i, (a i).IsWeakHomotopyEquivalence := fun i ↦
    isWeakHomotopyEquivalence_sigmaCWApproximationMap (TopCat.of (X i))
  choose s hs using fun i ↦ (ha i).exists_comp_homotopic (ContinuousMap.id (X i))
  have (i : ι) : T2Space (A i) := instT2SpaceSigmaCWApproximation (TopCat.of (X i))
  let (i : ι) : CWComplex (univ : Set (A i)) :=
    instCWComplexUnivSigmaCWApproximation (TopCat.of (X i))
  have : CWType (Σ i, A i) := CWType.of_cwComplex_univ _
  refine cwType_of_comp_homotopic_id (W := Σ i, A i)
    (ContinuousMap.sigma fun i ↦ (ContinuousMap.sigmaMk i).comp (s i))
    (ContinuousMap.sigma fun i ↦ (ContinuousMap.sigmaMk i).comp (a i)) ?_
  exact Homotopic.sigma (f := fun i ↦ (ContinuousMap.sigmaMk i).comp ((a i).comp (s i)))
    (g := fun i ↦ ContinuousMap.sigmaMk i)
    fun i ↦ (Homotopic.refl (ContinuousMap.sigmaMk i)).comp (hs i)

/-- **Spaces with a good open cover have CW type**: a paracompact normal space with an open cover by
nonempty sets whose nonempty finite intersections are contractible is homotopy equivalent to the
nerve of the cover. -/
theorem cwType_of_good_cover {X : Type u} [TopologicalSpace X] [ParacompactSpace X] [NormalSpace X]
    {ι : Type u} (U : ι → Set X) (hopen : ∀ i, IsOpen (U i)) (hU : ∀ i, (U i).Nonempty)
    (hcover : ⋃ i, U i = univ)
    (hgood : ∀ σ : Finset ι, σ.Nonempty → (⋂ i ∈ σ, U i).Nonempty →
      ContractibleSpace ↥(⋂ i ∈ σ, U i)) : CWType X := by
  classical
  obtain ⟨e₁, -⟩ := Nerve.exists_homotopyEquiv_projSpace U hopen hU hcover
  obtain ⟨e₂, -⟩ := Nerve.exists_homotopyEquiv_projRealization U hU hgood
  let : LinearOrder ι := linearOrderOfSTO (WellOrderingRel (α := ι))
  let : Topology.CWComplex (univ : Set (AbstractSimplicialComplex.nerve U hU).Realization) :=
    AbstractSimplicialComplex.realizationCWComplex _
  exact (e₁.symm.trans e₂).cwType

/-- **Open subsets of a real normed space have CW type** (Bredon, *Introduction to Compact
Transformation Groups*, proof of Theorem V.1.6, p. 229): the balls contained in the set form a
cover whose nonempty finite intersections are convex. -/
theorem cwType_of_isOpen {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {O : Set E}
    (hO : IsOpen O) : CWType O := by
  let ι : Type u := {p : E × ℝ // 0 < p.2 ∧ Metric.ball p.1 p.2 ⊆ O}
  let U : ι → Set O := fun i ↦ (↑) ⁻¹' Metric.ball i.1.1 i.1.2
  refine cwType_of_good_cover U (fun i ↦ Metric.isOpen_ball.preimage continuous_subtype_val)
    (fun i ↦ ⟨⟨i.1.1, i.2.2 (Metric.mem_ball_self i.2.1)⟩, Metric.mem_ball_self i.2.1⟩) ?_ ?_
  · refine eq_univ_of_forall fun x ↦ ?_
    obtain ⟨ε, hε, hεO⟩ := Metric.isOpen_iff.1 hO x x.2
    exact mem_iUnion.2 ⟨⟨(x, ε), hε, hεO⟩, Metric.mem_ball_self hε⟩
  · intro σ hσ hne
    obtain ⟨i₀, hi₀⟩ := hσ
    have hconv : Convex ℝ (⋂ i ∈ σ, Metric.ball i.1.1 i.1.2) :=
      convex_iInter₂ fun i _ ↦ convex_ball _ _
    have hsub : (⋂ i ∈ σ, Metric.ball i.1.1 i.1.2) ⊆ O :=
      (iInter₂_subset i₀ hi₀).trans i₀.2.2
    have heq : (⋂ i ∈ σ, U i) = (↑) ⁻¹' (⋂ i ∈ σ, Metric.ball i.1.1 i.1.2) := by
      simp only [U, preimage_iInter]
    obtain ⟨x, hx⟩ := hne
    rw [heq] at hx ⊢
    have : ContractibleSpace ↥(⋂ i ∈ σ, Metric.ball i.1.1 i.1.2) :=
      hconv.contractibleSpace ⟨x, hx⟩
    have e : ↥((↑) ⁻¹' (⋂ i ∈ σ, Metric.ball i.1.1 i.1.2) : Set O) ≃ₜ
        ↥(⋂ i ∈ σ, Metric.ball i.1.1 i.1.2) :=
      { toFun := fun y ↦ ⟨y.1, y.2⟩
        invFun := fun y ↦ ⟨⟨y.1, hsub y.2⟩, y.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
        continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
    exact e.contractibleSpace

/-- **Euclidean neighbourhood retracts have CW type.** -/
theorem IsEuclideanNeighborhoodRetract.cwType {P : Type u} [TopologicalSpace P]
    (hP : IsEuclideanNeighborhoodRetract P) : CWType P := by
  obtain ⟨N, e, U, r, he, hU, heU, hr, hre⟩ := hP
  have := cwType_of_isOpen hU
  refine cwType_of_comp_homotopic_id (W := U)
    ⟨fun p ↦ ⟨e p, heU (mem_range_self p)⟩, he.continuous.subtype_mk _⟩
    ⟨U.domRestrict r, hr.domRestrict⟩ ?_
  have : (ContinuousMap.comp ⟨U.domRestrict r, hr.domRestrict⟩
      ⟨fun p ↦ ⟨e p, heU (mem_range_self p)⟩, he.continuous.subtype_mk _⟩ : C(P, P)) =
      ContinuousMap.id P := ContinuousMap.ext hre
  rw [this]

section Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)

include I

/-- **Second countable manifolds are Euclidean neighbourhood retracts**, with or without
boundary. -/
theorem isEuclideanNeighborhoodRetract_of_chartedSpace (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] [T2Space M] [SecondCountableTopology M] [Nonempty M] :
    IsEuclideanNeighborhoodRetract M := by
  have := I.locallyCompactSpace
  have := ChartedSpace.locallyCompactSpace H M
  have := TopologicalSpace.metrizableSpace_of_t3_secondCountable M
  have := I.stronglyLocallyContractibleSpace
  have := ChartedSpace.stronglyLocallyContractibleSpace H M
  exact isEuclideanNeighborhoodRetract_of_locallyContractibleSpace
    (hasCoveringDimLE_of_modelWithCorners I M)
    StronglyLocallyContractibleSpace.locallyContractible

/-- **Theorem V.1.6: manifolds have the homotopy type of a CW complex** (Bredon, *Introduction to
Compact Transformation Groups*, p. 229). A paracompact Hausdorff manifold `M`, with or without
boundary, has the homotopy type of a CW complex. The manifold is modelled on a finite-dimensional
real model with corners `I`: the model `ℝⁿ` gives manifolds without boundary, and the half-space
gives manifolds with boundary. -/
theorem cwType_of_chartedSpace (M : Type u) [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
    [ParacompactSpace M] : CWType M := by
  have := I.locallyCompactSpace
  have := ChartedSpace.locallyCompactSpace H M
  have := I.stronglyLocallyContractibleSpace
  have := ChartedSpace.stronglyLocallyContractibleSpace H M
  have h : ∀ C : ConnectedComponents M, CWType (ConnectedComponents.mk ⁻¹' {C} : Set M) := by
    intro C
    have ho : IsOpen (ConnectedComponents.mk ⁻¹' {C} : Set M) :=
      (isOpen_discrete {C}).preimage ConnectedComponents.continuous_coe
    have hc : IsClosed (ConnectedComponents.mk ⁻¹' {C} : Set M) :=
      (isClosed_discrete {C}).preimage ConnectedComponents.continuous_coe
    let : ChartedSpace H (ConnectedComponents.mk ⁻¹' {C} : Set M) :=
      TopologicalSpace.Opens.instChartedSpace ⟨_, ho⟩
    have : ParacompactSpace (ConnectedComponents.mk ⁻¹' {C} : Set M) :=
      hc.isClosedEmbedding_subtypeVal.paracompactSpace
    have := ChartedSpace.locallyCompactSpace H (ConnectedComponents.mk ⁻¹' {C} : Set M)
    have := sigmaCompactSpace_of_paracompactSpace (ConnectedComponents.mk ⁻¹' {C} : Set M)
    have := I.secondCountableTopology
    have := ChartedSpace.secondCountable_of_sigmaCompact H
      (ConnectedComponents.mk ⁻¹' {C} : Set M)
    exact (isEuclideanNeighborhoodRetract_of_chartedSpace I _).cwType
  have := cwType_sigma h
  exact connectedComponentsSigmaHomeomorph.symm.cwType

end Manifold

end TopComb

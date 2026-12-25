module

public import TopComb.Dimension.EmptyInterior
public import TopComb.TransformationGroups.FixedPrincipalOrbits
public import TopComb.TransformationGroups.LocallySmoothDifferentiable
public import TopComb.TransformationGroups.NonprincipalImages.Dimension
public import TopComb.TransformationGroups.SmoothActions.SliceTheorem

/-!
# The nonprincipal orbits of a smooth action form a smooth image of a closed manifold

Let a compact Lie group `G` act smoothly on the closed manifold `M` with connected orbit space, and
let `A` be the union of the nonprincipal orbits. This closed set is the image of a closed manifold
of the dimension `k = dim A` under a smooth map. If `M` is connected of dimension `n + 1`, then
`k ≤ n`. The manifold is a disjoint union of finitely many spheres `Sᵏ`.

In a tube `G ×_K V` about the orbit of a point `y` of `A` the set `A` is the union of the orbits
through the points of the spaces `V^L` of fixed vectors, for the isotropy groups `L` of `K` on `V`
which are not principal isotropy groups of `G`. There are finitely many such groups up to
conjugation, and the orbits through the points of `V^L` are covered by smooth images of balls of the
dimension `dim G ⧸ N_K(L) + dim V^L ≤ dim A`.

* `isClosed_nonprincipal`: the set `A` is closed;
* `sphereCovered_nonprincipal`: the cover of `A` by smooth spheres;
* `exists_contMDiff_range_eq_nonprincipal`: the map from a closed `k`-manifold;
* `hasCoveringDimLE_nonprincipal`: the estimate `dim A ≤ n` for `dim M = n + 1`.
-/

@[expose] public section

noncomputable section

open Set Topology Module MulAction Manifold Filter Metric TopologicalSpace
open scoped ContDiff

namespace TopComb

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {HG : Type*} [TopologicalSpace HG] (I : ModelWithCorners ℝ E HG) [I.Boundaryless]
  (G : Type*) [TopologicalSpace G] [ChartedSpace HG G] [Group G] [LieGroup I ∞ G]
  [CompactSpace G]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] (IM : ModelWithCorners ℝ EM HM) [IM.Boundaryless]
  (M : Type*) [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M] [T2Space M]
  [SecondCountableTopology M] [MulAction G M] [ContMDiffSMul I IM ∞ G M]

section Closed

variable [PreconnectedSpace (orbitRel.Quotient G M)]

omit [I.Boundaryless] in
include I IM in
/-- The union of the principal orbits is open and dense. -/
theorem isOpen_principal : IsOpen {x : M | IsPrincipalOrbit G x} ∧
    Dense {x : M | IsPrincipalOrbit G x} := by
  rcases isEmpty_or_nonempty M with h | h
  · exact ⟨isOpen_discrete _, fun x => isEmptyElim x⟩
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : ContinuousSMul G M := ContMDiffSMul.continuousSMul (I := I) (I' := IM) ∞
  obtain ⟨H, hH, h₁, h₂, -⟩ := exists_isPrincipalIsotropy_of_isLocallySmooth
    (isFiniteDimRealLieGroup_of_lieGroup I G) (isLocallySmooth_of_contMDiffSMul I IM G M)
  have h : {x : M | IsPrincipalOrbit G x} = pointsOfType G H :=
    ext fun x => isPrincipalOrbit_iff_mem_pointsOfType hH
  exact ⟨h ▸ h₁, h ▸ h₂⟩

omit [I.Boundaryless] in
include I IM in
/-- The union of the nonprincipal orbits is closed. -/
theorem isClosed_nonprincipal : IsClosed {x : M | ¬ IsPrincipalOrbit G x} :=
  (isOpen_principal I G IM M).1.isClosed_compl

omit [I.Boundaryless] in
include I IM in
/-- The union of the nonprincipal orbits has smaller dimension than the manifold. -/
theorem hasCoveringDimLE_nonprincipal {n : ℕ} (hn : finrank ℝ EM = n + 1) :
    HasCoveringDimLE {x : M | ¬ IsPrincipalOrbit G x} n := by
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional IM
  have : MetrizableSpace M := metrizableSpace_of_t3_secondCountable M
  refine hasCoveringDimLE_of_interior_eq_empty (fun x => ?_) (isClosed_nonprincipal I G IM M)
    (interior_eq_empty_iff_dense_compl.mpr ?_)
  · let _ : ChartedSpace EM HM :=
      IM.toHomeomorph.toOpenPartialHomeomorph.singletonChartedSpace rfl
    let _ : ChartedSpace EM M := ChartedSpace.comp EM HM M
    exact hn ▸ isLocallyEuclideanAt_of_chartedSpace x
  · simpa [compl_ofPred] using (isOpen_principal I G IM M).2

end Closed

include I

/-- **The nonprincipal orbits are covered by smooth spheres.** Let the compact Lie group `G` act
smoothly on the closed manifold `M` with connected orbit space. If the union `A` of the nonprincipal
orbits has dimension at most `k`, it is covered by finitely many smooth images of `Sᵏ` in `A`. -/
theorem sphereCovered_nonprincipal [CompactSpace M] [PreconnectedSpace (orbitRel.Quotient G M)]
    {k : ℕ} (hk : coveringDim {x : M | ¬ IsPrincipalOrbit G x} ≤ k) :
    SphereCovered IM k {x : M | ¬ IsPrincipalOrbit G x} {x : M | ¬ IsPrincipalOrbit G x} := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : ContinuousSMul G M := ContMDiffSMul.continuousSMul (I := I) (I' := IM) ∞
  have : MetrizableSpace M := metrizableSpace_of_t3_secondCountable M
  have hlie := isFiniteDimRealLieGroup_of_lieGroup I G
  have hM := isLocallySmooth_of_contMDiffSMul I IM G M
  set A : Set M := {x | ¬ IsPrincipalOrbit G x} with hAdef
  have hAc : IsCompact A := (isClosed_nonprincipal I G IM M).isCompact
  have key := SphereCovered.of_isCompact (J := IM) (k := k) (A := A) hAc id fun y hy => ?_
  · rwa [image_id] at key
  -- a tube about the orbit of `y`
  obtain ⟨m, ρ, hρ, φ, hφ, h0⟩ := exists_isSmoothTube I IM (G := G) y
  let _ := orthogonalDistribMulAction ρ
  have := smulCommClass_orthogonalDistribMulAction ρ
  have : ContinuousSMul (stabilizer G y) (EuclideanSpace ℝ (Fin m)) :=
    continuousSMul_orthogonalMulAction ρ hρ
  have : CompactSpace (stabilizer G y) := compactSpace_stabilizer y
  let V := EuclideanSpace ℝ (Fin m)
  let σ : V → M := fun v => φ (TwistedProduct.mk 1 v)
  have hσ : ContMDiff 𝓘(ℝ, V) IM ∞ σ := hφ.contMDiff_mk_one
  have hequi (h : stabilizer G y) (v : V) : σ (h • v) = (h : G) • σ v := by
    change φ _ = _ • φ _
    rw [TwistedProduct.mk_one_smul, hφ.equivariant]
  have hinj (g : G) (v v' : V) (h : g • σ v = σ v') :
      ∃ h : stabilizer G y, (h : G) = g ∧ h • v = v' := by
    have h₁ : TwistedProduct.mk g v = TwistedProduct.mk 1 v' :=
      hφ.injective ((hφ.apply_mk g v).trans h)
    obtain ⟨l, hl, hv⟩ := TwistedProduct.mk_eq_mk_iff.mp h₁.symm
    exact ⟨l, by rw [hl, one_mul], hv.symm⟩
  have hK : IsClosed (stabilizer G y : Set G) := isClosed_stabilizer_of_continuousSMul y
  -- the isotropy groups in the slice
  have hst (v : V) : stabilizer G (σ v) =
      (stabilizer (stabilizer G y) v).map (stabilizer G y).subtype := hφ.stabilizer_apply_mk_one v
  have hAF (v : V) (hv : σ v ∈ A) (g : G) (w : V)
      (hw : w ∈ fixedVectorSubspace (stabilizer (stabilizer G y) v) V) : g • σ w ∈ A := by
    intro h
    refine hv (((isPrincipalOrbit_smul_iff g).mp h).of_stabilizer_le ?_)
    rw [hst, hst]
    exact Subgroup.map_mono fun l hl => hw ⟨l, hl⟩
  -- representatives of the orbit types
  have hfin : (range (orbitTypeOf (stabilizer G y) : V → OrbitType (stabilizer G y))).Finite :=
    finite_range_orbitTypeOf_orthogonalMulAction ρ (isFiniteDimRealLieGroup_stabilizer hlie y) hρ
  let v (o : OrbitType (stabilizer G y)) : V := Function.invFun (orbitTypeOf (stabilizer G y)) o
  have hv (o) (ho : o ∈ range (orbitTypeOf (stabilizer G y) : V → OrbitType (stabilizer G y))) :
      orbitTypeOf (stabilizer G y) (v o) = o := Function.invFun_eq ho
  let F (o : OrbitType (stabilizer G y)) : Submodule ℝ V :=
    fixedVectorSubspace (stabilizer (stabilizer G y) (v o)) V
  let T (o : OrbitType (stabilizer G y)) : Set M :=
    (fun p : G × V => p.1 • σ p.2) '' (univ ×ˢ (closedBall 0 1 ∩ F o))
  let R : Set (OrbitType (stabilizer G y)) :=
    {o ∈ range (orbitTypeOf (stabilizer G y) : V → _) | σ (v o) ∈ A}
  have hcov : SphereCovered IM k A (⋃ o ∈ R, T o) := by
    have hR : R.Finite := hfin.subset fun o (ho : o ∈ R) => ho.1
    refine .biUnion hR fun o (ho : o ∈ R) => ?_
    exact sphereCovered_smul_fixedVectors I hK (isClosed_stabilizer_of_continuousSMul _) hσ hequi
      (finrank_add_finrank_le_of_coveringDim_le I hM hK hσ.continuous hequi hinj (v o)
        (hAF _ ho.2) hk) (hAF _ ho.2)
      ((isCompact_closedBall _ _).inter_right (F o).isClosed_of_finiteDimensional)
      inter_subset_right
  -- the neighbourhood of `y`
  have hopen : IsOpenMap fun p : G × V => φ (TwistedProduct.mk p.1 p.2) :=
    hφ.isOpenEmbedding.isOpenMap.comp TwistedProduct.isOpenQuotientMap_mk'.isOpenMap
  have hU := (hopen (univ ×ˢ ball (0 : V) 1) (isOpen_univ.prod isOpen_ball)).mem_nhds
    ⟨(1, 0), ⟨mem_univ _, mem_ball_self one_pos⟩, h0⟩
  refine ⟨_, inter_mem_nhdsWithin A hU, hcov.mono ?_⟩
  rintro _ ⟨_, ⟨ha, ⟨g, u⟩, ⟨-, hu⟩, rfl⟩, rfl⟩
  change φ (TwistedProduct.mk g u) ∈ A at ha
  change φ (TwistedProduct.mk g u) ∈ _
  rw [hφ.apply_mk] at ha ⊢
  let o := orbitTypeOf (stabilizer G y) u
  have ho : o ∈ range (orbitTypeOf (stabilizer G y) : V → _) := mem_range_self u
  obtain ⟨l, hl⟩ := orbitType_mk_eq_mk_iff.mp (hv o ho).symm
  rw [← stabilizer_smul_eq_stabilizer_map_conj] at hl
  have hlu : σ (l • u) ∈ A := by
    rw [hequi]
    exact fun h => ha ((isPrincipalOrbit_smul_iff g).mpr ((isPrincipalOrbit_smul_iff _).mp h))
  have hvo : σ (v o) ∈ A := by
    intro h
    refine hlu ?_
    change IsPrincipalIsotropy G M _ at h ⊢
    rwa [hst, hl, ← hst]
  refine mem_biUnion (show o ∈ R from ⟨ho, hvo⟩) ⟨(g * (l : G)⁻¹, l • u), ⟨mem_univ _, ?_, ?_⟩, ?_⟩
  · rw [mem_closedBall_zero_iff,
      (isLinearIsometricAction_orthogonalMulAction ρ).norm_smul_eq l u]
    exact (mem_ball_zero_iff.mp hu).le
  · intro h
    exact hl.ge h.2
  · change (g * (l : G)⁻¹) • σ (l • u) = g • σ u
    rw [hequi, smul_smul, inv_mul_cancel_right]

/-- **The nonprincipal orbits as a smooth image** (compare Kushkuley and Balanov, *Geometric Methods
in Degree Theory for Equivariant Maps*, Remark 5.3, p. 94). Let the compact Lie group `G` act
smoothly on the closed manifold `M` with connected orbit space. If the union `A` of the nonprincipal
orbits has dimension at most `k`, it is the image of a closed manifold of dimension `k`, a finite
disjoint union of spheres, under a smooth map to `M`. -/
theorem exists_contMDiff_range_eq_nonprincipal [CompactSpace M]
    [PreconnectedSpace (orbitRel.Quotient G M)] {k : ℕ}
    (hk : coveringDim {x : M | ¬ IsPrincipalOrbit G x} ≤ k) :
    ∃ (p : ℕ) (f : Fin p × StandardSphere k → M),
      letI : ChartedSpace (EuclideanSpace ℝ (Fin 0)) (Fin p) := ChartedSpace.ofDiscreteTopology
      ContMDiff ((𝓡 0).prod (𝓡 k)) IM ∞ f ∧ range f = {x : M | ¬ IsPrincipalOrbit G x} :=
  (sphereCovered_nonprincipal I G IM M hk).exists_contMDiff_range_eq

end TopComb

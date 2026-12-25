module

public import TauCeti.Geometry.Manifold.Gluing.Basic
public import TopComb.EquivariantHopf.ExtensionClasses.CodimensionOne
public import TopComb.EquivariantHopf.ManifoldClassification.Classification
public import TopComb.GCW.LefschetzCompact.FixedPointSum
public import TopComb.Index.OrbitDegree.Concordance
public import TopComb.TransformationGroups.ContractibleManifolds.OrthogonalActions

/-!
# The condition (5.25) for the actions of abelian and nilpotent groups

Let a finite group `G` act locally linearly on a compact space `M` and orthogonally on `V`, and let
`S` be the unit sphere of `V`. Let `M^H` be a closed connected manifold of the dimension of `S^H`
with orientations which are concordant with the action of the normalizer `N(H)`. If the condition
(5.25') on the subsets of `M^{>H}` of codimension one holds, then the condition (5.25) of
A. Kushkuley and Z. Balanov, *Geometric Methods in Degree Theory for Equivariant Maps*, p. 106,
holds for `H`. This is the case for nilpotent groups `G`, in particular for abelian groups (Remark
5.6, p. 107, and p. 110).

* `TopComb.OrbitDegree.IsLocallyLinear.isLocallySmooth`: linear tubes are linear slices.
* `TopComb.OrbitDegree.FixedRow.integralPullback_translation`: the action of `N(H)` on the top
  cohomology groups of `M^H` and `S^H` for concordant orientations.
* `TopComb.OrbitDegree.topDegreeCondition_of_codimensionOne`,
  `TopComb.OrbitDegree.topDegreeCondition_of_isNilpotent`: the condition (5.25).
-/

@[expose] public section

noncomputable section

open Set Topology Metric Module TauCeti MulAction TopologicalSpace

namespace TopComb.OrbitDegree

/-- **Locally linear actions of finite groups are locally smooth**: the linear tubes are linear
slices. -/
theorem IsLocallyLinear.isLocallySmooth {G M : Type*} [Group G] [TopologicalSpace G]
    [DiscreteTopology G] [Finite G] [TopologicalSpace M] [T2Space M] [MulAction G M]
    [ContinuousConstSMul G M] (h : IsLocallyLinear G M) : IsLocallySmooth G M := by
  intro x
  obtain ⟨T, _, _, _, τ, hτ⟩ := h x
  obtain ⟨σ, L, hσ, hL⟩ := exists_orthogonalOp_of_norm_map (V := T) rfl
    { toFun := fun k => (τ.rep k).toLinearEquiv.toLinearMap
      map_one' := by
        rw [map_one]
        rfl
      map_mul' := fun k l => by
        rw [map_mul]
        rfl } (fun k v => (τ.rep k).norm_map v) fun v => continuous_of_discreteTopology
  have : ContinuousSMul G M := ⟨continuous_prod_of_discrete_left.mpr continuous_const_smul⟩
  have : CompactSpace G := Finite.compactSpace
  refine ⟨range τ.e, (isSlice_iff (S := range τ.e) ⟨0, τ.apply_zero⟩).2
    ⟨fun y hy hyc => ?_, ?_, ?_, ?_⟩, _, σ,
    (τ.isOpenEmbedding.isEmbedding.toHomeomorph.symm.trans L.toHomeomorph), hσ, fun k v => ?_⟩
  · obtain ⟨g, -, _, ⟨t, rfl⟩, rfl⟩ := hy
    obtain ⟨_, ⟨_, ⟨t₁, rfl⟩, h₁⟩, t₂, h₂⟩ := mem_closure_iff.1 hyc ((g • ·) '' range τ.e)
      ((Homeomorph.smul g).isOpenMap _ τ.isOpenEmbedding.isOpen_range) ⟨τ.e t, ⟨t, rfl⟩, rfl⟩
    have hg := hτ g t₁ t₂ (h₁.trans h₂.symm)
    exact ⟨τ.rep ⟨g, hg⟩ t, τ.apply_smul ⟨g, hg⟩ t⟩
  · exact τ.isOpenEmbedding.isOpen_range.smul_left
  · rintro k hk _ ⟨t, rfl⟩
    exact ⟨τ.rep ⟨k, hk⟩ t, τ.apply_smul ⟨k, hk⟩ t⟩
  · rintro g _ ⟨t, rfl⟩ ⟨t', ht'⟩
    exact hτ g t t' ht'.symm
  · change τ.e (L.symm (orthogonalOp σ k v)) = (k : G) • τ.e (L.symm v)
    rw [← τ.apply_smul]
    refine congrArg τ.e (L.symm_apply_eq.mpr ?_)
    exact ((hL k (L.symm v)).trans (by rw [L.apply_symm_apply])).symm

variable {G : Type} [Group G] [Finite G] [TopologicalSpace G] [DiscreteTopology G]
  {M V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace M] [T2Space M] [CompactSpace M] [MulAction G M] [ContinuousSMul G M]
  {ρ : G →* (V ≃ₗᵢ[ℝ] V)} [MulAction G (sphere (0 : V) 1)] [ContinuousSMul G (sphere (0 : V) 1)]
  {H : Subgroup G}

section Translation

variable (hρ : ∀ (g : G) (x : sphere (0 : V) 1), ((g • x : sphere (0 : V) 1) : V) = ρ g x)
  (r : FixedRow ρ M H) (o : CohomologyOrientation (fixedPoints H (sphere (0 : V) 1)) (r.m + 1))

include hρ

omit [Finite G] [DiscreteTopology G] [ContinuousSMul G (sphere (0 : V) 1)] in
/-- There is a map `M^H → S^H` which is not zero on the top cohomology groups. -/
theorem FixedRow.exists_integralPullback_ne_zero :
    ∃ f : C(fixedPoints H M, fixedPoints H (sphere (0 : V) 1)),
      integralPullback f (r.m + 1) o.generator ≠ 0 := by
  have := r.connectedSpace
  have : ConnectedSpace (sphere (0 : fixedVec ρ H) 1) :=
    BoundaryDegree.connectedSpace_sphere (m := r.m)
  obtain ⟨φ, hφ⟩ := exists_degree_eq_one_or r.o r.oS r.finrank_eq finrank_euclideanSpace_fin
    r.fact.out (Nat.succ_pos _)
  let e := fixedPointsSphereEquiv hρ H
  let c := fixedPointsEquivFixedSubMulAction M H
  let e' : C(sphere (0 : fixedVec ρ H) 1, fixedPoints H (sphere (0 : V) 1)) := e.symm
  let c' : C(fixedPoints H M, fixedSubMulAction H M) := c
  refine ⟨e'.comp (φ.comp c'), fun h => ?_⟩
  rw [integralPullback_comp, integralPullback_comp] at h
  let z := integralPullback e' (r.m + 1) o.generator
  have h₁ : integralPullback φ (r.m + 1) z = 0 := by
    refine (integralPullback_symm_comp c.symm (r.m + 1) _).symm.trans (Eq.trans
      (congrArg (integralPullback (c.symm : C(fixedSubMulAction H M, fixedPoints H M))
        (r.m + 1)) h) (map_zero _))
  have h₂ := integralEvaluation_integralPullback r.o r.finrank_eq r.oS (by simp) φ z
  have h₀ {X E : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [NormedAddCommGroup E]
      [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E X]
      (O : HomologicalOrientation X E (r.m + 1)) (hn : finrank ℝ E = r.m + 1) :
      integralEvaluation O hn 0 = 0 := by
    simpa using integralEvaluation_zsmul O hn 0 0
  rw [h₁, h₀] at h₂
  have h₃ : z = 0 := by
    refine integralEvaluation_injective r.oS (by simp) ?_
    rw [h₀]
    rcases hφ with hφ | hφ <;> rw [hφ] at h₂ <;> linarith
  have h₄ := congrArg (integralPullback (e : C(fixedPoints H (sphere (0 : V) 1), _)) (r.m + 1)) h₃
  rw [integralPullback_symm_comp e, map_zero] at h₄
  exact one_ne_zero (o.symm.map_eq_zero_iff.1 h₄)

omit [Finite G] in
/-- The elements of `N(H)` act on the classes of the maps `M^H → S^H` by their signs on `S^H`, if
the orientations are concordant with the action of `N(H)`. -/
theorem FixedRow.integralPullback_translation_map (hr : r.NormalizerConcordant)
    (w : NormalizerQuotient H) (f : C(fixedPoints H M, fixedPoints H (sphere (0 : V) 1))) :
    integralPullback (translation (fixedPoints H M) w) (r.m + 1)
        (integralPullback f (r.m + 1) o.generator) =
      ((orientationSign (G := NormalizerQuotient H) o w : ℤˣ) : ℤ) •
        integralPullback f (r.m + 1) o.generator := by
  obtain ⟨n, rfl⟩ := QuotientGroup.mk_surjective w
  have hn := Subgroup.mem_normalizer_iff.1 n.2
  let t := translation (fixedPoints H M) (n : NormalizerQuotient H)
  let u := translation (fixedPoints H (sphere (0 : V) 1)) (n : NormalizerQuotient H)⁻¹
  have h : r.mapDeg hρ (u.comp (f.comp t)) = r.mapDeg hρ f := by
    refine Eq.trans ?_ (hr n hn _)
    refine congrArg (r.o.degree r.oS r.finrank_eq) (ContinuousMap.ext fun x =>
      Subtype.ext (Subtype.ext ?_))
    exact hρ _ _
  rw [r.mapDeg_eq_iff hρ o, integralPullback_comp, integralPullback_translation, map_zsmul,
    integralPullback_comp, map_inv] at h
  refine Eq.trans ?_ (congrArg
    (((orientationSign (G := NormalizerQuotient H) o n : ℤˣ) : ℤ) • ·) h)
  rw [smul_smul]
  change _ = ((orientationSign (G := NormalizerQuotient H) o n *
    (orientationSign (G := NormalizerQuotient H) o n)⁻¹ : ℤˣ) : ℤ) • _
  rw [mul_inv_cancel, Units.val_one, one_smul]

omit [Finite G] in
/-- **The action of `N(H)` on the top cohomology group of `M^H`** is given by the signs of its
action on `S^H`, if the orientations are concordant with the action of `N(H)`. -/
theorem FixedRow.integralPullback_translation (hr : r.NormalizerConcordant)
    (w : NormalizerQuotient H) (v : integralCohomology (fixedPoints H M) (r.m + 1)) :
    integralPullback (translation (fixedPoints H M) w) (r.m + 1) v =
      ((orientationSign (G := NormalizerQuotient H) o w : ℤˣ) : ℤ) • v := by
  have := r.connectedSpace
  let c := fixedPointsEquivFixedSubMulAction M H
  let c' : C(fixedSubMulAction H M, fixedPoints H M) := c.symm
  -- the top cohomology group consists of the multiples of one class
  obtain ⟨p, f, hp, hf⟩ : ∃ (p : integralCohomology (fixedPoints H M) (r.m + 1))
      (f : integralCohomology (fixedPoints H M) (r.m + 1) →+ ℤ), (∀ v, v = f v • p) ∧ f p = 1 := by
    have : SecondCountableTopology (fixedSubMulAction H M) :=
      ChartedSpace.secondCountable_of_sigmaCompact r.E _
    have : LocallyPathConnectedSpace (fixedSubMulAction H M) :=
      ChartedSpace.locallyPathConnectedSpace r.E _
    have : PathConnectedSpace (fixedSubMulAction H M) :=
      pathConnectedSpace_iff_connectedSpace.mpr inferInstance
    obtain ⟨x⟩ := (inferInstance : Nonempty (fixedSubMulAction H M))
    obtain ⟨f, hf⟩ := exists_addMonoidHom_pointCohomologyClass r.o r.finrank_eq
      (fun _ => (1 : ℤ)) fun _ _ _ => rfl
    let p := pointCohomologyClass r.o r.finrank_eq x
    have h₁ (v) : v = f v • p := DFunLike.congr_fun (addMonoidHom_ext_pointCohomologyClass r.o
      r.finrank_eq (f := AddMonoidHom.id _) (g := (AddMonoidHom.mk' (fun c : ℤ => c • p)
        fun a b => add_zsmul p a b).comp f) fun y => by
          change pointCohomologyClass r.o r.finrank_eq y =
            f (pointCohomologyClass r.o r.finrank_eq y) • p
          rw [hf, one_smul]
          exact pointCohomologyClass_eq_of_joined r.o r.finrank_eq
            (PathConnectedSpace.joined y x)) v
    let C := integralPullback (c : C(fixedPoints H M, fixedSubMulAction H M)) (r.m + 1)
    let C' := integralPullback c' (r.m + 1)
    have h₂ (v) : C (C' v) = v := integralPullback_symm_comp c (r.m + 1) v
    have h₃ (v) : C' (C v) = v := integralPullback_symm_comp c.symm (r.m + 1) v
    refine ⟨C p, f.comp C'.toAddMonoidHom, fun v => ?_, ?_⟩
    · change v = f (C' v) • C p
      rw [← map_zsmul, ← h₁, h₂]
    · change f (C' (C p)) = 1
      rw [h₃, hf]
  obtain ⟨φ, hφ⟩ := r.exists_integralPullback_ne_zero hρ o
  have h₁ := r.integralPullback_translation_map hρ o hr w φ
  set k := integralPullback φ (r.m + 1) o.generator with hk
  set ε := ((orientationSign (G := NormalizerQuotient H) o w : ℤˣ) : ℤ)
  let L := integralPullback (translation (fixedPoints H M) w) (r.m + 1)
  have h₂ : f (L p) = ε := by
    have h₃ : f k ≠ 0 := fun h => hφ (by rw [hp k, h, zero_smul])
    have h₄ := congrArg f h₁
    rw [hp k, map_zsmul, map_zsmul, map_zsmul, map_zsmul, hf] at h₄
    refine mul_left_cancel₀ h₃ (h₄.trans ?_)
    simp only [smul_eq_mul, mul_one]
    exact mul_comm _ _
  rw [hp v, map_zsmul]
  change f v • L p = _
  rw [hp (L p), h₂, smul_comm]

end Translation

section Condition

variable (hρ : ∀ (g : G) (x : sphere (0 : V) 1), ((g • x : sphere (0 : V) 1) : V) = ρ g x)
  (K : RelGCWComplex.{0, 0} G (univ : Set M) ∅)

include hρ

/-- **The condition (5.25) from the condition (5.25')** (Kushkuley and Balanov, Remark 5.6, p. 107).
Let the finite group `G` act locally linearly on `M`, and let `M^H` be a closed connected oriented
manifold of the dimension of `S^H`, with orientations which are concordant with the action of
`N(H)`. If `H` satisfies the condition (5.25'), then it satisfies the condition (5.25). -/
theorem topDegreeCondition_of_codimensionOne (hM : IsLocallyLinear G M) (r : FixedRow ρ M H)
    (hr : r.NormalizerConcordant) (hcod : CodimensionOneCondition M H) :
    TopDegreeCondition ρ K H := by
  intro q hq hdim o
  obtain rfl : q = r.m := by
    have := r.fact.out
    omega
  have hX := hM.isLocallySmooth
  have hHc : IsClosed (H : Set G) := isClosed_discrete _
  have hcG : CompactSpace G := Finite.compactSpace
  have := r.connectedSpace
  let c := fixedPointsEquivFixedSubMulAction M H
  let _ : ChartedSpace r.E (fixedPoints H M) :=
    chartedSpaceOfIsOpenEmbedding (U := fun _ : Unit => fixedSubMulAction H M)
      (φ := fun _ => c.symm) (fun _ => c.symm.isOpenEmbedding) fun x => ⟨(), c x, rfl⟩
  have : CompactSpace (fixedPoints H M) := compactSpace_fixedPoints_of_subgroup H
  have : ConnectedSpace (fixedPoints H M) := c.symm.surjective.connectedSpace c.symm.continuous
  have : LocallyPathConnectedSpace (fixedPoints H M) :=
    ChartedSpace.locallyPathConnectedSpace r.E _
  have : PathConnectedSpace (fixedPoints H M) := pathConnectedSpace_iff_connectedSpace.mpr ‹_›
  have : SecondCountableTopology (fixedPoints H M) :=
    ChartedSpace.secondCountable_of_sigmaCompact r.E _
  let OX : HomologicalOrientation (fixedPoints H M) r.E (r.m + 1) := r.o.comap c.isOpenEmbedding
  have : Finite (NormalizerQuotient H) := inferInstance
  have := discreteTopology_normalizerQuotient hHc
  have := Fintype.ofFinite (NormalizerQuotient H)
  have hne := nonempty_fixedPoints_sphere hρ (hq.ge.trans' (Nat.succ_pos _))
  refine (closedOrbitComplex K hHc).absoluteForgetClass_injective_of_transitive
    (univ_subset_closedOrbitComplex K hHc hdim) (cyclicTarget_fixedPoints_sphere hρ hq) o
    (CellExtensionAssumptions.stabilizer_closedOrbitComplex H) OX r.finrank_eq
    (hX.isClosed_fixedAbove hHc) (hX.isENR_fixedAbove hHc (isENR_of_chartedSpace r.E _))
    (fun w x => integralPullback_pointCohomologyClass OX r.finrank_eq
      (r.integralPullback_translation hρ o hr w) x (w • x)) fun x hx y hy hxy => ?_
  refine hX.exists_joinedIn_fixedAbove (isFiniteDimRealLieGroup_of_finite_discrete G)
    hHc (fun z hz d h1 h2 => ?_) hx hy hxy
  by_contra hcon
  push Not at hcon
  refine hcod z hz d h1 h2 (le_antisymm (fun g hg => hcon g hg.1 hg.2) (le_inf ?_ ?_))
  · exact Subgroup.le_normalizer
  · exact le_stabilizer_of_mem_fixedPoints z

/-- **The condition (5.25) for nilpotent groups** (Kushkuley and Balanov, Remark 5.6, p. 107, and
p. 110), in particular for abelian groups. -/
theorem topDegreeCondition_of_isNilpotent [Group.IsNilpotent G] (hM : IsLocallyLinear G M)
    (r : FixedRow ρ M H) (hr : r.NormalizerConcordant) : TopDegreeCondition ρ K H :=
  topDegreeCondition_of_codimensionOne hρ K hM r hr (CodimensionOneCondition.of_isNilpotent H)

end Condition

end TopComb.OrbitDegree

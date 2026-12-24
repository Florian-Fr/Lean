module

public import TopComb.Cech.FixedSetOrientation
public import TopComb.Cech.LocalFiniteness
public import TopComb.Cech.OrientationCoeff
public import TopComb.Cech.ZeroConnected
public import TopComb.CechBorel.InvolutionSquaresPlane
public import TopComb.TransformationGroups.EquivariantJoinMapsFixedDimension

@[expose] public section

/-!
# The dimension of the fixed point set and its cohomology

* `TopComb.isLocallyEuclideanAt_fixedPoints_of_contMDiffSMul`: for a smooth action of a compact Lie
  group the fixed point set is locally Euclidean at a fixed point `x`, of the dimension of the space
  of the fixed tangent vectors at `x`;
* `TopComb.Cech.not_subsingleton_of_isLocallyEuclideanAt`: if every point of the compact Hausdorff
  space `Z` is locally Euclidean of some dimension, and `k` is this dimension at one point, then
  `Ȟᵏ(Z; ℤ₂) ≠ 0`; if `Z` is connected, then `Ȟⁱ(Z; ℤ₂) = 0` for `i > k`;
* `TopComb.Cech.IsModCohomologySphere.eq_of_isLocallyEuclideanAt`,
  `TopComb.Cech.IsCohomologyProjectiveSpace.eq_of_isLocallyEuclideanAt`,
  `TopComb.Cech.IsModCohomologyDisk.eq_of_isLocallyEuclideanAt`: such a space with the mod 2
  cohomology of `S^q`, of `P²(q)` or of a point has the dimension `q`, `2 q` or `0` at each point.

These statements are used for the fixed point sets in Section VII.8 of G. E. Bredon, *Introduction
to Compact Transformation Groups*.
-/

noncomputable section

open Set Topology Function MulAction Module
open scoped Manifold ContDiff

universe u

namespace TopComb

/-! ### The dimension of the fixed point set -/

section Chart

variable {EM : Type} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] (IM : ModelWithCorners ℝ EM HM) [IM.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  {HG : Type*} [TopologicalSpace HG] (J : ModelWithCorners ℝ EG HG) [J.Boundaryless]
  {G : Type} [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup J ∞ G]
  [IsTopologicalGroup G] [CompactSpace G] [MulAction G M] [ContMDiffSMul J IM ∞ G M]

omit [FiniteDimensional ℝ EG] in
include J in
/-- **The dimension of the fixed point set**: at the fixed point `x` of a smooth action of a compact
Lie group the fixed point set is locally Euclidean of the dimension of the space of the fixed
tangent vectors. -/
theorem isLocallyEuclideanAt_fixedPoints_of_contMDiffSMul (x : fixedPoints G M) :
    IsLocallyEuclideanAt x (finrank ℝ (TauCeti.fixedTangentSubspace IM G (x : M))) := by
  obtain ⟨e, hxe, he0, -, -, he⟩ := exists_chart_fixedPoints J IM (x := (x : M)) x.2
  set W : Submodule ℝ EM := TauCeti.fixedTangentSubspace IM G (x : M) with hW
  let L : EuclideanSpace ℝ (Fin (finrank ℝ W)) ≃L[ℝ] W :=
    ContinuousLinearEquiv.ofFinrankEq (by rw [finrank_euclideanSpace_fin])
  let c : EuclideanSpace ℝ (Fin (finrank ℝ W)) → EM := fun v => (L v : EM)
  have hc : Continuous c := continuous_subtype_val.comp L.continuous
  let O : Set (EuclideanSpace ℝ (Fin (finrank ℝ W))) := c ⁻¹' e.target
  have hO : IsOpen O := e.open_target.preimage hc
  let U : Set (fixedPoints G M) := Subtype.val ⁻¹' e.source
  have hU : IsOpen U := e.open_source.preimage continuous_subtype_val
  have hmem (v : O) : e.symm (c v) ∈ fixedPoints G M := by
    refine (he _ (e.map_target v.2)).2 ?_
    rw [e.right_inv v.2]
    exact (L v).2
  have hmem' (z : U) : e z.1.1 ∈ W := (he _ z.2).1 z.1.2
  have hcL (w : W) : c (L.symm w) = w := congrArg Subtype.val (L.apply_symm_apply w)
  let φ : O ≃ₜ U :=
    { toFun := fun v => ⟨⟨e.symm (c v), hmem v⟩, e.map_target v.2⟩
      invFun := fun z => ⟨L.symm ⟨e z.1.1, hmem' z⟩, by
        change c _ ∈ e.target
        rw [hcL]
        exact e.map_source z.2⟩
      left_inv := fun v => Subtype.ext (by
        change L.symm ⟨e (e.symm (c v)), _⟩ = v
        rw [ContinuousLinearEquiv.symm_apply_eq]
        exact Subtype.ext (e.right_inv v.2))
      right_inv := fun z => Subtype.ext (Subtype.ext (by
        change e.symm (c (L.symm ⟨e z.1.1, _⟩)) = z.1.1
        rw [hcL]
        exact e.left_inv z.2))
      continuous_toFun := by
        refine .subtype_mk (.subtype_mk ?_ _) _
        exact e.continuousOn_symm.comp_continuous (hc.comp continuous_subtype_val) fun v => v.2
      continuous_invFun := by
        refine .subtype_mk (L.symm.continuous.comp (.subtype_mk ?_ _)) _
        exact e.continuousOn.comp_continuous (continuous_subtype_val.comp continuous_subtype_val)
          fun z => z.2 }
  have h0 : IsLocallyEuclideanAt (φ.symm ⟨x, hxe⟩) (finrank ℝ W) :=
    Cech.isLocallyEuclidean_iff.1 (Cech.isLocallyEuclidean_euclideanSpace.subtype hO) _
  have h1 := h0.map (hU.isOpenEmbedding_subtypeVal.comp φ.isOpenEmbedding)
  rwa [comp_apply, φ.apply_symm_apply] at h1

end Chart

namespace Cech

/-! ### Closed manifolds with components of different dimensions -/

section Degrees

variable {Z : Type u} [TopologicalSpace Z] [T2Space Z] [CompactSpace Z]
  (h : ∀ z : Z, ∃ k, IsLocallyEuclideanAt z k) {z : Z} {k : ℕ} (hz : IsLocallyEuclideanAt z k)

include h hz

/-- **The top cohomology group**: if every point of the compact Hausdorff space `Z` is locally
Euclidean of some dimension, and `Z` has the dimension `k` at the point `z`, then
`Ȟᵏ(Z; ℤ₂) ≠ 0`. -/
theorem not_subsingleton_of_isLocallyEuclideanAt : ¬Subsingleton (PairGroup (ZMod 2) Z ∅ k) := by
  intro hs
  have hcell : ∀ {z : Z} {k : ℕ}, IsLocallyEuclideanAt z k → ∃ V, IsOpenCell k V ∧ z ∈ V := by
    rintro z k ⟨φ, hφ, hz⟩
    exact ⟨range φ, ⟨hφ.isOpen_range, ⟨hφ.isEmbedding.toHomeomorph.symm⟩⟩, hz⟩
  obtain ⟨V, hV, hzV⟩ := hcell hz
  obtain ⟨hCo, hC⟩ := isLocallyEuclidean_connectedComponent (fun z => by
    obtain ⟨k, hk⟩ := h z
    exact ⟨k, hcell hk⟩) hV hzV
  have hCcl : IsClosed (connectedComponent z) := isClosed_connectedComponent
  have : CompactSpace (connectedComponent z) := isCompact_iff_compactSpace.1 hCcl.isCompact
  have : PreconnectedSpace (connectedComponent z) := isPreconnected_iff_preconnectedSpace.1
    isPreconnected_connectedComponent
  have : Nonempty (connectedComponent z) := ⟨⟨z, mem_connectedComponent⟩⟩
  have := hC.secondCountableTopology_of_compactSpace
  obtain ⟨e⟩ := (isOrientable_zmod_two hC).nonempty_linearEquiv_of_compactSpace hC
  have h1 : Subsingleton (PairGroup (ZMod 2) (connectedComponent z) ∅ k) :=
    subsingleton_of_isClopen ⟨hCcl, hCo⟩ hs
  exact one_ne_zero (α := ZMod 2) (e.symm.injective (h1.elim _ _))

/-- **Vanishing above the dimension**: if `Z` is connected, then `Ȟⁱ(Z; ℤ₂) = 0` for `i > k`. -/
theorem subsingleton_of_isLocallyEuclideanAt [PreconnectedSpace Z] {i : ℕ} (hi : k < i) :
    Subsingleton (PairGroup (ZMod 2) Z ∅ i) :=
  subsingleton_cohomology_of_isLocallyEuclidean_of_compactSpace
    (IsLocallyEuclidean.of_preconnectedSpace h hz) _ hi

/-- A cohomology point has the dimension `0`. -/
theorem IsModCohomologyDisk.eq_of_isLocallyEuclideanAt (hD : IsModCohomologyDisk 2 Z ∅ 0) :
    k = 0 := by
  by_contra hk
  refine not_subsingleton_of_isLocallyEuclideanAt h hz
    ((rank_zero_iff (R := ZMod 2)).1 (Cardinal.toENat_eq_zero.1 ?_))
  exact (hD k).trans (by rw [ite_eq_right hk, Nat.cast_zero])

/-- **A cohomology sphere has the dimension of the sphere**: for `q = 0` all components are
points. -/
theorem IsModCohomologySphere.eq_of_isLocallyEuclideanAt {q : ℕ}
    (hS : IsModCohomologySphere 2 Z q) : k = q := by
  have hk : k = 0 ∨ k = q := by
    by_contra! hk
    refine not_subsingleton_of_isLocallyEuclideanAt h hz
      ((rank_zero_iff (R := ZMod 2)).1 (Cardinal.toENat_eq_zero.1 ?_))
    exact (hS k).trans (by rw [ite_eq_right hk.1, ite_eq_right hk.2, Nat.cast_zero])
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simpa using hk
  have : PreconnectedSpace Z := by
    by_contra hcon
    have h2 := two_le_rankENat_cohomology_zero_of_not_preconnected 2 hcon
    rw [hS 0] at h2
    simp [hq.ne] at h2
  refine hk.resolve_left fun hk0 => ?_
  have h1 := subsingleton_of_isLocallyEuclideanAt h hz (hk0 ▸ hq : k < q)
  have h2 := rankENat_eq_zero (k := ZMod 2) (A := PairGroup (ZMod 2) Z ∅ q)
  have h3 := (hS q).symm.trans h2
  simp [hq.ne'] at h3

end Degrees

/-! ### Cohomology projective planes -/

section Plane

variable {Z : Type u} [TopologicalSpace Z] {q : ℕ}

/-- **A cohomology projective plane `P²(q)` has the dimension `2 q`.** -/
theorem IsCohomologyProjectiveSpace.eq_of_isLocallyEuclideanAt [T2Space Z] [CompactSpace Z]
    (h : ∀ z : Z, ∃ k, IsLocallyEuclideanAt z k) {z : Z} {k : ℕ} (hz : IsLocallyEuclideanAt z k)
    (hP : IsCohomologyProjectiveSpace (ZMod 2) Z 2 q) : k = 2 * q := by
  have hq := hP.degree_pos (by norm_num)
  have hk : k = 0 ∨ k = q ∨ k = 2 * q := by
    by_contra! hk
    have := (hP.finrank_plane k).1
    refine not_subsingleton_of_isLocallyEuclideanAt h hz ((finrank_zero_iff (R := ZMod 2)).1 ?_)
    rw [(hP.finrank_plane k).2, ite_eq_right hk.1, ite_eq_right hk.2.1, ite_eq_right hk.2.2]
  have : PreconnectedSpace Z := by
    by_contra hcon
    have := (hP.finrank_plane 0).1
    have h2 := two_le_rankENat_cohomology_zero_of_not_preconnected 2 hcon
    have h3 : rankENat (ZMod 2) (PairGroup (ZMod 2) Z ∅ 0) = 1 := by
      rw [rankENat_eq_finrank, (hP.finrank_plane 0).2]
      rw [ite_eq_left rfl, ite_eq_right (by omega), ite_eq_right (by omega)]
      rfl
    exact absurd (h2.trans h3.le) (by norm_num)
  by_contra hne
  have h1 := subsingleton_of_isLocallyEuclideanAt h hz (by omega : k < 2 * q)
  have h2 := (hP.finrank_plane (2 * q)).2
  rw [finrank_zero_of_subsingleton, ite_eq_left rfl] at h2
  omega

end Plane

end Cech

end TopComb

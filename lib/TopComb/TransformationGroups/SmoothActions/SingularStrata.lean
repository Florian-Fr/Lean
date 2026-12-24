module

public import TopComb.TransformationGroups.SmoothActions.Strata
public import TopComb.TransformationGroups.PrincipalOrbit

/-!
# Singular strata have codimension at least two

Let a compact Lie group `G` act smoothly on `M` with connected orbit space, and let the orbit of `x`
be singular, that is, of smaller dimension than the principal orbits. Then the stratum of the points
whose isotropy group is conjugate to `G_x` has codimension at least `2` in `M` (T. tom Dieck,
*Transformation Groups*, Proposition I.5.15, p. 43).

If the fixed space of the slice representation `V` of `K = G_x` has codimension at most `1`, then
`K` acts by signs on its orthogonal complement, so all isotropy groups of `K` on `V` have finite
index in `K`. Since the principal orbits are dense, the orbit of `x` then has the dimension of a
principal orbit.

* `finite_orbit_orthogonalOp_of_le`: the orbits of an orthogonal representation whose fixed space
  has codimension at most `1` are finite;
* `finrank_fixedVectorSubspace_add_two_le`: the fixed space of the slice representation at a
  singular orbit has codimension at least `2`;
* `add_two_le_of_isSingularOrbit`: singular strata have codimension at least `2`.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction Function Manifold Module TauCeti

open scoped ContDiff Manifold

namespace TopComb

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

open TwistedProduct

/-- If the fixed space of an orthogonal representation `ρ` of `L` on `ℝᵐ` has dimension at least
`m - 1`, then all orbits are finite. -/
theorem finite_orbit_orthogonalOp_of_le {L : Type*} [Group L] {m : ℕ}
    (ρ : L →* Matrix.orthogonalGroup (Fin m) ℝ) (h : m ≤ finrank ℝ (orthogonalFixed ρ) + 1)
    (v : EuclideanSpace ℝ (Fin m)) : (range fun l : L ↦ orthogonalOp ρ l v).Finite := by
  set F := orthogonalFixed ρ
  obtain ⟨f, hf, w, hw, rfl⟩ := F.exists_add_mem_mem_orthogonal v
  have h1 : finrank ℝ Fᗮ ≤ 1 := by
    have h2 := F.finrank_add_finrank_orthogonal
    rw [finrank_euclideanSpace_fin] at h2
    omega
  obtain ⟨u, hu⟩ := finrank_le_one_iff.1 h1
  refine (Set.toFinite {f + w, f - w}).subset ?_
  rintro _ ⟨l, rfl⟩
  have hl := orthogonalOp_mem_orthogonal ρ l hw
  obtain ⟨a, ha⟩ := hu ⟨w, hw⟩
  obtain ⟨b, hb⟩ := hu ⟨_, hl⟩
  have ha' : a • (u : EuclideanSpace ℝ (Fin m)) = w := congrArg Subtype.val ha
  have hb' : b • (u : EuclideanSpace ℝ (Fin m)) = orthogonalOp ρ l w := congrArg Subtype.val hb
  have hn : ‖b • (u : EuclideanSpace ℝ (Fin m))‖ = ‖a • (u : EuclideanSpace ℝ (Fin m))‖ := by
    rw [ha', hb', norm_orthogonalOp_apply]
  simp only [map_add, mem_orthogonalFixed.1 hf l, ← hb', mem_insert_iff, mem_singleton_iff]
  rw [norm_smul, norm_smul] at hn
  rcases eq_or_ne (‖(u : EuclideanSpace ℝ (Fin m))‖) 0 with h0 | h0
  · left
    rw [← ha', norm_eq_zero.1 h0, smul_zero, smul_zero]
  · rcases abs_eq_abs.1 (mul_right_cancel₀ h0 hn) with h | h
    · left
      rw [← ha', h]
    · right
      rw [← ha', h, neg_smul, sub_eq_add_neg]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {HG : Type*} [TopologicalSpace HG] {I : ModelWithCorners ℝ E HG} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace HG G] [Group G] [LieGroup I ∞ G] [T2Space G]
  [CompactSpace G]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM} [IM.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M] [T2Space M]
  [SecondCountableTopology M] [MulAction G M] [ContMDiffSMul I IM ∞ G M]
  [PreconnectedSpace (orbitRel.Quotient G M)]

/-- **The slice representation at a singular orbit.** Let `M/G` be connected, let the orbit of `x`
be singular, and let `φ : G ×_{G_x} ℝᵐ → M` be a smooth tube with `φ[e, 0] = x` for an orthogonal
representation `ρ` of `G_x`. Then the fixed space of `ρ` has codimension at least `2`. -/
theorem finrank_fixedVectorSubspace_add_two_le {x : M} (hsing : IsSingularOrbit G x) {m : ℕ}
    {ρ : stabilizer G x →* Matrix.orthogonalGroup (Fin m) ℝ} (hρ : Continuous ρ)
    {hx : IsClosed (stabilizer G x : Set G)} :
    letI := orthogonalDistribMulAction ρ
    ∀ {φ : TwistedProduct (stabilizer G x) (EuclideanSpace ℝ (Fin m)) → M},
      IsSmoothTube I IM (isSmoothSubgroupAction_orthogonal I hx ρ hρ) φ →
        finrank ℝ (orthogonalFixed ρ) + 2 ≤ m := by
  let _ := orthogonalDistribMulAction ρ
  intro φ hφ
  by_contra! hlt
  have hG : TopologicalGroup.IsFiniteDimRealLieGroup G := isFiniteDimRealLieGroup_of_lieGroup I G
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : ContinuousSMul G M := ContMDiffSMul.continuousSMul (I := I) (I' := IM) ∞
  have : Nonempty M := ⟨x⟩
  obtain ⟨P, hP, hPx, hPfin⟩ := hsing
  obtain ⟨Q, hQ, -, hdense, -⟩ := exists_isPrincipalIsotropy_of_isLocallySmooth hG
    (isLocallySmooth_of_contMDiffSMul I IM G M)
  -- A principal orbit in the tube.
  obtain ⟨_, ⟨z, rfl⟩, hyQ⟩ := hdense.inter_open_nonempty _ hφ.isOpenEmbedding.isOpen_range
    ⟨φ (mk 1 0), mem_range_self _⟩
  obtain ⟨g, v, rfl⟩ := mk_surjective z
  have hv : φ (mk 1 v) ∈ pointsOfType G Q := by
    rw [hφ.apply_mk] at hyQ
    exact (orbitTypeOf_smul G g _).symm.trans hyQ
  have hK : IsPrincipalIsotropy G M (stabilizer G (φ (mk 1 v))) :=
    (isPrincipalOrbit_iff_mem_pointsOfType hQ).2 hv
  have hst := hφ.stabilizer_apply_mk_one v
  have hle : stabilizer G (φ (mk 1 v)) ≤ stabilizer G x := by
    rw [hst]
    exact Subgroup.map_subtype_le _
  refine hPfin ((finiteIndex_subgroupOf_iff_of_isPrincipalIsotropy hG hK hP hle hPx).1 ?_)
  have hcomap : (stabilizer G (φ (mk 1 v))).subgroupOf (stabilizer G x) =
      stabilizer (stabilizer G x) v := by
    rw [hst, Subgroup.subgroupOf]
    exact Subgroup.comap_map_eq_self_of_injective Subtype.val_injective _
  rw [hcomap]
  have hfin : Finite (orbit (stabilizer G x) v) :=
    (finite_orbit_orthogonalOp_of_le ρ (by omega) v).to_subtype
  have : Finite (stabilizer G x ⧸ stabilizer (stabilizer G x) v) :=
    Finite.of_equiv _ (orbitEquivQuotientStabilizer (stabilizer G x) v)
  exact Subgroup.finiteIndex_of_finite_quotient

variable (I IM)

include I

/-- **Singular strata have codimension at least two** (T. tom Dieck, *Transformation Groups*,
Proposition I.5.15). Let the compact Lie group `G` act smoothly on `M` with connected orbit space
`M/G`, and let the orbit of `x` be singular. If the stratum `M_(G_x)` of the points whose isotropy
group is conjugate to `G_x` has dimension `d` near `x`, then `d + 2 ≤ dim M`. -/
theorem add_two_le_of_isSingularOrbit {x : M} (hsing : IsSingularOrbit G x) {d : ℕ}
    (hd : IsSubmanifoldAt IM (pointsOfType G (stabilizer G x)) x d) : d + 2 ≤ finrank ℝ EM := by
  obtain ⟨m, ρ, hρ, φ, hφ, h0⟩ := exists_isSmoothTube I IM (G := G) x
  have hx := isClosed_stabilizer_of_contMDiffSMul I IM (G := G) x
  let _ := orthogonalDistribMulAction ρ
  have := smulCommClass_orthogonalDistribMulAction ρ
  have : ContinuousSMul (stabilizer G x) (EuclideanSpace ℝ (Fin m)) :=
    continuousSMul_orthogonalMulAction ρ hρ
  have h1 := finrank_fixedVectorSubspace_add_two_le hsing hρ hφ
  have h2 := hd.dim_unique (mem_pointsOfType_stabilizer x) (hφ.isSubmanifoldAt_pointsOfType h0)
  have h3 : fixedVectorSubspace (stabilizer G x) (EuclideanSpace ℝ (Fin m)) =
      orthogonalFixed ρ := by
    ext v
    exact mem_orthogonalFixed.symm
  have h4 := hφ.finrank_add 0
  have h5 := Subgroup.finrank_quotientModelSpace_add_finrank_lieSubalgebraOfSubgroup I
    (stabilizer G x) hx
  change _ + finrank ℝ (SubgroupModelSpace I (stabilizer G x)) = _ at h5
  rw [h3] at h2
  rw [finrank_euclideanSpace_fin] at h4
  omega

end TopComb

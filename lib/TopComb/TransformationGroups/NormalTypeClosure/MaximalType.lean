module

public import TopComb.TransformationGroups.NormalTypeClosure.StratumClosure
public import TopComb.TransformationGroups.PrincipalOrbit
public import TopComb.TransformationGroups.LocallySmoothDifferentiable

/-!
# The maximal normal orbit type of a smooth action

Let `G` be a compact Lie group and `M` a nonempty smooth `G`-manifold with connected orbit space. We
show that among the normal orbit types of the points of `M` there is a greatest one `γ`, and that
the stratum `M_γ` is open and dense in `M` (T. tom Dieck, *Transformation Groups*,
Exercise I.(9.10) 6, p. 72). The type `γ` is `[H, 0]`, where `G/H` is the principal orbit type of
`M`, and `M_γ` is the set of the points on principal orbits.

* `subsingleton_normalRepresentation`: `V_x = 0` if `M_(H)`, `H = G_x`, is a neighbourhood of `x`;
* `isConjugatePair_of_subsingleton`: pairs `(H, 0)` and `(K, 0)` are equivalent if `H` and `K` are
  conjugate;
* `exists_isGreatest_normalOrbitType`: the greatest normal orbit type of `M`.
-/

public section

noncomputable section

open Set Topology MulAction Function Manifold Module TauCeti Filter

open scoped ContDiff Manifold

namespace TopComb

open TwistedProduct

/-- If `H` and `K` are conjugate, then the pairs `(H, 0)` and `(K, 0)` are equivalent. -/
theorem isConjugatePair_of_subsingleton {G : Type*} [Group G] {H K : Subgroup G} {V W : Type*}
    [AddCommGroup V] [Module ℝ V] [DistribMulAction H V] [AddCommGroup W] [Module ℝ W]
    [DistribMulAction K W] [Subsingleton V] [Subsingleton W] {a : G}
    (h : K.map (MulAut.conj a).toMonoidHom = H) : IsConjugatePair H V K W := by
  refine ⟨a, fun g ↦ ?_, 0, fun _ _ ↦ Subsingleton.elim _ _⟩
  rw [← h]
  constructor
  · rintro ⟨k, hk, rfl⟩
    simpa [mul_assoc] using hk
  · exact fun hg ↦ ⟨a⁻¹ * g * a, hg, by simp [mul_assoc]⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {HG : Type*} [TopologicalSpace HG] (I : ModelWithCorners ℝ E HG) [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace HG G] [Group G] [LieGroup I ∞ G]
  [T2Space G] [CompactSpace G]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] (IM : ModelWithCorners ℝ EM HM) [IM.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  [T2Space M] [SecondCountableTopology M] [MulAction G M] [ContMDiffSMul I IM ∞ G M]

/-- If the isotropy groups of all points near `x` are conjugate to `G_x`, then the normal
representation `V_x` is zero. -/
theorem subsingleton_normalRepresentation {x : M}
    (hx : pointsOfType G (stabilizer G x) ∈ 𝓝 x) :
    Subsingleton (NormalRepresentation I IM G x) := by
  obtain ⟨m, ρ, hρ, φ, hφ, h0⟩ := exists_isSmoothTube I IM (G := G) x
  let _ := orthogonalDistribMulAction ρ
  have := smulCommClass_orthogonalDistribMulAction ρ
  have : ContinuousSMul (stabilizer G x) (EuclideanSpace ℝ (Fin m)) :=
    continuousSMul_orthogonalMulAction ρ hρ
  let hS := isSmoothSubgroupAction_orthogonal I (isClosed_stabilizer_of_contMDiffSMul I IM x) ρ hρ
  let _ := smoothChartedSpace I hS
  -- Every vector of the slice is fixed by `G_x`.
  have hfix (s : EuclideanSpace ℝ (Fin m)) :
      s ∈ fixedVectorSubspace (stabilizer G x) (EuclideanSpace ℝ (Fin m)) := by
    have hcont : Continuous fun t : ℝ ↦
        φ (TwistedProduct.mk 1 (t • s) : TwistedProduct (stabilizer G x) _) :=
      hφ.contMDiff.continuous.comp ((contMDiff_mk' I hS).continuous.comp
        (continuous_const.prodMk (continuous_id.smul continuous_const)))
    have hlim : Tendsto (fun t : ℝ ↦
        φ (TwistedProduct.mk 1 (t • s) : TwistedProduct (stabilizer G x) _)) (𝓝[>] 0) (𝓝 x) := by
      have h4 := hcont.tendsto 0
      rw [zero_smul, h0] at h4
      exact h4.mono_left nhdsWithin_le_nhds
    obtain ⟨t, h1, ht⟩ := ((hlim.eventually hx).and self_mem_nhdsWithin).exists
    have h2 := (hφ.apply_mk_mem_pointsOfType_iff 1 (t • s)).1 h1
    have h3 := Submodule.smul_mem _ t⁻¹ h2
    rwa [inv_smul_smul₀ (ne_of_gt ht)] at h3
  obtain ⟨-, -, L, -⟩ := (hφ.isConjugatePair_orbitNormalSpace h0).normalQuotient
  have : Subsingleton (NormalQuotient (stabilizer G x) (EuclideanSpace ℝ (Fin m))) :=
    subsingleton_of_forall_eq 0 fun u ↦ by
      obtain ⟨s, rfl⟩ := mkNormalQuotient_surjective _ _ u
      exact mkNormalQuotient_eq_zero_iff.2 (hfix s)
  exact L.symm.injective.subsingleton

variable (M) in
/-- **The maximal normal orbit type** (T. tom Dieck, *Transformation Groups*,
Exercise I.(9.10) 6, p. 72). Let `M` be a nonempty smooth `G`-manifold with `M/G` connected. Among
the normal orbit types that occur in `M` there is a greatest one, `γ`, and the stratum `M_γ` is open
and dense in `M`. Moreover `M_γ = M_(H)` for a principal isotropy group `H` of `M`, and the normal
representations of the points of `M_γ` are zero. -/
theorem exists_isGreatest_normalOrbitType [Nonempty M]
    [PreconnectedSpace (orbitRel.Quotient G M)] :
    letI := normalOrbitTypePartialOrder I (G := G)
    ∃ γ : NormalOrbitType G,
      IsGreatest {α : NormalOrbitType G |
        ((normalTypeStratum I IM α : SubMulAction G M) : Set M).Nonempty} γ ∧
      IsOpen ((normalTypeStratum I IM γ : SubMulAction G M) : Set M) ∧
      Dense ((normalTypeStratum I IM γ : SubMulAction G M) : Set M) ∧
      ∃ H : Subgroup G, IsPrincipalIsotropy G M H ∧
        ((normalTypeStratum I IM γ : SubMulAction G M) : Set M) = pointsOfType G H ∧
        ∀ x ∈ (normalTypeStratum I IM γ : SubMulAction G M),
          Subsingleton (NormalRepresentation I IM G x) := by
  let _ := normalOrbitTypePartialOrder I (G := G)
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : ContinuousSMul G M := ContMDiffSMul.continuousSMul (I := I) (I' := IM) ∞
  obtain ⟨H, hH, hopen, hdense, -⟩ := exists_isPrincipalIsotropy_of_isLocallySmooth
    (isFiniteDimRealLieGroup_of_lieGroup I G) (isLocallySmooth_of_contMDiffSMul I IM G M)
  have hsub (y : M) (hy : y ∈ pointsOfType G H) :
      Subsingleton (NormalRepresentation I IM G y) :=
    subsingleton_normalRepresentation I IM (pointsOfType_eq_of_mem hy ▸ hopen.mem_nhds hy)
  obtain ⟨x, hx⟩ := hdense.nonempty
  obtain ⟨γ, hγ⟩ := exists_mem_normalTypeStratum I IM (G := G) x
  have heq : ((normalTypeStratum I IM γ : SubMulAction G M) : Set M) = pointsOfType G H := by
    induction γ using Quotient.ind with | _ p
    ext y
    constructor
    · intro hy
      have h1 := mem_pointsOfType_of_mem_normalStratum hy
      have h2 := mem_pointsOfType_of_mem_normalStratum hγ
      rw [pointsOfType_eq_of_mem hx, ← pointsOfType_eq_of_mem h2]
      exact h1
    · intro hy
      have := hsub x hx
      have := hsub y hy
      have h1 : y ∈ pointsOfType G (stabilizer G x) := pointsOfType_eq_of_mem hx ▸ hy
      obtain ⟨a, ha⟩ := orbitType_mk_eq_mk_iff.1 h1
      exact IsConjugatePair.trans hγ (isConjugatePair_of_subsingleton ha)
  rw [← heq] at hopen hdense
  refine ⟨γ, ⟨⟨x, hγ⟩, ?_⟩, hopen, hdense, H, hH, heq, fun y hy ↦ hsub y (heq ▸ hy)⟩
  rintro α ⟨y, hy⟩
  exact (mem_closure_normalTypeStratum_iff hy).1 (hdense y)

end TopComb

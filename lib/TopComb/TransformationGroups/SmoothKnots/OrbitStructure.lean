module

public import TopComb.TransformationGroups.SmoothKnots.OrbitPoints
public import TopComb.TransformationGroups.SmoothKnots.FixedPointTube
public import TopComb.TransformationGroups.SmoothKnots.TubeCharts
public import TopComb.TransformationGroups.SmoothActions.Strata
public import TopComb.TransformationGroups.SmoothTubes.Uniqueness

/-!
# The orbit space of an `O(n)`-knot manifold

The orbit space `X` of an `O(n)`-knot manifold `M`, `n ≥ 2`, has a differentiable structure as a
manifold with boundary (G. E. Bredon, *Introduction to Compact Transformation Groups*, Academic
Press, 1972, p. 334): off the image `Σ` of the fixed points it is the structure of the orbit space
of a special `O(n)`-manifold, and near `Σ` it is given by a tubular neighbourhood `ℂⁿ × M^G` of
`M^G`, whose orbit space is `(ℝ₊ × ℂ) × M^G`.

* `TopComb.IsKnotManifold.exists_isOrbitChart`: the orbit charts off the fixed points;
* `TopComb.IsKnotManifold.exists_isKnotOrbitMap`: every `O(n)`-knot manifold lies over a pair
  `(X, Σ)`.
-/

@[expose] public section

noncomputable section

open Set Function MulAction Matrix Manifold Topology Module Filter TauCeti Bundle

open scoped ContDiff Manifold

namespace TopComb

/-! ### Boundary points and types -/

/-- Every point of a manifold with boundary is a limit of interior points. -/
theorem mem_closure_compl_boundary {m : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace (m + 1)) X] (x : X) :
    x ∈ closure ((𝓡∂ (m + 1)).boundary X)ᶜ := by
  let e := chartAt (EuclideanHalfSpace (m + 1)) x
  let p := splitFirst m ((𝓡∂ (m + 1)) (e x))
  let c : ℝ → EuclideanHalfSpace (m + 1) := fun t ↦ halfSpacePoint (p.1 + t, p.2)
  have hc : Continuous c := continuous_halfSpacePoint.comp
    ((continuous_const.add continuous_id).prodMk continuous_const)
  have hc0 : c 0 = e x := by
    change halfSpacePoint (p.1 + 0, p.2) = _
    rw [add_zero]
    exact halfSpacePoint_splitFirst _
  have hx : x ∈ e.source := mem_chart_source _ x
  have h1 : Tendsto (fun t ↦ e.symm (c t)) (𝓝[>] 0) (𝓝 x) := by
    have h2 : ContinuousAt e.symm (c 0) := by
      rw [hc0]
      exact e.symm.continuousAt (e.map_source hx)
    have h3 := h2.comp hc.continuousAt
    rw [ContinuousAt, Function.comp_apply, hc0, e.left_inv hx] at h3
    exact h3.mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto h1 ?_
  have h4 : ∀ᶠ t in 𝓝[>] (0 : ℝ), c t ∈ e.target :=
    (hc.continuousAt.eventually (e.open_target.mem_nhds (hc0 ▸ e.map_source hx))).filter_mono
      nhdsWithin_le_nhds
  filter_upwards [h4, self_mem_nhdsWithin] with t ht ht0
  have ht0' : 0 < t := ht0
  have hp : 0 ≤ p.1 := splitFirst_nonneg _
  rw [mem_compl_iff, ModelWithCorners.mem_boundary_euclideanHalfSpace_iff (e.map_target ht),
    e.right_inv ht]
  have h5 : (c t).1 0 = p.1 + t := by
    have h6 := congrArg Prod.fst (splitFirst_halfSpacePoint (m := m) (p := (p.1 + t, p.2))
      (by change 0 ≤ p.1 + t; positivity))
    rwa [splitFirst_apply_fst] at h6
  rw [h5]
  positivity

/-- The types `O(n)/O(n - 1)` and `O(n)/O(n - 2)` are different. -/
theorem orbitType_orthogonalStabilizer_ne {n : ℕ} (hn : 2 ≤ n) :
    OrbitType.mk (orthogonalStabilizer n 1) ≠ OrbitType.mk (orthogonalStabilizer n 2) := by
  intro h
  obtain ⟨a, ha⟩ := orbitType_mk_eq_mk_iff.1 h
  have h1 := eq_of_le_of_map_conj_eq (isClosed_orthogonalStabilizer_two hn)
    (orthogonalStabilizer_two_le_one hn) ha
  have h2 := (norm_pairGram_eq_iff hn (basePair hn)).2 ⟨1, fun A hA ↦ by
    rw [one_smul]
    rw [h1, ← stabilizer_basePair hn] at hA
    exact hA⟩
  rw [pairGram_basePair, norm_zero] at h2
  norm_num at h2

/-- The points of `A` have the largest type, and the types decrease from the boundary to the
interior. -/
theorem knotStructure_two_le {n : ℕ} (hn : 2 ≤ n) {X : Type} {B A : Set X} (x : X) :
    OrbitType.mk (orthogonalStabilizer n 2) ≤ knotStructure n B A x := by
  unfold knotStructure
  split_ifs
  · exact orbitType_mk_mono le_top
  · exact orbitType_mk_mono (orthogonalStabilizer_two_le_one hn)
  · exact le_rfl

/-- **Isotropy groups at the interior points.** Let the orbit types of `M` be given by `B` and `A`.
If `G_y ⊆ G_x` for a point `x` over `X - B - A`, then `G_y = G_x`. -/
theorem stabilizer_eq_of_le_of_knotStructure {n : ℕ} (hn : 2 ≤ n) {X : Type} {B A : Set X}
    {M : Type*} [MulAction (orthogonalGroup (Fin n) ℝ) M] {φ : M → X}
    (htype : ∀ p : M, orbitTypeOf (orthogonalGroup (Fin n) ℝ) p = knotStructure n B A (φ p))
    {x y : M} (hcl : IsClosed (stabilizer (orthogonalGroup (Fin n) ℝ) x :
      Set (orthogonalGroup (Fin n) ℝ))) (hxA : φ x ∉ A) (hxB : φ x ∉ B)
    (hy : stabilizer (orthogonalGroup (Fin n) ℝ) y ≤ stabilizer (orthogonalGroup (Fin n) ℝ) x) :
    stabilizer (orthogonalGroup (Fin n) ℝ) y = stabilizer (orthogonalGroup (Fin n) ℝ) x := by
  have h2 : OrbitType.mk (stabilizer (orthogonalGroup (Fin n) ℝ) x) ≤
      OrbitType.mk (stabilizer (orthogonalGroup (Fin n) ℝ) y) := by
    refine (htype x).trans_le ?_
    rw [knotStructure, ite_eq_right hxA, ite_eq_right hxB]
    exact (knotStructure_two_le hn _).trans_eq (htype y).symm
  obtain ⟨a, ha⟩ := orbitType_mk_le_mk_iff.1 h2
  have h3 : a ∈ Subgroup.normalizer (stabilizer (orthogonalGroup (Fin n) ℝ) x :
      Set (orthogonalGroup (Fin n) ℝ)) :=
    (mem_normalizer_iff_forall_conj_mem hcl).2 fun g hg ↦ hy (ha ⟨g, hg, rfl⟩)
  refine le_antisymm hy fun g hg ↦ ha ⟨a⁻¹ * g * a, ?_, ?_⟩
  · refine (Subgroup.mem_normalizer_iff.1 h3 _).2 ?_
    have h4 : a * (a⁻¹ * g * a) * a⁻¹ = g := by group
    rwa [h4]
  · change a * (a⁻¹ * g * a) * a⁻¹ = g
    group

/-- **Isotropy groups at the boundary points.** Let the orbit types of `M` be given by `B` and `A`,
and let `x` be a point over `B - A`. If `G_y ⊆ G_x`, then `G_y = G_x` if and only if `y` lies
over `B`. -/
theorem stabilizer_eq_iff_of_knotStructure {n : ℕ} (hn : 2 ≤ n) {X : Type} {B A : Set X}
    {M : Type*} [MulAction (orthogonalGroup (Fin n) ℝ) M] {φ : M → X}
    (htype : ∀ p : M, orbitTypeOf (orthogonalGroup (Fin n) ℝ) p = knotStructure n B A (φ p))
    {x y : M} (hcl : IsClosed (stabilizer (orthogonalGroup (Fin n) ℝ) y :
      Set (orthogonalGroup (Fin n) ℝ))) (hxA : φ x ∉ A) (hxB : φ x ∈ B) (hyA : φ y ∉ A)
    (hy : stabilizer (orthogonalGroup (Fin n) ℝ) y ≤ stabilizer (orthogonalGroup (Fin n) ℝ) x) :
    stabilizer (orthogonalGroup (Fin n) ℝ) y = stabilizer (orthogonalGroup (Fin n) ℝ) x ↔
      φ y ∈ B := by
  have hx1 : OrbitType.mk (stabilizer (orthogonalGroup (Fin n) ℝ) x) =
      OrbitType.mk (orthogonalStabilizer n 1) := by
    refine (htype x).trans ?_
    rw [knotStructure, ite_eq_right hxA, ite_eq_left hxB]
  constructor
  · intro h
    by_contra hyB
    have h2 : OrbitType.mk (stabilizer (orthogonalGroup (Fin n) ℝ) y) = _ := htype y
    rw [h, hx1, knotStructure, ite_eq_right hyA, ite_eq_right hyB] at h2
    exact orbitType_orthogonalStabilizer_ne hn h2
  · intro hyB
    have h2 : OrbitType.mk (stabilizer (orthogonalGroup (Fin n) ℝ) y) = _ := htype y
    rw [knotStructure, ite_eq_right hyA, ite_eq_left hyB, ← hx1] at h2
    obtain ⟨a, ha⟩ := orbitType_mk_eq_mk_iff.1 h2.symm
    exact (eq_of_le_of_map_conj_eq hcl hy ha).symm

section Knot

variable {n k : ℕ} {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  [FiniteDimensional ℝ EG] {HG : Type*} [TopologicalSpace HG] (I : ModelWithCorners ℝ EG HG)
  [I.Boundaryless] [ChartedSpace HG (orthogonalGroup (Fin n) ℝ)]
  [LieGroup I ∞ (orthogonalGroup (Fin n) ℝ)]
  {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin (2 * n + k))) M] [IsManifold (𝓡 (2 * n + k)) ∞ M]
  [MulAction (orthogonalGroup (Fin n) ℝ) M]
  [ContMDiffSMul I (𝓡 (2 * n + k)) ∞ (orthogonalGroup (Fin n) ℝ) M]

include I in
/-- **The orbit charts off the fixed points** (Bredon, *Introduction to Compact Transformation
Groups*, p. 334). The complement of the fixed point set in an `O(n)`-knot manifold is a special
`O(n)`-manifold: its orbit space has orbit charts in the half-space of dimension `k + 3`. -/
theorem IsKnotManifold.exists_isOrbitChart (hM : IsKnotManifold n k M) (hn : 2 ≤ n) {x : M}
    (hx : x ∉ fixedPoints (orthogonalGroup (Fin n) ℝ) M) :
    ∃ e : OpenPartialHomeomorph (orbitRel.Quotient (orthogonalGroup (Fin n) ℝ) M)
        (EuclideanHalfSpace (k + 2 + 1)),
      Quotient.mk _ x ∈ e.source ∧
        IsOrbitSpaceChart (𝓡 (2 * n + k)) (𝓡∂ (k + 2 + 1)) (Quotient.mk _) e := by
  let X := orbitRel.Quotient (orthogonalGroup (Fin n) ℝ) M
  have : ContinuousSMul (orthogonalGroup (Fin n) ℝ) M :=
    ContMDiffSMul.continuousSMul (I := I) (I' := 𝓡 (2 * n + k)) ∞
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin (2 * n + k))) M
  have : T2Space X := t2Space_orbitRel_quotient
  have hφ : IsOrbitMap (orthogonalGroup (Fin n) ℝ) (Quotient.mk _ : M → X) := isOrbitMap_quotientMk
  let B : Set X := manifoldBoundary X (k + 2)
  let A : Set X := Quotient.mk _ '' fixedPoints (orthogonalGroup (Fin n) ℝ) M
  have hA : ∀ p : M, (Quotient.mk _ p : X) ∈ A ↔
      p ∈ fixedPoints (orthogonalGroup (Fin n) ℝ) M := fun p ↦ by
    refine ⟨fun ⟨q, hq, hqp⟩ ↦ ?_, fun h ↦ ⟨p, h, rfl⟩⟩
    obtain ⟨g, hg⟩ := hφ.exists_smul_eq hqp.symm
    rw [← hg, hq g]
    exact hq
  have hcl : ∀ p : M, IsClosed (stabilizer (orthogonalGroup (Fin n) ℝ) p :
      Set (orthogonalGroup (Fin n) ℝ)) := fun p ↦ isClosed_stabilizer_of_contMDiffSMul I
        (𝓡 (2 * n + k)) p
  -- An isotropy group in `G_x` is not `G`.
  have hAy : ∀ y : M, stabilizer (orthogonalGroup (Fin n) ℝ) y ≤
      stabilizer (orthogonalGroup (Fin n) ℝ) x → (Quotient.mk _ y : X) ∉ A := by
    intro y hy h
    exact hx fun g ↦ hy ((hA y).1 h g)
  have hxA : (Quotient.mk _ x : X) ∉ A := hAy x le_rfl
  have hX : ∀ q : X, q ∉ B → IsLocallyEuclideanAt q (k + 2 + 1) := fun q hq ↦
    ((Cech.isLocallyEuclidean_iff.1
      (Cech.isLocallyEuclidean_compl_manifoldBoundary hM.isManifoldWithBoundary)) ⟨q, hq⟩).map
        ((isClosed_manifoldBoundary
          hM.isManifoldWithBoundary).isOpen_compl.isOpenEmbedding_subtypeVal)
  by_cases hxB : (Quotient.mk _ x : X) ∈ B
  · have heq := fun (y : M) hy ↦ stabilizer_eq_iff_of_knotStructure hn hM.orbitTypeOf_eq (hcl y) hxA
      hxB (hAy y hy) hy
    let _ : ChartedSpace (EuclideanHalfSpace (k + 2 + 1)) X :=
      hM.isManifoldWithBoundary.chartedSpace
    have hBb : B = (𝓡∂ (k + 2 + 1)).boundary X := manifoldBoundary_eq_boundary
    refine hφ.exists_isOrbitChart_of_boundary I (fun y hy ↦ (heq y hy.le).1 hy) (fun y hy ↦ ?_)
      ?_ ?_
    · have hyB : (Quotient.mk _ y : X) ∉ B := fun hyB ↦ hy.ne ((heq y hy.le).2 hyB)
      exact ⟨hyB, hX _ hyB⟩
    · have h2 : ∀ b : (𝓡∂ (k + 2 + 1)).boundary X, IsLocallyEuclideanAt b (k + 2) := fun b ↦ by
        simpa using isLocallyEuclideanAt_of_chartedSpace (E := EuclideanSpace ℝ (Fin (k + 2))) b
      exact IsLocallyEuclideanAt.map (Homeomorph.setCongr hBb.symm).isOpenEmbedding
        (h2 ⟨_, hBb ▸ hxB⟩)
    · change _ ∈ closure Bᶜ
      rw [hBb]
      exact mem_closure_compl_boundary _
  · exact hφ.exists_isOrbitChart_of_forall_stabilizer_eq I (fun y hy ↦
      stabilizer_eq_of_le_of_knotStructure hn hM.orbitTypeOf_eq (hcl x) hxA hxB hy) (hX _ hxB)

include I in
/-- **The tube of the fixed point set** (Bredon, *Introduction to Compact Transformation Groups*,
p. 333). The fixed point set `M^G` of an `O(n)`-knot manifold is a smooth submanifold of dimension
`k`, and by Lemma VI.7.1 it has an invariant open neighbourhood that is equivariantly diffeomorphic
to `ℂⁿ × M^G`. -/
theorem IsKnotManifold.exists_fixedPoint_tube (hM : IsKnotManifold n k M) (hn : 2 ≤ n) :
    ∃ _ : ChartedSpace (EuclideanSpace ℝ (Fin k)) (fixedPoints (orthogonalGroup (Fin n) ℝ) M),
      IsManifold (𝓡 k) ∞ (fixedPoints (orthogonalGroup (Fin n) ℝ) M) ∧
      ∃ τ : FramePair n × fixedPoints (orthogonalGroup (Fin n) ℝ) M → M,
        IsLocalDiffeomorph (𝓘(ℝ, FramePair n).prod (𝓡 k)) (𝓡 (2 * n + k)) ∞ τ ∧ Injective τ ∧
        (∀ (g : orthogonalGroup (Fin n) ℝ) v y, τ (g • v, y) = g • τ (v, y)) ∧
        ∀ y, τ (0, y) = y := by
  have : ContinuousSMul (orthogonalGroup (Fin n) ℝ) M :=
    ContMDiffSMul.continuousSMul (I := I) (I' := 𝓡 (2 * n + k)) ∞
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin (2 * n + k))) M
  have hcl : IsClosed (fixedPoints (orthogonalGroup (Fin n) ℝ) M) :=
    isClosed_fixedPoints_of_contMDiffSMul I (𝓡 (2 * n + k))
  have : CompactSpace (fixedPoints (orthogonalGroup (Fin n) ℝ) M) :=
    isCompact_iff_compactSpace.1 hcl.isCompact
  have hdim : ∀ p ∈ fixedPoints (orthogonalGroup (Fin n) ℝ) M,
      IsSubmanifoldAt (𝓡 (2 * n + k)) (fixedPoints (orthogonalGroup (Fin n) ℝ) M) p k := by
    intro p hp
    obtain ⟨d, hd⟩ := isSmoothSubmanifold_fixedPoints I (𝓡 (2 * n + k))
      (G := orthogonalGroup (Fin n) ℝ) p hp
    obtain ⟨c, hpc, -⟩ := IsSubmanifoldAt.exists_isEmbeddedChart (x := ⟨p, hp⟩) hd
    obtain ⟨cs, -⟩ := hM.orientable
    have h1 : IsLocallyEuclideanAt
        (⟨p, hp⟩ : fixedPoints (orthogonalGroup (Fin n) ℝ) M) k := by
      simpa using isLocallyEuclideanAt_of_chartedSpace (E := EuclideanSpace ℝ (Fin k))
        (⟨p, hp⟩ : fixedPoints (orthogonalGroup (Fin n) ℝ) M)
    have h2 : IsLocallyEuclideanAt
        (⟨p, hp⟩ : fixedPoints (orthogonalGroup (Fin n) ℝ) M) d := by
      have h3 : IsLocallyEuclideanAt (⟨_, c.map_source hpc⟩ : c.target) d :=
        .of_map c.open_target.isOpenEmbedding_subtypeVal (isLocallyEuclideanAt_euclideanSpace _)
      have h4 := h3.map (c.open_source.isOpenEmbedding_subtypeVal.comp
        c.toHomeomorphSourceTarget.symm.isOpenEmbedding)
      have h5 : (Subtype.val ∘ c.toHomeomorphSourceTarget.symm) ⟨_, c.map_source hpc⟩ =
          (⟨p, hp⟩ : fixedPoints (orthogonalGroup (Fin n) ℝ) M) := c.left_inv hpc
      rwa [h5] at h4
    exact h1.eq h2 ▸ hd
  obtain ⟨cs, hman, hemb⟩ := exists_chartedSpace_of_isSubmanifoldAt hdim
  refine ⟨cs, hman, ?_⟩
  let f : SmoothEmbedding (𝓡 k) (𝓡 (2 * n + k)) ∞
      (fixedPoints (orthogonalGroup (Fin n) ℝ) M) M :=
    .ofIsSmoothEmbedding _ (hemb.isSmoothEmbedding Subtype.val_injective)
  have hfv : ⇑f = Subtype.val := SmoothEmbedding.coe_ofIsSmoothEmbedding _ _
  let _ : MulAction (orthogonalGroup (Fin n) ℝ) (fixedPoints (orthogonalGroup (Fin n) ℝ) M) :=
    { smul := fun _ y ↦ y, one_smul := fun _ ↦ rfl, mul_smul := fun _ _ _ ↦ rfl }
  have : ContMDiffSMul I (𝓡 k) ∞ (orthogonalGroup (Fin n) ℝ)
      (fixedPoints (orthogonalGroup (Fin n) ℝ) M) := ⟨contMDiff_snd⟩
  have hrange : range f = fixedPoints (orthogonalGroup (Fin n) ℝ) M := by
    rw [hfv, Subtype.range_coe]
  obtain ⟨ξ, φ, hφ, -⟩ := exists_isInvariantTube I f
    (fun g y ↦ by rw [hfv]; exact (y.2 g).symm)
    (by rw [hrange]; exact hcl) isOpen_univ (subset_univ _)
  obtain ⟨γ, hγ⟩ := ξ.isGBundle.exists_isInvariantMetric
  obtain ⟨Θ, hΘ₁, hΘ₂, hΘ₃, -⟩ := hM.exists_trivialization hn hrange ξ.isGBundle hγ hφ
  have hsw : IsLocalDiffeomorph (𝓘(ℝ, FramePair n).prod (𝓡 k)) ((𝓡 k).prod 𝓘(ℝ, FramePair n)) ∞
      (Prod.swap : FramePair n × fixedPoints (orthogonalGroup (Fin n) ℝ) M → _) :=
    (Diffeomorph.prodComm 𝓘(ℝ, FramePair n) (𝓡 k) (FramePair n)
      (fixedPoints (orthogonalGroup (Fin n) ℝ) M) ∞).isLocalDiffeomorph
  refine ⟨fun q ↦ φ (Θ.symm q.swap), fun q ↦ ?_, fun q q' h ↦ ?_, fun g v y ↦ ?_, fun y ↦ ?_⟩
  · exact IsLocalDiffeomorphAt.comp (hg := hφ.isLocalDiffeomorph _)
      (hf := IsLocalDiffeomorphAt.comp (hg := Θ.symm.isLocalDiffeomorph _) (hf := hsw q))
  · exact Prod.swap_injective (Θ.symm.injective (hφ.injective h))
  · refine Eq.trans (congrArg φ ?_) (hφ.map_smul g _)
    refine Θ.injective ?_
    change Θ _ = Θ _
    rw [Diffeomorph.apply_symm_apply]
    refine Prod.ext ?_ ?_
    · rw [hΘ₁, ξ.isGBundle.proj_smul, ← hΘ₁, Diffeomorph.apply_symm_apply]
      rfl
    · rw [hΘ₃, Diffeomorph.apply_symm_apply]
      rfl
  · refine Eq.trans (congrArg φ ?_) ((hφ.map_zero y).trans (congrFun hfv y))
    refine Θ.injective ?_
    change Θ _ = Θ _
    rw [Diffeomorph.apply_symm_apply]
    exact Prod.ext (hΘ₁ ⟨y, 0⟩).symm (hΘ₂ y).map_zero.symm

include I in
/-- **Every `O(n)`-knot manifold lies over a pair `(X, Σ)`** (Bredon, *Introduction to Compact
Transformation Groups*, p. 334). The orbit space `X = M/G` has the structure of a smooth manifold
with boundary, contractible and of dimension `k + 3`, the image `Σ` of the fixed point set is a
closed, connected, orientable smooth submanifold of dimension `k` of `∂X`, and `M` lies over the
pair `(X, Σ)`. -/
theorem IsKnotManifold.exists_isKnotOrbitMap (hM : IsKnotManifold n k M) (hn : 2 ≤ n) :
    ∃ (_ : ChartedSpace (EuclideanHalfSpace (k + 2 + 1))
        (orbitRel.Quotient (orthogonalGroup (Fin n) ℝ) M))
      (_ : IsManifold (𝓡∂ (k + 2 + 1)) ∞ (orbitRel.Quotient (orthogonalGroup (Fin n) ℝ) M))
      (_ : T2Space (orbitRel.Quotient (orthogonalGroup (Fin n) ℝ) M))
      (Z : Set ((𝓡∂ (k + 2 + 1)).boundary (orbitRel.Quotient (orthogonalGroup (Fin n) ℝ) M))),
      IsKnotPair Z ∧
        IsKnotOrbitMap n Z (Quotient.mk _ : M → orbitRel.Quotient (orthogonalGroup (Fin n) ℝ) M)
    := by
  have : ContinuousSMul (orthogonalGroup (Fin n) ℝ) M :=
    ContMDiffSMul.continuousSMul (I := I) (I' := 𝓡 (2 * n + k)) ∞
  have : T2Space (orbitRel.Quotient (orthogonalGroup (Fin n) ℝ) M) := t2Space_orbitRel_quotient
  have hφ : IsOrbitMap (orthogonalGroup (Fin n) ℝ)
    (Quotient.mk _ : M → orbitRel.Quotient (orthogonalGroup (Fin n) ℝ) M) := isOrbitMap_quotientMk
  have hcl : IsClosed (fixedPoints (orthogonalGroup (Fin n) ℝ) M) :=
    isClosed_fixedPoints_of_contMDiffSMul I (𝓡 (2 * n + k))
  obtain ⟨cN, hN, τ, hτ, hτi, hτg, hτ0⟩ := hM.exists_fixedPoint_tube I hn
  have hne : Nonempty (fixedPoints (orthogonalGroup (Fin n) ℝ) M) :=
    hM.connected.nonempty.to_subtype
  obtain ⟨cX, hX, hsm, κ, κ', hκ, hκ', ho, hκs, hκs', hb⟩ := hφ.exists_tubeStructure hn hτ hτi hτg
    (Z := Quotient.mk _ '' fixedPoints (orthogonalGroup (Fin n) ℝ) M)
    (hcl.isCompact.image hφ.continuous).isClosed
    (by
      ext q
      constructor
      · rintro ⟨y, rfl⟩
        exact ⟨y, y.2, congrArg _ (hτ0 y).symm⟩
      · rintro ⟨y, hy, rfl⟩
        exact ⟨⟨y, hy⟩, congrArg _ (hτ0 ⟨y, hy⟩)⟩)
    (by
      rintro ⟨p⟩ hp
      exact hM.exists_isOrbitChart I hn fun h ↦ hp ⟨p, h, rfl⟩)
  have hB : manifoldBoundary (orbitRel.Quotient (orthogonalGroup (Fin n) ℝ) M) (k + 2) =
      (𝓡∂ (k + 2 + 1)).boundary (orbitRel.Quotient (orthogonalGroup (Fin n) ℝ) M) :=
    manifoldBoundary_eq_boundary
  let Z : Set ((𝓡∂ (k + 2 + 1)).boundary (orbitRel.Quotient (orthogonalGroup (Fin n) ℝ) M)) :=
    Subtype.val ⁻¹' (Quotient.mk _ '' fixedPoints (orthogonalGroup (Fin n) ℝ) M)
  have hZ : Subtype.val '' Z = (Quotient.mk _ '' fixedPoints (orthogonalGroup (Fin n) ℝ) M :
      Set (orbitRel.Quotient (orthogonalGroup (Fin n) ℝ) M)) := by
    rw [Subtype.image_preimage_coe, inter_eq_right, ← hB]
    exact hM.fixedPoints_subset
  have hκ0 : range (fun y ↦ κ (0, y)) = Subtype.val '' Z := by
    rw [hZ]
    ext q
    constructor
    · rintro ⟨y, rfl⟩
      refine ⟨y, y.2, ?_⟩
      change _ = κ (0, y)
      rw [← gramTheta_eq_zero_iff.2 (rfl : (0 : FramePair n) = 0), ← hκ, hτ0]
    · rintro ⟨y, hy, rfl⟩
      refine ⟨⟨y, hy⟩, ?_⟩
      change κ (0, _) = _
      rw [← gramTheta_eq_zero_iff.2 (rfl : (0 : FramePair n) = 0), ← hκ, hτ0]
  have hknot : IsKnotOrbitMap n Z
      (Quotient.mk _ : M → orbitRel.Quotient (orthogonalGroup (Fin n) ℝ) M) :=
    { hZ.symm ▸ hsm with
      orbitTypeOf_eq := fun p ↦ by rw [hM.orbitTypeOf_eq, hZ, hB]
      exists_tube := ⟨_, _, cN, hN, τ, κ, hτ, hτi, hτg, hκs, ho, ⟨κ', hκs', hκ'⟩, hκ, hκ0⟩ }
  obtain ⟨e, -⟩ := hknot.exists_homeomorph_fixedPoints hn
  refine ⟨cX, hX, inferInstance, Z, ⟨hM.contractible, ?_, fun z hz ↦
    isSubmanifoldAt_of_tubeBase hκ' ho hκs hκs' hb hκ0 hz, ?_, hM.orientable.of_homeomorph e.symm⟩,
    hknot⟩
  · exact (hcl.isCompact.image hφ.continuous).isClosed.preimage continuous_subtype_val
  · have h1 : ConnectedSpace (fixedPoints (orthogonalGroup (Fin n) ℝ) M) :=
      isConnected_iff_connectedSpace.1 hM.connected
    exact isConnected_iff_connectedSpace.2 (e.surjective.connectedSpace e.continuous)

end Knot

end TopComb

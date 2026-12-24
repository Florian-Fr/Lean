module

public import TopComb.TransformationGroups.SmoothKnots.FibreRepresentation
public import TopComb.TransformationGroups.SmoothKnots.ModelOrbitMap
public import TopComb.Smooth.HaarAverage
public import TopComb.TransformationGroups.SmoothTubes.ClosedTube
public import TopComb.TransformationGroups.SmoothKnots.FibrewiseLinear
public import TopComb.TransformationGroups.SmoothKnots.EquivariantFrame

/-!
# Trivializations of `O(n)`-vector bundles with fibre `ℂⁿ`

Let `ξ` be a smooth `O(n)`-vector bundle over a manifold `A` on which `O(n)`, `n ≥ 2`, acts
trivially, with an invariant inner product, such that every fibre is isometric to the representation
`ℂⁿ`. If there is an equivariant map `m : E(ξ) → ℂⁿ` that carries the images of the pair `(e₀, e₁)`
to linearly independent pairs, then `ξ` is equivalent to the product bundle `A × ℂⁿ`
(`TopComb.exists_equivariant_metric_equiv`). The map `m` is not assumed to be linear on the fibres.

The equivalence is found among the equivariant fibrewise linear maps `Λ : E(ξ) → ℂⁿ` for which
`Λ(v)` is close to `m(v)` for the images `v` of the orbit of `(e₀, e₁)`. This is a convex condition;
such maps exist near every point, and they are patched together with a partition of unity and
averaged over `O(n)`.
-/

@[expose] public section

noncomputable section

open Bundle Set Function Manifold Topology Module Filter MulAction Matrix MeasureTheory

open scoped ContDiff Manifold

namespace TopComb

universe u

/-! ### Degenerate pairs of vectors -/

section Degenerate

variable {n : ℕ}

/-- The pairs of linearly dependent vectors of `ℝⁿ`. -/
def dependentPairs (n : ℕ) : Set (FramePair n) := {z | (gramTheta z).1 = 0}

theorem isClosed_dependentPairs : IsClosed (dependentPairs n) :=
  isClosed_eq (continuous_fst.comp contDiff_gramTheta.continuous) continuous_const

theorem isometry_smul_framePair (g : orthogonalGroup (Fin n) ℝ) :
    Isometry fun z : FramePair n ↦ g • z := by
  refine Isometry.of_dist_eq fun z w ↦ ?_
  have h : ∀ x y : EuclideanSpace ℝ (Fin n), dist (g • x) (g • y) = dist x y := fun x y ↦ by
    rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_orthogonalGroup_smul]
  rw [Prod.dist_eq, Prod.dist_eq]
  exact congrArg₂ max (h _ _) (h _ _)

theorem norm_smul_framePair (g : orthogonalGroup (Fin n) ℝ) (z : FramePair n) :
    ‖g • z‖ = ‖z‖ := by
  rw [Prod.norm_def, Prod.norm_def]
  exact congrArg₂ max (norm_orthogonalGroup_smul _ _) (norm_orthogonalGroup_smul _ _)

/-- The distance of a pair to the pairs of linearly dependent vectors. -/
def dependentDist (z : FramePair n) : ℝ := Metric.infDist z (dependentPairs n)

theorem continuous_dependentDist : Continuous (dependentDist : FramePair n → ℝ) :=
  Metric.continuous_infDist_pt _

theorem dependentDist_smul (g : orthogonalGroup (Fin n) ℝ) (z : FramePair n) :
    dependentDist (g • z) = dependentDist z := by
  have h : (fun z : FramePair n ↦ g • z) '' dependentPairs n = dependentPairs n := by
    refine Subset.antisymm ?_ fun w hw ↦ ⟨g⁻¹ • w, ?_, smul_inv_smul g w⟩
    · rintro _ ⟨w, hw, rfl⟩
      change (gramTheta (g • w)).1 = 0
      rw [gramTheta_smul]
      exact hw
    · change (gramTheta (g⁻¹ • w)).1 = 0
      rw [gramTheta_smul]
      exact hw
  have h1 := Metric.infDist_image (isometry_smul_framePair g) (x := z) (t := dependentPairs n)
  rwa [h] at h1

theorem dependentPairs_nonempty : (dependentPairs n).Nonempty :=
  ⟨0, by simp [dependentPairs, gramTheta, pairGram]⟩

theorem dependentDist_pos {z : FramePair n} (hz : z ∉ dependentPairs n) : 0 < dependentDist z :=
  (isClosed_dependentPairs.notMem_iff_infDist_pos dependentPairs_nonempty).1 hz

/-- Pairs near an independent pair are independent. -/
theorem notMem_dependentPairs_of_norm_sub_le {z w : FramePair n} (hz : z ∉ dependentPairs n)
    (h : ‖w - z‖ ≤ dependentDist z / 2) : w ∉ dependentPairs n := fun hw ↦ by
  have h1 : dependentDist z ≤ dist z w := Metric.infDist_le_dist_of_mem hw
  rw [dist_comm, dist_eq_norm] at h1
  linarith [dependentDist_pos hz]

/-- An equivariant linear map of `ℂⁿ` that carries `(e₀, e₁)` to an independent pair is
injective. -/
theorem injective_of_basePair_notMem (hn : 2 ≤ n) {C : FramePair n →ₗ[ℝ] FramePair n}
    (hC : ∀ (g : orthogonalGroup (Fin n) ℝ) z, C (g • z) = g • C z)
    (h : C (basePair hn) ∉ dependentPairs n) : Injective C := by
  have hC' := eq_frameRight_of_equivariant hn hC
  have h1 : Complex.normSq (planeCoeff hn (C (basePair hn))).1 ≠
      Complex.normSq (planeCoeff hn (C (basePair hn))).2 := fun h1 ↦ h (by
    change (gramTheta (C (basePair hn))).1 = 0
    rw [hC', gramTheta_frameRight_basePair, h1]
    simp)
  intro z w hzw
  rw [hC' z, hC' w] at hzw
  rw [← frameRight_inverse h1 z, hzw, frameRight_inverse h1]

/-- Two pairs with the values of an equivariant map: there is an equivariant linear map of `ℂⁿ`
that carries `(e₀, e₁)` to a given pair whose isotropy group contains that of `(e₀, e₁)`. -/
theorem exists_equivariant_basePair (hn : 2 ≤ n) {M : FramePair n}
    (hM : ∀ g : orthogonalGroup (Fin n) ℝ, g • basePair hn = basePair hn → g • M = M) :
    ∃ C : FramePair n →ₗ[ℝ] FramePair n,
      (∀ (g : orthogonalGroup (Fin n) ℝ) z, C (g • z) = g • C z) ∧ C (basePair hn) = M :=
  ⟨frameRightLinear _ _, fun g z ↦ frameRight_smul _ _ g z, frameRight_planeCoeff hn fun g hg ↦
    hM g (by rwa [← stabilizer_basePair hn] at hg)⟩

end Degenerate

section Frame

variable {n : ℕ} {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {I : ModelWithCorners ℝ EG HG}
  [ChartedSpace HG (orthogonalGroup (Fin n) ℝ)] [LieGroup I ∞ (orthogonalGroup (Fin n) ℝ)]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} [IB.Boundaryless]
  {A : Type u} [TopologicalSpace A] [ChartedSpace HB A] [IsManifold IB ∞ A] [T2Space A]
  [SigmaCompactSpace A] [MulAction (orthogonalGroup (Fin n) ℝ) A]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {ξ : A → Type u} [TopologicalSpace (TotalSpace F ξ)]
  [∀ x, TopologicalSpace (ξ x)] [∀ x, AddCommGroup (ξ x)] [∀ x, Module ℝ (ξ x)]
  [FiberBundle F ξ] [VectorBundle ℝ F ξ] [ContMDiffVectorBundle ∞ F ξ IB]
  [MulAction (orthogonalGroup (Fin n) ℝ) (TotalSpace F ξ)]
  {h : IsSmoothGVectorBundle I IB (orthogonalGroup (Fin n) ℝ) F ξ}
  {hA : ∀ (g : orthogonalGroup (Fin n) ℝ) (x : A), g • x = x}
  {γ : ContMDiffRiemannianMetric IB ∞ F ξ}

/-- The linear maps `L : ξ_x → ℂⁿ` with `L(v)` close to `m(v)` for the images `v` of the points of
the orbit of `(e₀, e₁)`. -/
def closeMaps (h : IsSmoothGVectorBundle I IB (orthogonalGroup (Fin n) ℝ) F ξ)
    (hA : ∀ (g : orthogonalGroup (Fin n) ℝ) (x : A), g • x = x)
    (γ : ContMDiffRiemannianMetric IB ∞ F ξ) (hn : 2 ≤ n) (m : TotalSpace F ξ → FramePair n)
    (x : A) : Set (ξ x →ₗ[ℝ] FramePair n) :=
  {L | ∀ v, (⟨x, v⟩ : TotalSpace F ξ) ∈ basePairSet h hA γ hn →
    ‖L v - m ⟨x, v⟩‖ ≤ dependentDist (m ⟨x, v⟩) / 2}

omit [FiniteDimensional ℝ EG] [LieGroup I ∞ (orthogonalGroup (Fin n) ℝ)] [FiniteDimensional ℝ EB]
  [IB.Boundaryless] [IsManifold IB ∞ A] [T2Space A] [SigmaCompactSpace A]
  [FiniteDimensional ℝ F] [ContMDiffVectorBundle ∞ F ξ IB] in
theorem convex_closeMaps {hn : 2 ≤ n} {m : TotalSpace F ξ → FramePair n} (x : A) :
    Convex ℝ (closeMaps h hA γ hn m x) := by
  intro L hL L' hL' a b ha hb hab v hv
  have h1 := convex_closedBall (m ⟨x, v⟩) (dependentDist (m ⟨x, v⟩) / 2)
    (mem_closedBall_iff_norm.2 (hL v hv)) (mem_closedBall_iff_norm.2 (hL' v hv)) ha hb hab
  exact mem_closedBall_iff_norm.1 h1

omit [FiniteDimensional ℝ EG] [LieGroup I ∞ (orthogonalGroup (Fin n) ℝ)] [FiniteDimensional ℝ EB]
  [IB.Boundaryless] [IsManifold IB ∞ A] [SigmaCompactSpace A] in
/-- Smooth fibrewise linear maps close to `m` exist near every point. -/
theorem exists_local_closeMaps [LocallyCompactSpace A]
    (hγ : IsInvariantMetric (orthogonalGroup (Fin n) ℝ) γ) {hn : 2 ≤ n}
    {m : TotalSpace F ξ → FramePair n} (hm : Continuous m)
    (hmg : ∀ (g : orthogonalGroup (Fin n) ℝ) p, m (g • p) = g • m p) {x₀ : A}
    {P : FramePair n ≃ₗ[ℝ] ξ x₀} (hP : IsFibreFrame h hA γ x₀ P)
    (hmP : m ⟨x₀, P (basePair hn)⟩ ∉ dependentPairs n) :
    ∃ U ∈ 𝓝 x₀, ∃ Λ : TotalSpace F ξ → FramePair n,
      ContMDiffOn (IB.prod 𝓘(ℝ, F)) 𝓘(ℝ, FramePair n) ∞ Λ (TotalSpace.proj ⁻¹' U) ∧
        ∀ x ∈ U, ∃ L ∈ closeMaps h hA γ hn m x, ∀ v, Λ ⟨x, v⟩ = L v := by
  have hmP' : ∀ g : orthogonalGroup (Fin n) ℝ,
      m ⟨x₀, P (g • basePair hn)⟩ = g • m ⟨x₀, P (basePair hn)⟩ := fun g ↦ by
    rw [← hmg, h.smul_mk_fibreRep hA, hP.map_smul]
  obtain ⟨C, hC, hCb⟩ := exists_equivariant_basePair hn (M := m ⟨x₀, P (basePair hn)⟩)
    fun g hg ↦ by rw [← hmP', hg]
  let L₀ : ξ x₀ →ₗ[ℝ] FramePair n := C ∘ₗ P.symm.toLinearMap
  have hL₀ : ∀ v, (⟨x₀, v⟩ : TotalSpace F ξ) ∈ basePairSet h hA γ hn →
      L₀ v = m ⟨x₀, v⟩ ∧ m ⟨x₀, v⟩ ∉ dependentPairs n := fun v hv ↦ by
    obtain ⟨g, rfl⟩ := hP.exists_eq hv
    rw [hmP']
    refine ⟨?_, fun h1 ↦ hmP ?_⟩
    · change C (P.symm (P _)) = _
      rw [P.symm_apply_apply, hC, hCb]
    · have h2 : (gramTheta (g • m ⟨x₀, P (basePair hn)⟩)).1 = 0 := h1
      rwa [gramTheta_smul] at h2
  let e := trivializationAt F ξ x₀
  have hx₀ : x₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x₀
  let Λ : TotalSpace F ξ → FramePair n := fun p ↦ L₀ (e.symmₗ ℝ x₀ (e p).2)
  have hΛ₀ : ∀ v, Λ ⟨x₀, v⟩ = L₀ v := fun v ↦ by
    change L₀ (e.symmₗ ℝ x₀ (e ⟨x₀, v⟩).2) = _
    rw [e.symmₗ_apply hx₀, e.symm_apply_apply_mk hx₀]
  have hΛ : ContMDiffOn (IB.prod 𝓘(ℝ, F)) 𝓘(ℝ, FramePair n) ∞ Λ
      (TotalSpace.proj ⁻¹' e.baseSet) := by
    let K : F →L[ℝ] FramePair n := LinearMap.toContinuousLinearMap (L₀ ∘ₗ e.symmₗ ℝ x₀)
    have h1 := (e.contMDiffOn (IB := IB) (n := ∞)).mono (s := e.source) subset_rfl
    rw [e.source_eq] at h1
    exact K.contDiff.contMDiff.comp_contMDiffOn (contMDiff_snd.comp_contMDiffOn h1)
  obtain ⟨K, hK, hKc, hKe⟩ := exists_mem_nhds_isClosed_subset (e.open_baseSet.mem_nhds hx₀)
  have hproj : Continuous (TotalSpace.proj : TotalSpace F ξ → A) := FiberBundle.continuous_proj F ξ
  -- the vectors at which the condition is violated
  let S : Set (TotalSpace F ξ) := basePairSet h hA γ hn ∩
    {p ∈ TotalSpace.proj ⁻¹' K | dependentDist (m p) / 2 ≤ ‖Λ p - m p‖}
  have hS : IsClosed S := by
    refine isClosed_basePairSet.inter ((hKc.preimage hproj).isClosed_le ?_ ?_)
    · exact ((continuous_dependentDist.comp hm).div_const 2).continuousOn
    · exact ((hΛ.continuousOn.mono (preimage_mono hKe)).sub hm.continuousOn).norm
  have hSp : IsClosed (TotalSpace.proj '' S) := isClosed_image_proj_of_subset γ hS
    fun p hp ↦ (basePairSet_inner_self hγ hp.1).le
  have hxS : x₀ ∉ TotalSpace.proj '' S := by
    rintro ⟨⟨x, v⟩, ⟨hv, -, hv'⟩, hx⟩
    obtain rfl : x = x₀ := hx
    obtain ⟨h1, h2⟩ := hL₀ v hv
    rw [hΛ₀, h1, sub_self, norm_zero] at hv'
    linarith [dependentDist_pos h2]
  refine ⟨K ∩ (TotalSpace.proj '' S)ᶜ, inter_mem hK (hSp.isOpen_compl.mem_nhds hxS), Λ,
    hΛ.mono (preimage_mono (inter_subset_left.trans hKe)), fun x hx ↦ ?_⟩
  refine ⟨L₀ ∘ₗ e.symmₗ ℝ x₀ ∘ₗ (e.linearMapAt ℝ x), fun v hv ↦ ?_, fun v ↦ ?_⟩
  · by_contra h1
    refine hx.2 ⟨⟨x, v⟩, ⟨hv, hx.1, ?_⟩, rfl⟩
    refine (not_le.1 h1).le.trans (le_of_eq ?_)
    change ‖L₀ (e.symmₗ ℝ x₀ (e.linearMapAt ℝ x v)) - _‖ = _
    rw [e.linearMapAt_apply, ite_eq_left (hKe hx.1)]
  · change _ = L₀ (e.symmₗ ℝ x₀ (e.linearMapAt ℝ x v))
    rw [e.linearMapAt_apply, ite_eq_left (hKe hx.1)]

omit [FiniteDimensional ℝ F] [FiniteDimensional ℝ EB] [SigmaCompactSpace A] [T2Space A] in
/-- **Averages over `O(n)`** of fibrewise linear maps close to `m` are equivariant, fibrewise linear
and close to `m`. -/
theorem exists_equivariant_closeMaps {hn : 2 ≤ n}
    {m : TotalSpace F ξ → FramePair n}
    (hmg : ∀ (g : orthogonalGroup (Fin n) ℝ) p, m (g • p) = g • m p)
    {Λ : TotalSpace F ξ → FramePair n}
    (hΛ : ContMDiff (IB.prod 𝓘(ℝ, F)) 𝓘(ℝ, FramePair n) ∞ Λ)
    (hL : ∀ x, ∃ L ∈ closeMaps h hA γ hn m x, ∀ v, Λ ⟨x, v⟩ = L v) :
    ∃ Λ' : TotalSpace F ξ → FramePair n,
      ContMDiff (IB.prod 𝓘(ℝ, F)) 𝓘(ℝ, FramePair n) ∞ Λ' ∧
      (∀ (g : orthogonalGroup (Fin n) ℝ) p, Λ' (g • p) = g • Λ' p) ∧
      ∀ x, ∃ L ∈ closeMaps h hA γ hn m x, ∀ v, Λ' ⟨x, v⟩ = L v := by
  borelize ↥(orthogonalGroup (Fin n) ℝ)
  let μ : Measure ↥(orthogonalGroup (Fin n) ℝ) := TauCeti.haarProb ↥(orthogonalGroup (Fin n) ℝ)
  choose L hLm hLe using hL
  have hf : ContMDiff ((IB.prod 𝓘(ℝ, F)).prod I) 𝓘(ℝ, FramePair n) ∞
      (uncurry fun (p : TotalSpace F ξ) (g : ↥(orthogonalGroup (Fin n) ℝ)) ↦ g • Λ (g⁻¹ • p)) := by
    have hinv : ContMDiff ((IB.prod 𝓘(ℝ, F)).prod I) I ∞
        fun q : TotalSpace F ξ × ↥(orthogonalGroup (Fin n) ℝ) ↦ q.2⁻¹ :=
      (contMDiff_inv I ∞).comp contMDiff_snd
    exact (contMDiff_smul_framePair I).comp (contMDiff_snd.prodMk
      (hΛ.comp (h.contMDiff_smul.comp (hinv.prodMk contMDiff_fst))))
  have hcont : ∀ p, Continuous fun g : ↥(orthogonalGroup (Fin n) ℝ) ↦ g • Λ (g⁻¹ • p) := fun p ↦
    hf.continuous.comp (continuous_const.prodMk continuous_id)
  have hint : ∀ p, Integrable (fun g ↦ g • Λ (g⁻¹ • p)) μ := fun p ↦
    integrableOn_univ.1 ((hcont p).continuousOn.integrableOn_compact isCompact_univ)
  have hρ : ∀ (g : ↥(orthogonalGroup (Fin n) ℝ)) x v,
      Λ (g • (⟨x, v⟩ : TotalSpace F ξ)) = L x (h.fibreRep hA x g v) := fun g x v ↦ by
    rw [h.smul_mk_fibreRep hA, hLe]
  have : Nonempty (orthogonalGroup (Fin n) ℝ) := ⟨1⟩
  refine ⟨fun p ↦ ∫ g, g • Λ (g⁻¹ • p) ∂μ, contMDiff_integral_haar (n := ⊤) hf, fun g p ↦ ?_,
    fun x ↦ ⟨⟨⟨fun v ↦ ∫ g, g • Λ (g⁻¹ • ⟨x, v⟩) ∂μ, fun v w ↦ ?_⟩, fun r v ↦ ?_⟩,
      fun v hv ↦ ?_, fun v ↦ rfl⟩⟩
  · change (∫ a, a • Λ (a⁻¹ • g • p) ∂μ) = g • ∫ a, a • Λ (a⁻¹ • p) ∂μ
    rw [← integral_mul_left_eq_self (μ := μ) (fun a ↦ a • Λ (a⁻¹ • g • p)) g]
    let T : FramePair n →L[ℝ] FramePair n :=
      LinearMap.toContinuousLinearMap
        { toFun := fun z ↦ g • z, map_add' := smul_add g, map_smul' := fun r z ↦ smul_comm g r z }
    refine Eq.trans ?_ (T.integral_comp_comm (hint p))
    refine integral_congr_ae (.of_forall fun a ↦ ?_)
    change (g * a) • Λ ((g * a)⁻¹ • g • p) = g • a • Λ (a⁻¹ • p)
    rw [_root_.mul_inv_rev, mul_smul a⁻¹, inv_smul_smul, mul_smul]
  · rw [← integral_add (hint _) (hint _)]
    refine integral_congr_ae (.of_forall fun a ↦ ?_)
    change a • Λ (a⁻¹ • _) = a • Λ (a⁻¹ • _) + a • Λ (a⁻¹ • _)
    rw [hρ, hρ, hρ, map_add, map_add, smul_add]
  · change _ = r • ∫ g, _ ∂μ
    rw [← integral_smul]
    refine integral_congr_ae (.of_forall fun a ↦ ?_)
    change a • Λ (a⁻¹ • _) = r • a • Λ (a⁻¹ • _)
    rw [hρ, hρ, map_smul, map_smul, smul_comm]
  · change ‖(∫ g, _ ∂μ) - _‖ ≤ _
    have h1 : m ⟨x, v⟩ = ∫ _ : ↥(orthogonalGroup (Fin n) ℝ), m ⟨x, v⟩ ∂μ := by
      rw [integral_const, probReal_univ, one_smul]
    nth_rw 1 [h1]
    rw [← integral_sub (hint _) (integrable_const _)]
    refine (norm_integral_le_of_norm_le_const (μ := μ) (C := dependentDist (m ⟨x, v⟩) / 2)
      (.of_forall fun a ↦ ?_)).trans_eq (by rw [probReal_univ, mul_one])
    have h2 : m ⟨x, v⟩ = a • m (a⁻¹ • ⟨x, v⟩) := by rw [hmg, smul_inv_smul]
    rw [h2, ← smul_sub, norm_smul_framePair, dependentDist_smul, hρ, h.smul_mk_fibreRep hA]
    refine hLm x _ ?_
    obtain ⟨g', hg'⟩ := hv
    refine ⟨g' * a, fun g ↦ ?_⟩
    have h3 := hg' g
    change γ.inner x (h.fibreRep hA x (g' * a) (h.fibreRep hA x a⁻¹ v))
      (h.fibreRep hA x g (h.fibreRep hA x (g' * a) (h.fibreRep hA x a⁻¹ v))) = _
    have h4 : h.fibreRep hA x (g' * a) (h.fibreRep hA x a⁻¹ v) = h.fibreRep hA x g' v := by
      rw [← LinearMap.comp_apply]
      change (h.fibreRep hA x (g' * a) * h.fibreRep hA x a⁻¹) v = _
      rw [← map_mul, mul_assoc, mul_inv_cancel, mul_one]
    rw [h4]
    exact h3

/-- The pull-back of the inner product of `ℂⁿ` under a linear map of a fibre. -/
def fibrePullback (L : ∀ x, ξ x →ₗ[ℝ] FramePair n) (x : A) : ξ x →L[ℝ] ξ x →L[ℝ] ℝ :=
  have := isTopologicalAddGroup_fiber F ξ
  have := continuousSMul_fiber F ξ
  have : FiniteDimensional ℝ (ξ x) :=
    (VectorBundle.continuousLinearEquivAt ℝ F ξ x).symm.toLinearEquiv.finiteDimensional
  have : T2Space (ξ x) :=
    (VectorBundle.continuousLinearEquivAt ℝ F ξ x).toHomeomorph.symm.t2Space
  (LinearMap.mk₂ ℝ (fun u v ↦ pairInner (L x u) (L x v))
    (fun u u' v ↦ by simp only [pairInner, map_add, Prod.fst_add, Prod.snd_add,
      inner_add_left]; ring)
    (fun r u v ↦ by simp only [pairInner, map_smul, Prod.smul_fst, Prod.smul_snd,
      real_inner_smul_left, smul_eq_mul]; ring)
    (fun u v v' ↦ by simp only [pairInner, map_add, Prod.fst_add, Prod.snd_add,
      inner_add_right]; ring)
    (fun r u v ↦ by simp only [pairInner, map_smul, Prod.smul_fst, Prod.smul_snd,
      real_inner_smul_right, smul_eq_mul]; ring)).toContinuousBilinearMap

/-- **Trivialization of `O(n)`-vector bundles with fibre `ℂⁿ`.** Let `ξ` be a smooth `O(n)`-vector
bundle, `n ≥ 2`, over a manifold `A` with the trivial action, with an invariant inner product, and
let `m : E(ξ) → ℂⁿ` be an equivariant map. Suppose that for each `x ∈ A` there is an equivariant
linear isometry `P : ℂⁿ → ξ_x` for which `m(P(e₀, e₁))` is a pair of linearly independent vectors.
Then `ξ` is equivalent to the bundle `A × ℂⁿ`: there is a diffeomorphism `Θ : E(ξ) → A × ℂⁿ` over
`A` that is linear on the fibres, commutes with the action of `O(n)` and preserves the inner
products. -/
theorem exists_equivariant_metric_equiv [Nonempty A]
    (hγ : IsInvariantMetric (orthogonalGroup (Fin n) ℝ) γ) (hn : 2 ≤ n)
    {m : TotalSpace F ξ → FramePair n} (hm : Continuous m)
    (hmg : ∀ (g : orthogonalGroup (Fin n) ℝ) p, m (g • p) = g • m p)
    (hP : ∀ x, ∃ P, IsFibreFrame h hA γ x P ∧ m ⟨x, P (basePair hn)⟩ ∉ dependentPairs n) :
    ∃ Θ : TotalSpace F ξ ≃ₘ⟮IB.prod 𝓘(ℝ, F), IB.prod 𝓘(ℝ, FramePair n)⟯ (A × FramePair n),
      (∀ p, (Θ p).1 = p.proj) ∧ (∀ x, IsLinearMap ℝ fun v : ξ x ↦ (Θ ⟨x, v⟩).2) ∧
        (∀ (g : orthogonalGroup (Fin n) ℝ) p, (Θ (g • p)).2 = g • (Θ p).2) ∧
          ∀ x v w, pairInner (Θ ⟨x, v⟩).2 (Θ ⟨x, w⟩).2 = γ.inner x v w := by
  have : LocallyCompactSpace HB := IB.locallyCompactSpace
  have : LocallyCompactSpace A := ChartedSpace.locallyCompactSpace HB A
  choose P hPf hPm using hP
  obtain ⟨Λ₀, hΛ₀, hL₀⟩ := exists_contMDiff_linear_of_local (IB := IB)
    (t := closeMaps h hA γ hn m) (fun x ↦ convex_closeMaps x) fun x₀ ↦
      exists_local_closeMaps hγ hm hmg (hPf x₀) (hPm x₀)
  obtain ⟨Λ, hΛ, hΛg, hL⟩ := exists_equivariant_closeMaps hmg hΛ₀ hL₀
  choose L hLm hL using hL
  have hLg : ∀ g x v, L x (h.fibreRep hA x g v) = g • L x v := fun g x v ↦ by
    rw [← hL, ← hL, ← h.smul_mk_fibreRep hA, hΛg]
  have hLi : ∀ x, Injective (L x) := fun x ↦ by
    have h1 : Injective (L x ∘ₗ (P x).toLinearMap) := by
      refine injective_of_basePair_notMem hn (fun g z ↦ ?_) ?_
      · change L x (P x (g • z)) = g • L x (P x z)
        rw [(hPf x).map_smul, hLg]
      · refine notMem_dependentPairs_of_norm_sub_le (hPm x) (hLm x _ ?_)
        have h2 := (hPf x).mk_mem (hn := hn) 1
        rwa [one_smul] at h2
    intro v w hvw
    obtain ⟨v, rfl⟩ := (P x).surjective v
    obtain ⟨w, rfl⟩ := (P x).surjective w
    exact congrArg (P x) (h1 hvw)
  have hrank : ∀ x, finrank ℝ (ξ x) = finrank ℝ F := fun x ↦
    (VectorBundle.continuousLinearEquivAt ℝ F ξ x).toLinearEquiv.finrank_eq
  have hdim : finrank ℝ F = finrank ℝ (FramePair n) :=
    (hrank (Classical.arbitrary A)).symm.trans (P (Classical.arbitrary A)).finrank_eq.symm
  -- the correction that makes the equivalence isometric
  let k : ∀ x, ξ x →L[ℝ] ξ x →L[ℝ] ℝ := fibrePullback (F := F) L
  have hkL : ∀ x v w, k x v w = pairInner (L x v) (L x w) := fun _ _ _ ↦ rfl
  have hh := isSmoothFormFamily_inner (F := F) γ
  have hk : IsSmoothFormFamily IB F fun _ : ℝ ↦ k := fun u s t _ hs ht ↦ by
    have h1 : ∀ {s : ∀ x, ξ x},
        ContMDiffOn IB (IB.prod 𝓘(ℝ, F)) ∞ (fun x ↦ (⟨x, s x⟩ : TotalSpace F ξ)) u →
        ContMDiffOn (𝓘(ℝ, ℝ).prod IB) 𝓘(ℝ, FramePair n) ∞ (fun z : ℝ × A ↦ L z.2 (s z.2))
          (univ ×ˢ u) := fun {s} hs ↦ by
      have h2 := (hΛ.comp_contMDiffOn hs).comp
        (contMDiffOn_snd (I := 𝓘(ℝ, ℝ)) (J := IB) (s := (univ : Set ℝ) ×ˢ u)) fun z hz ↦ hz.2
      exact h2.congr fun z _ ↦ (hL z.2 _).symm
    have h3 : ContDiff ℝ ∞ fun q : FramePair n × FramePair n ↦ pairInner q.1 q.2 := by
      exact ((contDiff_fst.fst').inner ℝ (contDiff_fst.snd')).add
        ((contDiff_snd.fst').inner ℝ (contDiff_snd.snd'))
    exact h3.contMDiff.comp_contMDiffOn ((h1 hs).prodMk_space (h1 ht))
  have hpos : ∀ (_ : ℝ) (x : A), IsInnerForm (γ.inner x) := fun _ ↦ isInnerForm_inner γ
  have kpos : ∀ (_ : ℝ) (x : A), IsInnerForm (k x) := fun _ x ↦ by
    refine ⟨fun u v ↦ ?_, fun v hv ↦ ?_⟩
    · simp only [hkL, pairInner, real_inner_comm]
    · rw [hkL]
      refine lt_of_le_of_ne ?_ fun h0 ↦ hv ?_
      · rw [pairInner, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
        positivity
      · exact hLi x ((eq_zero_of_pairInner_self h0.symm).trans (map_zero (L x)).symm)
  let T : SmoothBundleEquiv IB F ξ F ξ := metricBundleEquiv hh hk hpos kpos 0
  have hT : ∀ x v, T.toEquiv x v = metricTransport (γ.inner x) (k x) v := fun _ _ ↦ rfl
  have hTi : ∀ x v w, pairInner (L x (T.toEquiv x v)) (L x (T.toEquiv x w)) = γ.inner x v w :=
    fun x v w ↦ by
      rw [← hkL]
      exact (isMetricTransport_metricTransport (hpos 0 x) (kpos 0 x)
        (fiberCoordinates F ξ x)).isometry v w
  have hLT : ∀ x v, Λ (T.total ⟨x, v⟩) = L x (T.toEquiv x v) := fun x v ↦ hL x _
  obtain ⟨Θ, hΘ⟩ := exists_diffeomorph_prod (IB := IB) hdim (hΛ.comp T.total.contMDiff)
    fun x ↦ ⟨L x ∘ₗ (T.toEquiv x).toLinearMap, (hLi x).comp (T.toEquiv x).injective, hLT x⟩
  have hΘ2 : ∀ x v, (Θ ⟨x, v⟩).2 = L x (T.toEquiv x v) := fun x v ↦ by
    rw [hΘ]
    exact hLT x v
  refine ⟨Θ, fun p ↦ by rw [hΘ], fun x ↦ ⟨fun v w ↦ ?_, fun r v ↦ ?_⟩, fun g p ↦ ?_,
    fun x v w ↦ by rw [hΘ2, hΘ2, hTi]⟩
  · rw [hΘ2, hΘ2, hΘ2, map_add, map_add]
  · rw [hΘ2, hΘ2, map_smul, map_smul]
  · obtain ⟨x, v⟩ := p
    rw [h.smul_mk_fibreRep hA, hΘ2, hΘ2, hT, hT, ← hLg]
    refine congrArg (L x) ?_
    have hinv : ∀ (g : orthogonalGroup (Fin n) ℝ) v,
        h.fibreRep hA x g (h.fibreRep hA x g⁻¹ v) = v := fun g v ↦ by
      change (h.fibreRep hA x g * h.fibreRep hA x g⁻¹) v = v
      rw [← map_mul, mul_inv_cancel, map_one]
      rfl
    let R : ξ x ≃ₗ[ℝ] ξ x := LinearEquiv.ofLinearMap (h.fibreRep hA x g) (h.fibreRep hA x g⁻¹)
      (LinearMap.ext (hinv g)) (LinearMap.ext fun v ↦ by simp)
    exact metricTransport_naturality (hpos 0 x) (kpos 0 x) (fiberCoordinates F ξ x) (hpos 0 x)
      (kpos 0 x) (fiberCoordinates F ξ x) R (inner_fibreRep hγ g x)
      (fun u w ↦ by
        change k x (h.fibreRep hA x g u) (h.fibreRep hA x g w) = k x u w
        rw [hkL, hkL, hLg, hLg, pairInner_smul_smul]) v

end Frame

end TopComb

module

public import TopComb.TransformationGroups.SmoothTubes.MetricTransport

/-!
# Closed invariant tubes and their isotopies

Let `ξ` be a smooth euclidean `G`-vector bundle, that is, a smooth `G`-vector bundle with a smooth
invariant inner product `γ`, and let `D(ξ)` be its unit disc bundle. A closed invariant tube of an
equivariant map `f : A → M` is the restriction to `D(ξ)` of an open invariant tube `E(ξ) → M`, and
an isotopy of closed tubes is the restriction of an isotopy of open tubes whose equivalence
`θ : ξ → η` preserves the inner products (G. E. Bredon, *Introduction to Compact Transformation
Groups*, Academic Press, 1972, pp. 306, 309).

* `TopComb.unitDisc γ`: the unit disc bundle;
* `TopComb.IsClosedInvariantTube`, `TopComb.ClosedTubeIsotopic`: closed tubes and their isotopies;
* `TopComb.TubeIsotopic.exists_isMetricEquiv`: for two open tubes of euclidean `G`-vector bundles
  the equivalence `θ` of an isotopy can be chosen to preserve the inner products.
-/

@[expose] public section

noncomputable section

open Bundle Set Filter Function Manifold Module

open scoped Topology ContDiff Manifold

namespace TopComb

variable {G : Type*} [Group G]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {I : ModelWithCorners ℝ EG HG}
  [TopologicalSpace G] [ChartedSpace HG G]
  {EA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA]
  {HA : Type*} [TopologicalSpace HA] {IA : ModelWithCorners ℝ EA HA}
  {A : Type*} [TopologicalSpace A] [ChartedSpace HA A] [MulAction G A]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [MulAction G M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {ξ : A → Type*} [TopologicalSpace (TotalSpace F ξ)]
  [∀ x, TopologicalSpace (ξ x)] [∀ x, AddCommGroup (ξ x)] [∀ x, Module ℝ (ξ x)]
  [FiberBundle F ξ] [VectorBundle ℝ F ξ] [MulAction G (TotalSpace F ξ)]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
  {η : A → Type*} [TopologicalSpace (TotalSpace F' η)]
  [∀ x, TopologicalSpace (η x)] [∀ x, AddCommGroup (η x)] [∀ x, Module ℝ (η x)]
  [FiberBundle F' η] [VectorBundle ℝ F' η] [MulAction G (TotalSpace F' η)]

section Defs

/-- **Unit disc bundle.** The vectors of length at most `1` in the euclidean vector bundle `ξ`. -/
def unitDisc (γ : ContMDiffRiemannianMetric IA ∞ F ξ) : Set (TotalSpace F ξ) :=
  {p | γ.inner p.proj p.2 p.2 ≤ 1}

/-- The equivalence `θ` of euclidean vector bundles preserves the inner products. -/
def SmoothBundleEquiv.IsMetricEquiv (θ : SmoothBundleEquiv IA F ξ F' η)
    (γ : ContMDiffRiemannianMetric IA ∞ F ξ) (γ' : ContMDiffRiemannianMetric IA ∞ F' η) : Prop :=
  ∀ (x : A) (v w : ξ x), γ'.inner x (θ.toEquiv x v) (θ.toEquiv x w) = γ.inner x v w

/-- An equivalence of euclidean vector bundles maps the unit disc bundle to the unit disc
bundle. -/
theorem SmoothBundleEquiv.IsMetricEquiv.total_mem_unitDisc {θ : SmoothBundleEquiv IA F ξ F' η}
    {γ : ContMDiffRiemannianMetric IA ∞ F ξ} {γ' : ContMDiffRiemannianMetric IA ∞ F' η}
    (h : θ.IsMetricEquiv γ γ') (p : unitDisc γ) : θ.total p ∈ unitDisc γ' :=
  (h p.1.proj p.1.2 p.1.2).trans_le p.2

variable (G IA IM)

/-- **Closed invariant tube.** The inner product `γ` is invariant, and the map `φ : D(ξ) → M` on
the unit disc bundle is the restriction of an open invariant tube of `f`. -/
def IsClosedInvariantTube (f : A → M) (γ : ContMDiffRiemannianMetric IA ∞ F ξ)
    (φ : unitDisc γ → M) : Prop :=
  IsInvariantMetric G γ ∧ ∃ φ' : TotalSpace F ξ → M, IsInvariantTube G IA IM f φ' ∧
    ∀ p : unitDisc γ, φ' p = φ p

/-- **Isotopy of closed tubes.** The equivalence `θ` preserves the inner products, and there is an
isotopy `Φ_t : E(ξ) → M` of open tubes such that `Φ_t = φ` on `D(ξ)` for `t ≥ 2/3` and
`Φ_t = ψ ∘ θ` on `D(ξ)` for `t ≤ 1/3`. -/
def ClosedTubeIsotopic (f : A → M) {γ : ContMDiffRiemannianMetric IA ∞ F ξ}
    {γ' : ContMDiffRiemannianMetric IA ∞ F' η} (φ : unitDisc γ → M) (ψ : unitDisc γ' → M)
    (θ : SmoothBundleEquiv IA F ξ F' η) : Prop :=
  ∃ hθ : θ.IsMetricEquiv γ γ', ∃ Φ : ℝ × TotalSpace F ξ → M,
    ContMDiff (𝓘(ℝ, ℝ).prod (IA.prod 𝓘(ℝ, F))) IM ∞ Φ ∧
    (∀ t, IsInvariantTube G IA IM f fun p ↦ Φ (t, p)) ∧
    (∀ t (p : unitDisc γ), t ≤ 1 / 3 → Φ (t, p) = ψ ⟨θ.total p, hθ.total_mem_unitDisc p⟩) ∧
    ∀ t (p : unitDisc γ), 2 / 3 ≤ t → Φ (t, p) = φ p

end Defs

section Metric

variable [FiniteDimensional ℝ F] [ContMDiffVectorBundle ∞ F ξ IA]

/-- The coordinates of a fibre of a vector bundle in a euclidean space. -/
def fiberCoordinates (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (ξ : A → Type*) [TopologicalSpace (TotalSpace F ξ)] [∀ x, TopologicalSpace (ξ x)]
    [∀ x, AddCommGroup (ξ x)] [∀ x, Module ℝ (ξ x)] [FiberBundle F ξ] [VectorBundle ℝ F ξ]
    (x : A) : EuclideanSpace ℝ (Fin (finrank ℝ F)) ≃L[ℝ] ξ x :=
  (ContinuousLinearEquiv.ofFinrankEq (𝕜 := ℝ) finrank_euclideanSpace_fin).trans
    (VectorBundle.continuousLinearEquivAt ℝ F ξ x).symm

omit [VectorBundle ℝ F ξ] [FiniteDimensional ℝ F] [ContMDiffVectorBundle ∞ F ξ IA] in
theorem isInnerForm_inner [VectorBundle ℝ F ξ] (γ : ContMDiffRiemannianMetric IA ∞ F ξ) (x : A) :
    IsInnerForm (γ.inner x) :=
  ⟨γ.symm x, γ.pos x⟩

/-- The canonical isometry from the inner product `k` to the inner product `h` is the inverse of the
canonical isometry from `h` to `k`. -/
theorem metricTransport_metricTransport {V : Type*} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] {E₀ : Type*} [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀]
    [FiniteDimensional ℝ E₀] {h k : V →L[ℝ] V →L[ℝ] ℝ} (hh : IsInnerForm h) (hk : IsInnerForm k)
    (L : E₀ ≃L[ℝ] V) (v : V) : metricTransport k h (metricTransport h k v) = v := by
  have hfin : FiniteDimensional ℝ V := L.toLinearEquiv.finiteDimensional
  have H := isMetricTransport_metricTransport hh hk L
  let S : V ≃ₗ[ℝ] V :=
    LinearEquiv.ofInjectiveEndo (metricTransport h k) (metricTransport_injective hh hk L)
  have hS : ∀ v, S v = metricTransport h k v := fun v ↦ rfl
  have h1 : IsMetricTransport k h S.symm.toLinearMap := by
    refine ⟨fun u v ↦ ?_, fun u ↦ ?_, fun u v ↦ ?_⟩
    · obtain ⟨a, rfl⟩ := S.surjective u
      obtain ⟨b, rfl⟩ := S.surjective v
      obtain ⟨a, rfl⟩ := S.surjective a
      obtain ⟨b, rfl⟩ := S.surjective b
      simp only [LinearEquiv.coe_coe, S.symm_apply_apply]
      rw [hS (S b), hS (S a), hS a, hS b, H.isometry, H.isometry, H.symm]
    · obtain ⟨a, rfl⟩ := S.surjective u
      obtain ⟨a, rfl⟩ := S.surjective a
      simp only [LinearEquiv.coe_coe, S.symm_apply_apply]
      rw [hS (S a), hS a, H.isometry, hh.1]
      exact H.nonneg a
    · obtain ⟨a, rfl⟩ := S.surjective u
      obtain ⟨b, rfl⟩ := S.surjective v
      simp only [LinearEquiv.coe_coe, S.symm_apply_apply]
      rw [hS, hS, H.isometry]
  rw [h1.eq hk hh L]
  exact S.symm_apply_apply v

/-- The canonical isometry between two members of smooth families of inner products is a smooth
vector bundle equivalence. -/
def metricBundleEquiv {h k : ℝ → ∀ x : A, ξ x →L[ℝ] ξ x →L[ℝ] ℝ}
    (hh : IsSmoothFormFamily IA F h) (hk : IsSmoothFormFamily IA F k)
    (hpos : ∀ t x, IsInnerForm (h t x)) (kpos : ∀ t x, IsInnerForm (k t x)) (t : ℝ) :
    SmoothBundleEquiv IA F ξ F ξ where
  toEquiv x := LinearEquiv.ofLinearMap (metricTransport (h t x) (k t x))
    (metricTransport (k t x) (h t x))
    (LinearMap.ext fun v ↦
      metricTransport_metricTransport (kpos t x) (hpos t x) (fiberCoordinates F ξ x) v)
    (LinearMap.ext fun v ↦
      metricTransport_metricTransport (hpos t x) (kpos t x) (fiberCoordinates F ξ x) v)
  contMDiff_toFun := (contMDiff_metricTransport hh hk hpos kpos).comp
    (contMDiff_const.prodMk contMDiff_id)
  contMDiff_invFun := (contMDiff_metricTransport hk hh kpos hpos).comp
    (contMDiff_const.prodMk contMDiff_id)

omit [FiniteDimensional ℝ F] [ContMDiffVectorBundle ∞ F ξ IA] in
/-- The inner product, as a family that does not depend on the parameter, is smooth. -/
theorem isSmoothFormFamily_inner (γ : ContMDiffRiemannianMetric IA ∞ F ξ) :
    IsSmoothFormFamily IA F fun _ ↦ γ.inner := by
  intro u s t _ hs ht z hz
  exact contMDiffWithinAt_metric_inner γ
    ((hs z.2 hz.2).comp z contMDiffWithinAt_snd fun _ h ↦ h.2)
    ((ht z.2 hz.2).comp z contMDiffWithinAt_snd fun _ h ↦ h.2)

/-- **Deformation of the inner product.** The family `(1 - s) γ + s θ^*γ'` of inner products on
`ξ`, with `s = tubeStep t`. -/
def metricPath (θ : SmoothBundleEquiv IA F ξ F' η) (γ : ContMDiffRiemannianMetric IA ∞ F ξ)
    (γ' : ContMDiffRiemannianMetric IA ∞ F' η) (t : ℝ) (x : A) : ξ x →L[ℝ] ξ x →L[ℝ] ℝ :=
  haveI := isTopologicalAddGroup_fiber F ξ
  haveI := continuousSMul_fiber F ξ
  haveI : T2Space (ξ x) := (fiberCoordinates F ξ x).symm.toHomeomorph.symm.t2Space
  haveI : FiniteDimensional ℝ (ξ x) := (fiberCoordinates F ξ x).toLinearEquiv.finiteDimensional
  (LinearMap.mk₂ ℝ (fun v w ↦ (1 - tubeStep t) * γ.inner x v w +
      tubeStep t * γ'.inner x (θ.toEquiv x v) (θ.toEquiv x w))
    (by intros; simp; ring) (by intros; simp; ring) (by intros; simp; ring)
    (by intros; simp; ring)).toContinuousBilinearMap

omit [ContMDiffVectorBundle ∞ F ξ IA] in
theorem metricPath_apply (θ : SmoothBundleEquiv IA F ξ F' η)
    (γ : ContMDiffRiemannianMetric IA ∞ F ξ) (γ' : ContMDiffRiemannianMetric IA ∞ F' η) (t : ℝ)
    (x : A) (v w : ξ x) :
    metricPath θ γ γ' t x v w = (1 - tubeStep t) * γ.inner x v w +
      tubeStep t * γ'.inner x (θ.toEquiv x v) (θ.toEquiv x w) :=
  rfl

omit [ContMDiffVectorBundle ∞ F ξ IA] in
theorem isInnerForm_metricPath (θ : SmoothBundleEquiv IA F ξ F' η)
    (γ : ContMDiffRiemannianMetric IA ∞ F ξ) (γ' : ContMDiffRiemannianMetric IA ∞ F' η) (t : ℝ)
    (x : A) : IsInnerForm (metricPath θ γ γ' t x) := by
  refine ⟨fun u v ↦ ?_, fun v hv ↦ ?_⟩
  · rw [metricPath_apply, metricPath_apply, γ.symm, γ'.symm]
  · rw [metricPath_apply]
    have h1 := γ.pos x v hv
    have h2 := γ'.pos x (θ.toEquiv x v) (by simpa using hv)
    have h3 := tubeStep_nonneg t
    have h4 := tubeStep_le_one t
    rcases h3.eq_or_lt with h5 | h5
    · rw [← h5]; simpa using h1
    · have h6 := mul_nonneg (sub_nonneg.2 h4) h1.le
      have h7 := mul_pos h5 h2
      linarith

omit [ContMDiffVectorBundle ∞ F ξ IA] in
theorem isSmoothFormFamily_metricPath (θ : SmoothBundleEquiv IA F ξ F' η)
    (γ : ContMDiffRiemannianMetric IA ∞ F ξ) (γ' : ContMDiffRiemannianMetric IA ∞ F' η) :
    IsSmoothFormFamily IA F (metricPath θ γ γ') := by
  intro u s t hu hs ht
  have h1 := isSmoothFormFamily_inner γ u s t hu hs ht
  have h2 := isSmoothFormFamily_inner γ' u (fun x ↦ θ.toEquiv x (s x))
    (fun x ↦ θ.toEquiv x (t x)) hu
    (θ.contMDiff_toFun.comp_contMDiffOn hs) (θ.contMDiff_toFun.comp_contMDiffOn ht)
  have h3 : ContMDiffOn (𝓘(ℝ, ℝ).prod IA) 𝓘(ℝ, ℝ) ∞ (fun z : ℝ × A ↦ tubeStep z.1)
      (univ ×ˢ u) :=
    (contDiff_tubeStep.contMDiff.comp contMDiff_fst).contMDiffOn
  exact (((contMDiffOn_const.sub h3).mul h1).add (h3.mul h2)).congr fun z _ ↦
    metricPath_apply θ γ γ' z.1 z.2 _ _

end Metric

section Isometric

variable {f : A → M} {φ : TotalSpace F ξ → M} {ψ : TotalSpace F' η → M}
  {θ : SmoothBundleEquiv IA F ξ F' η}

omit [TopologicalSpace G] [MulAction G A] [MulAction G (TotalSpace F' η)] in
omit [VectorBundle ℝ F ξ] [VectorBundle ℝ F' η] in
/-- An isotopy to `ψ` with the equivalence `θ` is an isotopy to `ψ ∘ θ` with the identity. -/
theorem TubeIsotopic.to_comp (H : TubeIsotopic G IA IM f φ ψ θ) :
    TubeIsotopic G IA IM f φ (fun p ↦ ψ (θ.total p))
      (⟨fun x ↦ LinearEquiv.refl ℝ (ξ x), contMDiff_id, contMDiff_id⟩ :
        SmoothBundleEquiv IA F ξ F ξ) := H

/-- **Isotopies with an equivalence that preserves the inner products.** Let `ξ` and `η` be smooth
euclidean `G`-vector bundles, with invariant inner products, and let an isotopy from the open tube
`ψ : E(η) → M` to the open tube `φ : E(ξ) → M` be given. Then there is an isotopy from `ψ` to `φ`
whose equivalence `ξ → η` preserves the inner products. -/
theorem TubeIsotopic.exists_isMetricEquiv [FiniteDimensional ℝ F]
    [ContMDiffVectorBundle ∞ F ξ IA] (H : TubeIsotopic G IA IM f φ ψ θ)
    (hξ : IsSmoothGVectorBundle I IA G F ξ) (hψ : IsInvariantTube G IA IM f ψ)
    {γ : ContMDiffRiemannianMetric IA ∞ F ξ} (hγ : IsInvariantMetric G γ)
    {γ' : ContMDiffRiemannianMetric IA ∞ F' η} (hγ' : IsInvariantMetric G γ') :
    ∃ θ' : SmoothBundleEquiv IA F ξ F' η, θ'.IsMetricEquiv γ γ' ∧
      TubeIsotopic G IA IM f φ ψ θ' := by
  have hθ := H.equivariant hψ
  have hψθ := H.isInvariantTube_comp
  have hh := isSmoothFormFamily_inner γ
  have hk := isSmoothFormFamily_metricPath θ γ γ'
  have hpos : ∀ (_ : ℝ) (x : A), IsInnerForm (γ.inner x) := fun _ ↦ isInnerForm_inner γ
  have kpos := isInnerForm_metricPath θ γ γ'
  let T : ℝ → SmoothBundleEquiv IA F ξ F ξ := metricBundleEquiv hh hk hpos kpos
  have hT : ∀ t (p : TotalSpace F ξ), (T t).total p =
      ⟨p.proj, metricTransport (γ.inner p.proj) (metricPath θ γ γ' t p.proj) p.2⟩ :=
    fun _ _ ↦ rfl
  -- The canonical isometries are equivariant.
  have hTg : ∀ t (g : G) p, (T t).total (g • p) = g • (T t).total p := by
    rintro t g ⟨x, v⟩
    have hrank : ∀ x, finrank ℝ (ξ x) = finrank ℝ F := fun x ↦
      (VectorBundle.continuousLinearEquivAt ℝ F ξ x).toLinearEquiv.finrank_eq
    have hfin : ∀ x, FiniteDimensional ℝ (ξ x) := fun x ↦
      (VectorBundle.continuousLinearEquivAt ℝ F ξ x).symm.toLinearEquiv.finiteDimensional
    let R : ξ x ≃ₗ[ℝ] ξ (g • x) := LinearEquiv.ofInjectiveOfFinrankEq (hξ.fiberMap g x)
      (hξ.fiberMap_injective g x) ((hrank x).trans (hrank (g • x)).symm)
    have hR : ∀ v, g • (⟨x, v⟩ : TotalSpace F ξ) = ⟨g • x, R v⟩ := fun v ↦ hξ.smul_mk g x v
    have hγR : ∀ u v, γ.inner (g • x) (R u) (R v) = γ.inner x u v := fun u v ↦
      hγ g x _ u v _ _ (hR u) (hR v)
    have hθR : ∀ v, g • (⟨x, θ.toEquiv x v⟩ : TotalSpace F' η) =
        ⟨g • x, θ.toEquiv (g • x) (R v)⟩ := fun v ↦ by
      rw [← θ.total_mk, ← hθ, hR, θ.total_mk]
    have hkR : ∀ u v, metricPath θ γ γ' t (g • x) (R u) (R v) = metricPath θ γ γ' t x u v :=
      fun u v ↦ by
        rw [metricPath_apply, metricPath_apply, hγR, hγ' g x _ _ _ _ _ (hθR u) (hθR v)]
    rw [hR, hT, hT, hR]
    exact congrArg (TotalSpace.mk (g • x)) (metricTransport_naturality (hpos t x) (kpos t x)
      (fiberCoordinates F ξ x) (hpos t _) (kpos t _) (fiberCoordinates F ξ (g • x)) R hγR hkR v)
  have hT0 : ∀ p, (T 0).total p = p := fun p ↦ by
    rw [hT, show metricPath θ γ γ' 0 p.proj = γ.inner p.proj from
      ContinuousLinearMap.ext fun u ↦ ContinuousLinearMap.ext fun v ↦ by
        rw [metricPath_apply, tubeStep_of_le (by norm_num)]; simp,
      metricTransport_self (hpos 0 _) (fiberCoordinates F ξ _)]
    rfl
  have hiso : ((T 1).trans θ).IsMetricEquiv γ γ' := fun x v w ↦ by
    have h1 := (isMetricTransport_metricTransport (hpos 1 x) (kpos 1 x)
      (fiberCoordinates F ξ x)).isometry v w
    rw [metricPath_apply, tubeStep_of_ge (by norm_num), sub_self, zero_mul, one_mul,
      zero_add] at h1
    exact h1
  have hTs : ContMDiff (𝓘(ℝ, ℝ).prod (IA.prod 𝓘(ℝ, F))) (IA.prod 𝓘(ℝ, F)) ∞
      (fun z : ℝ × TotalSpace F ξ ↦ (T z.1).total z.2) :=
    contMDiff_metricTransport hh hk hpos kpos
  have h2 : TubeIsotopic G IA IM f (fun p ↦ ψ (θ.total p)) ψ ((T 1).trans θ) := by
    refine tubeIsotopic_of_family
      (Φ := fun z ↦ ψ (θ.total ((T (1 - z.1)).total z.2))) (fun t p _ _ ↦ ?_)
      (fun t _ _ ↦ hψθ.comp_total (T (1 - t)) (hTg _)) (fun p ↦ ?_) fun p ↦ ?_
    · have h3 : ContMDiff (𝓘(ℝ, ℝ).prod (IA.prod 𝓘(ℝ, F)))
          (𝓘(ℝ, ℝ).prod (IA.prod 𝓘(ℝ, F))) ∞
          (fun z : ℝ × TotalSpace F ξ ↦ (1 - z.1, z.2)) :=
        (ContMDiff.comp (g := fun t : ℝ ↦ 1 - t)
          (contDiff_const.sub contDiff_id).contMDiff contMDiff_fst).prodMk contMDiff_snd
      exact (hψθ.contMDiff.comp (hTs.comp h3)) (t, p)
    · simp only [sub_zero]; rfl
    · simp only [sub_self, hT0]
  exact ⟨_, fun x v w ↦ hiso x v w, H.to_comp.trans h2 hψθ⟩

omit [TopologicalSpace G] [MulAction G A] [MulAction G (TotalSpace F' η)] in
/-- An isotopy of open tubes whose equivalence preserves the inner products restricts to an isotopy
of closed tubes. -/
theorem TubeIsotopic.closedTubeIsotopic (H : TubeIsotopic G IA IM f φ ψ θ)
    {γ : ContMDiffRiemannianMetric IA ∞ F ξ} {γ' : ContMDiffRiemannianMetric IA ∞ F' η}
    (hθ : θ.IsMetricEquiv γ γ') {φ' : unitDisc γ → M} {ψ' : unitDisc γ' → M}
    (hφ : ∀ p : unitDisc γ, φ p = φ' p) (hψ : ∀ p : unitDisc γ', ψ p = ψ' p) :
    ClosedTubeIsotopic G IA IM f φ' ψ' θ := by
  obtain ⟨Φ, h1, h2, h3, h4⟩ := H
  exact ⟨hθ, Φ, h1, h2, fun t p ht ↦ (h3 t p ht).trans (hψ ⟨_, hθ.total_mem_unitDisc p⟩),
    fun t p ht ↦ (h4 t p ht).trans (hφ p)⟩

end Isometric

end TopComb

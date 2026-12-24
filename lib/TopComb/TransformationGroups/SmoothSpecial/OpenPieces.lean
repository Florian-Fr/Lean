module

public import TopComb.TransformationGroups.SmoothSpecial.Rigidity

/-!
# Open pieces of special `G`-manifolds

An equivariant injective local diffeomorphism `κ : C → M` identifies the `G`-manifold `C` with an
open invariant part of `M`. This file compares the slices, the regular points and the rigid special
points of `C` and of `M` (`TopComb.IsOpenPiece.isRegularOrbitPoint_iff`,
`TopComb.IsOpenPiece.isRigidSpecialOrbitPoint_iff`). It is used for Theorem VI.6.3 of G. E. Bredon,
*Introduction to Compact Transformation Groups*, Academic Press, 1972.
-/

@[expose] public section

noncomputable section

open Set Function MulAction Manifold Topology Filter TauCeti

open scoped ContDiff Manifold

namespace TopComb

open TwistedProduct

/-! ### Local diffeomorphisms -/

section LocalDiffeo

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

/-- An injective smooth map with a smooth section near `f(x)` is a local diffeomorphism at `x`. -/
theorem isLocalDiffeomorphAt_of_section {f : M → N} (hf : ContMDiff I I' ∞ f) (hinj : Injective f)
    {U : Set N} (hU : IsOpen U) {x : M} (hx : f x ∈ U) {s : N → M} (hs : ContMDiffOn I' I ∞ s U)
    (hfs : ∀ u ∈ U, f (s u) = u) : IsLocalDiffeomorphAt I I' ∞ f x := by
  have hsf : ∀ z ∈ f ⁻¹' U, s (f z) = z := fun z hz ↦ hinj (hfs _ hz)
  let Φ : PartialDiffeomorph I I' M N ∞ :=
    { toFun := f
      invFun := s
      source := f ⁻¹' U
      target := U
      map_source' := fun z hz ↦ hz
      map_target' := fun u hu ↦ by rwa [mem_preimage, hfs u hu]
      left_inv' := hsf
      right_inv' := hfs
      open_source := hU.preimage hf.continuous
      open_target := hU
      contMDiffOn_toFun := hf.contMDiffOn
      contMDiffOn_invFun := hs }
  exact PartialDiffeomorph.isLocalDiffeomorphAt I I' ∞ Φ hx

/-- A continuous map into a manifold is smooth if its composite with an injective local
diffeomorphism is smooth. -/
theorem contMDiffAt_of_comp_isLocalDiffeomorph {κ : M → N} (hκ : IsLocalDiffeomorph I I' ∞ κ)
    (hinj : Injective κ) {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] {H₁ : Type*}
    [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁} {Z : Type*} [TopologicalSpace Z]
    [ChartedSpace H₁ Z] {F : Z → M} {z : Z} (hF : ContMDiffAt I₁ I' ∞ (κ ∘ F) z) :
    ContMDiffAt I₁ I ∞ F z := by
  have h := hκ (F z)
  have h1 : ContMDiffAt I₁ I ∞ (h.localInverse ∘ (κ ∘ F)) z :=
    ContMDiffAt.comp (g := h.localInverse) z h.contMDiffAt_localInverse hF
  refine h1.congr_of_eventuallyEq ?_
  have h2 := hF.continuousAt.preimage_mem_nhds
    (h.localInverse_open_source.mem_nhds h.localInverse_mem_source)
  filter_upwards [h2] with w hw
  exact (hinj (h.localInverse_right_inv hw)).symm

end LocalDiffeo

variable {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {I : ModelWithCorners ℝ EG HG}
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup I ∞ G]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [MulAction G M] [ContMDiffSMul I IM ∞ G M]
  {C : Type*} [TopologicalSpace C] [ChartedSpace HM C] [MulAction G C] [ContMDiffSMul I IM ∞ G C]
  {m : ℕ}

/-! ### Special points from product slices -/

section Slices

variable [FiniteDimensional ℝ EG] [T2Space G] [I.Boundaryless] [CompactSpace G] [T2Space M]

omit [T2Space M] in
/-- **Product slices give smooth tubes.** -/
theorem IsProductSlice.isSmoothTube {K : Subgroup G} (hK : IsClosed (K : Set G)) {n : ℕ}
    (ρ : K →* Matrix.orthogonalGroup (Fin n) ℝ) (hρ : Continuous ρ)
    {σ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → M}
    (hσ : letI := orthogonalDistribMulAction ρ; IsProductSlice I IM K σ) :
    letI := specialDistribMulAction ρ m
    ∃ τ : TwistedProduct K (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) → M,
      IsSmoothTube I IM (isSmoothSubgroupAction_special I hK ρ hρ m) τ ∧
        ∀ q, τ (TwistedProduct.mk 1 q) = σ q := by
  let _ := orthogonalDistribMulAction ρ
  let _ := specialDistribMulAction ρ m
  have hS := isSmoothSubgroupAction_special I hK ρ hρ m
  let _ := smoothChartedSpace I hS
  let τ : TwistedProduct K (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) → M :=
    TwistedProduct.lift (fun g q ↦ g • σ q) fun g k q ↦ by
      rw [mul_smul, ← hσ.smul]
      rfl
  have hτ : ∀ g q, τ (TwistedProduct.mk g q) = g • σ q := fun g q ↦ lift_mk _ _ g q
  have hsm : ContMDiff 𝓘(ℝ, SmoothModelSpace I K _) IM ∞ τ :=
    (contMDiff_iff_comp_mk' I hS).2 (hσ.contMDiff_smul.congr fun p ↦ hτ p.1 p.2)
  have hinj : Injective τ := by
    intro z z'
    obtain ⟨g, q, rfl⟩ := TwistedProduct.mk_surjective z
    obtain ⟨g', q', rfl⟩ := TwistedProduct.mk_surjective z'
    rw [hτ, hτ]
    intro h
    obtain ⟨k, hk, hkq⟩ := hσ.inj (g'⁻¹ * g) q q' (by rw [mul_smul, h, inv_smul_smul])
    have h1 : g = g' * k := by rw [hk, mul_inv_cancel_left]
    have h2 : k • q = q' := hkq
    rw [h1, ← h2, mk_mul_smul]
  refine ⟨τ, ⟨fun g z ↦ ?_, hinj, fun z ↦ ?_⟩, fun q ↦ by rw [hτ, one_smul]⟩
  · obtain ⟨g', q, rfl⟩ := TwistedProduct.mk_surjective z
    rw [smul_mk, hτ, hτ, mul_smul]
  · obtain ⟨g, q, rfl⟩ := TwistedProduct.mk_surjective z
    obtain ⟨U, hU, hpU, a, r, -, -, ha, hr, har⟩ := hσ.exists_lift g q
    refine isLocalDiffeomorphAt_of_section hsm hinj hU (by rwa [hτ])
      (s := fun p ↦ TwistedProduct.mk (a p) (r p)) ?_ fun p hp ↦ by rw [hτ, har p hp]
    exact (contMDiff_mk' I hS).comp_contMDiffOn (ha.prodMk hr)

/-- A product slice for the isotropy group with a rigid representation shows that the point is a
rigid special singular point. -/
theorem IsRigidSpecialOrbitPoint.of_isProductSlice {x : M} {n : ℕ}
    {ρ : stabilizer G x →* Matrix.orthogonalGroup (Fin n) ℝ} (hρ : Continuous ρ) (hn : 0 < n)
    (ht : IsSphereTransitive ρ)
    (hr : ∃ (v₀ : EuclideanSpace ℝ (Fin n)) (H : Subgroup (stabilizer G x)), ‖v₀‖ = 1 ∧
      (∀ k, orthogonalOp ρ k v₀ = v₀ ↔ k ∈ H) ∧ IsRigidPair H)
    {σ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → M}
    (hσ : letI := orthogonalDistribMulAction ρ; IsProductSlice I IM (stabilizer G x) σ)
    (hx : σ (0, 0) = x) : IsRigidSpecialOrbitPoint I G IM m x := by
  obtain ⟨τ, hτ, hτσ⟩ := hσ.isSmoothTube (isClosed_stabilizer_of_contMDiffSMul I IM x) ρ hρ
  exact ⟨n, ρ, hρ, hn, ht, hr, τ, hτ, (hτσ 0).trans hx⟩

/-- The slice at a rigid special singular point, for a group that is equal to the isotropy group. -/
theorem IsRigidSpecialOrbitPoint.exists_isProductSlice {x : M}
    (hx : IsRigidSpecialOrbitPoint I G IM m x) {K : Subgroup G} (hK : stabilizer G x = K) :
    ∃ (n : ℕ) (ρ : K →* Matrix.orthogonalGroup (Fin n) ℝ), Continuous ρ ∧ 0 < n ∧
      IsSphereTransitive ρ ∧
      (∃ (v₀ : EuclideanSpace ℝ (Fin n)) (H : Subgroup K), ‖v₀‖ = 1 ∧
        (∀ k, orthogonalOp ρ k v₀ = v₀ ↔ k ∈ H) ∧ IsRigidPair H) ∧
      letI := orthogonalDistribMulAction ρ
      ∃ σ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → M,
        IsProductSlice I IM K σ ∧ σ (0, 0) = x := by
  subst hK
  obtain ⟨n, ρ, hρ, hn, ht, hr, τ, hτ, hτx⟩ := hx
  let _ := specialDistribMulAction ρ m
  let _ := orthogonalDistribMulAction ρ
  exact ⟨n, ρ, hρ, hn, ht, hr, _, hτ.isProductSlice fun k v y ↦ rfl, hτx⟩

end Slices

omit [ContMDiffSMul I IM ∞ G M] [LieGroup I ∞ G] in
/-- **Small slices.** For every neighbourhood `O` of `(0, 0)` there is a slice with the same centre
whose image is contained in `σ(O)`. -/
theorem IsProductSlice.exists_shrink {K : Subgroup G} {V E : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [DistribMulAction K V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {σ : V × E → M} (hσ : IsProductSlice I IM K σ) (hnorm : ∀ (k : K) (v : V), ‖k • v‖ = ‖v‖)
    (hlin : ∀ (k : K) (c : ℝ) (v : V), k • c • v = c • k • v) {O : Set M}
    (hO : σ ⁻¹' O ∈ 𝓝 ((0 : V), (0 : E))) :
    ∃ σ' : V × E → M, IsProductSlice I IM K σ' ∧ σ' (0, 0) = σ (0, 0) ∧ ∀ q, σ' q ∈ O := by
  obtain ⟨r, hr, hrO⟩ := Metric.mem_nhds_iff.1 hO
  let a := OpenPartialHomeomorph.univBall (0 : V) r
  let b := OpenPartialHomeomorph.univBall (0 : E) r
  have ha : ∀ v, a v ∈ Metric.ball (0 : V) r := fun v ↦ by
    have h1 := a.map_source (x := v) (by simp [a])
    rwa [OpenPartialHomeomorph.univBall_target _ hr] at h1
  have hb : ∀ y, b y ∈ Metric.ball (0 : E) r := fun y ↦ by
    have h1 := b.map_source (x := y) (by simp [b])
    rwa [OpenPartialHomeomorph.univBall_target _ hr] at h1
  have hform : ∀ v, a v = (r * (√(1 + ‖v‖ ^ 2))⁻¹) • v := fun v ↦ by
    simp [a, OpenPartialHomeomorph.univBall, dite_eq_left hr, OpenPartialHomeomorph.univUnitBall,
      smul_smul]
  refine ⟨σ ∘ fun q ↦ (a q.1, b q.2), hσ.comp (ψ' := fun q ↦ (a.symm q.1, b.symm q.2))
    (O := Metric.ball 0 r ×ˢ Metric.ball 0 r) (Metric.isOpen_ball.prod Metric.isOpen_ball)
    ((OpenPartialHomeomorph.contDiff_univBall.comp contDiff_fst).prodMk
      (OpenPartialHomeomorph.contDiff_univBall.comp contDiff_snd))
    ((OpenPartialHomeomorph.contDiffOn_univBall_symm.comp contDiffOn_fst
        fun q (hq : q ∈ Metric.ball (0 : V) r ×ˢ Metric.ball (0 : E) r) ↦ hq.1).prodMk
      (OpenPartialHomeomorph.contDiffOn_univBall_symm.comp contDiffOn_snd
        fun q (hq : q ∈ Metric.ball (0 : V) r ×ˢ Metric.ball (0 : E) r) ↦ hq.2))
    (fun q ↦ ⟨ha _, hb _⟩) (fun q ↦ Prod.ext (a.left_inv (by simp [a])) (b.left_inv (by simp [b])))
    (fun q hq ↦ Prod.ext (a.right_inv ?_) (b.right_inv ?_)) fun k v y ↦ Prod.ext ?_ rfl, ?_,
    fun q ↦ hrO ?_⟩
  · rw [OpenPartialHomeomorph.univBall_target _ hr]
    exact hq.1
  · rw [OpenPartialHomeomorph.univBall_target _ hr]
    exact hq.2
  · change a (k • v) = k • a v
    rw [hform, hform, hnorm, hlin]
  · change σ (a 0, b 0) = σ (0, 0)
    rw [OpenPartialHomeomorph.univBall_apply_zero, OpenPartialHomeomorph.univBall_apply_zero]
  · rw [← ball_prod_same]
    exact ⟨ha _, hb _⟩

/-! ### Open pieces -/

variable (G IM) in
/-- **Open pieces.** An equivariant injective local diffeomorphism `κ : C → M`, that is, a
`G`-diffeomorphism of `C` onto an open invariant part of `M`. -/
structure IsOpenPiece (κ : C → M) : Prop where
  map_smul : ∀ (g : G) c, κ (g • c) = g • κ c
  injective : Injective κ
  isLocalDiffeomorph : IsLocalDiffeomorph IM IM ∞ κ

namespace IsOpenPiece

variable {κ : C → M}

omit [ContMDiffSMul I IM ∞ G M] [ContMDiffSMul I IM ∞ G C] [LieGroup I ∞ G] [TopologicalSpace G]
  [ChartedSpace HG G] in
theorem stabilizer_eq (hκ : IsOpenPiece G IM κ) (c : C) :
    stabilizer G (κ c) = stabilizer G c := by
  ext g
  rw [mem_stabilizer_iff, mem_stabilizer_iff, ← hκ.map_smul, hκ.injective.eq_iff]

omit [ContMDiffSMul I IM ∞ G M] [ContMDiffSMul I IM ∞ G C] [LieGroup I ∞ G] in
/-- A slice of `C` is a slice of `M`. -/
theorem isProductSlice (hκ : IsOpenPiece G IM κ) {K : Subgroup G} {V E : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [MulAction K V] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {σ : V × E → C} (hσ : IsProductSlice I IM K σ) :
    IsProductSlice I IM K (κ ∘ σ) where
  contMDiff := hκ.isLocalDiffeomorph.contMDiff.comp hσ.contMDiff
  smul k v y := by rw [comp_apply, comp_apply, hσ.smul, hκ.map_smul]
  inj g q q' h := hσ.inj g q q' (hκ.injective (by rw [hκ.map_smul]; exact h))
  exists_section q := by
    obtain ⟨U, hU, s, hs, hsU, hsσ⟩ := hσ.exists_section q
    have h := hκ.isLocalDiffeomorph (σ q)
    have h1 : h.localInverse (κ (σ q)) = σ q := h.localInverse_left_inv h.localInverse_mem_target
    have h2 : ∀ p ∈ h.localInverse.source, κ (h.localInverse p) = p := fun p hp ↦
      h.localInverse_right_inv hp
    obtain ⟨U', hU'U, hU', hqU'⟩ := mem_nhds_iff.1 hU
    have hO : IsOpen (h.localInverse.source ∩ h.localInverse ⁻¹' U') :=
      h.contMDiffOn_localInverse.continuousOn.isOpen_inter_preimage h.localInverse_open_source hU'
    refine ⟨_, hO.mem_nhds ⟨h.localInverse_mem_source,
      show h.localInverse (κ (σ q)) ∈ U' from h1.symm ▸ hqU'⟩,
      s ∘ h.localInverse, by rw [comp_apply, comp_apply, h1, hs], ?_, fun p hp ↦ ?_⟩
    · exact (hsU.mono hU'U).comp (h.contMDiffOn_localInverse.mono inter_subset_left)
        fun p hp ↦ hp.2
    · rw [comp_apply, comp_apply, ← hκ.map_smul, hsσ _ (hU'U hp.2), h2 p hp.1]

omit [ContMDiffSMul I IM ∞ G M] [ContMDiffSMul I IM ∞ G C] [LieGroup I ∞ G] in
/-- A slice of `M` in the image of `κ` is a slice of `C`. -/
theorem exists_isProductSlice (hκ : IsOpenPiece G IM κ) {K : Subgroup G} {V E : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [MulAction K V] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {σ : V × E → M} (hσ : IsProductSlice I IM K σ)
    (h : ∀ q, σ q ∈ range κ) :
    ∃ σ' : V × E → C, IsProductSlice I IM K σ' ∧ ∀ q, κ (σ' q) = σ q := by
  choose σ' hσ' using h
  refine ⟨σ', ⟨fun q ↦ ?_, fun k v y ↦ hκ.injective ?_, fun g q q' h ↦ hσ.inj g q q' ?_,
    fun q ↦ ?_⟩, hσ'⟩
  · refine contMDiffAt_of_comp_isLocalDiffeomorph hκ.isLocalDiffeomorph hκ.injective ?_
    exact (hσ.contMDiff q).congr_of_eventuallyEq (Eventually.of_forall hσ')
  · rw [hκ.map_smul, hσ', hσ', hσ.smul]
  · rw [← hσ', ← hσ', ← hκ.map_smul, h]
  · obtain ⟨U, hU, s, hs, hsU, hsσ⟩ := hσ.exists_section q
    have hκs := hκ.isLocalDiffeomorph.contMDiff
    refine ⟨κ ⁻¹' U, hκs.continuous.continuousAt.preimage_mem_nhds (by rwa [hσ']), s ∘ κ,
      by rw [comp_apply, hσ', hs], hsU.comp hκs.contMDiffOn fun p hp ↦ hp, fun p hp ↦ ?_⟩
    apply hκ.injective
    rw [hκ.map_smul, hσ']
    exact hsσ _ hp

variable [FiniteDimensional ℝ EG] [T2Space G] [I.Boundaryless] [CompactSpace G] [T2Space M]
  [T2Space C]

omit [ContMDiffSMul I IM ∞ G M] [ContMDiffSMul I IM ∞ G C] [I.Boundaryless] [CompactSpace G]
  [T2Space M] [T2Space C] in
/-- The regular points of `C` are the regular points of `M` in the image of `κ`. -/
theorem isRegularOrbitPoint_iff (hκ : IsOpenPiece G IM κ) (c : C) :
    IsRegularOrbitPoint I G EM m (κ c) ↔ IsRegularOrbitPoint I G EM m c := by
  have h1 : ∀ c, orbitTypeOf G (κ c) = orbitTypeOf G c := fun c ↦ by
    change OrbitType.mk _ = OrbitType.mk _
    rw [hκ.stabilizer_eq]
  have h2 : 𝓝 (κ c) = map κ (𝓝 c) :=
    ((IsOpenEmbedding.of_continuous_injective_isOpenMap
      hκ.isLocalDiffeomorph.contMDiff.continuous hκ.injective
      hκ.isLocalDiffeomorph.isOpenMap).map_nhds_eq c).symm
  rw [IsRegularOrbitPoint, IsRegularOrbitPoint, hκ.stabilizer_eq, h2, eventually_map]
  simp only [h1]

/-- The rigid special singular points of `C` are those of `M` in the image of `κ`. -/
theorem isRigidSpecialOrbitPoint_iff (hκ : IsOpenPiece G IM κ) (c : C) :
    IsRigidSpecialOrbitPoint I G IM m (κ c) ↔ IsRigidSpecialOrbitPoint I G IM m c := by
  constructor
  · intro h
    obtain ⟨n, ρ, hρ, hn, ht, hr, σ, hσ, hσc⟩ := h.exists_isProductSlice (hκ.stabilizer_eq c)
    let _ := orthogonalDistribMulAction ρ
    have hO : IsOpen (σ ⁻¹' range κ) :=
      hκ.isLocalDiffeomorph.isOpen_range.preimage hσ.contMDiff.continuous
    obtain ⟨σ', hσ', hσ'0, hσ'O⟩ := hσ.exists_shrink
      (fun k v ↦ norm_orthogonalOp_apply ρ k v) (fun k c v ↦ _root_.map_smul (orthogonalOp ρ k) c v)
      (hO.mem_nhds (show σ (0, 0) ∈ range κ from hσc ▸ mem_range_self c))
    obtain ⟨σ'', hσ'', hκσ⟩ := hκ.exists_isProductSlice hσ' hσ'O
    exact .of_isProductSlice hρ hn ht hr hσ'' (hκ.injective (by rw [hκσ, hσ'0, hσc]))
  · intro h
    obtain ⟨n, ρ, hρ, hn, ht, hr, σ, hσ, hσc⟩ :=
      h.exists_isProductSlice (hκ.stabilizer_eq c).symm
    let _ := orthogonalDistribMulAction ρ
    exact .of_isProductSlice hρ hn ht hr (hκ.isProductSlice hσ) (congrArg κ hσc)

end IsOpenPiece

end TopComb

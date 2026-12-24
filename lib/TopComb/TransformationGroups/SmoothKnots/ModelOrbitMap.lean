module

public import TopComb.TransformationGroups.SmoothKnots.Model
public import TopComb.TransformationGroups.SmoothKnots.ThetaRoot

/-!
# The orbit map of the pull-back `M(s)`

Let `s = (s₀, w) : X → ℝ₊ × ℂ` be a regular family and `M(s) = {(x, z) | θ(z) = s(x)}`. The group
`O(n)`, `n ≥ 2`, acts smoothly on `M(s)`, the projection `M(s) → X` is the orbit map, the fixed
points are the points over the zeros of `s`, and off the zeros of `s` the projection induces an
isomorphism of functional structures: a function on an open set `U ⊆ X` without zeros of `s` is
smooth if and only if its composite with `M(s) → X` is smooth (G. E. Bredon, *Introduction to
Compact Transformation Groups*, Academic Press, 1972, p. 334).

* `TopComb.KnotModel.isOrbitMap_proj`, `TopComb.KnotModel.mem_fixedPoints_iff`;
* `TopComb.IsSmoothOrbitMapOff`: orbit maps that are smooth off a subset of the orbit space;
* `TopComb.IsRegularFamily.isSmoothOrbitMapOff_proj`: the projection is such a map;
* `TopComb.SmoothParam.contMDiffAt_of_sq`: smoothness at boundary points is tested after the
  substitution `t = v²`.
-/

@[expose] public section

noncomputable section

open Set Function MulAction Matrix Manifold Topology Module Filter

open scoped ContDiff Manifold

namespace TopComb

open Whitney

/-! ### Orbit maps that are smooth off a set -/

section OrbitMapOff

variable {G : Type*} [Group G]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM]
  (IM : ModelWithCorners ℝ EM HM)
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [MulAction G M]
  {EX : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX] {HX : Type*} [TopologicalSpace HX]
  (IX : ModelWithCorners ℝ EX HX)
  {X : Type*} [TopologicalSpace X] [ChartedSpace HX X]

variable (G) in
/-- **Orbit maps that are smooth off a set.** The map `φ : M → X` induces a homeomorphism of `M/G`
with `X`, and on the complement of `Z ⊆ X` this homeomorphism is a diffeomorphism for the
functional structure of `M/G`: a function `f` on an open set `U ⊆ X - Z` is smooth if and only if
`f ∘ φ` is smooth on `φ⁻¹(U)`. For `Z = ∅` this is `TopComb.IsSmoothOrbitMap`. -/
structure IsSmoothOrbitMapOff (Z : Set X) (φ : M → X) : Prop extends IsOrbitMap G φ where
  /-- Smooth functions on open subsets of `X - Z` are the invariant smooth functions. -/
  smooth_iff : ∀ U : Set X, IsOpen U → Disjoint U Z → ∀ f : X → ℝ,
    ContMDiffOn IX 𝓘(ℝ, ℝ) ∞ f U ↔ ContMDiffOn IM 𝓘(ℝ, ℝ) ∞ (f ∘ φ) (φ ⁻¹' U)

end OrbitMapOff

/-! ### Smoothness at boundary points -/

variable {n m : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace (m + 1)) X]

/-- **Smoothness at a boundary point after the substitution `t = v²`.** If `f(χ(v², y))` is a smooth
function of `(v, y)` near `(0, y₀)`, then `f` is smooth at `χ(0, y₀)`. -/
theorem SmoothParam.contMDiffAt_of_sq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F]
    (χ : SmoothParam (𝓡∂ (m + 1)) X (halfSpace E)) {f : X → F} {y₀ : E} {W : Set (ℝ × E)}
    (hW : W ∈ 𝓝 (0, y₀)) (hf : ContDiffOn ℝ ∞ (fun p : ℝ × E ↦ f (χ.toFun (p.1 ^ 2, p.2))) W) :
    ContMDiffAt (𝓡∂ (m + 1)) 𝓘(ℝ, F) ∞ f (χ.toFun (0, y₀)) := by
  obtain ⟨r, hr, hrW⟩ := Metric.mem_nhds_iff.1 hW
  let O : Set (ℝ × E) := Iio (r ^ 2) ×ˢ Metric.ball y₀ r
  have hO : IsOpen O := isOpen_Iio.prod Metric.isOpen_ball
  have h1 : normSqMap (V := ℝ) (E := E) ⁻¹' O ⊆ W := by
    rintro ⟨v, y⟩ ⟨hv, hy⟩
    refine hrW ?_
    rw [← ball_prod_same]
    refine ⟨?_, hy⟩
    rw [mem_ball_zero_iff]
    exact lt_of_pow_lt_pow_left₀ 2 hr.le hv
  have h2 : ContDiffOn ℝ ∞ ((f ∘ χ.toFun) ∘ normSqMap (V := ℝ)) (normSqMap ⁻¹' O) := by
    refine (hf.mono h1).congr fun p _ ↦ ?_
    simp [normSqMap]
  have h3 := ((smoothOnHalf_iff_contDiffOn_comp hO).2 h2).contDiffOn hO
  have hq : ((0 : ℝ), y₀) ∈ O ∩ halfSpace E :=
    ⟨⟨by simpa using pow_pos hr 2, Metric.mem_ball_self hr⟩, le_refl (0 : ℝ)⟩
  have h4 : ContMDiffOn (𝓡∂ (m + 1)) 𝓘(ℝ, F) ∞ ((f ∘ χ.toFun) ∘ χ.invFun)
      (χ.toFun '' (halfSpace E ∩ O)) := by
    refine h3.contMDiffOn.comp (χ.contMDiffOn_invFun.mono (image_mono inter_subset_left)) ?_
    rintro _ ⟨q, hq, rfl⟩
    rw [mem_preimage, χ.left_inv q hq.1]
    exact ⟨hq.2, hq.1⟩
  refine (h4.congr ?_).contMDiffAt ((χ.isOpen_image_inter hO).mem_nhds ⟨_, hq.symm, rfl⟩)
  rintro _ ⟨q, hq, rfl⟩
  rw [Function.comp_apply, Function.comp_apply, χ.left_inv q hq.1]

/-- **Hadamard's lemma at a point of the half-space.** A function that is smooth near `(0, y₀)` and
vanishes for `t = 0` is `t c(t, y)` with a smooth function `c`. -/
theorem exists_eq_mul_of_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {f : ℝ × E → ℝ} {y₀ : E} {U : Set (ℝ × E)} (hU : U ∈ 𝓝 (0, y₀))
    (hf : ContDiffOn ℝ ∞ f U) (h0 : ∀ y, (0, y) ∈ U → f (0, y) = 0) :
    ∃ c : ℝ × E → ℝ, ContDiff ℝ ∞ c ∧ ∀ᶠ p in 𝓝 (0, y₀), f p = p.1 * c p := by
  obtain ⟨F, hF, hFf⟩ := exists_contDiff_eventuallyEq hU hf
  refine ⟨hadamardQuot F, contDiff_hadamardQuot hF, ?_⟩
  have h1 : Tendsto (fun p : ℝ × E ↦ ((0 : ℝ), p.2)) (𝓝 (0, y₀)) (𝓝 (0, y₀)) :=
    (continuous_const.prodMk continuous_snd).tendsto' _ _ rfl
  filter_upwards [hFf, h1.eventually hFf, h1.eventually hU] with p hp hp0 hp0U
  rw [← hp, hadamardQuot_spec hF p, hp0, h0 _ hp0U, zero_add, smul_eq_mul]

/-! ### The orbit map of `M(s)` -/

theorem contDiff_const_smul_framePair (g : orthogonalGroup (Fin n) ℝ) :
    ContDiff ℝ ∞ (fun M : FramePair n ↦ g • M) := by
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    LinearMap.toContinuousLinearMap
      (DistribSMul.toLinearMap ℝ (EuclideanSpace ℝ (Fin n)) g)
  exact (L.contDiff.comp contDiff_fst).prodMk (L.contDiff.comp contDiff_snd)

/-- The only fixed point of `ℂⁿ` is the origin. -/
theorem framePair_mem_fixedPoints_iff {M : FramePair n} :
    M ∈ fixedPoints (orthogonalGroup (Fin n) ℝ) (FramePair n) ↔ M = 0 := by
  refine ⟨fun h ↦ ?_, fun h g ↦ by rw [h, smul_zero]⟩
  have h1 : (-1 : orthogonalGroup (Fin n) ℝ) • M = M := h _
  have h2 : (-1 : orthogonalGroup (Fin n) ℝ) • M = -M := by
    refine Prod.ext ?_ ?_ <;>
    · ext i
      change ((-1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ _) i = _
      simp [Matrix.neg_mulVec]
  rw [h2] at h1
  have h3 : (2 : ℝ) • M = 0 := by
    rw [two_smul]
    nth_rw 1 [← h1]
    exact neg_add_cancel M
  exact (smul_eq_zero.1 h3).resolve_left two_ne_zero

variable {s : X → ℝ × ℂ}

namespace KnotModel

omit [ChartedSpace (EuclideanHalfSpace (m + 1)) X] in
theorem isProperMap_gramTheta : IsProperMap (gramTheta : FramePair n → ℝ × ℂ) := by
  have h : IsProperMap (pairGram : FramePair n → ℝ × ℂ) := isProperMap_pairGram
  rw [isProperMap_iff_ultrafilter]
  refine ⟨contDiff_gramTheta.continuous, fun 𝒰 p hp ↦ ?_⟩
  have h1 : Continuous fun q : ℝ × ℂ ↦ (√(q.1 + Complex.normSq q.2), q.2) := by
    have := Complex.continuous_normSq
    fun_prop
  have h2 : Tendsto (pairGram : FramePair n → ℝ × ℂ) 𝒰 (𝓝 (√(p.1 + Complex.normSq p.2), p.2)) :=
    ((h1.tendsto p).comp hp).congr fun M ↦
      show (√((gramTheta M).1 + Complex.normSq (gramTheta M).2), (gramTheta M).2) = pairGram M from
        Prod.ext (pairGram_fst_eq M).symm rfl
  obtain ⟨M, -, hM⟩ := (isProperMap_iff_ultrafilter.1 h).2 h2
  exact ⟨M, tendsto_nhds_unique ((contDiff_gramTheta.continuous.tendsto M).comp hM) hp, hM⟩

omit [ChartedSpace (EuclideanHalfSpace (m + 1)) X] in
theorem isProperMap_proj (hs : Continuous s) : IsProperMap (proj : KnotModel n s → X) := by
  rw [isProperMap_iff_ultrafilter]
  refine ⟨continuous_proj, fun 𝒰 x hx ↦ ?_⟩
  have h1 : Tendsto (fun p : KnotModel n s ↦ gramTheta p.vec) 𝒰 (𝓝 (s x)) :=
    ((hs.tendsto x).comp hx).congr fun p ↦ p.gramTheta_vec.symm
  have h2 : Tendsto (gramTheta : FramePair n → ℝ × ℂ) (𝒰.map vec) (𝓝 (s x)) := h1
  obtain ⟨z, hz, hz'⟩ := (isProperMap_iff_ultrafilter.1 isProperMap_gramTheta).2 h2
  refine ⟨mk x z hz, rfl, ?_⟩
  rw [isEmbedding_incl.isInducing.nhds_eq_comap, ← tendsto_iff_comap]
  exact Tendsto.prodMk_nhds hx hz'

omit [ChartedSpace (EuclideanHalfSpace (m + 1)) X] in
/-- **The projection `M(s) → X` is the orbit map**, for `n ≥ 2` and `s₀ ≥ 0`. -/
theorem isOrbitMap_proj (hn : 2 ≤ n) (hs : Continuous s) (h0 : ∀ x, 0 ≤ (s x).1) :
    IsOrbitMap (orthogonalGroup (Fin n) ℝ) (proj : KnotModel n s → X) := by
  have heq : ∀ p q : KnotModel n s,
      p.proj = q.proj ↔ orbitRel (orthogonalGroup (Fin n) ℝ) (KnotModel n s) p q := by
    intro p q
    constructor
    · intro h
      obtain ⟨g, hg⟩ := gramTheta_eq_iff.1 (show gramTheta p.vec = gramTheta q.vec by
        rw [p.gramTheta_vec, q.gramTheta_vec, h])
      exact ⟨g, ext h.symm hg⟩
    · rintro ⟨g, rfl⟩
      rfl
  have hsurj : Surjective (proj : KnotModel n s → X) := fun x ↦ by
    obtain ⟨z, hz⟩ := exists_gramTheta_eq hn (h0 x)
    exact ⟨mk x z hz, rfl⟩
  have hq : IsQuotientMap (proj : KnotModel n s → X) :=
    (isProperMap_proj hs).isClosedMap.isQuotientMap continuous_proj hsurj
  refine ⟨⟨hsurj, continuous_proj, fun U hU ↦ ?_⟩, heq⟩
  rw [← hq.isOpen_preimage]
  have h1 : (proj : KnotModel n s → X) ⁻¹' (proj '' U) =
      ⋃ g : orthogonalGroup (Fin n) ℝ, (fun p : KnotModel n s ↦ g • p) ⁻¹' U := by
    ext p
    rw [mem_preimage, mem_iUnion]
    constructor
    · rintro ⟨q, hq, hqp⟩
      obtain ⟨g, hg⟩ := (heq q p).1 hqp
      have hg' : g • p = q := hg
      exact ⟨g, by rwa [mem_preimage, hg']⟩
    · rintro ⟨g, hg⟩
      exact ⟨g • p, hg, rfl⟩
  rw [h1]
  refine isOpen_iUnion fun g ↦ hU.preimage ?_
  rw [isEmbedding_incl.continuous_iff]
  exact continuous_proj.prodMk
    ((contDiff_const_smul_framePair g).continuous.comp continuous_vec)

omit [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace (m + 1)) X] in
/-- **The fixed points of `M(s)`** are the points over the zeros of `s`. -/
theorem mem_fixedPoints_iff (p : KnotModel n s) :
    p ∈ fixedPoints (orthogonalGroup (Fin n) ℝ) (KnotModel n s) ↔ s p.proj = 0 := by
  rw [← p.gramTheta_vec, gramTheta_eq_zero_iff, ← framePair_mem_fixedPoints_iff]
  exact forall_congr' fun g ↦ ⟨fun h ↦ congrArg vec h, fun h ↦ ext rfl h⟩

end KnotModel

/-! ### Smoothness -/

section Smooth

variable {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  {HG : Type*} [TopologicalSpace HG] (I : ModelWithCorners ℝ EG HG)
  [ChartedSpace HG (orthogonalGroup (Fin n) ℝ)] [LieGroup I ∞ (orthogonalGroup (Fin n) ℝ)]
  {d : ℕ} [ChartedSpace (EuclideanSpace ℝ (Fin d)) (KnotModel n s)]
  (hM : IsSmoothlyEmbedded (EuclideanSpace ℝ (Fin d)) ((𝓡∂ (m + 1)).prod 𝓘(ℝ, FramePair n))
    (KnotModel.incl : KnotModel n s → X × FramePair n))

/-- `O(n)` acts smoothly on `ℂⁿ`. -/
theorem contMDiff_smul_framePair :
    ContMDiff (I.prod 𝓘(ℝ, FramePair n)) 𝓘(ℝ, FramePair n) ∞
      fun p : orthogonalGroup (Fin n) ℝ × FramePair n ↦ p.1 • p.2 := by
  have h1 : ContMDiff (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞
      fun p : orthogonalGroup (Fin n) ℝ × EuclideanSpace ℝ (Fin n) ↦ p.1 • p.2 :=
    ((contMDiff_orthogonalOp I (MonoidHom.id _) continuous_id).comp contMDiff_fst).clm_apply
      contMDiff_snd
  exact (h1.comp (contMDiff_fst.prodMk (contDiff_fst.contMDiff.comp contMDiff_snd))).prodMk_space
    (h1.comp (contMDiff_fst.prodMk (contDiff_snd.contMDiff.comp contMDiff_snd)))

include hM in
theorem IsSmoothlyEmbedded.contMDiff_proj :
    ContMDiff (𝓡 d) (𝓡∂ (m + 1)) ∞ (KnotModel.proj : KnotModel n s → X) :=
  contMDiff_fst.comp hM.contMDiff

include hM in
theorem IsSmoothlyEmbedded.contMDiff_vec :
    ContMDiff (𝓡 d) 𝓘(ℝ, FramePair n) ∞ (KnotModel.vec : KnotModel n s → FramePair n) :=
  contMDiff_snd.comp hM.contMDiff

include hM in
/-- **The action of `O(n)` on `M(s)` is smooth.** -/
theorem IsSmoothlyEmbedded.contMDiffSMul :
    ContMDiffSMul I (𝓡 d) ∞ (orthogonalGroup (Fin n) ℝ) (KnotModel n s) := by
  refine ⟨hM.contMDiff_iff.2 ?_⟩
  exact (hM.contMDiff_proj.comp contMDiff_snd).prodMk ((contMDiff_smul_framePair I).comp
    (contMDiff_fst.prodMk (hM.contMDiff_vec.comp contMDiff_snd)))

include hM in
/-- **The orbit map of `M(s)` is smooth off the zeros of `s`** (Bredon, *Introduction to Compact
Transformation Groups*, p. 334). For a regular family `s`, a function on an open subset `U` of `X`
that contains no zero of `s` is smooth if and only if its composite with `M(s) → X` is smooth. -/
theorem IsRegularFamily.isSmoothOrbitMapOff_proj [IsManifold (𝓡∂ (m + 1)) ∞ X]
    (hs : IsRegularFamily m s) (hn : 2 ≤ n) :
    IsSmoothOrbitMapOff (orthogonalGroup (Fin n) ℝ) (𝓡 d) (𝓡∂ (m + 1)) {x | s x = 0}
      (KnotModel.proj : KnotModel n s → X) := by
  refine { KnotModel.isOrbitMap_proj hn hs.contMDiff.continuous hs.nonneg with
    smooth_iff := fun U hU hUZ f ↦ ⟨fun hf ↦ hf.comp hM.contMDiff_proj.contMDiffOn
      fun p hp ↦ hp, fun hf x hx ↦ ContMDiffAt.contMDiffWithinAt ?_⟩ }
  have hx0 : s x ≠ 0 := fun h ↦ disjoint_left.1 hUZ hx h
  by_cases hb : (𝓡∂ (m + 1)).IsBoundaryPoint x
  · have h0 : (s x).1 = 0 := (hs.fst_eq_zero_iff x).2 hb
    have hw : (s x).2 ≠ 0 := fun h ↦ hx0 (Prod.ext h0 h)
    obtain ⟨χ, hχU, hχ⟩ := exists_smoothParam_boundary hb
      ((hU.inter (hs.contMDiff.continuous.isOpen_preimage _ (isOpen_ne.preimage
        continuous_snd))).mem_nhds (⟨hx, hw⟩ : x ∈ U ∩ s ⁻¹' (Prod.snd ⁻¹' {w | w ≠ 0})))
    obtain ⟨V, s', hV, hqV, hs', hss', -, hpos⟩ := hs.exists_extension χ 0
    obtain ⟨c, hc, hsc⟩ := exists_eq_mul_of_zero (hV.mem_nhds hqV)
      (contDiff_fst.comp_contDiffOn hs') fun y hy ↦ by
        have h1 : ((0 : ℝ), y) ∈ halfSpace (EuclideanSpace ℝ (Fin m)) := le_refl (0 : ℝ)
        change (s' (0, y)).1 = 0
        rw [← hss' _ hy h1]
        exact (hs.fst_eq_zero_iff _).2 ((χ.isBoundaryPoint_iff h1).2 rfl)
    have hc0 : 0 < c (0, 0) := by
      have h1 : HasDerivAt (fun t : ℝ ↦ (s' (t, 0)).1) (fderiv ℝ s' (0, 0) (1, 0)).1 0 := by
        have h2 := (hs'.contDiffAt (hV.mem_nhds hqV)).differentiableAt (by simp)
        exact ((ContinuousLinearMap.fst ℝ ℝ ℂ).hasFDerivAt.comp _ h2.hasFDerivAt).comp_hasDerivAt
          (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ)
            (0 : EuclideanSpace ℝ (Fin m))))
      have h3 : HasDerivAt (fun t : ℝ ↦ t * c (t, 0)) (c (0, 0)) 0 := by
        have h4 : HasDerivAt (fun t : ℝ ↦ c (t, 0)) (fderiv ℝ c (0, 0) (1, 0)) 0 :=
          (hc.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt
            (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ)
            (0 : EuclideanSpace ℝ (Fin m))))
        have h5 := (hasDerivAt_id' (0 : ℝ)).mul h4
        rw [one_mul, zero_mul, add_zero] at h5
        exact h5
      have h5 : (fun t : ℝ ↦ (s' (t, 0)).1) =ᶠ[𝓝 0] fun t ↦ t * c (t, 0) :=
        ((continuous_id.prodMk continuous_const).tendsto' (0 : ℝ) _ rfl).eventually hsc
      rw [← h1.unique (h3.congr_of_eventuallyEq h5)]
      exact hpos _ hqV
    -- The curve of points over `χ(v², y)`.
    let sq : ℝ × EuclideanSpace ℝ (Fin m) → ℝ × EuclideanSpace ℝ (Fin m) := fun p ↦ (p.1 ^ 2, p.2)
    have hsq : ContDiff ℝ ∞ sq := (contDiff_fst.pow 2).prodMk contDiff_snd
    have hsqt : Tendsto sq (𝓝 (0, 0)) (𝓝 (0, 0)) := by
      have := hsq.continuous.tendsto (0, 0)
      simpa [sq] using this
    have hgood : ∀ᶠ p in 𝓝 ((0 : ℝ), (0 : EuclideanSpace ℝ (Fin m))),
        sq p ∈ V ∧ 0 < c (sq p) ∧ (s' (sq p)).1 = (sq p).1 * c (sq p) :=
      hsqt.eventually ((show ∀ᶠ p in 𝓝 ((0 : ℝ), (0 : EuclideanSpace ℝ (Fin m))), p ∈ V from
        hV.mem_nhds hqV).and
        ((hc.continuous.continuousAt.eventually (lt_mem_nhds hc0)).and hsc))
    obtain ⟨W, hWgood, hW, h0W⟩ := eventually_nhds_iff.1 hgood
    have hsqS : ∀ p, sq p ∈ halfSpace (EuclideanSpace ℝ (Fin m)) := fun p ↦ sq_nonneg p.1
    let q : ℝ × EuclideanSpace ℝ (Fin m) → ℝ × ℂ := fun p ↦
      (p.1 * √(c (sq p)), (s' (sq p)).2)
    have hqsm : ContDiffOn ℝ ∞ q W := by
      refine (contDiff_fst.contDiffOn.mul ((hc.comp hsq).contDiffOn.sqrt fun p hp ↦
        (hWgood p hp).2.1.ne')).prodMk ?_
      exact contDiff_snd.comp_contDiffOn (hs'.comp hsq.contDiffOn fun p hp ↦ (hWgood p hp).1)
    have hqs : ∀ p ∈ W, ((q p).1 ^ 2, (q p).2) = s (χ.toFun (sq p)) := by
      intro p hp
      obtain ⟨h1, h2, h3⟩ := hWgood p hp
      rw [hss' _ h1 (hsqS p)]
      refine Prod.ext ?_ rfl
      change (p.1 * √(c (sq p))) ^ 2 = _
      rw [mul_pow, Real.sq_sqrt h2.le, h3]
    have hqslit : ∀ p ∈ W, q p ∈ slitSet := by
      intro p hp
      have h1 : (s (χ.toFun (sq p))).2 ≠ 0 := (hχU (mem_image_of_mem _ (hsqS p))).2
      rw [← hqs p hp] at h1
      exact Or.inr h1
    have hσ : ∀ p ∈ W, gramTheta (thetaRoot hn (q p)) = s (χ.toFun (sq p)) := fun p hp ↦ by
      rw [gramTheta_thetaRoot hn (hqslit p hp), hqs p hp]
    classical
    obtain ⟨p₀⟩ : Nonempty (KnotModel n s) :=
      ⟨KnotModel.mk _ _ (hσ (0, 0) h0W)⟩
    let σ : ℝ × EuclideanSpace ℝ (Fin m) → KnotModel n s := fun p ↦
      if h : p ∈ W then KnotModel.mk (χ.toFun (sq p)) (thetaRoot hn (q p)) (hσ p h) else p₀
    have hσi : ∀ p ∈ W, (σ p).incl = (χ.toFun (sq p), thetaRoot hn (q p)) := fun p hp ↦ by
      simp only [σ, dite_eq_left hp, KnotModel.incl_mk]
    have hσsm : ContMDiffOn 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin m)) (𝓡 d) ∞ σ W := by
      rw [hM.contMDiffOn_iff hW]
      refine ContMDiffOn.congr (ContMDiffOn.prodMk ?_ ?_) hσi
      · exact χ.contMDiffOn_toFun.comp hsq.contMDiff.contMDiffOn fun p _ ↦ hsqS p
      · exact ((contDiffOn_thetaRoot hn).comp hqsm hqslit).contMDiffOn
    rw [← hχ]
    refine χ.contMDiffAt_of_sq (hW.mem_nhds h0W) (contMDiffOn_iff_contDiffOn.1 ?_)
    refine (hf.comp hσsm fun p hp ↦ ?_).congr fun p hp ↦ ?_
    · change (σ p).incl.1 ∈ U
      rw [hσi p hp]
      exact (hχU (mem_image_of_mem _ (hsqS p))).1
    · change _ = f (σ p).incl.1
      rw [hσi p hp]
  · -- Interior points: a smooth local section.
    have h0 : ∀ x', ¬ (𝓡∂ (m + 1)).IsBoundaryPoint x' → 0 < (s x').1 := fun x' h ↦
      lt_of_le_of_ne (hs.nonneg _) fun h' ↦ h ((hs.fst_eq_zero_iff _).1 h'.symm)
    let W : Set X := {x' | 0 < (s x').1}
    have hW : IsOpen W := isOpen_lt continuous_const (continuous_fst.comp hs.contMDiff.continuous)
    let q : X → ℝ × ℂ := fun x' ↦ (√(s x').1, (s x').2)
    have hq : ContMDiffOn (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ × ℂ) ∞ q W := by
      have h1 : ContDiffOn ℝ ∞ (fun p : ℝ × ℂ ↦ (√p.1, p.2)) {p | 0 < p.1} :=
        (contDiff_fst.contDiffOn.sqrt fun p hp ↦ ne_of_gt hp).prodMk contDiff_snd.contDiffOn
      exact h1.contMDiffOn.comp hs.contMDiff.contMDiffOn fun x' hx' ↦ hx'
    have hqslit : ∀ x' ∈ W, q x' ∈ slitSet := fun x' hx' ↦ Or.inl (Real.sqrt_pos.2 hx')
    have hσ : ∀ x' ∈ W, gramTheta (thetaRoot hn (q x')) = s x' := fun x' hx' ↦ by
      rw [gramTheta_thetaRoot hn (hqslit x' hx')]
      exact Prod.ext (Real.sq_sqrt (le_of_lt hx')) rfl
    classical
    obtain ⟨p₀⟩ : Nonempty (KnotModel n s) := ⟨KnotModel.mk _ _ (hσ x (h0 x hb))⟩
    let σ : X → KnotModel n s := fun x' ↦
      if h : x' ∈ W then KnotModel.mk x' (thetaRoot hn (q x')) (hσ x' h) else p₀
    have hσi : ∀ x' ∈ W, (σ x').incl = (x', thetaRoot hn (q x')) := fun x' hx' ↦ by
      simp only [σ, dite_eq_left hx', KnotModel.incl_mk]
    have hσsm : ContMDiffOn (𝓡∂ (m + 1)) (𝓡 d) ∞ σ W := by
      rw [hM.contMDiffOn_iff hW]
      exact (contMDiffOn_id.prodMk ((contDiffOn_thetaRoot hn).contMDiffOn.comp hq
        hqslit)).congr hσi
    have h1 : ContMDiffOn (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) ∞ ((f ∘ KnotModel.proj) ∘ σ) (W ∩ U) := by
      refine hf.comp (hσsm.mono inter_subset_left) fun x' hx' ↦ ?_
      change (σ x').incl.1 ∈ U
      rw [hσi x' hx'.1]
      exact hx'.2
    refine (h1.congr fun x' hx' ↦ ?_).contMDiffAt ((hW.inter hU).mem_nhds ⟨h0 x hb, hx⟩)
    change _ = f (σ x').incl.1
    rw [hσi x' hx'.1]

end Smooth

end TopComb

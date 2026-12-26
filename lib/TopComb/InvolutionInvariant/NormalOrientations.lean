module

public import TopComb.InvolutionInvariant.ChartValues

@[expose] public section

/-!
# Orientations of the normal spaces of an embedded manifold

Let `θ : X → V` be an immersion of an oriented manifold in a vector space with the model space `E`,
and let `D_x` be projections of `V` onto the tangent spaces `dθ(T_xX)`. A frame `l : F → ker D_x` is
positive if the determinant of `T_xX ⊕ F → V` (`TopComb.InvolutionInvariant.frameDet`) has the sign
given by the orientations of `X` and of `V`. There are positive frames at each point
(`TopComb.InvolutionInvariant.exists_frameDet_pos`), and near a positive frame there are positive
frames at the points nearby (`TopComb.InvolutionInvariant.eventually_exists_frame`).
-/

noncomputable section

open Set Topology Filter Function TauCeti Module Manifold ContDiff
open TopComb.FramedManifolds TopComb.BaseBordism TopComb.InvolutionSignature

namespace TopComb.InvolutionInvariant

variable {E H X V F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace X] [T2Space X]
  [ChartedSpace H X] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {n : ℕ}

omit [FiniteDimensional ℝ E] in
/-- The value of a class of a vector space is the same at all points. -/
theorem chartValue_eq_chartValue [FiniteDimensional ℝ E] {μ : ∀ v : E, PairH ℝ E {v}ᶜ n →ₗ[ℝ] ℝ}
    (hμ : IsOrientationFamily μ) (v v' : E) (Λ : PairH ℝ E {0}ᶜ n) :
    chartValue 𝓘(ℝ, E) (μ v) Λ = chartValue 𝓘(ℝ, E) (μ v') Λ := by
  have hd (v u : E) : mvfderiv 𝓘(ℝ, E) (id : E → E) v u = ContinuousLinearEquiv.refl ℝ E u := by
    rw [mvfderiv_eq_fderiv, fderiv_id]
    rfl
  have h := chartValue_eq_of_convex hμ isOpen_univ (κ := (id : E → E)) injective_id.injOn
    (K := segment ℝ v v') (isCompact_segment ℝ v v') (subset_univ _) (by
      rw [image_id]; exact convex_segment v v') continuous_id.continuousOn
    (left_mem_segment ℝ v v') (right_mem_segment ℝ v v')
    BoundarylessManifold.isInteriorPoint BoundarylessManifold.isInteriorPoint contMDiffAt_id
    contMDiffAt_id (hd v) (hd v') Λ
  have h₁ : pairPull ((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E) : C(E, E))
      (mapsTo_equiv _) n Λ = Λ := pairPull_id _ n Λ
  rwa [h₁] at h

section Determinants

variable {V' : Type} [NormedAddCommGroup V'] [NormedSpace ℝ V'] {M : V' ≃L[ℝ] E × F}

/-- **The determinant** of `(d, l) : E × F → V`, for an identification `M` of `V` with `E × F`. -/
def frameDet (M : V' ≃L[ℝ] E × F) (d : E →L[ℝ] V') (l : F →L[ℝ] V') : ℝ :=
  ((M : V' →L[ℝ] E × F) ∘L d.coprod l).det

/-- The determinant after automorphisms of `E` and `F`. -/
theorem frameDet_comp (d : E →L[ℝ] V') (l : F →L[ℝ] V') (A : E →L[ℝ] E) (B : F →L[ℝ] F) :
    frameDet M (d ∘L A) (l ∘L B) = frameDet M d l * (A.det * B.det) := by
  have h : (M : V' →L[ℝ] E × F) ∘L (d ∘L A).coprod (l ∘L B) =
      ((M : V' →L[ℝ] E × F) ∘L d.coprod l) ∘L A.prodMap B := by
    ext v <;> simp
  rw [frameDet, h]
  exact (LinearMap.det_comp _ _).trans (congrArg _ (LinearMap.det_prodMap _ _))

theorem frameDet_comp_right (d : E →L[ℝ] V') (l : F →L[ℝ] V') (B : F →L[ℝ] F) :
    frameDet M d (l ∘L B) = frameDet M d l * B.det := by
  have h := frameDet_comp (M := M) d l (.id ℝ E) B
  have h₁ : (ContinuousLinearMap.id ℝ E).det = 1 := LinearMap.det_id
  rwa [h₁, one_mul, ContinuousLinearMap.comp_id] at h

theorem frameDet_comp_left (d : E →L[ℝ] V') (l : F →L[ℝ] V') (A : E →L[ℝ] E) :
    frameDet M (d ∘L A) l = frameDet M d l * A.det := by
  have h := frameDet_comp (M := M) d l A (.id ℝ F)
  have h₁ : (ContinuousLinearMap.id ℝ F).det = 1 := LinearMap.det_id
  rwa [h₁, mul_one, ContinuousLinearMap.comp_id] at h

/-- A frame with a determinant that is not zero gives an isomorphism. -/
theorem bijective_of_frameDet {d : E →L[ℝ] V'} {l : F →L[ℝ] V'} (h : frameDet M d l ≠ 0) :
    Bijective (d.coprod l) :=
  (Bijective.of_comp_iff' M.bijective _).1
    (((M : V' →L[ℝ] E × F) ∘L d.coprod l).toContinuousLinearEquivOfDetNeZero h).bijective

/-- **Existence of positive frames**: for a projection `D` onto the image of the injective map `d`
there is a frame `l` of the kernel of `D` with `a det(d, l) > 0`, if `a ≠ 0`. -/
theorem exists_frameDet_pos {a : ℝ} (ha : a ≠ 0) {d : E →L[ℝ] V'} (hd : Injective d)
    {D : V' →L[ℝ] V'} (hD : ∀ v, ∃ u, d u = D v) (hD' : ∀ u, D (d u) = d u) (hF : 0 < finrank ℝ F) :
    ∃ l : F →L[ℝ] V', (∀ f, D (l f) = 0) ∧ 0 < a * frameDet M d l := by
  have : FiniteDimensional ℝ V' := M.symm.toLinearEquiv.finiteDimensional
  let D' : V' →ₗ[ℝ] V' := D
  -- the kernel of `D` has the dimension of `F`
  have hr : LinearMap.range D' = LinearMap.range (d : E →ₗ[ℝ] V') := by
    ext v
    constructor
    · rintro ⟨w, rfl⟩
      exact hD w
    · rintro ⟨u, rfl⟩
      exact ⟨d u, hD' u⟩
  have hk : finrank ℝ F = finrank ℝ (LinearMap.ker D') := by
    have h₁ := LinearMap.finrank_range_add_finrank_ker D'
    rw [hr, LinearMap.finrank_range_of_inj hd, M.toLinearEquiv.finrank_eq,
      Module.finrank_prod] at h₁
    omega
  let j : F ≃L[ℝ] LinearMap.ker D' := ContinuousLinearEquiv.ofFinrankEq hk
  let l₀ : F →L[ℝ] V' := (LinearMap.ker D').subtypeL ∘L (j : F →L[ℝ] LinearMap.ker D')
  have hl₀ (f : F) : D (l₀ f) = 0 := (j f).2
  have hi : Injective (d.coprod l₀) := (injective_iff_map_eq_zero _).2 fun ⟨u, f⟩ h ↦ by
    have h₁ : d u + l₀ f = 0 := h
    have h₂ : d u = 0 := by
      have h₂ := congrArg D h₁
      rwa [map_add, hD', hl₀, add_zero, map_zero] at h₂
    rw [h₂, zero_add] at h₁
    exact Prod.ext (hd (h₂.trans (map_zero d).symm))
      (j.injective (Subtype.ext (h₁.trans (by simp))))
  have h₀ : frameDet M d l₀ ≠ 0 := by
    let e : (E × F) ≃ₗ[ℝ] E × F := LinearEquiv.ofInjectiveEndo
      ((M : V' →L[ℝ] E × F) ∘L d.coprod l₀ : E × F →L[ℝ] E × F).toLinearMap (M.injective.comp hi)
    exact (LinearEquiv.isUnit_det' e).ne_zero
  rcases (mul_ne_zero ha h₀).lt_or_gt with h | h
  · obtain ⟨L, hL⟩ := exists_det_neg F hF
    refine ⟨l₀ ∘L (L : F →L[ℝ] F), fun f ↦ hl₀ _, ?_⟩
    rw [frameDet_comp_right, ← mul_assoc]
    exact mul_pos_of_neg_of_neg h hL
  · exact ⟨l₀, hl₀, h⟩

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem continuousAt_frameDet {X : Type} [TopologicalSpace X] {x₀ : X} {d : X → E →L[ℝ] V'}
    {l : X → F →L[ℝ] V'} (hd : ContinuousAt d x₀) (hl : ContinuousAt l x₀) :
    ContinuousAt (fun x ↦ frameDet M (d x) (l x)) x₀ := by
  let p₁ : E × F →L[ℝ] E := .fst ℝ E F
  let p₂ : E × F →L[ℝ] F := .snd ℝ E F
  have h₁ : ContinuousAt (fun x ↦ d x ∘L p₁ + l x ∘L p₂) x₀ :=
    (hd.clm_comp continuousAt_const).add (hl.clm_comp continuousAt_const)
  have h₂ : ContinuousAt (fun x ↦ (d x).coprod (l x)) x₀ := by
    refine h₁.congr (.of_forall fun x ↦ ?_)
    ext v <;> simp [p₁, p₂]
  have h : ContinuousAt (fun x ↦ (M : V' →L[ℝ] E × F) ∘L (d x).coprod (l x)) x₀ :=
    continuousAt_const.clm_comp h₂
  exact ContinuousLinearMap.continuous_det.continuousAt.comp h

end Determinants

variable {I} {θ : X → V} {M : V ≃L[ℝ] E × F}

theorem mul_pos_of_sign {c v b d : ℝ} (hd : d ≠ 0) (h : 0 < c * ((SignType.sign d : ℝ) * v) * b) :
    0 < c * v * (b * d) := by
  have h₁ := mul_pos h (abs_pos.2 hd)
  have h₂ : c * v * (b * d) = c * v * (b * ((SignType.sign d : ℝ) * |d|)) := by rw [sign_mul_abs]
  rw [h₂]
  linarith

/-- **The values near a point** `x₀`: with the derivative `C` of the chart at `x₀` at the point `x`,
the value of `T` at `x`, times the sign of `det C`, is the value at `x₀`. -/
theorem eventually_sign_mul_chartValue [I.Boundaryless] [IsManifold I ∞ X]
    {μ : ∀ x : X, PairH ℝ X {x}ᶜ n →ₗ[ℝ] ℝ} (hμ : IsOrientationFamily μ) (T : PairH ℝ E {0}ᶜ n)
    (x₀ : X) : ∀ᶠ x in 𝓝 x₀, ∀ C : E ≃L[ℝ] E, (∀ v : E, mvfderiv I (extChartAt I x₀) x v = C v) →
      (SignType.sign (C : E →L[ℝ] E).det : ℝ) * chartValue I (μ x) T = chartValue I (μ x₀) T := by
  let φ := extChartAt I x₀
  have hφ₀ : φ x₀ ∈ φ.target := mem_extChartAt_target x₀
  have ht : IsOpen φ.target := isOpen_extChartAt_target x₀
  have hs : IsOpen φ.source := isOpen_extChartAt_source x₀
  -- a compact ball in the chart
  obtain ⟨ε, hε, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (ht.mem_nhds hφ₀)
  let K : Set X := φ.symm '' Metric.closedBall (φ x₀) ε
  have hK : IsCompact K := (isCompact_closedBall _ _).image_of_continuousOn
    ((continuousOn_extChartAt_symm x₀).mono hball)
  have hKs : K ⊆ φ.source := by
    rintro _ ⟨v, hv, rfl⟩
    exact φ.map_target (hball hv)
  have hKi : φ '' K = Metric.closedBall (φ x₀) ε := by
    rw [image_image]
    exact (image_congr fun v hv ↦ φ.right_inv (hball hv)).trans (image_id' _)
  have hx₀K : x₀ ∈ K :=
    ⟨φ x₀, Metric.mem_closedBall_self hε.le, φ.left_inv (mem_extChartAt_source x₀)⟩
  have hKn : K ∈ 𝓝 x₀ := by
    refine mem_of_superset (inter_mem (hs.mem_nhds (mem_extChartAt_source x₀))
      ((continuousAt_extChartAt (I := I) x₀).preimage_mem_nhds
        (Metric.closedBall_mem_nhds _ hε))) ?_
    exact fun x hx ↦ ⟨φ x, hx.2, φ.left_inv hx.1⟩
  filter_upwards [hKn] with x hx C hC
  have hx₀s := mem_extChartAt_source (I := I) x₀
  have hcs {z : X} (hz : z ∈ φ.source) : ContMDiffAt I 𝓘(ℝ, E) 1 φ z :=
    contMDiffAt_extChartAt' (I := I) (x := x₀) (by
      have h := hz
      rwa [extChartAt_source] at h)
  rw [← chartValue_pairPull, chartValue_eq_of_convex hμ hs φ.injOn hK hKs
    (hKi ▸ convex_closedBall _ _) (continuousOn_extChartAt x₀) hx hx₀K
    BoundarylessManifold.isInteriorPoint BoundarylessManifold.isInteriorPoint (hcs (hKs hx))
    (hcs hx₀s) hC (A' := .refl ℝ E) (fun v ↦ congrArg (fun L : E →L[ℝ] E ↦ L v)
      (mfderiv_extChartAt_eq_id x₀)) T]
  exact congrArg (chartValue I (μ x₀)) (pairPull_id _ n T)

omit [FiniteDimensional ℝ E] [T2Space X] [FiniteDimensional ℝ V] in
/-- The derivative of `θ` in the chart at `x₀`. -/
theorem exists_mvfderiv_eq [I.Boundaryless] [IsManifold I ∞ X] (hθ : ContMDiff I 𝓘(ℝ, V) ∞ θ)
    (x₀ : X) : ∃ G : X → E →L[ℝ] V, ContinuousAt G x₀ ∧ (mvfderiv I θ x₀ : E →L[ℝ] V) = G x₀ ∧
      ∀ᶠ x in 𝓝 x₀, ∃ C : E ≃L[ℝ] E, (∀ v : E, mvfderiv I (extChartAt I x₀) x v = C v) ∧
        (mvfderiv I θ x : E →L[ℝ] V) = G x ∘L (C : E →L[ℝ] E) := by
  let φ := extChartAt I x₀
  let g : E → V := θ ∘ φ.symm
  have hφ₀ : φ x₀ ∈ φ.target := mem_extChartAt_target x₀
  have ht : IsOpen φ.target := isOpen_extChartAt_target x₀
  have hs : IsOpen φ.source := isOpen_extChartAt_source x₀
  have hg : ContDiffOn ℝ ∞ g φ.target := by
    have h := hθ.comp_contMDiffOn (contMDiffOn_extChartAt_symm (n := ∞) x₀)
    exact contMDiffOn_iff_contDiffOn.1 h
  refine ⟨fun x ↦ fderiv ℝ g (φ x), ((hg.contDiffAt (ht.mem_nhds hφ₀)).fderiv_right (m := 0)
    (by simp)).continuousAt.comp (continuousAt_extChartAt x₀), ?_, ?_⟩
  · refine (mfderiv_eq_fderiv_comp_mfderiv_extChartAt (mem_extChartAt_source x₀) ((hg.contDiffAt
      (ht.mem_nhds hφ₀)).differentiableAt (by simp))).trans ?_
    rw [mfderiv_extChartAt_eq_id]
    exact ContinuousLinearMap.comp_id _
  · filter_upwards [hs.mem_nhds (mem_extChartAt_source x₀)] with x hx
    obtain ⟨C, hC⟩ := isInvertible_mfderiv_extChartAt hx
    refine ⟨C, fun v ↦ (congrArg (fun L : E →L[ℝ] E ↦ L v) hC).symm, ?_⟩
    refine (mfderiv_eq_fderiv_comp_mfderiv_extChartAt hx ((hg.contDiffAt
      (ht.mem_nhds (φ.map_source hx))).differentiableAt (by simp))).trans ?_
    rw [← hC]
    rfl

omit [FiniteDimensional ℝ V] in
/-- **Positive frames at the points near a positive frame.** The operators `D_x` are projections. -/
theorem eventually_exists_frame [I.Boundaryless] [IsManifold I ∞ X]
    {μ : ∀ x : X, PairH ℝ X {x}ᶜ n →ₗ[ℝ] ℝ} (hμ : IsOrientationFamily μ) (c : ℝ)
    (T : PairH ℝ E {0}ᶜ n) (hθ : ContMDiff I 𝓘(ℝ, V) ∞ θ) {D : X → V →L[ℝ] V}
    (hD : ∀ x v, D x (D x v) = D x v) {x₀ : X} (hDc : ContinuousAt D x₀) {l₀ : F →L[ℝ] V}
    (hl₀ : ∀ f, D x₀ (l₀ f) = 0)
    (h₀ : 0 < c * chartValue I (μ x₀) T * frameDet M (mvfderiv I θ x₀) l₀) {U : Set (F →L[ℝ] V)}
    (hU : U ∈ 𝓝 l₀) : ∀ᶠ x in 𝓝 x₀, ∃ l ∈ U, (∀ f, D x (l f) = 0) ∧
      0 < c * chartValue I (μ x) T * frameDet M (mvfderiv I θ x) l := by
  obtain ⟨G, hGc, hG₀, hG⟩ := exists_mvfderiv_eq hθ x₀
  -- the frame `(1 - D_x) l₀`
  let l (x : X) : F →L[ℝ] V := (.id ℝ V - D x) ∘L l₀
  have hl (x f) : D x (l x f) = 0 := by
    change D x (l₀ f - D x (l₀ f)) = 0
    rw [map_sub, hD, sub_self]
  have hlx₀ : l x₀ = l₀ := ContinuousLinearMap.ext fun f ↦ by
    change l₀ f - D x₀ (l₀ f) = l₀ f
    rw [hl₀, sub_zero]
  have hlc : ContinuousAt l x₀ := (continuousAt_const.sub hDc).clm_comp continuousAt_const
  have hb := continuousAt_frameDet (M := M) hGc hlc
  have h₁ : ∀ᶠ x in 𝓝 x₀, 0 < c * chartValue I (μ x₀) T * frameDet M (G x) (l x) := by
    refine (continuousAt_const.mul hb).eventually (lt_mem_nhds ?_)
    change 0 < c * chartValue I (μ x₀) T * frameDet M (G x₀) (l x₀)
    rw [hlx₀, ← hG₀]
    exact h₀
  have h₂ : ∀ᶠ x in 𝓝 x₀, l x ∈ U := hlc (by rwa [hlx₀])
  filter_upwards [eventually_sign_mul_chartValue (I := I) hμ T x₀, hG, h₁, h₂]
    with x hval ⟨C, hC₁, hC₂⟩ h₁ h₂
  refine ⟨l x, h₂, hl x, ?_⟩
  have hCd : (C : E →L[ℝ] E).det ≠ 0 := (LinearEquiv.isUnit_det' C.toLinearEquiv).ne_zero
  rw [hC₂, frameDet_comp_left]
  rw [← hval C hC₁] at h₁
  exact mul_pos_of_sign hCd h₁

end TopComb.InvolutionInvariant

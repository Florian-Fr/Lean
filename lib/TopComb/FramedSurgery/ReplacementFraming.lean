module

public import TopComb.FramedSurgery.Collar
public import TopComb.FramedSurgery.SphereFramings

@[expose] public section

/-!
# The framing of the replacement of a tube

* `TopComb.FramedSurgery.IsFramedTube`: the framing of `X`, pulled back to the tube
  `φ : Sⁱ × ℝˡ⁺¹ → X`, is homotopic to the framing of `Sⁱ × ℝˡ⁺¹` by the normal vector of the
  sphere;
* `TopComb.FramedSurgery.IsReplacement.exists_framing`: then `X_φ` has a framing that is equal to
  the framing of `X` off the image of the tube of radius 1.
-/

noncomputable section

open Set Function Topology Manifold TauCeti Metric Module Bundle

open scoped ContDiff Manifold EuclideanSpace RealInnerProductSpace

namespace TopComb.FramedSurgery

variable {E X Y V W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]
  [ChartedSpace E X] [TopologicalSpace Y] [ChartedSpace E Y] {i l : ℕ}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
  {φ : UnitSphere i × Ambient l → X}

/-- **A framed tube.** The framing of `X` along the tube `φ` differs from the framing
`(ξ, β, v) ↦ (ξ + ℓ(v) x, β, v - ℓ(v) v₁)` of `Sⁱ × ℝˡ⁺¹` by a family of isomorphisms that is
homotopic to a constant family. -/
def IsFramedTube (φ : UnitSphere i × Ambient l → X)
    (θ : ∀ x : X, TangentSpace 𝓘(ℝ, E) x × V →ₗ[ℝ] W) : Prop :=
  ∃ (f : V →ₗ[ℝ] ℝ) (v₁ : V) (hf : f v₁ = 1)
    (Λ : (UnitSphere i × Ambient l) × ℝ → FrameSpace i l f ≃ₗ[ℝ] W), IsContinuousFamily Λ ∧
      (∀ p q, Λ (p, 0) = Λ (q, 0)) ∧ ∀ p (ζ : EuclideanSpace ℝ (Fin i) × Ambient l) (v : V),
        Λ (p, 1) (coreFraming f hf p.1 (ζ, v)) =
          θ (φ p) (mfderiv ((𝓡 i).prod 𝓘(ℝ, Ambient l)) 𝓘(ℝ, E) φ p ζ, v)

/-- The parameter of the homotopy at the radius `t`: zero for `t ≤ 1/2` and one for `t ≥ 1`. -/
def radiusRamp (t : ℝ) : ℝ := max 0 (min 1 (2 * t - 1))

theorem continuous_radiusRamp : Continuous radiusRamp := by
  unfold radiusRamp
  fun_prop

theorem radiusRamp_one : radiusRamp 1 = 1 := by norm_num [radiusRamp]

theorem radiusRamp_of_le {t : ℝ} (ht : t ≤ 1 / 2) : radiusRamp t = 0 :=
  max_eq_left ((min_le_right _ _).trans (by linarith))

section Filling

variable {f : V →ₗ[ℝ] ℝ} [FiniteDimensional ℝ V]

/-- The family over `ℝⁱ⁺¹ × Sˡ` that is given by the homotopy `Λ` and the rotations. -/
def coreFamily (Λ : (UnitSphere i × Ambient l) × ℝ → FrameSpace i l f ≃ₗ[ℝ] W)
    (q : Ambient i × UnitSphere l) : FrameSpace i l f ≃ₗ[ℝ] W :=
  (planeRotation (radialDirection (basePoint i) q.1) q.2
    (Real.pi / 2 * radiusRamp ‖q.1‖)).symm.trans
      (Λ ((radialDirection (basePoint i) q.1, (q.2 : Ambient l)), radiusRamp ‖q.1‖))

theorem isContinuousFamily_coreFamily
    {Λ : (UnitSphere i × Ambient l) × ℝ → FrameSpace i l f ≃ₗ[ℝ] W} (hΛ : IsContinuousFamily Λ)
    (h₀ : ∀ p q, Λ (p, 0) = Λ (q, 0)) : IsContinuousFamily (coreFamily Λ) := by
  have h1 : IsContinuousFamily fun q : (UnitSphere i × Ambient i) × UnitSphere l ↦
      (planeRotation (K := LinearMap.ker f) q.1.1 q.2
        (Real.pi / 2 * radiusRamp ‖q.1.2‖)).symm.trans
          (Λ ((q.1.1, (q.2 : Ambient l)), radiusRamp ‖q.1.2‖)) := by
    have hr := continuous_radiusRamp
    refine IsContinuousFamily.trans (IsContinuousFamily.symm ?_) ?_
    · exact isContinuousFamily_planeRotation.comp
        (f := fun q : (UnitSphere i × Ambient i) × UnitSphere l ↦
          ((q.1.1, q.2), Real.pi / 2 * radiusRamp ‖q.1.2‖)) (by fun_prop)
    · exact hΛ.comp (f := fun q : (UnitSphere i × Ambient i) × UnitSphere l ↦
        ((q.1.1, (q.2 : Ambient l)), radiusRamp ‖q.1.2‖)) (by fun_prop)
  refine continuous_iff_continuousAt.2 fun p ↦ ?_
  by_cases hp : p.1.1 = 0
  · have h2 : (fun z : (Ambient i × UnitSphere l) × FrameSpace i l f ↦ coreFamily Λ z.1 z.2)
        =ᶠ[𝓝 p] fun z ↦ Λ ((basePoint i, 0), 0) z.2 := by
      have h3 : IsOpen {z : (Ambient i × UnitSphere l) × FrameSpace i l f | ‖z.1.1‖ < 1 / 2} :=
        isOpen_lt (by fun_prop) continuous_const
      filter_upwards [h3.mem_nhds (by change ‖p.1.1‖ < 1 / 2; rw [hp, norm_zero]; norm_num)]
        with z hz
      have hz' : radiusRamp ‖z.1.1‖ = 0 := radiusRamp_of_le hz.le
      unfold coreFamily
      rw [hz', mul_zero, planeRotation_zero, h₀ _ (basePoint i, 0)]
      rfl
    refine ContinuousAt.congr ?_ h2.symm
    exact ((LinearMap.continuous_of_finiteDimensional
      (Λ ((basePoint i, 0), 0)).toLinearMap).comp continuous_snd).continuousAt
  · have h3 : ContinuousAt (fun z : (Ambient i × UnitSphere l) × FrameSpace i l f ↦
        radialDirection (basePoint i) z.1.1) p :=
      ContinuousAt.comp (f := fun z : (Ambient i × UnitSphere l) × FrameSpace i l f ↦ z.1.1)
        (contMDiffAt_radialDirection hp).continuousAt (by fun_prop)
    have h4 : ContinuousAt (fun z : (Ambient i × UnitSphere l) × FrameSpace i l f ↦ z.1.1) p := by
      fun_prop
    have h5 : ContinuousAt (fun z : (Ambient i × UnitSphere l) × FrameSpace i l f ↦ z.1.2) p := by
      fun_prop
    have h2 : ContinuousAt (fun z : (Ambient i × UnitSphere l) × FrameSpace i l f ↦
        (((radialDirection (basePoint i) z.1.1, z.1.1), z.1.2), z.2)) p :=
      ((h3.prodMk h4).prodMk h5).prodMk continuousAt_snd
    exact ContinuousAt.comp (f := fun z : (Ambient i × UnitSphere l) × FrameSpace i l f ↦
      (((radialDirection (basePoint i) z.1.1, z.1.1), z.1.2), z.2)) (Continuous.continuousAt h1) h2

omit [FiniteDimensional ℝ V] in
theorem coreFamily_apply (Λ : (UnitSphere i × Ambient l) × ℝ → FrameSpace i l f ≃ₗ[ℝ] W)
    (x : UnitSphere i) (y : UnitSphere l) (z : FrameSpace i l f) :
    coreFamily Λ ((x : Ambient i), y) (planeRotation x y (Real.pi / 2) z) =
      Λ ((x, (y : Ambient l)), 1) z := by
  have h1 : radialDirection (basePoint i) (x : Ambient i) = x := by
    have h := congrArg Prod.snd (polarMap_smul y x one_pos)
    rwa [one_smul] at h
  have h2 : ‖(x : Ambient i)‖ = 1 := mem_sphere_zero_iff_norm.1 x.2
  unfold coreFamily
  rw [LinearEquiv.trans_apply]
  simp only [h1, h2, radiusRamp_one, mul_one, LinearEquiv.symm_apply_apply]

omit [FiniteDimensional ℝ V] in
theorem coreFamily_cocoreFraming (f : V →ₗ[ℝ] ℝ) {v₁ : V} (hf : f v₁ = 1)
    (Λ : (UnitSphere i × Ambient l) × ℝ → FrameSpace i l f ≃ₗ[ℝ] W) {p : UnitSphere i × Ambient l}
    (hp : ‖p.2‖ = 1) (ζ : EuclideanSpace ℝ (Fin i) × Ambient l) (v : V) :
    coreFamily Λ (polarMap i l p) (cocoreFraming f hf (polarMap i l p).2
      (mfderiv ((𝓡 i).prod 𝓘(ℝ, Ambient l)) (𝓘(ℝ, Ambient i).prod (𝓡 l)) (polarMap i l) p ζ, v)) =
      Λ (p, 1) (coreFraming f hf p.1 (ζ, v)) := by
  obtain ⟨x, b⟩ := p
  obtain ⟨y, rfl⟩ : ∃ y : UnitSphere l, (y : Ambient l) = b :=
    ⟨⟨b, mem_sphere_zero_iff_norm.2 hp⟩, rfl⟩
  have h8 : polarMap i l (x, (y : Ambient l)) = ((x : Ambient i), y) := by
    have h := polarMap_smul x y one_pos
    rwa [one_smul, one_smul] at h
  have h9 : ∀ q (z : Ambient i × EuclideanSpace ℝ (Fin l)), q = ((x : Ambient i), y) →
      coreFamily Λ q (cocoreFraming f hf q.2 (z, v)) =
        coreFamily Λ ((x : Ambient i), y) (cocoreFraming f hf y (z, v)) := by
    rintro _ _ rfl
    rfl
  exact (h9 _ _ h8).trans ((congrArg _ (cocoreFraming_polarMap f hf x y ζ v)).trans
    (coreFamily_apply Λ x y _))

end Filling

variable [T2Space X] {h : IsSphereTube (E := E) φ} {s₁ : h.compl → Y}
  {s₂ : Ambient i × UnitSphere l → Y}

theorem norm_polarMap_fst (p : UnitSphere i × Ambient l) : ‖(polarMap i l p).1‖ = ‖p.2‖ := by
  change ‖‖p.2‖ • (p.1 : Ambient i)‖ = _
  rw [norm_smul, mem_sphere_zero_iff_norm.1 p.1.2, mul_one, norm_norm]

/-- The complement of `Bⁱ⁺¹ × Sˡ` in `X_φ`, for the open unit ball `Bⁱ⁺¹`. -/
theorem IsReplacement.image_left_eq (r : IsReplacement h s₁ s₂) :
    s₁ '' {x | ∀ p, φ p = x → 1 ≤ ‖p.2‖} = (s₂ '' (ball 0 1 ×ˢ univ))ᶜ := by
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩ ⟨q, hq, hqx⟩
    obtain ⟨p, -, hpx, rfl⟩ := (r.eq_iff x q).1 hqx.symm
    have h1 := mem_ball_zero_iff.1 hq.1
    rw [norm_polarMap_fst] at h1
    exact absurd (hx p hpx) (not_le.2 h1)
  · intro hz
    obtain ⟨x, rfl⟩ : z ∈ range s₁ := by
      obtain hz' | ⟨q, rfl⟩ := r.mem_range_or z
      · exact hz'
      · have h0 : q.1 ≠ 0 := fun h0 ↦
          hz ⟨q, ⟨by rw [h0]; exact mem_ball_self one_pos, trivial⟩, rfl⟩
        exact ⟨_, (r.left_toCompl (polarMap_fst_ne_zero (p := q.swap) h0)).trans
          (congrArg s₂ (congrArg Prod.swap (polarInv_polarMap (p := q.swap) h0)))⟩
    refine ⟨x, fun p hp ↦ ?_, rfl⟩
    by_contra h1
    refine hz ⟨polarMap i l p, ⟨?_, trivial⟩, ((r.eq_iff _ _).2
      ⟨p, h.apply_mem_compl.1 (hp ▸ x.2), hp, rfl⟩).symm⟩
    rw [mem_ball_zero_iff, norm_polarMap_fst]
    exact not_le.1 h1

/-- The derivatives of the two embeddings at a point of the overlap. -/
theorem IsReplacement.exists_tangent
    (r : IsReplacement h s₁ s₂) {p : UnitSphere i × Ambient l} (hp : p.2 ≠ 0) (ξ : E) :
    ∃ ζ : EuclideanSpace ℝ (Fin i) × Ambient l,
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Subtype.val : h.compl → X) (h.toCompl p) ξ : E) =
        mfderiv ((𝓡 i).prod 𝓘(ℝ, Ambient l)) 𝓘(ℝ, E) φ p ζ ∧
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) s₁ (h.toCompl p) ξ : E) =
        mfderiv (𝓘(ℝ, Ambient i).prod (𝓡 l)) 𝓘(ℝ, E) s₂ (polarMap i l p)
          (mfderiv ((𝓡 i).prod 𝓘(ℝ, Ambient l)) (𝓘(ℝ, Ambient i).prod (𝓡 l)) (polarMap i l) p
            ζ) := by
  have hn : ∀ᶠ p' in 𝓝 p, p'.2 ≠ 0 := (isOpen_ne.preimage continuous_snd).mem_nhds hp
  have d1 : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (Subtype.val : h.compl → X) :=
    fun x ↦ isLocalDiffeomorph_subtype_val x
  have e1 : (Subtype.val : h.compl → X) ∘ h.toCompl =ᶠ[𝓝 p] φ :=
    hn.mono fun p' hp' ↦ h.coe_toCompl hp'
  have e2 : s₁ ∘ h.toCompl =ᶠ[𝓝 p] s₂ ∘ polarMap i l := hn.mono fun p' hp' ↦ r.left_toCompl hp'
  have hu : MDifferentiableAt ((𝓡 i).prod 𝓘(ℝ, Ambient l)) 𝓘(ℝ, E) h.toCompl p := by
    have h1 := ((h.isLocalDiffeomorph p).contMDiffAt.congr_of_eventuallyEq e1)
    exact ((TauCeti.ContMDiffAt.subtypeVal_comp_iff _ _ _).1 h1).mdifferentiableAt (by simp)
  obtain ⟨ζ, hζ⟩ := (bijective_mfderiv_of_isLocalDiffeomorph h.isLocalDiffeomorph p).2
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Subtype.val : h.compl → X) (h.toCompl p) ξ : E)
  have h2 : (mfderiv ((𝓡 i).prod 𝓘(ℝ, Ambient l)) 𝓘(ℝ, E) φ p ζ : E) =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Subtype.val : h.compl → X) (h.toCompl p)
        (mfderiv ((𝓡 i).prod 𝓘(ℝ, Ambient l)) 𝓘(ℝ, E) h.toCompl p ζ) :=
    (DFunLike.congr_fun e1.mfderiv_eq ζ).symm.trans
      (mfderiv_comp_apply p ((d1 _).mdifferentiableAt (by simp)) hu ζ)
  have h3 : (mfderiv ((𝓡 i).prod 𝓘(ℝ, Ambient l)) 𝓘(ℝ, E) h.toCompl p ζ : E) = ξ :=
    (bijective_mfderiv_of_isLocalDiffeomorph d1 _).1 (h2.symm.trans hζ)
  refine ⟨ζ, hζ.symm, ?_⟩
  have h4 := mfderiv_comp_apply p ((r.isLocalDiffeomorph_left _).mdifferentiableAt (by simp)) hu ζ
  have h5 := mfderiv_comp_apply p ((r.isLocalDiffeomorph_right _).mdifferentiableAt (by simp))
    ((contMDiffAt_polarMap hp).mdifferentiableAt (by simp)) ζ
  refine (congrArg _ h3).symm.trans (h4.symm.trans ?_)
  exact (DFunLike.congr_fun e2.mfderiv_eq ζ).trans h5

/-- The framings of the two pieces correspond to each other at the points `φ(x, y)`, `‖y‖ = 1`. -/
theorem IsReplacement.framing_eq
    (r : IsReplacement h s₁ s₂) {θ : ∀ x : X, TangentSpace 𝓘(ℝ, E) x × V →ₗ[ℝ] W}
    {f : V →ₗ[ℝ] ℝ} {v₁ : V} (hf : f v₁ = 1)
    {Λ : (UnitSphere i × Ambient l) × ℝ → FrameSpace i l f ≃ₗ[ℝ] W}
    (h₁ : ∀ p (ζ : EuclideanSpace ℝ (Fin i) × Ambient l) (v : V),
      Λ (p, 1) (coreFraming f hf p.1 (ζ, v)) =
        θ (φ p) (mfderiv ((𝓡 i).prod 𝓘(ℝ, Ambient l)) 𝓘(ℝ, E) φ p ζ, v))
    {x : h.compl} (hx : ∀ p, φ p = x → 1 ≤ ‖p.2‖) {q : Ambient i × UnitSphere l} (hq : ‖q.1‖ ≤ 1)
    (hxq : s₁ x = s₂ q) {ξ₁ : E} {ξ₂ : Ambient i × EuclideanSpace ℝ (Fin l)} (v : V)
    (hξ : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) s₁ x ξ₁ : E) =
      mfderiv (𝓘(ℝ, Ambient i).prod (𝓡 l)) 𝓘(ℝ, E) s₂ q ξ₂) :
    θ x (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Subtype.val : h.compl → X) x ξ₁, v) =
      coreFamily Λ q (cocoreFraming f hf q.2 (ξ₂, v)) := by
  obtain ⟨p, hp, hpx, rfl⟩ := (r.eq_iff x q).1 hxq
  obtain rfl : h.toCompl p = x := Subtype.ext ((h.coe_toCompl hp).trans hpx)
  have hb : ‖p.2‖ = 1 := le_antisymm (by rwa [norm_polarMap_fst] at hq) (hx _ hpx)
  obtain ⟨ζ, h5, h6⟩ := r.exists_tangent hp ξ₁
  have h7 : (mfderiv ((𝓡 i).prod 𝓘(ℝ, Ambient l)) (𝓘(ℝ, Ambient i).prod (𝓡 l)) (polarMap i l) p ζ :
      Ambient i × EuclideanSpace ℝ (Fin l)) = ξ₂ :=
    (bijective_mfderiv_of_isLocalDiffeomorph r.isLocalDiffeomorph_right _).1 (h6.symm.trans hξ)
  have h9 := coreFamily_cocoreFraming f hf Λ hb ζ v
  rw [h7] at h9
  refine Eq.trans ?_ ((h₁ p ζ v).symm.trans h9.symm)
  have h10 : ∀ (x' : X) (η : E), x' = φ p →
      η = mfderiv ((𝓡 i).prod 𝓘(ℝ, Ambient l)) 𝓘(ℝ, E) φ p ζ →
      θ x' (η, v) = θ (φ p) (mfderiv ((𝓡 i).prod 𝓘(ℝ, Ambient l)) 𝓘(ℝ, E) φ p ζ, v) := by
    rintro _ _ rfl rfl
    rfl
  exact h10 _ _ (h.coe_toCompl hp) h5

/-- **The framing of the replacement.** Let `X` be framed, and let `φ` be a framed tube. Then `X_φ`
has a framing which is equal to the framing of `X` at the points that are not of the form
`φ(x, b)`, `‖b‖ < 1`. -/
theorem IsReplacement.exists_framing [T2Space Y] [IsManifold 𝓘(ℝ, E) ∞ X]
    [IsManifold 𝓘(ℝ, E) ∞ Y] [FiniteDimensional ℝ V] (r : IsReplacement h s₁ s₂)
    {θ : ∀ x : X, TangentSpace 𝓘(ℝ, E) x × V →ₗ[ℝ] W} (hθ : IsFraming θ)
    (hφ : IsFramedTube φ θ) :
    ∃ θ' : ∀ z : Y, TangentSpace 𝓘(ℝ, E) z × V →ₗ[ℝ] W, IsFraming θ' ∧
      ∀ x : h.compl, (∀ p, φ p = x → 1 ≤ ‖p.2‖) → ∀ (ξ : E) (v : V),
        θ' (s₁ x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) s₁ x ξ, v) =
          θ x (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Subtype.val : h.compl → X) x ξ, v) := by
  obtain ⟨f, v₁, hf, Λ, hΛ, h₀, h₁⟩ := hφ
  have : Nonempty h.compl := h.nonempty_compl
  have d1 : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (Subtype.val : h.compl → X) :=
    fun x ↦ isLocalDiffeomorph_subtype_val x
  have t₁ := isFraming_pullback hθ d1
  have t₂ := isFraming_family_comp (isFraming_cocoreFraming (i := i) (l := l) f hf)
    (isContinuousFamily_coreFamily hΛ h₀)
  let C₁ : Set h.compl := {x | ∀ p, φ p = x → 1 ≤ ‖p.2‖}
  let C₂ : Set (Ambient i × UnitSphere l) := closedBall 0 1 ×ˢ univ
  have hC₂ : IsClosed (s₂ '' C₂) := (((isCompact_closedBall _ _).prod isCompact_univ).image
    r.isOpenEmbedding_right.continuous).isClosed
  have hC₁ : s₁ '' C₁ = (s₂ '' (ball 0 1 ×ˢ univ))ᶜ := r.image_left_eq
  have hC₁' : IsClosed (s₁ '' C₁) := by
    rw [hC₁]
    exact (r.isOpenEmbedding_right.isOpenMap _ (isOpen_ball.prod isOpen_univ)).isClosed_compl
  have hc : s₁ '' C₁ ∪ s₂ '' C₂ = univ := by
    rw [hC₁]
    refine eq_univ_of_forall fun z ↦ or_iff_not_imp_left.2 fun hz ↦ ?_
    exact image_mono (prod_mono ball_subset_closedBall subset_rfl) (not_not.1 hz)
  obtain ⟨θ', h2, h3, -⟩ := exists_framing_of_union r.isOpenEmbedding_left r.isOpenEmbedding_right
    r.isLocalDiffeomorph_left r.isLocalDiffeomorph_right t₁ t₂ hC₁' hC₂ hc (by
    intro x hx q hq hxq ξ₁ ξ₂ v hξ
    exact r.framing_eq hf h₁ hx (mem_closedBall_zero_iff.1 hq.1) hxq v hξ)
  exact ⟨θ', h2, fun x hx ξ v ↦ h3 x hx ξ v⟩

end TopComb.FramedSurgery

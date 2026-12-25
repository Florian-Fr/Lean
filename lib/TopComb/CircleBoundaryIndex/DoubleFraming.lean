module

public import TopComb.CircleBoundaryIndex.FramedGluing
public import TopComb.CircleBoundaryIndex.LinearFamilies
public import TopComb.CircleBoundaryIndex.PuncturedCollar

@[expose] public section

/-!
# The framing of the connected sum of a manifold with itself

Let `Y` be a closed manifold with a ball `e : E → Y` around `y₀` and a framing `θ` of `Y ∖ y₀`. In
the coordinates of the ball `θ` is a family `L_v : E ⊕ V ≅ W`, `v ≠ 0`
(`TopComb.IsBallComparison`). If the square of the family `y ↦ L_{-u/2}⁻¹ L_{y/2}`, `‖y‖ = 1`, is
null-homotopic, then the union of two copies of `Y ∖ y₀` along the collars `(t, y) ↦ e(t y)` and
`(t, y) ↦ e(t ρ(y))`, `ρ` the reflection in `u^⊥`, has a framing
(`TopComb.hasFraming_double`).
-/

noncomputable section

open Set Metric Function Topology Module TauCeti Manifold TopologicalSpace

open scoped ContDiff Manifold RealInnerProductSpace

namespace TopComb

variable {E Y V W : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace Y] [T2Space Y] [ChartedSpace E Y] [IsManifold 𝓘(ℝ, E) ∞ Y]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] {e : E → Y}

/-- The open subset `E ∖ 0`. -/
def nonzeroOpens (E : Type) [NormedAddCommGroup E] : Opens E := ⟨{v | v ≠ 0}, isOpen_ne⟩

/-- The map `v ↦ e(v)` from `E ∖ 0` to the punctured manifold. -/
def puncturedBall (he : IsOpenEmbedding e) : nonzeroOpens E → punctured e := punctureMap he

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ Y] in
theorem isLocalDiffeomorph_puncturedBall (he : IsOpenEmbedding e)
    (hd : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ e) :
    IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (puncturedBall he) := fun v ↦ by
  have h1 : IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (Subtype.val ∘ puncturedBall he) v :=
    (isLocalDiffeomorph_subtype_val v).comp (hg := hd _)
  exact h1.of_comp_left (isLocalDiffeomorph_subtype_val _)
    ((he.continuous.comp continuous_subtype_val).subtype_mk _).continuousAt

/-- **A framing of the punctured manifold in the coordinates of the ball**: a continuous family
`L_v : E ⊕ V ≅ W`, `v ≠ 0`, with `L_v(ξ, w) = θ(de(ξ), w)`. -/
structure IsBallComparison (he : IsOpenEmbedding e)
    (θ : ∀ x : punctured e, TangentSpace 𝓘(ℝ, E) x × V →ₗ[ℝ] W)
    (L : nonzeroOpens E → (E × V) ≃ₗ[ℝ] W) : Prop where
  isContinuousFamily : IsContinuousFamily L
  apply_mfderiv : ∀ (v : nonzeroOpens E) (ξ : TangentSpace 𝓘(ℝ, E) v) (w : V),
    L v (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Subtype.val : nonzeroOpens E → E) v ξ, w) =
      θ (puncturedBall he v) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (puncturedBall he) v ξ, w)

omit [FiniteDimensional ℝ W] in
theorem exists_isBallComparison (he : IsOpenEmbedding e)
    (hd : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ e)
    {θ : ∀ x : punctured e, TangentSpace 𝓘(ℝ, E) x × V →ₗ[ℝ] W} (hθ : IsFraming θ) :
    ∃ L, IsBallComparison he θ L := by
  have h0 : IsFraming (I := 𝓘(ℝ, E)) (M := E) (V := V) fun x : E ↦
      (LinearMap.id : E × V →ₗ[ℝ] E × V) := by
    refine ⟨fun x ↦ bijective_id, ?_⟩
    have h1 := (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, E) (H := E)).continuous
    exact ((continuous_snd.comp h1).comp continuous_fst).prodMk continuous_snd
  obtain ⟨L, hL, hLθ⟩ := (h0.comp_isLocalDiffeomorph (M' := nonzeroOpens E) (I' := 𝓘(ℝ, E))
    (isLocalDiffeomorph_subtype_val)).exists_comparison
      (hθ.comp_isLocalDiffeomorph (isLocalDiffeomorph_puncturedBall he hd))
  exact ⟨L, hL, fun v ξ w ↦ hLθ v (ξ, w)⟩

omit [IsManifold 𝓘(ℝ, E) ∞ Y] [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
/-- **The derivative of the identification of the collars** in the coordinates of the ball. -/
theorem IsBallComparison.apply_neck [CompactSpace Y] {he : IsOpenEmbedding e}
    (hd : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ e)
    {θ : ∀ x : punctured e, TangentSpace 𝓘(ℝ, E) x × V →ₗ[ℝ] W}
    {L : nonzeroOpens E → (E × V) ≃ₗ[ℝ] W} (h : IsBallComparison he θ L)
    (y₀ : sphere (0 : E) 1) (ρ : E ≃ₗᵢ[ℝ] E) {v : E} (hv : v ≠ 0) (hv₁ : ‖v‖ < 1)
    {x : punctured e} (hx : x = puncturedBall he ⟨v, hv⟩) {N : punctured e → punctured e}
    (hN : N = (puncturedCollar he y₀).neck
      ((puncturedCollar he y₀).twist (sphereHomeomorph ρ)) rfl) (u : E) (w : V) :
    θ (N x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) N x u, w) =
      L ⟨punctureNeckMap ρ v, punctureNeckMap_ne_zero ρ hv hv₁⟩
        (fderiv ℝ (punctureNeckMap ρ) v ((L ⟨v, hv⟩).symm (θ x (u, w))).1,
          ((L ⟨v, hv⟩).symm (θ x (u, w))).2) := by
  subst hx
  let c := puncturedCollar he y₀
  let j := puncturedBall he
  let v₀ : nonzeroOpens E := ⟨v, hv⟩
  let v₁ : nonzeroOpens E := ⟨punctureNeckMap ρ v, punctureNeckMap_ne_zero ρ hv hv₁⟩
  have hj := isLocalDiffeomorph_puncturedBall he hd
  have hE : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (Subtype.val : nonzeroOpens E → E) :=
    isLocalDiffeomorph_subtype_val
  have hX : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (Subtype.val : punctured e → Y) :=
    isLocalDiffeomorph_subtype_val
  have hNj : ∀ (v : E) (hv : v ≠ 0) (hv₁ : ‖v‖ < 1), N (j ⟨v, hv⟩) =
      j ⟨punctureNeckMap ρ v, punctureNeckMap_ne_zero ρ hv hv₁⟩ := fun v hv hv₁ ↦ by
    rw [hN]
    exact puncturedCollar_param_neck he y₀ ρ hv hv₁
  have h2 : N (j v₀) = j v₁ := hNj v hv hv₁
  have hNd : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) N (j v₀) := by
    have h3 : j v₀ ∈ c.collarSet := by
      change punctureDist e (e v) < 1
      rw [punctureDist_apply he]
      exact (min_le_left _ _).trans_lt hv₁
    have h4 := (contMDiffOn_neck he hd y₀ ρ).contMDiffAt (c.isOpen_collarSet.mem_nhds h3)
    rw [hN]
    exact h4.mdifferentiableAt (by simp)
  have hbij : ∀ {M M' : Type} [TopologicalSpace M] [TopologicalSpace M'] [ChartedSpace E M]
      [ChartedSpace E M'] {f : M → M'} (_ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ f) (x : M),
      Bijective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f x) := fun hf x ↦ by
    rw [← hf.mfderivToContinuousLinearEquiv_coe (by simp) x]
    exact ContinuousLinearEquiv.bijective _
  have hdf : ∀ {M M' : Type} [TopologicalSpace M] [TopologicalSpace M'] [ChartedSpace E M]
      [ChartedSpace E M'] {f : M → M'} (_ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ f) (x : M),
      MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) f x := fun hf x ↦ (hf x).mdifferentiableAt (by simp)
  obtain ⟨ξ, rfl⟩ := (hbij hj v₀).2 u
  have h1 : (L v₀).symm (θ (j v₀) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) j v₀ ξ, w)) =
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Subtype.val : nonzeroOpens E → E) v₀ ξ, w) := by
    rw [← h.apply_mfderiv v₀ ξ w]
    exact (L v₀).symm_apply_apply _
  obtain ⟨ζ, hζ⟩ := (hbij hE v₁).2
    (fderiv ℝ (punctureNeckMap ρ) v
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Subtype.val : nonzeroOpens E → E) v₀ ξ))
  -- the two vectors have the same image in `Y`
  have h3 : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) N (j v₀) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) j v₀ ξ) : E) =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) j v₁ ζ := by
    have h4 : ∀ x', x' = j v₁ → ∀ η : E,
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Subtype.val : punctured e → Y) x' η : E) =
          mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Subtype.val : punctured e → Y) (j v₁) η := by
      rintro _ rfl η
      rfl
    refine (hbij hX (j v₁)).1 ((h4 _ h2 _).symm.trans ?_)
    have hn : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (punctureNeckMap ρ) v :=
      ((contDiffAt_punctureNeckMap ρ hv).differentiableAt (by simp)).mdifferentiableAt
    have h5 : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ((Subtype.val : punctured e → Y) ∘ (N ∘ j)) v₀ =
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E)
          (e ∘ (punctureNeckMap ρ ∘ (Subtype.val : nonzeroOpens E → E))) v₀ := by
      refine Filter.EventuallyEq.mfderiv_eq ?_
      have h6 : ∀ᶠ z : nonzeroOpens E in 𝓝 v₀, ‖(z : E)‖ < 1 :=
        (isOpen_lt (by fun_prop) continuous_const).mem_nhds hv₁
      filter_upwards [h6] with z hz
      exact congrArg Subtype.val (hNj z z.2 hz)
    have h7 : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ((Subtype.val : punctured e → Y) ∘ (N ∘ j)) v₀ ξ : E) =
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Subtype.val : punctured e → Y) (N (j v₀))
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) N (j v₀) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) j v₀ ξ)) := by
      rw [mfderiv_comp v₀ (hdf hX _) (hNd.comp v₀ (hdf hj v₀)), mfderiv_comp v₀ hNd (hdf hj v₀)]
      rfl
    have hf₁ : ∀ η : E, (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (punctureNeckMap ρ) v η : E) =
        fderiv ℝ (punctureNeckMap ρ) v η := fun η ↦ by
      rw [mfderiv_eq_fderiv]
      rfl
    have h8 : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E)
        (e ∘ (punctureNeckMap ρ ∘ (Subtype.val : nonzeroOpens E → E))) v₀ ξ : E) =
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e (punctureNeckMap ρ v)
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Subtype.val : nonzeroOpens E → E) v₁ ζ) := by
      rw [mfderiv_comp v₀ (hdf hd _) (hn.comp v₀ (hdf hE v₀)), mfderiv_comp v₀ hn (hdf hE v₀)]
      exact congrArg (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e (punctureNeckMap ρ v)) ((hf₁ _).trans hζ.symm)
    have h9 : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (e ∘ (Subtype.val : nonzeroOpens E → E)) v₁ ζ : E) =
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e (punctureNeckMap ρ v)
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Subtype.val : nonzeroOpens E → E) v₁ ζ) := by
      rw [mfderiv_comp v₁ (hdf hd _) (hdf hE v₁)]
      rfl
    have h10 : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ((Subtype.val : punctured e → Y) ∘ j) v₁ ζ : E) =
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Subtype.val : punctured e → Y) (j v₁)
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) j v₁ ζ) := by
      rw [mfderiv_comp v₁ (hdf hX _) (hdf hj v₁)]
      rfl
    exact h7.symm.trans ((congrArg (fun F ↦ (F ξ : E)) h5).trans (h8.trans (h9.symm.trans h10)))
  have h4 : ∀ x', x' = j v₁ → ∀ η η' : E, η = η' → θ x' (η, w) = θ (j v₁) (η', w) := by
    rintro _ rfl η _ rfl
    rfl
  refine (h4 _ h2 _ _ h3).trans ((h.apply_mfderiv v₁ ζ w).symm.trans ?_)
  rw [hζ]
  exact congrArg (fun p : E × V ↦ L v₁ (fderiv ℝ (punctureNeckMap ρ) v p.1, p.2)) h1.symm

omit [FiniteDimensional ℝ E] in
/-- The derivative of the neck map at a point of the sphere of radius `1 / 2`. -/
theorem fderiv_punctureNeckMap_half (ρ : E ≃ₗᵢ[ℝ] E) {y : E} (hy : ‖y‖ = 1) (u : E) :
    fderiv ℝ (punctureNeckMap ρ) ((1 / 2 : ℝ) • y) u = ρ (u - (2 * ⟪y, u⟫) • y) := by
  have hr : ‖(1 / 2 : ℝ) • y‖ = 1 / 2 := by rw [norm_smul, hy]; norm_num
  have h0 : (1 / 2 : ℝ) • y ≠ 0 := norm_ne_zero_iff.1 (by rw [hr]; norm_num)
  have h1 : HasFDerivAt (fun v : E ↦ ‖v‖) ((2 : ℝ) • innerSL ℝ ((1 / 2 : ℝ) • y))
      ((1 / 2 : ℝ) • y) := by
    have h2 := (hasStrictFDerivAt_norm_sq ((1 / 2 : ℝ) • y)).hasFDerivAt.sqrt (by rw [hr]; norm_num)
    simp only [Real.sqrt_sq (norm_nonneg _), hr] at h2
    refine h2.congr_fderiv ?_
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, Real.sqrt_sq (by norm_num)]
    norm_num
  have h2 : HasDerivAt (fun r : ℝ ↦ (1 - r) * r⁻¹) (-4) (1 / 2) := by
    have := ((hasDerivAt_id (1 / 2 : ℝ)).const_sub 1).mul (hasDerivAt_inv (x := (1 / 2 : ℝ))
      (by norm_num))
    refine this.congr_deriv ?_
    norm_num
  have h3 := (h2.comp_hasFDerivAt_of_eq _ h1 hr.symm).smul
    (ρ.toContinuousLinearEquiv.hasFDerivAt (x := (1 / 2 : ℝ) • y))
  have h4 : fderiv ℝ (punctureNeckMap ρ) ((1 / 2 : ℝ) • y) u =
      ((1 - ‖(1 / 2 : ℝ) • y‖) * ‖(1 / 2 : ℝ) • y‖⁻¹) • ρ u +
        ((-4 : ℝ) * (2 * ⟪(1 / 2 : ℝ) • y, u⟫)) • ρ ((1 / 2 : ℝ) • y) :=
    congrArg (fun F : E →L[ℝ] E ↦ F u) h3.fderiv
  rw [h4, hr, real_inner_smul_left, map_sub, map_smul, map_smul]
  module

section Double

variable [CompactSpace Y] {he : IsOpenEmbedding e}
  {θ : ∀ x : punctured e, TangentSpace 𝓘(ℝ, E) x × V →ₗ[ℝ] W}
  {L : nonzeroOpens E → (E × V) ≃ₗ[ℝ] W}

/-- **The clutching map of a framing of the punctured manifold**, normalized at `-u`: the map
`v ↦ L_{-u/2}⁻¹ L_{v/2}` from `E ∖ 0` to the automorphisms of `E ⊕ V`. -/
def IsBallComparison.clutching (h : IsBallComparison he θ L) {u : E} (hu : u ≠ 0) :
    C({v : E // v ≠ 0}, ((E × V) →L[ℝ] (E × V))ˣ) :=
  IsContinuousFamily.units (L := fun v : {v : E // v ≠ 0} ↦
    (L ⟨(1 / 2 : ℝ) • (v : E), smul_ne_zero (by norm_num) v.2⟩).trans
      (L ⟨(1 / 2 : ℝ) • -u, smul_ne_zero (by norm_num) (neg_ne_zero.2 hu)⟩).symm) <|
    (h.isContinuousFamily.comp (by fun_prop)).trans
      (h.isContinuousFamily.symm.comp continuous_const)

omit [IsManifold 𝓘(ℝ, E) ∞ Y] [CompactSpace Y] in
theorem IsBallComparison.clutching_apply (h : IsBallComparison he θ L) {u : E} (hu : u ≠ 0)
    (v : {v : E // v ≠ 0}) (z : E × V) :
    L ⟨(1 / 2 : ℝ) • -u, smul_ne_zero (by norm_num) (neg_ne_zero.2 hu)⟩
      ((h.clutching hu v : (E × V) →L[ℝ] (E × V)) z) =
        L ⟨(1 / 2 : ℝ) • (v : E), smul_ne_zero (by norm_num) v.2⟩ z :=
  (L _).apply_symm_apply _

/-- **The framing of a double.** Let two copies of `Y ∖ y₀` be glued along the collars
`(t, y) ↦ e(t y)` and `(t, y) ↦ e(t ρ(y))`, where `ρ` is the reflection in `u^⊥`, `‖u‖ = 1`. If the
square of the clutching map of a framing of `Y ∖ y₀` is null-homotopic on the unit sphere, then the
union has a framing. -/
theorem IsBallComparison.hasFraming_double [Nontrivial V] (h : IsBallComparison he θ L)
    (hθ : IsFraming θ) (hd : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ e) (hE : 1 < finrank ℝ E)
    (y₀ : sphere (0 : E) 1) {u : E} (hu : ‖u‖ = 1) (hu₀ : u ≠ 0)
    (hh : ((h.clutching hu₀).comp (unitSphereIncl E) *
      (h.clutching hu₀).comp (unitSphereIncl E)).Homotopic 1)
    {Z : Type} [TopologicalSpace Z] [T2Space Z] [ChartedSpace E Z] [IsManifold 𝓘(ℝ, E) ∞ Z]
    {s₁ s₂ : punctured e → Z} (o₁ : IsOpenEmbedding s₁) (o₂ : IsOpenEmbedding s₂)
    (d₁ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ s₁) (d₂ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ s₂)
    (hc : ∀ z, z ∈ range s₁ ∨ z ∈ range s₂)
    (hs : ∀ x y, s₁ x = s₂ y ↔ x ∈ (puncturedCollar he y₀).collarSet ∧
      (puncturedCollar he y₀).neck
        ((puncturedCollar he y₀).twist (sphereHomeomorph (ℝ ∙ u)ᗮ.reflection)) rfl x = y) :
    HasFraming 𝓘(ℝ, E) Z V W := by
  obtain ⟨f₀, hf₀⟩ := exists_ne (0 : V)
  obtain ⟨l₀, -, hl₀⟩ := exists_dual_vector ℝ f₀ (norm_ne_zero_iff.2 hf₀)
  have hl : (‖f₀‖⁻¹ • l₀.toLinearMap) f₀ = 1 := by
    change ‖f₀‖⁻¹ * l₀ f₀ = 1
    rw [hl₀]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.2 hf₀)
  let c := puncturedCollar he y₀
  let c' := c.twist (sphereHomeomorph (ℝ ∙ u)ᗮ.reflection)
  let α := h.clutching hu₀
  let r : C({v : E × ℝ // v ≠ 0}, ((E × V) →L[ℝ] (E × V))ˣ) :=
    (isContinuousFamily_partialReflection (E := E) hl).units
  have hu₁ : ((u, 0) : E × ℝ) ≠ 0 := fun h ↦ hu₀ (congrArg Prod.fst h)
  let r₀ : ((E × V) →L[ℝ] (E × V))ˣ := r ⟨(u, 0), hu₁⟩
  have hr₀ : r₀ * r₀ = 1 := Units.ext <| ContinuousLinearMap.ext fun z ↦
    involutive_reflectionMap hl ⟨(u, 0), hu₁⟩ z
  have hα : ∀ v : {v : E // v ≠ 0}, (v : E) = -u → α v = 1 := by
    rintro ⟨_, hv⟩ rfl
    exact Units.ext <| ContinuousLinearMap.ext fun z ↦ (L _).symm_apply_apply z
  obtain ⟨H⟩ := homotopic_one_of_reflections hu hE α hα hh r (r₀ := r₀)
    (fun v hv ↦ congrArg r (Subtype.ext hv)) hr₀
  let L₀ := L ⟨(1 / 2 : ℝ) • -u, smul_ne_zero (by norm_num) (neg_ne_zero.2 hu₀)⟩
  let G : C(ℝ × sphere (0 : E) 1, ((E × V) →L[ℝ] (E × V))ˣ) :=
    ⟨fun p ↦ H (projIcc 0 1 zero_le_one p.1, p.2), H.continuous.comp
      ((continuous_projIcc.comp continuous_fst).prodMk continuous_snd)⟩
  let g (t : ℝ) (y : {y : sphere (0 : E) 1 // (0 : ℝ) < 1}) : W ≃ₗ[ℝ] W :=
    L₀.symm.trans ((unitsFamily G (t, y.1)).trans L₀)
  have hg : IsContinuousFamily fun p : ℝ × {y : sphere (0 : E) 1 // (0 : ℝ) < 1} ↦ g p.1 p.2 := by
    have h1 : Continuous L₀ := L₀.toLinearMap.continuous_of_finiteDimensional
    have h2 : Continuous L₀.symm := L₀.symm.toLinearMap.continuous_of_finiteDimensional
    exact h1.comp ((isContinuousFamily_unitsFamily G).continuous.comp (by fun_prop : Continuous
      fun p : (ℝ × {y : sphere (0 : E) 1 // (0 : ℝ) < 1}) × W ↦
        ((p.1.1, p.1.2.1), L₀.symm p.2)))
  have : Nonempty (punctured e) := ⟨puncturedBall he ⟨u, hu₀⟩⟩
  have key := OpenCollar.hasFraming_gluing (c₁ := c) (c₂ := c') (h := rfl) o₁ o₂ d₁ d₂ hc hs hθ hθ
    (ρ := fun _ ↦ 1) continuous_const (fun _ ↦ le_rfl) (g := g) (a := .refl ℝ W) hg ?_ ?_ ⊤
    fun _ _ _ h ↦ absurd h (by norm_num)
  · refine key.of_isLocalDiffeomorph (f := fun x : Z ↦ (⟨x, trivial⟩ : (⊤ : Opens Z))) fun x ↦ ?_
    have h1 : IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞
        (Subtype.val ∘ fun x : Z ↦ (⟨x, trivial⟩ : (⊤ : Opens Z))) x :=
      (Diffeomorph.refl 𝓘(ℝ, E) Z ∞).isLocalDiffeomorph x
    exact h1.of_comp_left (isLocalDiffeomorph_subtype_val _)
      (by fun_prop : Continuous fun x : Z ↦ (⟨x, trivial⟩ : (⊤ : Opens Z))).continuousAt
  · intro y
    have h1 : G (1, y.1) = 1 := by
      change H (projIcc 0 1 zero_le_one 1, y.1) = 1
      rw [projIcc_right]
      exact H.map_one_left y.1
    refine LinearEquiv.ext fun w ↦ ?_
    change L₀ ((G (1, y.1) : (E × V) →L[ℝ] (E × V)) (L₀.symm w)) = w
    rw [h1]
    exact L₀.apply_symm_apply w
  · rintro ⟨y, -⟩ a w
    have hy : ‖(y : E)‖ = 1 := mem_sphere_zero_iff_norm.1 y.2
    have h1 : G (0, y) = α (unitSphereIncl E (unitSphereReflection hu y)) *
        (r₀ * r (unitSphereInclLeft E ℝ y)) * (α (unitSphereIncl E y))⁻¹ := by
      change H (projIcc 0 1 zero_le_one 0, y) = _
      rw [projIcc_left]
      exact H.map_zero_left y
    have h0 : (1 / 2 : ℝ) • (y : E) ≠ 0 := smul_ne_zero (by norm_num) (ne_zero_of_mem_unit_sphere y)
    have h02 : ‖(1 / 2 : ℝ) • (y : E)‖ = 1 / 2 := by rw [norm_smul, hy]; norm_num
    have h01 : ‖(1 / 2 : ℝ) • (y : E)‖ < 1 := by rw [h02]; norm_num
    have hx : c.slice y = puncturedBall he ⟨(1 / 2 : ℝ) • (y : E), h0⟩ :=
      puncturedCollar_param he y₀ y (half_pos c.size_pos)
    have hρ : ∀ v : E, (ℝ ∙ u)ᗮ.reflection v = v - (2 * ⟪u, v⟫) • u := fun v ↦ by
      rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply, hu]
      norm_num
      module
    refine Eq.trans ?_ (h.apply_neck hd y₀ (ℝ ∙ u)ᗮ.reflection h0 h01 hx rfl a w).symm
    set z := (L ⟨(1 / 2 : ℝ) • (y : E), h0⟩).symm (θ (c.slice y) (a, w)) with hz
    have e1 : (((α (unitSphereIncl E y))⁻¹ : ((E × V) →L[ℝ] (E × V))ˣ) : (E × V) →L[ℝ] (E × V))
        (L₀.symm (θ (c.slice y) (a, w))) = z := by
      have e2 : L₀.symm (θ (c.slice y) (a, w)) =
          (α (unitSphereIncl E y) : (E × V) →L[ℝ] (E × V)) z := by
        refine L₀.symm_apply_eq.2 (Eq.trans ?_ (h.clutching_apply hu₀ (unitSphereIncl E y) z).symm)
        exact ((L ⟨(1 / 2 : ℝ) • (y : E), h0⟩).apply_symm_apply _).symm
      rw [e2]
      exact congrArg (fun F : (E × V) →L[ℝ] (E × V) ↦ F z) (α (unitSphereIncl E y)).inv_mul
    have e3 : (r (unitSphereInclLeft E ℝ y) : (E × V) →L[ℝ] (E × V)) z =
        (z.1 - (2 * ⟪(y : E), z.1⟫) • (y : E), z.2) := partialReflection_left hl hy _ z
    have e4 : ∀ z : E × V, (r₀ : (E × V) →L[ℝ] (E × V)) z = ((ℝ ∙ u)ᗮ.reflection z.1, z.2) :=
      fun z ↦ (partialReflection_left hl hu hu₁ z).trans (by rw [hρ])
    have e5 : punctureNeckMap (ℝ ∙ u)ᗮ.reflection ((1 / 2 : ℝ) • (y : E)) =
        (1 / 2 : ℝ) • (unitSphereReflection hu y : E) := by
      change ((1 - ‖(1 / 2 : ℝ) • (y : E)‖) * ‖(1 / 2 : ℝ) • (y : E)‖⁻¹) • _ = _
      rw [h02, map_smul, hρ]
      norm_num
      rfl
    have e6 : L ⟨punctureNeckMap (ℝ ∙ u)ᗮ.reflection ((1 / 2 : ℝ) • (y : E)),
        punctureNeckMap_ne_zero _ h0 h01⟩ =
        L ⟨(1 / 2 : ℝ) • (unitSphereReflection hu y : E),
          smul_ne_zero (by norm_num) (ne_zero_of_mem_unit_sphere _)⟩ :=
      congrArg L (Subtype.ext e5)
    rw [e6, fderiv_punctureNeckMap_half _ hy]
    refine Eq.trans ?_ (h.clutching_apply hu₀ (unitSphereIncl E (unitSphereReflection hu y)) _)
    change L₀ ((G (0, y) : (E × V) →L[ℝ] (E × V)) (L₀.symm (θ (c.slice y) (a, w)))) = _
    rw [h1]
    refine congrArg (fun z ↦ L₀ ((α (unitSphereIncl E (unitSphereReflection hu y)) :
      (E × V) →L[ℝ] (E × V)) z)) ?_
    exact (congrArg (fun z ↦ (r₀ : (E × V) →L[ℝ] (E × V))
      ((r (unitSphereInclLeft E ℝ y) : (E × V) →L[ℝ] (E × V)) z)) e1).trans
        ((congrArg (fun z ↦ (r₀ : (E × V) →L[ℝ] (E × V)) z) e3).trans (e4 _))

end Double

end TopComb

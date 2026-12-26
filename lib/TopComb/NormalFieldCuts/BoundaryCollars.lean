module

public import TopComb.NormalFieldCuts.AdaptedFunctions
public import TopComb.CircleBoundaryIndex.CollarCohomology
public import TopComb.CircleBoundaryIndex.EquivariantCollar

/-!
# Smooth collars of an involution

* `TopComb.NormalFieldCuts.IsSmoothCollar`: smooth collars of the boundary of a manifold with an
  involution;
* `TopComb.NormalFieldCuts.exists_isSmoothCollar`: they exist on compact manifolds;
* `TopComb.NormalFieldCuts.IsSmoothCollar.exists_pos`: for a function adapted to a normal field on
  the boundary, the derivative of its pull-back to the collar is positive on an extension of the
  field near the boundary.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Manifold TauCeti

open scoped ContDiff

namespace TopComb.NormalFieldCuts

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {W : Type} [TopologicalSpace W] [ChartedSpace H W]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  (J : ModelWithCorners ℝ E' H') {M : Type} [TopologicalSpace M] [ChartedSpace H' M]

/-- **Smooth equivariant collars**: a collar `[0, ε) × M → W` that starts at `i : M → W`, with
smooth maps in both directions, for involutions `T` of `W` and `τ` of `M`. -/
structure IsSmoothCollar (T : W → W) (τ : M → M) (i : M → W) (c : ClosedCollar W M) : Prop where
  contMDiff_dist : ContMDiff I 𝓘(ℝ, ℝ) ∞ c.dist
  contMDiffOn_proj : ContMDiffOn I J ∞ c.proj {x | c.dist x < c.size}
  contMDiffOn_param : ContMDiffOn (𝓘(ℝ, ℝ).prod J) I ∞ c.param {q | 0 ≤ q.1 ∧ q.1 < c.size}
  param_zero : ∀ y, c.param (0, y) = i y
  dist_invol : ∀ x, c.dist (T x) = c.dist x
  proj_invol : ∀ x, c.dist x < c.size → c.proj (T x) = τ (c.proj x)

/-- **Smooth collars** of a compact manifold with an involution. -/
theorem exists_isSmoothCollar {m : ℕ} {W : Type} [TopologicalSpace W]
    [ChartedSpace (EuclideanHalfSpace (m + 1)) W] [IsManifold (𝓡∂ (m + 1)) ∞ W] [T2Space W]
    [CompactSpace W] {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin m)) M]
    [IsManifold (𝓡 m) ∞ M] [T2Space M] [CompactSpace M] [Nonempty M] {T : W → W} {τ : M → M}
    {i : M → W} (hT : Function.Involutive T) (hsm : ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ T)
    (hτ : Function.Involutive τ) (hτs : ContMDiff (𝓡 m) (𝓡 m) ∞ τ)
    (hi : IsSmoothEmbedding (𝓡 m) (𝓡∂ (m + 1)) ∞ i)
    (hib : range i = (𝓡∂ (m + 1)).boundary W) (hiT : ∀ y, i (τ y) = T (i y)) :
    ∃ c : ClosedCollar W M, IsSmoothCollar (𝓡∂ (m + 1)) (𝓡 m) T τ i c := by
  let := chartedSpaceUnits
  have := lieGroup_units
  let := involutionAction T hT
  let := involutionAction τ hτ
  have := contMDiffSMul_involutionAction hT hsm
  have := contMDiffSMul_involutionAction hτ hτs
  have hG : ∀ (g : ℤˣ) y, i (g • y) = g • i y := fun g y => by
    rcases Int.units_eq_one_or g with rfl | rfl
    · rw [one_smul, one_smul]
    · rw [involutionAction_neg_one hT, involutionAction_neg_one hτ, hiT]
  obtain ⟨f, r, ε, κ, hf, hf0, hfb, hfG, hε, hr, hrj, hrG, hκ, hκq, hκx, -⟩ :=
    exists_equivariant_smoothCollar 𝓘(ℝ, Fin 0 → ℝ) (.of_isSmoothEmbedding hi) hib hG
  let c : ClosedCollar W M :=
    { dist := f
      proj := r
      size := ε
      param := κ
      continuous_dist := hf.continuous
      dist_nonneg := hf0
      size_pos := hε
      continuousOn_proj := hr.continuousOn
      continuousOn_param := hκ.continuousOn
      dist_param := fun t y h₀ h₁ => (hκq (t, y) h₀ h₁).1
      proj_param := fun t y h₀ h₁ => (hκq (t, y) h₀ h₁).2
      param_dist := hκx }
  refine ⟨c, hf, hr, hκ, fun y => ?_, fun x => ?_, fun x hx => ?_⟩
  · have h1 : f (i y) = 0 := (hfb _).2 (hib ▸ mem_range_self y : i y ∈ (𝓡∂ (m + 1)).boundary W)
    have h2 := hκx (i y) (h1.trans_lt hε)
    rwa [h1, hrj] at h2
  · exact (congrArg f (involutionAction_neg_one hT x)).symm.trans (hfG (-1) x)
  · refine (congrArg r (involutionAction_neg_one hT x)).symm.trans ((hrG (-1) x hx).trans ?_)
    exact involutionAction_neg_one hτ _

namespace IsSmoothCollar

variable {I J} {T : W → W} {τ : M → M} {i : M → W} {c : ClosedCollar W M}
  (hc : IsSmoothCollar I J T τ i c)

include hc

theorem contMDiffAt_proj {x : W} (hx : c.dist x < c.size) : ContMDiffAt I J ∞ c.proj x :=
  hc.contMDiffOn_proj.contMDiffAt
    ((isOpen_lt c.continuous_dist continuous_const).mem_nhds hx)

theorem dist_apply (y : M) : c.dist (i y) = 0 := by
  rw [← hc.param_zero, c.dist_param 0 y le_rfl c.size_pos]

theorem proj_apply (y : M) : c.proj (i y) = y := by
  rw [← hc.param_zero, c.proj_param 0 y le_rfl c.size_pos]

theorem apply_proj {x : W} (hx : c.dist x = 0) : i (c.proj x) = x := by
  have h1 := c.param_dist x (hx.trans_lt c.size_pos)
  rwa [hx, hc.param_zero] at h1

/-- The slices of the collar are smooth. -/
theorem contMDiff_slice {t : ℝ} (h₀ : 0 ≤ t) (h₁ : t < c.size) :
    ContMDiff J I ∞ fun y => c.param (t, y) :=
  hc.contMDiffOn_param.comp_contMDiff (contMDiff_const.prodMk contMDiff_id) fun _ => ⟨h₀, h₁⟩

/-- **The pull-back to the collar** of a function that is regular at its zeros is regular at its
zeros. -/
theorem mvfderiv_comp_proj_ne_zero {g : M → ℝ} (hg : ContMDiff J 𝓘(ℝ, ℝ) ∞ g)
    (hr : HasRegularZeros J g) {x : W} (hx : c.dist x < c.size) (h0 : g (c.proj x) = 0) :
    mvfderiv I (g ∘ c.proj) x ≠ 0 := fun h => by
  have h2 := hc.contMDiff_slice (c.dist_nonneg x) hx
  have h1 : (g ∘ c.proj) ∘ (fun y => c.param (c.dist x, y)) = g :=
    funext fun y => congrArg g (c.proj_param _ y (c.dist_nonneg x) hx)
  refine hr _ h0 (ContinuousLinearMap.ext fun v => ?_)
  have h3 := mvfderiv_comp_apply_of_eq (g := g ∘ c.proj) (y := x) (c.proj x)
    (((hg _).comp x (hc.contMDiffAt_proj hx)).mdifferentiableAt (n := ∞) (by simp))
    ((h2 (c.proj x)).mdifferentiableAt (n := ∞) (by simp)) (c.param_dist x hx) v
  rw [h1, h] at h3
  exact h3

variable [IsManifold I ∞ W] [CompactSpace W] [T2Space W]
  {ξ : ∀ y : M, TangentSpace J y} {ξ₁ : ∀ x : W, TangentSpace I x}

/-- **Adapted functions near the boundary.** Let the normal field `ξ₁` on `W` extend the normal
field `ξ` on `M`, which has no zeros on the fixed set, and let `g` be adapted to `ξ`. In a short
collar the pull-back of `g` has a positive derivative in the direction of `ξ₁` at the fixed
points. -/
theorem exists_pos (hsm : Continuous T) (hξ : IsNormalField I T ξ₁)
    (hrel : ∀ y, τ y = y → mfderiv J I i y (ξ y) = ξ₁ (i y)) (h0 : ∀ y, τ y = y → ξ y ≠ 0)
    {g : M → ℝ} (hg : IsAdapted J τ ξ g) :
    ∃ δ, 0 < δ ∧ δ < c.size ∧ ∀ x, T x = x → c.dist x < δ →
      0 < mvfderiv I (g ∘ c.proj) x (ξ₁ x) := by
  let φ : W → ℝ := fun x => mvfderiv I (g ∘ c.proj) x (ξ₁ x)
  have hs := c.size_pos
  have hφ : ContinuousOn φ {x | c.dist x ≤ c.size / 2} := fun x hx =>
    (((hg.contMDiff _).comp x (hc.contMDiffAt_proj (lt_of_le_of_lt hx (half_lt_self hs)))).mvfderiv
      (hξ.contMDiff x) (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)).continuousAt.continuousWithinAt
  have hC : IsClosed ({x | c.dist x ≤ c.size / 2} ∩ φ ⁻¹' Iic 0 ∩ {x | T x = x}) :=
    (hφ.preimage_isClosed_of_isClosed (isClosed_le c.continuous_dist continuous_const)
      isClosed_Iic).inter (isClosed_eq hsm continuous_id)
  have hpos : ∀ x ∈ {x | c.dist x ≤ c.size / 2} ∩ φ ⁻¹' Iic 0 ∩ {x | T x = x}, 0 < c.dist x := by
    rintro x ⟨⟨h1, h2⟩, h3⟩
    refine (c.dist_nonneg x).lt_of_ne' fun h4 => not_lt.2 h2 ?_
    have h5 := hc.apply_proj h4
    have h6 : τ (c.proj x) = c.proj x := by
      rw [← hc.proj_invol x (h4.trans_lt hs)]
      exact congrArg c.proj h3
    have h7 := hc.contMDiff_slice le_rfl hs
    rw [show (fun y => c.param (0, y)) = i from funext hc.param_zero] at h7
    have h8 : (g ∘ c.proj) ∘ i = g := funext fun y => congrArg g (hc.proj_apply y)
    have h9 := mvfderiv_comp_apply_of_eq (g := g ∘ c.proj) (y := x) (c.proj x)
      (((hg.contMDiff _).comp x (hc.contMDiffAt_proj (h4.trans_lt hs))).mdifferentiableAt
        (n := ∞) (by simp)) ((h7 (c.proj x)).mdifferentiableAt (n := ∞) (by simp)) h5
      (ξ (c.proj x))
    have h10 := hg.pos _ h6 (h0 _ h6)
    rw [h8, hrel _ h6] at h9
    rw [h9] at h10
    have h11 : ∀ z, z = x → (mvfderiv I (g ∘ c.proj) x (ξ₁ z : E) : ℝ) = φ x := by
      rintro z rfl
      rfl
    exact h10.trans_eq (h11 _ h5)
  rcases ({x | c.dist x ≤ c.size / 2} ∩ φ ⁻¹' Iic 0 ∩ {x | T x = x}).eq_empty_or_nonempty with
    h1 | h1
  · refine ⟨c.size / 2, half_pos hs, half_lt_self hs, fun x hx hx' => not_le.1 fun h2 => ?_⟩
    exact h1.subset ⟨⟨hx'.le, h2⟩, hx⟩
  · obtain ⟨x₀, hx₀, h2⟩ := hC.isCompact.exists_isMinOn h1 c.continuous_dist.continuousOn
    refine ⟨c.dist x₀, hpos x₀ hx₀, lt_of_le_of_lt hx₀.1.1 (half_lt_self hs),
      fun x hx hx' => not_le.1 fun h3 => ?_⟩
    exact not_le.2 hx' (h2 ⟨⟨hx'.le.trans hx₀.1.1, h3⟩, hx⟩)

end IsSmoothCollar

end TopComb.NormalFieldCuts

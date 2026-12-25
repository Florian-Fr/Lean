module

public import TopComb.CircleBoundaryIndex.ClutchingBundles
public import TopComb.CircleBoundaryIndex.DoubleFraming
public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection

@[expose] public section

/-!
# The tangent bundle of an almost parallelizable manifold

Let `Y` be a manifold with a ball `e : E → Y` around `y₀` and a framing `θ` of `Y ∖ y₀` with values
in `W`. Let `L_v : E ⊕ V ≅ W` be the framing in the coordinates of the ball and
`γ(v) = L_{v/2} L₀⁻¹` the clutching map, `L₀ : E ⊕ V ≅ W` a fixed isomorphism. The sum of the
tangent bundle of `Y` with the trivial bundle `V` is the pull-back of the bundle with clutching map
`γ` along the collapse of `Y` to the one-point compactification of `E`. This is stated as a family of linear maps
`s_x : W ⊕ W → T_x Y ⊕ V`, injective on the fibres and continuous in `x`
(`TopComb.IsBallComparison.exists_tangentMap`).
-/

noncomputable section

open Set Metric Function Topology Module TauCeti Manifold TopologicalSpace Bundle

open scoped ContDiff Manifold RealInnerProductSpace

namespace TopComb

variable {E Y V W : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace Y] [T2Space Y] [ChartedSpace E Y] [IsManifold 𝓘(ℝ, E) ∞ Y]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] {e : E → Y}

/-- The ball `v ↦ e(v / 2)`. -/
def halfBall (e : E → Y) (v : E) : Y := e ((1 / 2 : ℝ) • v)

omit [T2Space Y] [ChartedSpace E Y] [FiniteDimensional ℝ E] in
theorem isOpenEmbedding_halfBall (he : IsOpenEmbedding e) : IsOpenEmbedding (halfBall e) :=
  he.comp (Homeomorph.smulOfNeZero (1 / 2 : ℝ) (by norm_num)).isOpenEmbedding

/-- The function on `Y` which is `c(v)` at `e(v / 2)` and `1` outside of the ball. -/
def outerCutoff (e : E → Y) : Y → ℝ := extend (halfBall e) cutoff fun _ ↦ 1

omit [ChartedSpace E Y] in
theorem continuous_outerCutoff (he : IsOpenEmbedding e) : Continuous (outerCutoff e) :=
  continuous_extend_const (isOpenEmbedding_halfBall he) continuous_cutoff
    (isCompact_closedBall (0 : E) 1) fun v hv ↦ cutoff_eq_one (by
      rw [mem_closedBall_zero_iff, not_le] at hv
      exact hv.le)

/-- The part of `s_x` in the ball: `p ↦ (1 - c(v)) (de ⊕ 1) L₀⁻¹ p` at `x = e(v / 2)`. -/
def innerTangentMap (e : E → Y) (L₀ : (E × V) ≃ₗ[ℝ] W) : Y → W →ₗ[ℝ] E × V :=
  extend (halfBall e) (fun v ↦ (1 - cutoff v) •
    ((show E →L[ℝ] E from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e ((1 / 2 : ℝ) • v)).toLinearMap.prodMap .id) ∘ₗ
      L₀.symm.toLinearMap) 0

/-- The part of `s_x` outside of the centre of the ball: `q ↦ c θ_x⁻¹ q`. -/
def outerTangentMap (e : E → Y) {θ : ∀ x : punctured e, TangentSpace 𝓘(ℝ, E) x × V →ₗ[ℝ] W}
    (hθ : IsFraming θ) : Y → W →ₗ[ℝ] E × V :=
  extend (Subtype.val : punctured e → Y) (fun x ↦ outerCutoff e x •
    ((show E →L[ℝ] E from
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Subtype.val : punctured e → Y) x).toLinearMap.prodMap .id) ∘ₗ
        (LinearEquiv.ofBijective (θ x) (hθ.1 x)).symm.toLinearMap) 0

section Continuity

variable {he : IsOpenEmbedding e}

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
theorem continuous_innerTangentMap (he : IsOpenEmbedding e)
    (hd : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ e) (L₀ : (E × V) ≃ₗ[ℝ] W) (p : W) :
    haveI : IsManifold 𝓘(ℝ, E) 1 Y := .of_le (n := ∞) (by simp)
    Continuous fun x ↦ ((⟨x, (innerTangentMap e L₀ x p).1⟩ : TangentBundle 𝓘(ℝ, E) Y),
      (innerTangentMap e L₀ x p).2) := by
  have : IsManifold 𝓘(ℝ, E) 1 Y := .of_le (n := ∞) (by simp)
  have hh := isOpenEmbedding_halfBall he
  refine continuous_iff_continuousAt.2 fun x ↦ ?_
  by_cases hx : x ∈ range (halfBall e)
  · obtain ⟨v, rfl⟩ := hx
    refine hh.continuousAt_iff.1 (Continuous.continuousAt ?_)
    have h1 : ∀ v : E, innerTangentMap e L₀ (halfBall e v) p = ((1 - cutoff v) •
        (show E →L[ℝ] E from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e ((1 / 2 : ℝ) • v)) (L₀.symm p).1,
          (1 - cutoff v) • (L₀.symm p).2) := fun v ↦
      congrArg (fun F : W →ₗ[ℝ] E × V ↦ F p) (hh.injective.extend_apply _ _ v)
    have h2 : Continuous fun v : E ↦ tangentMap 𝓘(ℝ, E) 𝓘(ℝ, E) e
        ⟨(1 / 2 : ℝ) • v, (1 - cutoff v) • (L₀.symm p).1⟩ :=
      (hd.contMDiff.continuous_tangentMap (by simp)).comp
        ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, E) (H := E)).symm.continuous.comp
          ((continuous_const.smul continuous_id).prodMk
            ((continuous_const.sub continuous_cutoff).smul continuous_const)))
    have h3 : Continuous fun v : E ↦ (1 - cutoff v) • (L₀.symm p).2 :=
      (continuous_const.sub continuous_cutoff).smul continuous_const
    refine (h2.prodMk h3).congr fun v ↦ ?_
    change _ = ((⟨halfBall e v, (innerTangentMap e L₀ (halfBall e v) p).1⟩ :
      TangentBundle 𝓘(ℝ, E) Y), (innerTangentMap e L₀ (halfBall e v) p).2)
    rw [h1]
    refine Prod.ext (congrArg (TotalSpace.mk (halfBall e v)) ?_) rfl
    exact (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e ((1 / 2 : ℝ) • v)).map_smul _ _
  · have h0 : ∀ᶠ y in 𝓝 x, y ∉ halfBall e '' closedBall 0 1 :=
      ((isCompact_closedBall (0 : E) 1).image hh.continuous).isClosed.isOpen_compl.mem_nhds
        fun ⟨v, _, hv⟩ ↦ hx ⟨v, hv⟩
    have h1 : ∀ᶠ y in 𝓝 x, innerTangentMap e L₀ y p = 0 := by
      filter_upwards [h0] with y hy
      by_cases hy' : ∃ v, halfBall e v = y
      · obtain ⟨v, rfl⟩ := hy'
        have h2 : 1 ≤ ‖v‖ := by
          by_contra h
          exact hy ⟨v, mem_closedBall_zero_iff.2 (not_le.1 h).le, rfl⟩
        rw [innerTangentMap, hh.injective.extend_apply, cutoff_eq_one h2, sub_self, zero_smul]
        rfl
      · rw [innerTangentMap, extend_apply' _ _ _ hy']
        rfl
    refine ContinuousAt.congr (f := fun y ↦ ((zeroSection E (TangentSpace 𝓘(ℝ, E)) y :
      TangentBundle 𝓘(ℝ, E) Y), (0 : V))) ?_ ?_
    · exact (contMDiff_zeroSection (n := 0) (IB := 𝓘(ℝ, E)) ℝ
        (TangentSpace 𝓘(ℝ, E) : Y → Type)).continuous.continuousAt.prodMk continuousAt_const
    · filter_upwards [h1] with y hy
      rw [hy]
      rfl

theorem continuous_outerTangentMap (he : IsOpenEmbedding e)
    {θ : ∀ x : punctured e, TangentSpace 𝓘(ℝ, E) x × V →ₗ[ℝ] W} (hθ : IsFraming θ) (q : W) :
    haveI : IsManifold 𝓘(ℝ, E) 1 Y := .of_le (n := ∞) (by simp)
    Continuous fun x ↦ ((⟨x, (outerTangentMap e hθ x q).1⟩ : TangentBundle 𝓘(ℝ, E) Y),
      (outerTangentMap e hθ x q).2) := by
  have : IsManifold 𝓘(ℝ, E) 1 Y := .of_le (n := ∞) (by simp)
  have hh := isOpenEmbedding_halfBall he
  have hi : IsOpenEmbedding (Subtype.val : punctured e → Y) :=
    (punctured e).isOpen.isOpenEmbedding_subtypeVal
  have hc := continuous_outerCutoff he
  refine continuous_iff_continuousAt.2 fun x ↦ ?_
  by_cases hx : x = e 0
  · have h0 : ∀ᶠ y in 𝓝 x, y ∈ halfBall e '' ball 0 (1 / 2) := by
      refine (hh.isOpenMap _ isOpen_ball).mem_nhds ⟨0, mem_ball_self (by norm_num), ?_⟩
      rw [halfBall, smul_zero, hx]
    have h1 : ∀ᶠ y in 𝓝 x, outerTangentMap e hθ y q = 0 := by
      filter_upwards [h0]
      rintro _ ⟨v, hv, rfl⟩
      by_cases hy : ∃ z : punctured e, (z : Y) = halfBall e v
      · obtain ⟨z, hz⟩ := hy
        rw [← hz, outerTangentMap, hi.injective.extend_apply, hz, outerCutoff,
          hh.injective.extend_apply, cutoff_eq_zero (mem_ball_zero_iff.1 hv).le, zero_smul]
        rfl
      · rw [outerTangentMap, extend_apply' _ _ _ hy]
        rfl
    refine ContinuousAt.congr (f := fun y ↦ ((zeroSection E (TangentSpace 𝓘(ℝ, E)) y :
      TangentBundle 𝓘(ℝ, E) Y), (0 : V))) ?_ ?_
    · exact (contMDiff_zeroSection (n := 0) (IB := 𝓘(ℝ, E)) ℝ
        (TangentSpace 𝓘(ℝ, E) : Y → Type)).continuous.continuousAt.prodMk continuousAt_const
    · filter_upwards [h1] with y hy
      rw [hy]
      rfl
  · obtain ⟨x, rfl⟩ : ∃ z : punctured e, (z : Y) = x := ⟨⟨x, hx⟩, rfl⟩
    refine hi.continuousAt_iff.1 (Continuous.continuousAt ?_)
    let Θ (z : punctured e) := (LinearEquiv.ofBijective (θ z) (hθ.1 z)).symm
    have h1 : ∀ z : punctured e, outerTangentMap e hθ z q = (outerCutoff e z •
        (show E →L[ℝ] E from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Subtype.val : punctured e → Y) z) (Θ z q).1,
          outerCutoff e z • (Θ z q).2) := fun z ↦
      congrArg (fun F : W →ₗ[ℝ] E × V ↦ F q) (hi.injective.extend_apply _ _ z)
    have h2 := hθ.continuous_symm.comp (continuous_id.prodMk
      ((hc.comp continuous_subtype_val).smul (continuous_const (y := q))))
    have h3 := ((isLocalDiffeomorph_subtype_val (U := punctured e) (I := 𝓘(ℝ, E))
      (n := ∞)).contMDiff.continuous_tangentMap (by simp)).comp (continuous_fst.comp h2)
    refine (h3.prodMk (continuous_snd.comp h2)).congr fun z ↦ ?_
    change ((⟨(z : Y), (show E →L[ℝ] E from
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Subtype.val : punctured e → Y) z)
      (Θ z (outerCutoff e z • q)).1⟩ : TangentBundle 𝓘(ℝ, E) Y), (Θ z (outerCutoff e z • q)).2) =
        ((⟨z, (outerTangentMap e hθ z q).1⟩ : TangentBundle 𝓘(ℝ, E) Y),
          (outerTangentMap e hθ z q).2)
    rw [h1, map_smul]
    refine Prod.ext (congrArg (TotalSpace.mk (z : Y)) ?_) rfl
    exact (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Subtype.val : punctured e → Y) z).map_smul _ _

end Continuity

section Fibres

omit [FiniteDimensional ℝ E] in
/-- The differential of a local diffeomorphism is bijective. -/
theorem bijective_mfderiv_of_isLocalDiffeomorph {M M' : Type} [TopologicalSpace M]
    [TopologicalSpace M'] [ChartedSpace E M] [ChartedSpace E M'] {f : M → M'}
    (hf : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ f) (x : M) :
    Bijective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f x) := by
  rw [← hf.mfderivToContinuousLinearEquiv_coe (by simp) x]
  exact ContinuousLinearEquiv.bijective _

/-- The differential of the inclusion of the punctured manifold. -/
def punctureDeriv (x : punctured e) : E →L[ℝ] E :=
  mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Subtype.val : punctured e → Y) x

/-- The differential of the ball. -/
def ballDeriv (e : E → Y) (v : E) : E →L[ℝ] E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e v

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
/-- The framing in the coordinates of the ball, in the tangent spaces of `Y`. -/
theorem IsBallComparison.symm_apply {he : IsOpenEmbedding e}
    (hd : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ e)
    {θ : ∀ x : punctured e, TangentSpace 𝓘(ℝ, E) x × V →ₗ[ℝ] W} (hθ : IsFraming θ)
    {L : nonzeroOpens E → (E × V) ≃ₗ[ℝ] W} (h : IsBallComparison he θ L) (v : nonzeroOpens E)
    (p : E × V) :
    (punctureDeriv (puncturedBall he v)
      ((LinearEquiv.ofBijective (θ (puncturedBall he v)) (hθ.1 _)).symm (L v p)).1,
      ((LinearEquiv.ofBijective (θ (puncturedBall he v)) (hθ.1 _)).symm (L v p)).2) =
      (ballDeriv e v p.1, p.2) := by
  have hE : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (Subtype.val : nonzeroOpens E → E) :=
    isLocalDiffeomorph_subtype_val
  have hX : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (Subtype.val : punctured e → Y) :=
    isLocalDiffeomorph_subtype_val
  have hj := isLocalDiffeomorph_puncturedBall he hd
  have hdf : ∀ {M M' : Type} [TopologicalSpace M] [TopologicalSpace M'] [ChartedSpace E M]
      [ChartedSpace E M'] {f : M → M'} (_ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ f) (x : M),
      MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) f x := fun hf x ↦ (hf x).mdifferentiableAt (by simp)
  obtain ⟨ξ, w⟩ := p
  obtain ⟨ζ, rfl⟩ := (bijective_mfderiv_of_isLocalDiffeomorph hE v).2 ξ
  have h1 : (LinearEquiv.ofBijective (θ (puncturedBall he v)) (hθ.1 _)).symm
      (L v (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Subtype.val : nonzeroOpens E → E) v ζ, w)) =
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (puncturedBall he) v ζ, w) := by
    rw [LinearEquiv.symm_apply_eq]
    exact h.apply_mfderiv v ζ w
  have h2 : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ((Subtype.val : punctured e → Y) ∘ puncturedBall he) v ζ : E) =
      punctureDeriv (puncturedBall he v)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (puncturedBall he) v ζ) := by
    rw [mfderiv_comp v (hdf hX _) (hdf hj v)]
    rfl
  have h3 : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (e ∘ (Subtype.val : nonzeroOpens E → E)) v ζ : E) =
      ballDeriv e v (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Subtype.val : nonzeroOpens E → E) v ζ) := by
    rw [mfderiv_comp v (hdf hd _) (hdf hE v)]
    rfl
  exact (congrArg (fun p : E × V ↦ (punctureDeriv (puncturedBall he v) p.1, p.2)) h1).trans
    (Prod.ext (h2.symm.trans h3) rfl)

variable {he : IsOpenEmbedding e}
  {θ : ∀ x : punctured e, TangentSpace 𝓘(ℝ, E) x × V →ₗ[ℝ] W} (hθ : IsFraming θ)
  {L : nonzeroOpens E → (E × V) ≃ₗ[ℝ] W}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
theorem outerTangentMap_apply (x : punctured e) (q : W) : outerTangentMap e hθ x q =
    outerCutoff e x • (punctureDeriv x ((LinearEquiv.ofBijective (θ x) (hθ.1 x)).symm q).1,
        ((LinearEquiv.ofBijective (θ x) (hθ.1 x)).symm q).2) :=
  congrArg (fun F : W →ₗ[ℝ] E × V ↦ F q) (Subtype.val_injective.extend_apply _ _ x)

include hθ in
/-- **The tangent bundle as a pull-back.** Let `γ(v) = L_{v/2} L₀⁻¹`. There is a family of linear
maps `s_x : W ⊕ W → T_x Y ⊕ V`, continuous in `x`, which is injective on the fibre over `v` of the
bundle with clutching map `γ` for `x = e(v / 2)`, and on `0 ⊕ W` if `x` is not in the ball. -/
theorem IsBallComparison.exists_tangentMap (hd : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ e)
    (h : IsBallComparison he θ L) (L₀ : (E × V) ≃ₗ[ℝ] W)
    {γ : C({v : E // v ≠ 0}, (W →L[ℝ] W)ˣ)}
    (hγ : ∀ v z, (γ v : W →L[ℝ] W) (L₀ z) =
      L ⟨(1 / 2 : ℝ) • (v : E), smul_ne_zero (by norm_num) v.2⟩ z) :
    haveI : IsManifold 𝓘(ℝ, E) 1 Y := .of_le (n := ∞) (by simp)
    ∃ s : ∀ x : Y, WithLp 2 (W × W) →ₗ[ℝ] TangentSpace 𝓘(ℝ, E) x × V,
      (∀ v z, s (halfBall e v) (clutchingFrame γ v z) = 0 → z = 0) ∧
      (∀ x ∉ range (halfBall e), ∀ w, w.fst = 0 → s x w = 0 → w = 0) ∧
      (∀ w, Continuous fun x ↦ (⟨x, (s x w).1⟩ : TangentBundle 𝓘(ℝ, E) Y)) ∧
      ∀ w, Continuous fun x ↦ (s x w).2 := by
  have : IsManifold 𝓘(ℝ, E) 1 Y := .of_le (n := ∞) (by simp)
  have hh := isOpenEmbedding_halfBall he
  let s (x : Y) : WithLp 2 (W × W) →ₗ[ℝ] E × V :=
    innerTangentMap e L₀ x ∘ₗ (WithLp.fstL 2 ℝ W W).toLinearMap +
      outerTangentMap e hθ x ∘ₗ (WithLp.sndL 2 ℝ W W).toLinearMap
  refine ⟨s, fun v z hz ↦ ?_, fun x hx w hw hz ↦ ?_, fun w ↦ ?_, fun w ↦ ?_⟩
  · let D : E × V → E × V := fun p ↦ (ballDeriv e ((1 / 2 : ℝ) • v) p.1, p.2)
    have hD : ∀ p, D p = 0 → p = 0 := fun p hp ↦ Prod.ext
      ((injective_iff_map_eq_zero _).1 (bijective_mfderiv_of_isLocalDiffeomorph hd _).1 p.1
        (congrArg Prod.fst hp)) (congrArg (fun p ↦ p.2) hp)
    have h1 : innerTangentMap e L₀ (halfBall e v) ((1 - cutoff v) • z) =
        ((1 - cutoff v) * (1 - cutoff v)) • D (L₀.symm z) := by
      rw [map_smul, mul_smul]
      exact congrArg (fun p ↦ (1 - cutoff v) • p)
        (congrArg (fun F : W →ₗ[ℝ] E × V ↦ F z) (hh.injective.extend_apply _ _ v))
    have h2 : outerTangentMap e hθ (halfBall e v) (cutoffClutching γ v z) =
        (cutoff v * cutoff v) • D (L₀.symm z) := by
      by_cases hv : v = 0
      · have h0 : ‖v‖ ≤ 1 / 2 := by rw [hv]; norm_num
        rw [cutoffClutching_eq_zero γ h0, cutoff_eq_zero h0, mul_zero, zero_smul]
        exact map_zero _
      · let v' : nonzeroOpens E := ⟨(1 / 2 : ℝ) • v, smul_ne_zero (by norm_num) hv⟩
        have h3 : outerCutoff e (halfBall e v) = cutoff v := hh.injective.extend_apply _ _ v
        have h4 : (γ ⟨v, hv⟩ : W →L[ℝ] W) z = L v' (L₀.symm z) := by
          rw [← hγ ⟨v, hv⟩ (L₀.symm z), LinearEquiv.apply_symm_apply]
        rw [cutoffClutching_apply γ hv]
        change outerTangentMap e hθ (halfBall e v) (cutoff v • (γ ⟨v, hv⟩ : W →L[ℝ] W) z) = _
        rw [map_smul, h4, mul_smul]
        refine congrArg (cutoff v • ·) ((outerTangentMap_apply hθ (puncturedBall he v') _).trans ?_)
        rw [h.symm_apply hd hθ v' (L₀.symm z)]
        exact congrArg (· • D (L₀.symm z)) h3
    have h5 : ((1 - cutoff v) * (1 - cutoff v) + cutoff v * cutoff v) • D (L₀.symm z) = 0 := by
      rw [add_smul, ← h1, ← h2]
      exact hz
    have h6 : (1 - cutoff v) * (1 - cutoff v) + cutoff v * cutoff v ≠ 0 := by
      nlinarith [sq_nonneg (2 * cutoff v - 1)]
    exact L₀.symm.map_eq_zero_iff.1 (hD _ ((smul_eq_zero.1 h5).resolve_left h6))
  · have hx' : ¬∃ v, halfBall e v = x := hx
    have hx₀ : x ≠ e 0 := fun h ↦ hx ⟨0, by rw [halfBall, smul_zero, h]⟩
    have h1 : outerCutoff e x = 1 := extend_apply' _ _ _ hx'
    have h2 := outerTangentMap_apply hθ ⟨x, hx₀⟩ w.snd
    replace hz : innerTangentMap e L₀ x w.fst + outerTangentMap e hθ x w.snd = 0 := hz
    rw [hw, map_zero, zero_add] at hz
    rw [show ((⟨x, hx₀⟩ : punctured e) : Y) = x from rfl, h1, one_smul, hz] at h2
    have h3 : (LinearEquiv.ofBijective (θ ⟨x, hx₀⟩) (hθ.1 _)).symm w.snd = 0 := Prod.ext
      ((injective_iff_map_eq_zero _).1 (bijective_mfderiv_of_isLocalDiffeomorph
        (isLocalDiffeomorph_subtype_val (U := punctured e)) _).1 _ (congrArg Prod.fst h2).symm)
      (congrArg (fun p ↦ p.2) h2).symm
    exact (WithLp.equiv 2 (W × W)).injective (Prod.ext hw ((LinearEquiv.map_eq_zero_iff _).1 h3))
  · have h1 := (contMDiff_zero_iff (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E).prod 𝓘(ℝ, E))).2
      (continuous_fst.comp (continuous_innerTangentMap he hd L₀ w.fst))
    have h2 := (contMDiff_zero_iff (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E).prod 𝓘(ℝ, E))).2
      (continuous_fst.comp (continuous_outerTangentMap he hθ w.snd))
    have h3 := fun x ↦ (h1 x).add_section (h2 x)
    exact contMDiff_zero_iff.1 h3
  · have h1 := continuous_snd.comp (continuous_innerTangentMap he hd L₀ w.fst)
    have h2 := continuous_snd.comp (continuous_outerTangentMap he hθ w.snd)
    exact h1.add h2

end Fibres

end TopComb

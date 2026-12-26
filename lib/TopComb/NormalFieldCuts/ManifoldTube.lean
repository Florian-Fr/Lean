module

public import TopComb.NormalFieldCuts.OrthogonalRetraction
public import TopComb.NormalFieldCuts.AdaptedFunctions
public import TopComb.OddFunctionTubes.InvolutionCut

/-!
# Tubes of the critical zeros of an odd function on a manifold

Let `T` be a smooth involution of the manifold `X` without boundary and `f` a smooth function with
`f ∘ T = -f` whose critical points on the fixed set form a compact set `Y`, with `f = ⟨h, k⟩` near
`Y` as in `TopComb.NormalFieldCuts.IsOddPair`.

* `TopComb.NormalFieldCuts.IsCriticalPair`: the conditions on `f`, `h`, `k` and `Y`;
* `TopComb.NormalFieldCuts.exists_tubeModel`: for an equivariant embedding `θ` of `X` in a Euclidean
  space they give the hypotheses of `TopComb.OddFunctionTubes.TubeModel` for `θ(Y)`;
* `TopComb.NormalFieldCuts.exists_isNormalTube`: a tube of `Y` over the pairs of normal vectors in
  which `4 f = |w|² - |u|²`;
* `TopComb.NormalFieldCuts.IsNormalTube.isTubeOf`: it is a tube in the sense of
  `TopComb.OddFunctionTubes.IsTubeOf`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Manifold Module TauCeti TopComb.OddFunctionTubes

open scoped ContDiff InnerProductSpace

namespace TopComb.NormalFieldCuts

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H₀ : Type*} [TopologicalSpace H₀]
  (I : ModelWithCorners ℝ E H₀) {X : Type*} [TopologicalSpace X] [ChartedSpace H₀ X]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {V₁ : Type*} [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁]

/-- **Critical points of an odd function on the fixed set.** The set `Y` of the critical points of
`f` on the fixed set `F` of `T` is compact, near `Y` the function is `⟨h, k⟩` with `h = k = 0` on
`Y`, `k ∘ T = -k`, and the form `⟨dh(v), dk(w)⟩`, `v` tangent to `F` and `w` normal to `F`, is not
degenerate in `w`. -/
structure IsCriticalPair (T : X → X) (f : X → ℝ) (h k : X → V₁) (Y : Set X) : Prop where
  isCompact : IsCompact Y
  contMDiff : ContMDiff I 𝓘(ℝ, ℝ) ∞ f
  odd : ∀ x, f (T x) = -f x
  mem_iff : ∀ x, x ∈ Y ↔ T x = x ∧ mvfderiv I f x = 0
  contMDiff_fst : ContMDiff I 𝓘(ℝ, V₁) ∞ h
  contMDiff_snd : ContMDiff I 𝓘(ℝ, V₁) ∞ k
  fst_eq_zero : ∀ y ∈ Y, h y = 0
  snd_invol : ∀ x, k (T x) = -k x
  eventually_eq : ∀ y ∈ Y, ∀ᶠ x in 𝓝 y, f x = ⟪h x, k x⟫_ℝ
  nondegenerate : ∀ y ∈ Y, ∀ w : TangentSpace I y, (mfderiv I I T y w : E) = -(w : E) →
    (∀ v : TangentSpace I y, (mfderiv I I T y v : E) = v →
      ⟪mvfderiv I h y v, mvfderiv I k y w⟫_ℝ = 0) → w = 0

variable {I} {T : X → X} {σ : V →L[ℝ] V} {θ : X → V} {O : Set V} {r : V → X} {f : X → ℝ}
  {h k : X → V₁} {Y : Set X}

namespace IsCriticalPair

theorem snd_eq_zero (hC : IsCriticalPair I T f h k Y) {y : X} (hy : T y = y) : k y = 0 := by
  have h1 := hC.snd_invol y
  rw [hy] at h1
  exact eq_zero_of_eq_neg h1

/-- The derivative of `k` is zero on the tangent space of the fixed set. -/
theorem mvfderiv_snd (hC : IsCriticalPair I T f h k Y) (hsm : ContMDiff I I ∞ T) {y : X}
    (hy : T y = y) {v : TangentSpace I y} (hv : (mfderiv I I T y v : E) = v) :
    mvfderiv I k y v = 0 := by
  have h1 := mvfderiv_comp_apply_of_eq y ((hC.contMDiff_snd y).mdifferentiableAt (n := ∞) (by simp))
    ((hsm y).mdifferentiableAt (n := ∞) (by simp)) hy v
  have h2 : k ∘ T = -k := funext hC.snd_invol
  rw [h2, mvfderiv_neg] at h1
  have h3 : mvfderiv I k y (mfderiv I I T y v : E) = mvfderiv I k y v := congrArg _ hv
  exact eq_zero_of_eq_neg (h3.symm.trans h1.symm)

end IsCriticalPair

variable [FiniteDimensional ℝ V]

/-- **The model of the critical points** in the Euclidean space `V`: the function `f ∘ r` near
`θ(Y)`, extended to a smooth odd function on `V`. -/
theorem exists_tubeModel [FiniteDimensional ℝ E] (hC : IsCriticalPair I T f h k Y)
    (hsm : ContMDiff I I ∞ T) (hσ : ∀ v, σ (σ v) = v) (hσi : ∀ a b, ⟪σ a, σ b⟫_ℝ = ⟪a, b⟫_ℝ)
    (hθ : ContMDiff I 𝓘(ℝ, V) ∞ θ) (hθi : ∀ x, Function.Injective (mvfderiv I θ x))
    (hθT : ∀ x, θ (T x) = σ (θ x)) (hr : IsOrthogonalRetraction I T σ θ O r) :
    ∃ g : V → ℝ, TubeModel σ (θ ∘ r) g (θ '' Y) ∧ ∀ y ∈ Y, ∀ᶠ v in 𝓝 (θ y), g v = f (r v) := by
  have hYc := hC.isCompact.image hθ.continuous
  have hO : ∀ y ∈ Y, ∀ᶠ v in 𝓝 (θ y), v ∈ O := fun y _ => hr.isOpen.mem_nhds (hr.apply_mem y)
  have hfr : ∀ v ∈ O, ContDiffAt ℝ ∞ (f ∘ r) v := fun v hv => hr.contDiffAt_comp hC.contMDiff hv
  obtain ⟨l, hl, hlr⟩ := exists_contDiff_eq_near_compact hYc hr.isOpen
    (by rintro _ ⟨y, -, rfl⟩; exact hr.apply_mem y) hfr
  let g : V → ℝ := fun v => (1 / 2 : ℝ) * (l v - l (σ v))
  have hg : ContDiff ℝ ∞ g := contDiff_const.mul (hl.sub (hl.comp σ.contDiff))
  have hσθ : ∀ y ∈ Y, σ (θ y) = θ y := fun y hy => by rw [← hθT, ((hC.mem_iff y).1 hy).1]
  have hσc : ∀ y ∈ Y, Tendsto σ (𝓝 (θ y)) (𝓝 (θ y)) := fun y hy => by
    have := σ.continuous.tendsto (θ y)
    rwa [hσθ y hy] at this
  have hgr : ∀ y ∈ Y, ∀ᶠ v in 𝓝 (θ y), g v = f (r v) := fun y hy => by
    filter_upwards [hlr _ ⟨y, hy, rfl⟩, (hσc y hy).eventually (hlr _ ⟨y, hy, rfl⟩), hO y hy] with
      v h4 h5 h6
    change (1 / 2 : ℝ) * (l v - l (σ v)) = _
    rw [h4, h5, Function.comp_apply, Function.comp_apply, hr.retr_invol v h6, hC.odd]
    ring
  have hrc : ∀ y ∈ Y, Tendsto r (𝓝 (θ y)) (𝓝 y) := fun y _ => by
    have h1 := (hr.contMDiffAt (hr.apply_mem y)).continuousAt.tendsto
    rwa [hr.retr_apply] at h1
  -- the differential
  have hdg : ∀ y ∈ Y, ∀ᶠ v in 𝓝 (θ y), θ (r v) = v →
      (fderiv ℝ g v = 0 ↔ mvfderiv I f (r v) = 0) := fun y hy => by
    filter_upwards [(hgr y hy).eventually_nhds, hO y hy] with v h1 h2 h3
    have h4 : fderiv ℝ g v = fderiv ℝ (f ∘ r) (θ (r v)) := by
      rw [h3]
      exact Filter.EventuallyEq.fderiv_eq h1
    rw [h4]
    refine ⟨fun h5 => ContinuousLinearMap.ext fun u => ?_, fun h5 => ?_⟩
    · rw [← hr.fderiv_comp_apply hC.contMDiff hθ, h5]
      rfl
    · have h6 := ((hC.contMDiff _).mdifferentiableAt (n := ∞) (by simp)).hasMFDerivAt.comp
        (θ (r v)) ((hr.contMDiffAt (hr.apply_mem (r v))).mdifferentiableAt (n := ∞)
          (by simp)).hasMFDerivAt
      have h7 : ∀ z, z = r v → ∀ u : E, (mfderiv I 𝓘(ℝ, ℝ) f z u : ℝ) = 0 := by
        rintro z rfl u
        exact DFunLike.congr_fun h5 u
      refine ContinuousLinearMap.ext fun a => ?_
      have h8 := h6.mfderiv
      rw [mfderiv_eq_fderiv] at h8
      exact (DFunLike.congr_fun h8 a).trans (h7 _ (hr.retr_apply _) _)
  refine ⟨g, ⟨hσ, hσi, hYc, ?_, ?_, ?_, ?_, hg, ?_, ?_, ?_, ?_⟩, hgr⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact (hO y hy).mono fun v hv => hr.contDiffAt_comp hθ hv
  · rintro _ ⟨y, hy, rfl⟩
    exact .of_forall fun v => congrArg θ (hr.retr_apply (r v))
  · rintro _ ⟨y, hy, rfl⟩
    exact (hO y hy).mono fun v hv => (congrArg θ (hr.retr_invol v hv)).trans (hθT _)
  · rintro _ ⟨y, hy, rfl⟩
    refine .of_forall fun v hv a b => ?_
    have h1 := hr.inner_fderiv hθ (r v) a b
    have hv' : θ (r v) = v := hv
    rwa [hv'] at h1
  · intro v
    change (1 / 2 : ℝ) * (l (σ v) - l (σ (σ v))) = -((1 / 2 : ℝ) * _)
    rw [hσ]
    ring
  · rintro _ ⟨y, hy, rfl⟩
    have h1 : Tendsto (θ ∘ r) (𝓝 (θ y)) (𝓝 (θ y)) := (hθ.continuous.tendsto y).comp (hrc y hy)
    filter_upwards [h1.eventually (hgr y hy), hgr y hy] with v h2 h3
    rw [h2, h3]
    exact congrArg f (hr.retr_apply (r v))
  · rintro _ ⟨y, hy, rfl⟩
    filter_upwards [hdg y hy] with v h1
    constructor
    · rintro ⟨x, hx, rfl⟩
      have h2 : θ (r (θ x)) = θ x := congrArg θ (hr.retr_apply x)
      refine ⟨h2, hσθ x hx, (h1 h2).2 ?_⟩
      rw [hr.retr_apply]
      exact ((hC.mem_iff x).1 hx).2
    · rintro ⟨h2, h3, h4⟩
      have h2' : θ (r v) = v := h2
      refine ⟨r v, (hC.mem_iff _).2 ⟨?_, (h1 h2').1 h4⟩, h2'⟩
      rw [← hr.retr_apply (T (r v)), hθT, h2', h3]
  · rintro _ ⟨y, hy, rfl⟩ a h1 h2 h3
    have hTy := ((hC.mem_iff y).1 hy).1
    obtain ⟨w, hw⟩ := hr.exists_fderiv_eq hθ y a
    rw [h1] at hw
    -- `w` is normal
    have h4 : (mfderiv I I T y w : E) = -(w : E) := by
      refine hθi y ?_
      have h5 := mvfderiv_comp_apply_of_eq y ((hθ y).mdifferentiableAt (n := ∞) (by simp))
        ((hsm y).mdifferentiableAt (n := ∞) (by simp)) hTy w
      have h6 := σ.mvfderiv_comp_apply ((hθ y).mdifferentiableAt (n := ∞) (by simp)) w
      have h7 : θ ∘ T = σ ∘ θ := funext hθT
      rw [h7] at h5
      have h8 : mvfderiv I θ y (-(w : E)) = -mvfderiv I θ y w := map_neg (mvfderiv I θ y) w
      rw [h8, ← hw, ← h2, hw]
      exact h5.symm.trans h6
    have h5 : w = 0 := by
      refine hC.nondegenerate y hy w h4 fun v hv => ?_
      -- the Hessian on `(w, v)`
      have hH := hr.contDiffAt_comp hC.contMDiff_fst (hr.apply_mem y)
      have hK := hr.contDiffAt_comp hC.contMDiff_snd (hr.apply_mem y)
      let b : V := mvfderiv I θ y v
      have hgH : g =ᶠ[𝓝 (θ y)] fun v => ⟪(h ∘ r) v, (k ∘ r) v⟫_ℝ := by
        filter_upwards [hgr y hy, (hrc y hy).eventually (hC.eventually_eq y hy)] with v h6 h7
        exact h6.trans h7
      have h6 : (fun v => fderiv ℝ g v b) =ᶠ[𝓝 (θ y)] fun v =>
          ⟪(h ∘ r) v, fderiv ℝ (k ∘ r) v b⟫_ℝ + ⟪fderiv ℝ (h ∘ r) v b, (k ∘ r) v⟫_ℝ := by
        filter_upwards [hgH.eventuallyEq_nhds, hO y hy] with v h7 h8
        rw [h7.fderiv_eq]
        exact fderiv_inner_apply ℝ
          ((hr.contDiffAt_comp hC.contMDiff_fst h8).differentiableAt (by simp))
          ((hr.contDiffAt_comp hC.contMDiff_snd h8).differentiableAt (by simp)) b
      have hH' : DifferentiableAt ℝ (fun v => fderiv ℝ (h ∘ r) v b) (θ y) :=
        ((hH.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)).clm_apply
          (differentiableAt_const _)
      have hK' : DifferentiableAt ℝ (fun v => fderiv ℝ (k ∘ r) v b) (θ y) :=
        ((hK.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)).clm_apply
          (differentiableAt_const _)
      have hHd := hH.differentiableAt (by simp)
      have hKd := hK.differentiableAt (by simp)
      have h7 : fderiv ℝ (fderiv ℝ g) (θ y) a b = fderiv ℝ (fun v => fderiv ℝ g v b) (θ y) a := by
        have h8 := (((hg.fderiv_right (m := 1) (by simp)).differentiable (by simp)
          (θ y)).hasFDerivAt.clm_apply (hasFDerivAt_const b (θ y))).fderiv
        rw [h8]
        simp
      have h0 : (h ∘ r) (θ y) = 0 := (congrArg h (hr.retr_apply y)).trans (hC.fst_eq_zero y hy)
      have k0 : (k ∘ r) (θ y) = 0 := (congrArg k (hr.retr_apply y)).trans (hC.snd_eq_zero hTy)
      rw [h3, h6.fderiv_eq, fderiv_fun_add (hHd.inner ℝ hK') (hH'.inner ℝ hKd),
        add_apply, fderiv_inner_apply ℝ hHd hK', fderiv_inner_apply ℝ hH' hKd,
        h0, k0, inner_zero_left, inner_zero_right, hw, hr.fderiv_comp_apply hC.contMDiff_fst hθ,
        hr.fderiv_comp_apply hC.contMDiff_snd hθ, hr.fderiv_comp_apply hC.contMDiff_snd hθ,
        hr.fderiv_comp_apply hC.contMDiff_fst hθ, hC.mvfderiv_snd hsm hTy hv, inner_zero_right,
        zero_add, zero_add, add_zero] at h7
      exact h7.symm
    rw [hw, h5, map_zero]

/-! ### The tube -/

variable (I) in
/-- **Tubes of the critical points**: `e` maps the ball bundle `{|u|² + |w|² < ρ²}` over `θ(Y)`
homeomorphically onto an open subset of `X`, with smooth inverse `H`; it carries the zero section to
`Y` and the exchange of `u` and `w` to `T`, and `4 f = |w|² - |u|²`. -/
structure IsNormalTube (T : X → X) (f : X → ℝ) (θ : X → V) (Y : Set X) (Q : V → V →L[ℝ] V)
    (ρ : ℝ) (e : totalSpace (θ '' Y) Q → X) (H : X → V × V × V) : Prop where
  pos : 0 < ρ
  continuousOn : ContinuousOn e (ballBundle _ _ ρ)
  isOpen_image : ∀ O ⊆ ballBundle _ _ ρ, IsOpen O → IsOpen (e '' O)
  left_inv : ∀ p ∈ ballBundle _ _ ρ, H (e p) = p
  smooth_inv : ContMDiffOn I 𝓘(ℝ, V × V × V) ∞ H (e '' ballBundle _ _ ρ)
  smooth : SmoothOnSubset (fun p => θ (e p)) (ballBundle _ _ ρ)
  apply_zero : ∀ y, θ (e (zeroTotal y)) = y
  apply_swap : ∀ p ∈ ballBundle _ _ ρ, e (swapTotal p) = T (e p)
  apply_eq : ∀ p ∈ ballBundle _ _ ρ, f (e p) = (‖p.1.2.2‖ ^ 2 - ‖p.1.2.1‖ ^ 2) / 4

/-- **Existence of tubes** of the critical points on the fixed set. The fibres are the images of
the normal spaces of the fixed set under `dθ`. -/
theorem exists_isNormalTube [FiniteDimensional ℝ E] (hC : IsCriticalPair I T f h k Y)
    (hsm : ContMDiff I I ∞ T) (hσ : ∀ v, σ (σ v) = v) (hσi : ∀ a b, ⟪σ a, σ b⟫_ℝ = ⟪a, b⟫_ℝ)
    (hθ : ContMDiff I 𝓘(ℝ, V) ∞ θ) (hθi : ∀ x, Function.Injective (mvfderiv I θ x))
    (hθT : ∀ x, θ (T x) = σ (θ x)) (hr : IsOrthogonalRetraction I T σ θ O r) :
    ContinuousOn (normalProj σ (θ ∘ r)) (θ '' Y) ∧
      ∃ ρ e H, IsNormalTube I T f θ Y (normalProj σ (θ ∘ r)) ρ e H := by
  obtain ⟨g, M, hg⟩ := exists_tubeModel hC hsm hσ hσi hθ hθi hθT hr
  refine ⟨M.continuousOn_normalProj, ?_⟩
  obtain ⟨ρ₁, hρ₁, e, H, he, he0, heσ, heg⟩ := M.exists_normalForm
  let e' : totalSpace (θ '' Y) (normalProj σ (θ ∘ r)) → X := fun p => r (e p)
  have hθe : ∀ p, θ (e' p) = e p := fun p => (e p).2
  have hO : ∀ p, (e p : V) ∈ O := fun p => hθe p ▸ hr.apply_mem _
  have he'c : ContinuousOn e' (ballBundle _ _ ρ₁) :=
    hr.contMDiffOn.continuousOn.comp he.smooth.continuousOn fun p _ => hO p
  let D : Set V := {v | ∀ᶠ z in 𝓝 v, g z = f (r z)}
  have hD : IsOpen D := isOpen_setOfPred_eventually_nhds
  obtain ⟨ρ, hρ, h2⟩ := exists_ballBundle_subset M.isCompact M.continuousOn_normalProj
    (he.smooth.continuousOn.isOpen_inter_preimage (isOpen_ballBundle ρ₁) hD) fun y =>
      ⟨zeroTotal_mem_ballBundle y hρ₁, by
        rw [mem_preimage, he0]
        obtain ⟨y, z, hz, rfl⟩ := y
        exact hg z hz⟩
  have h3 : ballBundle _ _ ρ ⊆ ballBundle _ _ ρ₁ := fun p hp => (h2 hp).1
  refine ⟨ρ, e', H ∘ θ, hρ, he'c.mono h3, fun O' hO' hOo => ?_, fun p hp => ?_, ?_,
    (funext hθe : (fun p => θ (e' p)) = fun p => (e p : V)) ▸ he.smooth.mono h3,
    fun y => (hθe _).trans (he0 y), fun p hp => ?_, fun p hp => ?_⟩
  · obtain ⟨G, hG, hGO⟩ := isOpen_induced_iff.1 (he.isOpen_image O' (hO'.trans h3) hOo)
    have h4 : e' '' O' = θ ⁻¹' G := by
      ext x
      constructor
      · rintro ⟨p, hp, rfl⟩
        have h5 : e p ∈ (Subtype.val ⁻¹' G : Set {v | (θ ∘ r) v = v}) := by
          rw [hGO]
          exact ⟨p, hp, rfl⟩
        rw [mem_preimage, hθe]
        exact h5
      · intro h6
        have h7 : (⟨θ x, congrArg θ (hr.retr_apply x)⟩ : {v | (θ ∘ r) v = v}) ∈
          Subtype.val ⁻¹' G := h6
        rw [hGO] at h7
        obtain ⟨p, hp, hpx⟩ := h7
        refine ⟨p, hp, ?_⟩
        change r (e p) = x
        rw [hpx]
        exact hr.retr_apply x
    rw [h4]
    exact hG.preimage hθ.continuous
  · exact (congrArg H (hθe p)).trans (he.left_inv p (h3 hp))
  · refine (he.smooth_inv.contMDiffOn).comp hθ.contMDiffOn ?_
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨_, ⟨p, h3 hp, rfl⟩, (hθe p).symm⟩
  · change r (e (swapTotal p)) = T (r (e p))
    rw [heσ p (h3 hp), hr.retr_invol _ (hO p)]
  · rw [← heg p (h3 hp)]
    exact ((h2 hp).2 : (e p : V) ∈ D).self_of_nhds.symm

/-- **The tube in the sense of** `TopComb.OddFunctionTubes.IsTubeOf`, for the disk bundles of a
smaller radius. -/
theorem IsNormalTube.isTubeOf {Q : V → V →L[ℝ] V} {ρ : ℝ} {e : totalSpace (θ '' Y) Q → X}
    {H : X → V × V × V} (he : IsNormalTube I T f θ Y Q ρ e H) (hY : IsCompact (θ '' Y))
    (hQ : ContinuousOn Q (θ '' Y)) {S : ℝ} (hS : 0 < S) (hSρ : 4 * S ≤ ρ ^ 2) :
    IsTubeOf T f fstSq sndSq shrinkTotal swapTotal e S where
  pos := hS
  continuous_fst := by unfold fstSq; fun_prop
  continuous_snd := by unfold sndSq; fun_prop
  fst_nonneg _ := sq_nonneg _
  snd_nonneg _ := sq_nonneg _
  continuous_contract := by unfold shrinkTotal; fun_prop
  contract_zero p := Subtype.ext (Prod.ext rfl (Prod.ext rfl
    (show (1 - (0 : ℝ)) • p.1.2.2 = p.1.2.2 by rw [sub_zero, one_smul])))
  fst_contract _ _ := rfl
  snd_contract t p := by
    change ‖(1 - t) • p.1.2.2‖ ^ 2 = (1 - t) ^ 2 * ‖p.1.2.2‖ ^ 2
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  fst_swap _ := rfl
  snd_swap _ := rfl
  isCompact_le c := isCompact_diskBundle hY hQ c
  continuousOn := he.continuousOn.mono fun p (hp : normSqTotal p < 4 * S) =>
    (hp.trans_le hSρ : normSqTotal p < ρ ^ 2)
  injOn p hp q hq hpq := by
    have h1 := he.left_inv p (LT.lt.trans_le hp hSρ)
    have h2 := he.left_inv q (LT.lt.trans_le hq hSρ)
    exact Subtype.ext (h1.symm.trans ((congrArg H hpq).trans h2))
  isOpen_image O hO := he.isOpen_image O fun p hp => LT.lt.trans_le (hO hp) hSρ
  apply_swap p hp := he.apply_swap p (LT.lt.trans_le hp hSρ)
  apply_eq p hp := he.apply_eq p (LT.lt.trans_le hp hSρ)

end TopComb.NormalFieldCuts

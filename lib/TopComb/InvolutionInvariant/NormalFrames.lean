module

public import TopComb.InvolutionInvariant.NormalOrientations
public import TopComb.NormalFieldCuts.FixedSetSections

@[expose] public section

/-!
# The orientation of the normal bundle of the zeros of a normal field

Let `θ : X → V` be an equivariant embedding of a manifold with an involution. Over the stratum of
codimension `q` of the fixed set the bundle `ν ⊕ ν ⊕ η`, for the normal bundle `ν` of the fixed set
and the normal bundle `η` of `θ`, has an orientation if `X` is oriented, also if `ν` is not
orientable: the frames `(k, k, l)`, for a frame `k` of `ν_x` and a positive frame `l` of `η_x`, are
positive (`TopComb.InvolutionInvariant.isFrameOrientation_normalFrames`).
-/

noncomputable section

open Set Topology Filter Function TauCeti Module Manifold ContDiff
open TopComb.FramedManifolds TopComb.BaseBordism TopComb.InvolutionSignature
open TopComb.NormalFieldCuts TopComb.OddFunctionTubes

namespace TopComb.InvolutionInvariant

section Kernels

variable {E V F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] {M : V ≃L[ℝ] E × F} {d : E →L[ℝ] V} {l : F →L[ℝ] V}

/-- The second part of a frame with a determinant that is not zero is injective. -/
theorem injective_right_of_frameDet (h : frameDet M d l ≠ 0) : Injective l := fun v w hvw ↦ by
  have h₁ := (bijective_of_frameDet h).1 (a₁ := (0, v)) (a₂ := (0, w)) (by simp [hvw])
  exact congrArg Prod.snd h₁

/-- For a projection `D` onto the image of `d`, the vectors in the kernel of `D` are in the image of
`l`, for a frame `l` of the kernel. -/
theorem exists_eq_of_frameDet (h : frameDet M d l ≠ 0) {D : V →L[ℝ] V}
    (hd : ∀ u, D (d u) = d u) (hl : ∀ f, D (l f) = 0)
    {v : V} (hv : D v = 0) : ∃ f, l f = v := by
  obtain ⟨⟨u, f⟩, huf⟩ := (bijective_of_frameDet h).2 v
  have h₁ : d u + l f = v := huf
  have h₂ : d u = 0 := by
    have h₃ := congrArg D h₁
    rwa [map_add, hd, hl, add_zero, hv] at h₃
  exact ⟨f, by rw [← h₁, h₂, zero_add]⟩

/-- Two frames of the same sign differ by an automorphism with a positive determinant. -/
theorem det_pos_of_frameDet {a : ℝ} {C : F →L[ℝ] F} (h : 0 < a * frameDet M d l)
    (h' : 0 < a * frameDet M d (l ∘L C)) : 0 < C.det := by
  rw [frameDet_comp_right, ← mul_assoc] at h'
  exact (pos_iff_pos_of_mul_pos h').1 h

end Kernels

section Frames

variable {V F : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- Two injective maps with the same image differ by an automorphism. -/
theorem exists_comp_eq_of_range {κ κ' : F →L[ℝ] V} (hκ : Injective κ) (hκ' : Injective κ')
    (h : ∀ v, ∃ w, κ w = κ' v) : ∃ L : F →L[ℝ] F, L.det ≠ 0 ∧ κ ∘L L = κ' := by
  choose L hL using h
  let L' : F →ₗ[ℝ] F :=
    { toFun := L
      map_add' := fun a b ↦ hκ (by rw [hL, map_add, map_add, hL, hL])
      map_smul' := fun a b ↦ hκ (by rw [hL, map_smul, map_smul, hL, RingHom.id_apply]) }
  have hi : Injective L' := fun a b h ↦ hκ' (by
    rw [← hL, ← hL]
    exact congrArg κ h)
  exact ⟨LinearMap.toContinuousLinearMap L',
    (LinearEquiv.isUnit_det' (LinearEquiv.ofInjectiveEndo L' hi)).ne_zero,
    ContinuousLinearMap.ext hL⟩

omit [FiniteDimensional ℝ F] in
/-- An injective map to the fixed vectors of `N` is onto them if the dimensions agree. -/
theorem exists_eq_of_finrank [FiniteDimensional ℝ V] {N : V →L[ℝ] V} {k : F →L[ℝ] V}
    (hk : Injective k) (hN : ∀ v, N (k v) = k v)
    (h : finrank ℝ (OddFunctionTubes.fixedVectors N) = finrank ℝ F) {v : V} (hv : N v = v) :
    ∃ w, k w = v := by
  have h₁ : LinearMap.range (k : F →ₗ[ℝ] V) = OddFunctionTubes.fixedVectors N :=
    Submodule.eq_of_le_of_finrank_eq (by rintro _ ⟨w, rfl⟩; exact hN w)
      ((LinearMap.finrank_range_of_inj hk).trans h.symm)
  exact h₁.ge hv

variable {R G₀ : Type} [NormedAddCommGroup R] [NormedSpace ℝ R] [NormedAddCommGroup G₀]
  [NormedSpace ℝ G₀]

/-- **The frame** `(k, k, l)` of `ν ⊕ ν ⊕ η`. -/
def tripleFrame (J : G₀ ≃L[ℝ] R × R × F) (k : R →L[ℝ] V) (l : F →L[ℝ] V) : G₀ →L[ℝ] V × V × V :=
  (k.prodMap (k.prodMap l)) ∘L (J : G₀ →L[ℝ] R × R × F)

omit [FiniteDimensional ℝ F] in
theorem continuous_tripleFrame (J : G₀ ≃L[ℝ] R × R × F) :
    Continuous fun p : (R →L[ℝ] V) × (F →L[ℝ] V) ↦ tripleFrame J p.1 p.2 := by
  have h₁ : Continuous fun p : (R →L[ℝ] V) × (F →L[ℝ] V) ↦ p.1.prodMap p.2 :=
    (ContinuousLinearMap.prodMapL ℝ R V F V).continuous
  have h₂ : Continuous fun p : (R →L[ℝ] V) × (R × F →L[ℝ] V × V) ↦ p.1.prodMap p.2 :=
    (ContinuousLinearMap.prodMapL ℝ R V (R × F) (V × V)).continuous
  exact (h₂.comp (continuous_fst.prodMk h₁)).clm_comp continuous_const

omit [FiniteDimensional ℝ F] in
theorem injective_tripleFrame (J : G₀ ≃L[ℝ] R × R × F) {k : R →L[ℝ] V} {l : F →L[ℝ] V}
    (hk : Injective k) (hl : Injective l) : Injective (tripleFrame J k l) :=
  (hk.prodMap (hk.prodMap hl)).comp J.injective

/-- **The sign of a change of frames**: an automorphism `L` with `(k', k', l') = (k, k, l) ∘ L`, for
`l' = l ∘ B` with `det B > 0`, has a positive determinant. -/
theorem det_pos_of_tripleFrame [FiniteDimensional ℝ R] (J : G₀ ≃L[ℝ] R × R × F)
    {k : R →L[ℝ] V} {l : F →L[ℝ] V} (hk : Injective k) (hl : Injective l) {A : R →L[ℝ] R}
    {B : F →L[ℝ] F} (hA : A.det ≠ 0) (hB : 0 < B.det) {L : G₀ →L[ℝ] G₀}
    (h : tripleFrame J (k ∘L A) (l ∘L B) = tripleFrame J k l ∘L L) : 0 < L.det := by
  let D : R × R × F →ₗ[ℝ] R × R × F :=
    (A : R →ₗ[ℝ] R).prodMap ((A : R →ₗ[ℝ] R).prodMap (B : F →ₗ[ℝ] F))
  have hL : (L : G₀ →ₗ[ℝ] G₀) =
      (J.symm.toLinearEquiv : R × R × F →ₗ[ℝ] G₀) ∘ₗ D ∘ₗ
        (J.toLinearEquiv : G₀ →ₗ[ℝ] R × R × F) := by
    refine LinearMap.ext fun z ↦ injective_tripleFrame J hk hl ?_
    refine (congrArg (fun T : G₀ →L[ℝ] V × V × V ↦ T z) h).symm.trans ?_
    change ((k.prodMap (k.prodMap l)) (D (J z)) : V × V × V) =
      (k.prodMap (k.prodMap l)) (J (J.symm (D (J z))))
    rw [J.apply_symm_apply]
  change 0 < LinearMap.det (L : G₀ →ₗ[ℝ] G₀)
  have h₁ := LinearMap.det_conj D J.symm.toLinearEquiv
  have h₂ : LinearMap.det (L : G₀ →ₗ[ℝ] G₀) = LinearMap.det D := by
    rw [hL]
    exact h₁
  rw [h₂]
  refine (LinearMap.det_prodMap _ _).trans_gt ?_
  rw [LinearMap.det_prodMap, ← mul_assoc]
  exact mul_pos (mul_self_pos.2 hA) hB

end Frames

section Stratum

variable {E H X V F R G₀ B : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace X] [T2Space X] [ChartedSpace H X] [IsManifold I ∞ X] [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [NormedAddCommGroup R] [NormedSpace ℝ R] [FiniteDimensional ℝ R]
  [NormedAddCommGroup G₀] [InnerProductSpace ℝ G₀] [TopologicalSpace B] {n q : ℕ}
  {T : X → X} {σ : V →L[ℝ] V} {θ : X → V} {O : Set V} {r : V → X}

variable (I) in
/-- **The positive frames** of `ν_x ⊕ ν_x ⊕ η_x`: `a` is the sign of the orientations at `x`. -/
def normalFrames (σ : V →L[ℝ] V) (θ : X → V) (r : V → X) (J : G₀ ≃L[ℝ] R × R × F)
    (M : V ≃L[ℝ] E × F) (a : X → ℝ) (x : X) : Set (G₀ →L[ℝ] V × V × V) :=
  {κ | ∃ (k : R →L[ℝ] V) (l : F →L[ℝ] V), κ = tripleFrame J k l ∧ Injective k ∧
    (∀ v, normalProj σ (θ ∘ r) (θ x) (k v) = k v) ∧ (∀ v, fderiv ℝ (θ ∘ r) (θ x) (l v) = 0) ∧
      0 < a x * frameDet M (mvfderiv I θ x) l}

omit [T2Space X] [I.Boundaryless] [FiniteDimensional ℝ E] [FiniteDimensional ℝ V]
  [IsManifold I ∞ X] in
theorem continuousAt_normalProj_comp (hr : IsOrthogonalRetraction I T σ θ O r)
    (hθ : ContMDiff I 𝓘(ℝ, V) ∞ θ) (x : X) :
    ContinuousAt (fun x ↦ normalProj σ (θ ∘ r) (θ x)) x :=
  (contDiffAt_normalProj σ (hr.contDiffAt_retr hθ (hr.apply_mem x))).continuousAt.comp (f := θ)
    hθ.continuous.continuousAt

omit [T2Space X] [I.Boundaryless] [FiniteDimensional ℝ E] [FiniteDimensional ℝ V]
  [IsManifold I ∞ X] in
theorem continuousAt_fderiv_comp (hr : IsOrthogonalRetraction I T σ θ O r)
    (hθ : ContMDiff I 𝓘(ℝ, V) ∞ θ) (x : X) : ContinuousAt (fun x ↦ fderiv ℝ (θ ∘ r) (θ x)) x :=
  ((hr.contDiffAt_retr hθ (hr.apply_mem x)).fderiv_right (m := 0) (by simp)).continuousAt.comp
    (f := θ) hθ.continuous.continuousAt

omit [T2Space X] [I.Boundaryless] [FiniteDimensional ℝ E] [FiniteDimensional ℝ V]
  [IsManifold I ∞ X] in
/-- Near a frame of `ν` there are frames of `ν` at the points near its base point. -/
theorem eventually_exists_normal (hr : IsOrthogonalRetraction I T σ θ O r)
    (hθ : ContMDiff I 𝓘(ℝ, V) ∞ θ) (hθT : ∀ x, θ (T x) = σ (θ x)) (hσ : ∀ v, σ (σ v) = v) {x₀ : X}
    {k : R →L[ℝ] V} (hki : Injective k) (hk : ∀ v, normalProj σ (θ ∘ r) (θ x₀) (k v) = k v)
    {U : Set (R →L[ℝ] V)} (hU : U ∈ 𝓝 k) : ∀ᶠ x in 𝓝 x₀, T x = x → ∃ k' ∈ U, Injective k' ∧
      ∀ v, normalProj σ (θ ∘ r) (θ x) (k' v) = k' v := by
  have h₄ : Tendsto (fun x ↦ normalProj σ (θ ∘ r) (θ x) ∘L k) (𝓝 x₀) (𝓝 k) := by
    have h₅ := (continuousAt_normalProj_comp hr hθ x₀).clm_comp (continuousAt_const (y := k))
    have h₆ : normalProj σ (θ ∘ r) (θ x₀) ∘L k = k := ContinuousLinearMap.ext hk
    rwa [ContinuousAt, h₆] at h₅
  filter_upwards [h₄ hU, h₄ (ContinuousLinearMap.isOpen_injective.mem_nhds hki)] with x h₅ h₆ hx
  exact ⟨_, h₅, h₆, fun v ↦ hr.normalProj_idem hθ hθT hσ hx _⟩

omit [FiniteDimensional ℝ V] in
/-- Near a positive frame there are positive frames over the points near its base point. -/
theorem eventually_mem_normalFrames (hr : IsOrthogonalRetraction I T σ θ O r)
    (hθ : ContMDiff I 𝓘(ℝ, V) ∞ θ) (hθT : ∀ x, θ (T x) = σ (θ x)) (hσ : ∀ v, σ (σ v) = v)
    (J : G₀ ≃L[ℝ] R × R × F) (M : V ≃L[ℝ] E × F) {μ : ∀ x : X, PairH ℝ X {x}ᶜ n →ₗ[ℝ] ℝ}
    (hμ : IsOrientationFamily μ) (c : ℝ) (t : PairH ℝ E {0}ᶜ n) {x₀ : X}
    {k : R →L[ℝ] V} {l : F →L[ℝ] V} (hki : Injective k)
    (hk : ∀ v, normalProj σ (θ ∘ r) (θ x₀) (k v) = k v)
    (hl : ∀ v, fderiv ℝ (θ ∘ r) (θ x₀) (l v) = 0)
    (h : 0 < c * chartValue I (μ x₀) t * frameDet M (mvfderiv I θ x₀) l)
    {U : Set (G₀ →L[ℝ] V × V × V)} (hU : U ∈ 𝓝 (tripleFrame J k l)) :
    ∀ᶠ x in 𝓝 x₀, T x = x →
      ∃ κ ∈ normalFrames I σ θ r J M (fun x ↦ c * chartValue I (μ x) t) x, κ ∈ U := by
  have h₁ := (continuous_tripleFrame (V := V) J).continuousAt (x := (k, l)) hU
  obtain ⟨U₁, hU₁, U₂, hU₂, hUU⟩ := mem_nhds_prod_iff.1 h₁
  have h₃ := eventually_exists_frame hμ c t hθ (hr.fderiv_retr_idem hθ)
    (continuousAt_fderiv_comp hr hθ x₀) hl h hU₂
  filter_upwards [h₃, eventually_exists_normal hr hθ hθT hσ hki hk hU₁] with x hx hx' hT
  obtain ⟨l', hlU, hl', h'⟩ := hx
  obtain ⟨k', hkU, hki', hk'⟩ := hx' hT
  have h₂ : (k', l') ∈ U₁ ×ˢ U₂ := ⟨hkU, hlU⟩
  exact ⟨tripleFrame J k' l', ⟨k', l', rfl, hki', hk', hl', h'⟩, hUU h₂⟩

/-- **The orientation of** `ν ⊕ ν ⊕ η` over the stratum of codimension `q`. -/
theorem isFrameOrientation_normalFrames (hr : IsOrthogonalRetraction I T σ θ O r)
    (hθ : ContMDiff I 𝓘(ℝ, V) ∞ θ) (hθi : ∀ x, Injective (mvfderiv I θ x))
    (hθT : ∀ x, θ (T x) = σ (θ x)) (hσ : ∀ v, σ (σ v) = v) (hsm : ContMDiff I I ∞ T)
    (hR : finrank ℝ R = q) (hF : 0 < finrank ℝ F) (J : G₀ ≃L[ℝ] R × R × F) (M : V ≃L[ℝ] E × F)
    {μ : ∀ x : X, PairH ℝ X {x}ᶜ n →ₗ[ℝ] ℝ} (hμ : IsOrientationFamily μ) {c : ℝ} (hc : c ≠ 0)
    {t : PairH ℝ E {0}ᶜ n} (ht : t ≠ 0) (s : C(B, stratum I T q)) :
    IsFrameOrientation ((stratumProj hr hθ q).comp s) fun b ↦
      normalFrames I σ θ r J M (fun x ↦ c * chartValue I (μ x) t) (s b) := by
  have ha (x : X) : c * chartValue I (μ x) t ≠ 0 :=
    mul_ne_zero hc (chartValue_ne_zero BoundarylessManifold.isInteriorPoint (hμ.ne_zero x) ht)
  have hN (b : B) : finrank ℝ (OddFunctionTubes.fixedVectors (normalProj σ (θ ∘ r) (θ (s b)))) =
      finrank ℝ R :=
    (hr.finrank_fixedVectors_normalProj hθ hθT hσ hsm hθi (s b).2.1).trans ((s b).2.2.trans hR.symm)
  constructor
  · intro b
    let e : R ≃L[ℝ] OddFunctionTubes.fixedVectors (normalProj σ (θ ∘ r) (θ (s b))) :=
      ContinuousLinearEquiv.ofFinrankEq (hN b).symm
    obtain ⟨l, hl, h⟩ := exists_frameDet_pos (M := M) (F := F) (ha (s b)) (hθi (s b))
      (D := fderiv ℝ (θ ∘ r) (θ (s b)))
      (fun v ↦ (hr.exists_fderiv_eq hθ (s b) v).imp fun _ h ↦ h.symm)
      (hr.fderiv_retr_mvfderiv hθ (s b)) hF
    exact ⟨_, (OddFunctionTubes.fixedVectors (normalProj σ (θ ∘ r) (θ (s b)))).subtypeL ∘L
      (e : R →L[ℝ] _), l, rfl, Subtype.val_injective.comp e.injective, fun v ↦ (e v).2, hl, h⟩
  · rintro b κ ⟨k, l, rfl, -, hk, hl, -⟩ v
    refine Prod.ext (hk _) (Prod.ext (hk _) ?_)
    change l _ - fderiv ℝ (θ ∘ r) (θ (s b)) (l _) = l _
    rw [hl, sub_zero]
  · rintro b κ ⟨k, l, rfl, hki, -, -, h⟩
    exact injective_tripleFrame J hki (injective_right_of_frameDet (right_ne_zero_of_mul h.ne'))
  · rintro b κ ⟨k, l, rfl, hki, hk, hl, h⟩ κ' ⟨k', l', rfl, hki', hk', hl', h'⟩ L hL
    have h₀ := right_ne_zero_of_mul h.ne'
    obtain ⟨A, hA, rfl⟩ := exists_comp_eq_of_range hki hki' fun v ↦
      exists_eq_of_finrank hki hk (hN b) (hk' v)
    obtain ⟨C, hC, rfl⟩ := exists_comp_eq_of_range (injective_right_of_frameDet h₀)
      (injective_right_of_frameDet (right_ne_zero_of_mul h'.ne')) fun v ↦
        exists_eq_of_frameDet h₀ (hr.fderiv_retr_mvfderiv hθ (s b)) hl (hl' v)
    refine det_pos_of_tripleFrame J hki (injective_right_of_frameDet h₀) hA
      (det_pos_of_frameDet h h') hL
  · rintro b₀ κ₀ ⟨k, l, rfl, hki, hk, hl, h⟩ U hU
    have h₁ : Continuous fun b ↦ (s b : X) := continuous_subtype_val.comp s.continuous
    exact (h₁.continuousAt.eventually (eventually_mem_normalFrames hr hθ hθT hσ J M hμ c t hki hk
      hl h hU)).mono fun b hb ↦ hb (s b).2.1

end Stratum

end TopComb.InvolutionInvariant

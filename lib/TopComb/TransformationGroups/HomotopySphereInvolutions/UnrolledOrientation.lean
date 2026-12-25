module

public import TopComb.TransformationGroups.HomotopySphereInvolutions.Unrolled
public import TopComb.TransformationGroups.SphereInvolutions.UnrolledOrientation

/-!
# Orientations of the fixed sets near the ends of `M × [0, 1]`

* `TopComb.SmoothInvolution.FitsAt`: the compatibility of an orientation of the fixed set of an
  involution of `M × [0, 1]` with the orientation of an object at an end;
* `TopComb.SmoothInvolution.Flattening.orientsNear_end`: in the coordinates of a flattening the
  orientation over `(0, 1)` and the product orientation beyond the end form a local orientation.

The statements extend those of `TopComb.TransformationGroups.SphereInvolutions.UnrolledOrientation`
from `Sⁿ` to manifolds `M`; for `M = Sⁿ` they are `TopComb.SphereInvolution.FitsAt` and
`TopComb.SphereInvolution.Flattening.orientsNear_end`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Metric Module

open scoped Manifold ContDiff

namespace TopComb.SmoothInvolution

variable {n k : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc n) M]
  [IsManifold (𝓡 n) ∞ M]
  {J : M × Icc (0 : ℝ) 1 → M × Icc (0 : ℝ) 1}

/-- The compatibility of an orientation of the fixed set of `J` with the one of `A` at the end
`M × {i}`. -/
def FitsAt (o' : FixedOrientation (modelC n) J (k + 1)) (A : SmoothInvolution n k M)
    (i : Icc (0 : ℝ) 1) : Prop :=
  ∀ x (b : Fin k → Euc n) (ν : Euc n × Euc 1), A.fixedOrientation.Positive x b →
    0 < heightDeriv (x, i) ν → (mfderiv (modelC n) (modelC n) J (x, i) ν : Euc n × Euc 1) = ν →
    o'.Positive (x, i) (Fin.cons ν fun j => (b j, 0) : Fin (k + 1) → Euc n × Euc 1)

omit [IsManifold (𝓡 n) ∞ M] in
theorem heightDeriv_horizontal (p : M × Icc (0 : ℝ) 1) (v : Euc n) :
    heightDeriv p ((v, 0) : Euc n × Euc 1) = 0 :=
  (heightDeriv_eq p _).trans (map_zero _)

omit [IsManifold (𝓡 n) ∞ M] in
theorem heightDeriv_add (p : M × Icc (0 : ℝ) 1) (v w : Euc n × Euc 1) :
    heightDeriv p (v + w : Euc n × Euc 1) = heightDeriv p v + heightDeriv p w :=
  map_add (mfderiv (modelC n) 𝓘(ℝ, ℝ) (fun q : M × Icc (0 : ℝ) 1 => (q.2 : ℝ)) p) v w

omit [IsManifold (𝓡 n) ∞ M] in
theorem heightDeriv_smul (p : M × Icc (0 : ℝ) 1) (c : ℝ) (v : Euc n × Euc 1) :
    heightDeriv p (c • v : Euc n × Euc 1) = c * heightDeriv p v :=
  map_smul (mfderiv (modelC n) 𝓘(ℝ, ℝ) (fun q : M × Icc (0 : ℝ) 1 => (q.2 : ℝ)) p) c v

/-- The differential of `J` at an end, on horizontal vectors. -/
theorem mfderiv_horizontal {A : SmoothInvolution n k M} (hJ : ContMDiff (modelC n) (modelC n) ∞ J)
    {i : Icc (0 : ℝ) 1} (hA : ∀ x, J (x, i) = (A x, i)) (x : M) (v : Euc n) :
    (mfderiv (modelC n) (modelC n) J (x, i) ((v, 0) : Euc n × Euc 1) : Euc n × Euc 1) =
      ((mfderiv (𝓡 n) (𝓡 n) A x v : Euc n), 0) := by
  have h1 := mfderiv_comp_apply x (g := J) (f := fun x : M => (x, i)) (I' := modelC n)
    (hJ.mdifferentiable (by simp) _) (mdifferentiableAt_id.prodMk mdifferentiableAt_const) v
  have h2 := mfderiv_comp_apply x (g := fun x : M => (x, i)) (f := A) (I'' := modelC n)
    (mdifferentiableAt_id.prodMk mdifferentiableAt_const) (A.mdifferentiable x) v
  rw [mfderiv_prod_left] at h1 h2
  rw [show J ∘ (fun x : M => (x, i)) = (fun x : M => (x, i)) ∘ A from funext hA] at h1
  exact h1.symm.trans h2

/-- At an end there is a fixed vector that points in the direction of the second coordinate. -/
theorem exists_fixed_pos (hJ : ContMDiff (modelC n) (modelC n) ∞ J)
    (o' : FixedOrientation (modelC n) J (k + 1)) {A : SmoothInvolution n k M} {i : Icc (0 : ℝ) 1}
    (hA : ∀ x, J (x, i) = (A x, i)) {x : M} {b : Fin k → Euc n}
    (hb : A.fixedOrientation.Positive x b) : ∃ ν : Euc n × Euc 1, 0 < heightDeriv (x, i) ν ∧
      (mfderiv (modelC n) (modelC n) J (x, i) ν : Euc n × Euc 1) = ν := by
  have hx : J (x, i) = (x, i) := by rw [hA, A.fixedOrientation.apply_eq_of_positive hb]
  obtain ⟨C, hC⟩ := o'.exists_positive hx
  have hCf := hC.isFixedFrame
  have hfix : ∀ j, (mfderiv (modelC n) (modelC n) J (x, i) (C j) : Euc n × Euc 1) = C j :=
    fun j => (hCf.2 _).1 (Submodule.subset_span ⟨j, rfl⟩)
  obtain ⟨j, hj⟩ : ∃ j, heightDeriv (x, i) (C j) ≠ 0 := by
    by_contra h
    push Not at h
    have h1 : ∀ j, (C j : Euc n × Euc 1) = (((C j : Euc n × Euc 1).1, 0) : Euc n × Euc 1) :=
      fun j => tangent_ext (p := (x, i)) rfl ((h j).trans (heightDeriv_horizontal _ _).symm)
    have h2 : ∀ j, (C j : Euc n × Euc 1).1 ∈ Submodule.span ℝ (range b) := fun j =>
      (hb.isFixedFrame.2 _).2 (congrArg Prod.fst (((mfderiv_horizontal hJ hA x _).symm.trans
        (congrArg (mfderiv (modelC n) (modelC n) J (x, i)) (h1 j).symm)).trans (hfix j)))
    have h3 : LinearIndependent ℝ fun j => (C j : Euc n × Euc 1).1 := by
      have h4 : LinearIndependent ℝ (fun j => (C j : Euc n × Euc 1)) := hCf.1
      refine LinearIndependent.of_comp (LinearMap.inl ℝ (Euc n) (Euc 1)) ?_
      have h5 : (LinearMap.inl ℝ (Euc n) (Euc 1) ∘ fun j => (C j : Euc n × Euc 1).1) =
          fun j => (C j : Euc n × Euc 1) := funext fun j => (h1 j).symm
      rw [h5]
      exact h4
    have h5 := (finrank_span_eq_card h3).symm.trans_le (Submodule.finrank_mono
      (Submodule.span_le.2 (range_subset_iff.2 h2)))
    have h6 : finrank ℝ (Submodule.span ℝ (range b)) = Fintype.card (Fin k) :=
      finrank_span_eq_card hb.isFixedFrame.1
    rw [h6] at h5
    simp at h5
  rcases hj.lt_or_gt with h | h
  · refine ⟨(-1 : ℝ) • (C j : Euc n × Euc 1), ?_, (map_smul _ _ _).trans
      (congrArg ((-1 : ℝ) • ·) (hfix j))⟩
    have h1 := heightDeriv_smul (x, i) (-1) (C j)
    exact (by linarith : 0 < -1 * heightDeriv (x, i) (C j)).trans_eq h1.symm
  · exact ⟨C j, h, hfix j⟩

namespace Flattening

variable (F : Flattening n J)

/-- **Orientations at an end.** Let `τ` be `0` or `1`, let `Q` be the half-line beyond `τ`, and let
`P` be the family of frames that is given by the orientation of the fixed set of `J` over `(0, 1)`
and by the product orientation over `Q`. It is a local orientation at the points of height `τ`. -/
theorem orientsNear_end (o' : FixedOrientation (modelC n) J (k + 1)) {A : SmoothInvolution n k M}
    {i : Icc (0 : ℝ) 1} (hA : ∀ x, J (x, i) = (A x, i)) (hf : FitsAt o' A i) {Q : Set ℝ}
    (hQ : UniqueDiffOn ℝ Q) {τ : ℝ} (hτ : τ ∈ Q) (hQS : ∀ x, ∀ t ∈ Q, F.S (x, t) = i)
    (hQl : ∀ x, ∀ t ∈ Q, F.lift (x, t) = (A x, t)) (hQn : ∀ᶠ t in 𝓝 τ, t ∈ Q ∨ t ∈ Ioo (0 : ℝ) 1)
    {P : ∀ z : M × ℝ, (Fin (k + 1) → TangentSpace (modelQ n) z) → Prop}
    (hP₁ : ∀ z : M × ℝ, z.2 ∈ Ioo (0 : ℝ) 1 → ∀ b, P z b ↔
      o'.Positive (F.D z) fun j => mfderiv (modelQ n) (modelC n) F.D z (b j))
    (hP₂ : ∀ z : M × ℝ, z.2 ∈ Q → ∀ b, P z b ↔
      (A.fixedOrientation.prodLine A.mdifferentiable).Positive z b) {x : M}
    (hx : F.lift (x, τ) = (x, τ)) : OrientsNear (modelQ n) F.lift P (x, τ) := by
  have hld : MDifferentiable (modelQ n) (modelQ n) F.lift := F.contMDiff_lift.mdifferentiable
    (by simp)
  have hAx : A x = x := congrArg Prod.fst ((hQl x τ hτ).symm.trans hx)
  obtain ⟨b, hb⟩ := A.fixedOrientation.exists_positive hAx
  obtain ⟨ν, hν, hν'⟩ := exists_fixed_pos F.contMDiff o' hA hb
  have hDz : F.D (x, τ) = (x, i) := Prod.ext rfl (hQS x τ hτ)
  -- Frames near the boundary point.
  obtain ⟨C, hC, hC₀, hC'⟩ := (o'.orientsNear (x, i) (by rw [hA, hAx])).exists_field
    (by rw [hA, hAx]) (hf x b ν hb hν hν')
  have hpr : MDifferentiable (modelQ n) (modelQ n) (Prod.map A id : M × ℝ → M × ℝ) :=
    A.mdifferentiable.prodMap mdifferentiable_id
  have hside : ∀ z : M × ℝ, z.2 ∈ Q → ∀ v : Euc n × ℝ,
      (mfderiv (modelQ n) (modelQ n) F.lift z v : Euc n × ℝ) =
        mfderiv (modelQ n) (modelQ n) (Prod.map A id : M × ℝ → M × ℝ) z v := fun z hz v =>
    mfderiv_eq_of_eqOn_side hQ hz (hld z) (hpr z) (fun y hy => hQl y.1 y.2 hy) v
  have hfr : ∀ z : M × ℝ, z.2 ∈ Q → ∀ c : Fin (k + 1) → Euc n × ℝ,
      IsFixedFrame (modelQ n) F.lift z c ↔ IsFixedFrame (modelQ n) (Prod.map A id) z c :=
    fun z hz c => and_congr_right fun _ => forall_congr' fun v => iff_congr Iff.rfl
      ⟨fun h => (hside z hz v).symm.trans h, fun h => (hside z hz v).trans h⟩
  have hpb : (A.fixedOrientation.prodLine A.mdifferentiable).Positive (x, τ)
      (consFrame (0, 1) b) := ⟨b, hb, .refl _⟩
  have hbf : IsFixedFrame (modelQ n) F.lift (x, τ) (consFrame (0, 1) b) :=
    (hfr (x, τ) hτ _).2 hpb.isFixedFrame
  -- Frames near the point of `M × ℝ`.
  obtain ⟨P', hP'', hP'b⟩ := exists_orientsNear F.lift_lift F.contMDiff_lift hx hbf
  have hP' := hP''.self_of_nhds hx
  obtain ⟨U, hU, hU₀, hU'⟩ := hP'.exists_field hx hP'b
  suffices h : ∀ᶠ z in 𝓝 ((x, τ) : M × ℝ), F.lift z = z → P z (U z) by
    have hPs : ∀ z : M × ℝ, (z.2 ∈ Q ∨ z.2 ∈ Ioo (0 : ℝ) 1) → F.lift z = z → ∀ c,
        P z (U z) → (P z c ↔ SameSide c (U z)) := by
      rintro z (hz | hz) hzf c hc
      · rw [hP₂ z hz] at hc ⊢
        exact hc.iff_sameSide c
      · rw [hP₁ z hz] at hc ⊢
        exact (hc.iff_sameSide _).trans (sameSide_mfderiv_iff (F.isLocalDiffeomorphAt_D hz))
    refine ⟨U, hU, ?_⟩
    filter_upwards [h, hU', (continuous_snd.tendsto ((x, τ) : M × ℝ)).eventually hQn]
      with z hz hz' hzQ hzf
    exact ⟨(hz' hzf).1, fun c => hPs z hzQ hzf c (hz hzf)⟩
  -- The outer side.
  have hout : ∀ᶠ z in 𝓝 ((x, τ) : M × ℝ), F.lift z = z → z.2 ∈ Q → P z (U z) := by
    let Z := {z : M × ℝ // F.lift z = z ∧ z.2 ∈ Q}
    have h1 := (A.fixedOrientation.prodLine A.mdifferentiable).eventually_positive_iff (Z := Z)
      (γ := Subtype.val) (b := fun z => U z.1) (z₀ := ⟨(x, τ), hx, hτ⟩)
      continuous_subtype_val.continuousAt
      (fun j => ContinuousAt.comp (g := fun y => (⟨y, U y j⟩ :
        TangentBundle (modelQ n) (M × ℝ))) (f := Subtype.val) (hU j)
        continuous_subtype_val.continuousAt) (by
        filter_upwards [continuous_subtype_val.continuousAt.eventually hU'] with z hz
        exact ⟨(hQl z.1.1 z.1.2 z.2.2).symm.trans z.2.1, (hfr _ z.2.2 _).1 (hz z.2.1).1⟩)
    rw [nhds_subtype_eq_comap, eventually_comap] at h1
    filter_upwards [h1] with z hz hzf hzQ
    refine (hP₂ z hzQ _).2 ((hz ⟨z, hzf, hzQ⟩ rfl).2 ?_)
    rw [hU₀]
    exact hpb
  -- The inner side.
  have hin : ∀ᶠ z in 𝓝 ((x, τ) : M × ℝ), F.lift z = z → z.2 ∈ Ioo (0 : ℝ) 1 → P z (U z) := by
    let Z := {z : M × ℝ // z = (x, τ) ∨ F.lift z = z ∧ z.2 ∈ Ioo (0 : ℝ) 1}
    let z₀ : Z := ⟨(x, τ), .inl rfl⟩
    have hv : ContinuousAt (Subtype.val : Z → _) z₀ := continuous_subtype_val.continuousAt
    have hDc : ContinuousAt (fun z : Z => F.D z.1) z₀ :=
      F.contMDiff_D.continuous.continuousAt.comp hv
    have hC1 : ∀ j, ContinuousAt (fun z : Z => (⟨F.D z.1, C (F.D z.1) j⟩ :
        TangentBundle (modelC n) (M × Icc (0 : ℝ) 1))) z₀ := fun j =>
      ContinuousAt.comp (g := fun y => (⟨y, C y j⟩ :
        TangentBundle (modelC n) (M × Icc (0 : ℝ) 1))) (by rw [hDz]; exact hC j) hDc
    -- The components of the frames.
    let u : Fin (k + 1) → Z → Euc n := fun j z => (C (F.D z.1) j : Euc n × Euc 1).1
    let γ : Fin (k + 1) → Z → ℝ := fun j z => heightDeriv (F.D z.1) (C (F.D z.1) j)
    have hu : ∀ j, ContinuousAt (fun z : Z => (⟨z.1.1, u j z⟩ : TangentBundle (𝓡 n) M))
        z₀ := fun j => by
      have h1 : Continuous (tangentMap (modelC n) (𝓡 n)
          (Prod.fst : M × Icc (0 : ℝ) 1 → M)) :=
        (contMDiff_fst (n := 1)).continuous_tangentMap le_rfl
      refine (h1.continuousAt.comp (hC1 j)).congr (.of_forall fun z => ?_)
      exact congrArg (Bundle.TotalSpace.mk (z.1.1 : M)) (by rw [mfderiv_fst]; rfl)
    have hγ : ∀ j, ContinuousAt (γ j) z₀ := fun j => by
      have h1 : Continuous (tangentMap (modelC n) 𝓘(ℝ, ℝ)
          (fun q : M × Icc (0 : ℝ) 1 => (q.2 : ℝ))) :=
        ((contMDiff_subtypeVal_Icc (n := 1)).comp contMDiff_snd).continuous_tangentMap le_rfl
      exact ((continuous_snd.comp (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ)).continuous).comp
        h1).continuousAt.comp (hC1 j)
    have hdS : ∀ {w : Z → Euc n} {t : ℝ}, ContinuousAt (fun z : Z => (⟨z.1.1, w z⟩ :
        TangentBundle (𝓡 n) M)) z₀ → ContinuousAt (fun z : Z => F.dS z.1 (w z, t)) z₀ :=
      fun {w t} hw => by
      have h1 : Continuous (tangentMap (modelQ n) 𝓘(ℝ, ℝ) fun z => (F.S z : ℝ)) :=
        F.contMDiff_coe_S.continuous_tangentMap (by simp)
      exact ((continuous_snd.comp (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ)).continuous).comp
        h1).continuousAt.comp (continuousAt_tangent_prod (γ := fun z : Z => z.1.1) (b := w)
          (s := fun z : Z => z.1.2) (τ := fun _ => t) hw (continuous_snd.continuousAt.comp hv)
          continuousAt_const)
    have hdS₀ : ∀ v, F.dS (x, τ) v = 0 := fun v => by
      refine (mfderiv_eq_of_eqOn_side hQ (z := (x, τ)) hτ (F.contMDiff_coe_S.mdifferentiable
        (by simp) _) (g := fun _ => (i : ℝ)) mdifferentiableAt_const
        (fun y hy => congrArg Subtype.val (hQS y.1 y.2 hy)) v).trans ?_
      rw [mfderiv_const]
      rfl
    have hC₀z : ∀ j, (C (F.D z₀.1) j : Euc n × Euc 1) =
        (Fin.cons ν fun j => (b j, 0) : Fin (k + 1) → Euc n × Euc 1) j := fun j => by
      have key : ∀ y, y = (x, i) → (C y j : Euc n × Euc 1) =
          (Fin.cons ν fun j => (b j, 0) : Fin (k + 1) → Euc n × Euc 1) j := by
        rintro _ rfl
        exact congrFun hC₀ j
      exact key _ hDz
    have hγ₀ : γ 0 z₀ = heightDeriv (x, i) ν := by
      have key : ∀ y (w : Euc n × Euc 1), y = (x, i) → w = ν →
          heightDeriv y w = heightDeriv (x, i) ν := by
        rintro _ _ rfl rfl
        rfl
      exact key _ _ hDz (hC₀z 0)
    have hγs : ∀ j : Fin k, γ j.succ z₀ = 0 := fun j => by
      have key : ∀ (y : M × Icc (0 : ℝ) 1) (w : Euc n × Euc 1), w = (b j, 0) →
          heightDeriv y w = 0 := by
        rintro y _ rfl
        exact heightDeriv_horizontal y _
      exact key _ _ (hC₀z j.succ)
    -- The frames in the coordinates.
    let δ : Z → ℝ := fun z => γ 0 z - F.dS z.1 (u 0 z, 0)
    have hδ : ContinuousAt δ z₀ := (hγ 0).sub (hdS (hu 0))
    have hδ₀ : δ z₀ = heightDeriv (x, i) ν := by
      change γ 0 z₀ - F.dS (x, τ) _ = _
      rw [hdS₀, hγ₀, sub_zero]
    let κ : Z → ℝ := fun z => F.dS z.1 (0, 1) / δ z
    have hκ : ContinuousAt κ z₀ := (hdS (w := fun _ => 0) (continuousAt_zero_field
      (continuous_fst.continuousAt.comp hv))).div hδ (by rw [hδ₀]; exact hν.ne')
    have hκ₀ : κ z₀ = 0 := by
      change F.dS (x, τ) _ / _ = 0
      rw [hdS₀, zero_div]
    let l : Fin k → Z → ℝ := fun j z => (F.dS z.1 (u j.succ z, 0) - γ j.succ z) / δ z
    have hl : ∀ j, ContinuousAt (l j) z₀ := fun j =>
      ((hdS (hu j.succ)).sub (hγ j.succ)).div hδ (by rw [hδ₀]; exact hν.ne')
    have hl₀ : ∀ j, l j z₀ = 0 := fun j => by
      change (F.dS (x, τ) _ - _) / _ = 0
      rw [hdS₀, hγs, sub_zero, zero_div]
    let c : ∀ z : Z, Fin (k + 1) → Euc n × ℝ := fun z =>
      consFrame (κ z • u 0 z + 0, 1) fun j => l j z • u 0 z + u j.succ z
    have hc : ∀ j, ContinuousAt (fun z : Z => (⟨z.1, c z j⟩ :
        TangentBundle (modelQ n) (M × ℝ))) z₀ := by
      have h1 : ContinuousAt (fun z : Z => z.1.2) z₀ := continuous_snd.continuousAt.comp hv
      refine Fin.cases ?_ fun j => ?_
      · exact continuousAt_tangent_prod (γ := fun z : Z => z.1.1)
          (b := fun z => (κ z • u 0 z + 0 : Euc n)) (s := fun z : Z => z.1.2) (τ := fun _ => 1)
          (continuousAt_smul_add (v := fun _ => (0 : Euc n)) hκ (hu 0) (continuousAt_zero_field
            (continuous_fst.continuousAt.comp hv))) h1 continuousAt_const
      · exact continuousAt_tangent_prod (γ := fun z : Z => z.1.1)
          (b := fun z => (l j z • u 0 z + u j.succ z : Euc n)) (s := fun z : Z => z.1.2)
          (τ := fun _ => 0) (continuousAt_smul_add (hl j) (hu 0) (hu j.succ)) h1
          continuousAt_const
    have hc₀ : c z₀ = consFrame (0, 1) b := by
      refine funext (Fin.cases ?_ fun j => ?_)
      · refine Prod.ext ?_ rfl
        change κ z₀ • u 0 z₀ + 0 = 0
        rw [hκ₀, zero_smul, add_zero]
      · refine Prod.ext ?_ rfl
        change l j z₀ • u 0 z₀ + u j.succ z₀ = b j
        rw [hl₀, zero_smul, zero_add]
        exact congrArg (fun p : Euc n × Euc 1 => p.1) (hC₀z j.succ)
    -- The frames `c z` are positive.
    have hpos : ∀ᶠ z in 𝓝 z₀, z.1.2 ∈ Ioo (0 : ℝ) 1 →
        o'.Positive (F.D z.1) fun j => mfderiv (modelQ n) (modelC n) F.D z.1 (c z j) := by
      have h1 : ∀ᶠ z in 𝓝 z₀, 0 < δ z := hδ.eventually (lt_mem_nhds (by rwa [hδ₀]))
      have h2 : ∀ᶠ z : Z in 𝓝 z₀, J (F.D z.1) = F.D z.1 →
          o'.Positive (F.D z.1) (C (F.D z.1)) := by
        have h3 := hDc.eventually (hDz ▸ hC')
        filter_upwards [h3] with z hz hJz using ((hz hJz).2 _).2 (.refl _)
      filter_upwards [h1, h2] with z hz hz2 hzI
      have hzf : F.lift z.1 = z.1 := by
        rcases z.2 with h | h
        · rw [h, hx]
        · exact h.1
      have h3 := hz2 (by rw [← F.D_lift, hzf])
      refine (h3.iff_sameSide _).2 (sameSide_of_triangular (E := Euc n × Euc 1) (κ := κ z)
        (l := fun j => l j z) (div_pos (F.dS_pos hzI) hz) ?_ fun j => ?_)
      · refine tangent_ext (p := F.D z.1) ((F.fst_mfderiv_D _ _).trans (add_zero _)) ?_
        refine (F.heightDeriv_mfderiv_D _ _).trans (Eq.trans ?_ (heightDeriv_smul _ _ _).symm)
        have h4 : c z 0 = κ z • ((u 0 z, 0) : Euc n × ℝ) + ((0, 1) : Euc n × ℝ) := by
          simp [c, consFrame_zero]
        rw [h4, map_add, map_smul, smul_eq_mul]
        change κ z * F.dS z.1 (u 0 z, 0) + F.dS z.1 (0, 1) = κ z * γ 0 z
        have h5 : κ z * δ z = F.dS z.1 (0, 1) := div_mul_cancel₀ _ hz.ne'
        rw [← h5]
        ring
      · refine tangent_ext (p := F.D z.1) ((F.fst_mfderiv_D _ _).trans (add_comm _ _)) ?_
        refine (F.heightDeriv_mfderiv_D _ _).trans (Eq.trans ?_ ((heightDeriv_add _ _ _).trans
          (congrArg _ (heightDeriv_smul _ _ _))).symm)
        have h4 : c z j.succ = l j z • ((u 0 z, 0) : Euc n × ℝ) +
            ((u j.succ z, 0) : Euc n × ℝ) := by
          simp [c, consFrame_succ]
        rw [h4, map_add, map_smul, smul_eq_mul]
        change l j z * F.dS z.1 (u 0 z, 0) + F.dS z.1 (u j.succ z, 0) =
          γ j.succ z + l j z * γ 0 z
        have h5 : l j z * δ z = F.dS z.1 (u j.succ z, 0) - γ j.succ z :=
          div_mul_cancel₀ _ hz.ne'
        have h6 : l j z * δ z = l j z * γ 0 z - l j z * F.dS z.1 (u 0 z, 0) := mul_sub _ _ _
        linarith
    have hUv : ∀ᶠ z : Z in 𝓝 z₀, F.lift z.1 = z.1 → IsFixedFrame (modelQ n) F.lift z.1 (U z.1) := by
      filter_upwards [hv.eventually hU'] with z hz hzf using (hz hzf).1
    have h1 := eventually_sameSide_iff_of_continuousAt (I := modelQ n) (γ := fun z : Z => z.1)
      (b := c) (b' := fun z => U z.1) (z₀ := z₀) hc
      (fun j => ContinuousAt.comp (g := fun y => (⟨y, U y j⟩ :
        TangentBundle (modelQ n) (M × ℝ))) (f := Subtype.val) (hU j) hv) hv
      (by rw [hc₀]; exact hbf.1) (by change LinearIndependent ℝ (U (x, τ)); rw [hU₀]; exact hbf.1)
      (by
        filter_upwards [hpos, hUv] with z hz hz2 j
        rcases z.2 with h | h
        · obtain rfl : z = z₀ := Subtype.ext h
          rw [hc₀]
          change _ ∈ Submodule.span ℝ (range (U (x, τ)))
          rw [hU₀]
          exact Submodule.subset_span ⟨j, rfl⟩
        · exact ((isFixedFrame_map_iff (F.isLocalDiffeomorphAt_D h.2) (hld _)
            (F.contMDiff.mdifferentiable (by simp) _) h.1 (.of_forall F.D_lift)).1
              (hz h.2).isFixedFrame).mem_span (hz2 h.1) j)
    have h2 : ∀ᶠ z : Z in 𝓝 z₀, z.1.2 ∈ Ioo (0 : ℝ) 1 → P z.1 (U z.1) := by
      filter_upwards [h1, hpos] with z hz hz2 hzI
      have h3 : SameSide (c z) (U z.1) := hz.2 (by
        rw [hc₀]
        change SameSide _ (U (x, τ))
        rw [hU₀]
        exact .refl _)
      exact (hP₁ z.1 hzI _).2 (((hz2 hzI).iff_sameSide _).2
        ((sameSide_mfderiv_iff (F.isLocalDiffeomorphAt_D hzI)).2 h3.symm))
    rw [nhds_subtype_eq_comap, eventually_comap] at h2
    filter_upwards [h2] with z hz hzf hzI using hz ⟨z, .inr ⟨hzf, hzI⟩⟩ rfl hzI
  filter_upwards [hin, hout, (continuous_snd.tendsto ((x, τ) : M × ℝ)).eventually hQn]
    with z h1 h2 h3 h4 using h3.elim (h2 h4) (h1 h4)

end Flattening

end TopComb.SmoothInvolution

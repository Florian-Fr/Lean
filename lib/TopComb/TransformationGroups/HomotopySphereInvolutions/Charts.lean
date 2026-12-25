module

public import TopComb.TransformationGroups.HomotopySphereInvolutions.Equivalence

/-!
# Invariant charts of smooth involutions

* `TopComb.SmoothInvolution.isPositiveChart_of_point`: whether an invariant chart preserves the
  orientations can be decided at one point;
* `TopComb.SmoothInvolution.exists_isPositiveChart`: invariant charts exist at each fixed point, if
  the fixed set has positive codimension;
* `TopComb.SmoothInvolution.exists_isEquivalence_chart`: uniqueness of invariant charts, if the
  manifold and the fixed set are connected.

The statements extend those of `TopComb.TransformationGroups.SphereInvolutions.Charts` from `Sⁿ` to
manifolds `M`; for `M = Sⁿ` they are `TopComb.SphereInvolution.isPositiveChart_of_point`,
`exists_isPositiveChart` and, from the module
`TopComb.TransformationGroups.SphereInvolutions.Discs`, `exists_isEquivalence_chart`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Metric Module

open scoped Manifold ContDiff

namespace TopComb.SmoothInvolution

variable {n k : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc n) M]
  [IsManifold (𝓡 n) ∞ M]
  {A : SmoothInvolution n k M}

/-- **Invariant charts and orientations.** An injective local diffeomorphism `ℝⁿ → M` that commutes
with the involutions preserves the orientations if it does so at one point of `ℝⁿ` and at one
point of `ℝᵏ`. -/
theorem isPositiveChart_of_point (hk : k ≤ n) {e : Euc n → M}
    (he : IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ e) (hi : Function.Injective e)
    (hA : ∀ v, e (linInvolution n k v) = A (e v)) {v w : Euc n} (hw : linInvolution n k w = w)
    (h : A.orientation.Positive (e v) fun i => mfderiv (𝓡 n) (𝓡 n) e v (stdFrame n n i : Euc n))
    (h' : A.fixedOrientation.Positive (e w)
      fun i => mfderiv (𝓡 n) (𝓡 n) e w (stdFrame n k i : Euc n)) : A.IsPositiveChart e := by
  have hd : ContMDiff (𝓡 n) (𝓡 n) ∞ e := he.contMDiff
  have hcont : ∀ c : Euc n, Continuous fun v : Euc n =>
      (⟨e v, mfderiv (𝓡 n) (𝓡 n) e v c⟩ : TangentBundle (𝓡 n) M) := fun c =>
    (hd.continuous_tangentMap (by simp)).comp ((tangentBundleModelSpaceHomeomorph
      (𝓡 n)).symm.continuous.comp (Continuous.prodMk_left (X := Euc n) c))
  refine ⟨he, hi, hA, fun x => ?_, fun x hx => ?_⟩
  · refine (A.orientation.positive_iff_of_preconnected (γ := e)
      (b := fun v i => mfderiv (𝓡 n) (𝓡 n) e v (stdFrame n n i : Euc n)) hd.continuous
      (fun i => hcont _) (fun _ => rfl) (fun y => ?_) x v).2 h
    exact (isFixedFrame_map_iff (he y) mdifferentiableAt_id mdifferentiableAt_id rfl
      (.of_forall fun _ => rfl)).2 (isFixedFrame_id_stdFrame y)
  · have : PreconnectedSpace {v : Euc n | linInvolution n k v = v} :=
      isPreconnected_iff_preconnectedSpace.1 isPreconnected_fixed_linInvolution
    refine (A.fixedOrientation.positive_iff_of_preconnected
      (Z := {v : Euc n | linInvolution n k v = v}) (γ := fun v => e v)
      (b := fun v i => mfderiv (𝓡 n) (𝓡 n) e v (stdFrame n k i : Euc n))
      (hd.continuous.comp continuous_subtype_val)
      (fun i => (hcont _).comp continuous_subtype_val) (fun y => by rw [← hA, y.2]) (fun y => ?_)
      ⟨x, hx⟩ ⟨w, hw⟩).2 h'
    exact (isFixedFrame_map_iff (he y) ((linInvolution n k).contDiff.contMDiff.mdifferentiable
      (n := 1) (by simp) _) (A.mdifferentiable _) y.2 (.of_forall hA)).2
        (isFixedFrame_stdFrame hk y)

/-- Composition of an invariant chart with an equivariant embedding of `ℝⁿ` that preserves the
orientations at one point. -/
theorem IsPositiveChart.comp (hk : k ≤ n) {e : Euc n → M} (h : A.IsPositiveChart e)
    {θ : Euc n → Euc n} (hθ : IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ θ) (hi : Function.Injective θ)
    (hL : ∀ v, θ (linInvolution n k v) = linInvolution n k (θ v)) {v : Euc n}
    (hv : linInvolution n k v = v)
    (h1 : SameSide (E := Euc n) (fun i => mfderiv (𝓡 n) (𝓡 n) θ v (stdFrame n n i : Euc n))
      (stdFrame n n))
    (h2 : SameSide (E := Euc n) (fun i => mfderiv (𝓡 n) (𝓡 n) θ v (stdFrame n k i : Euc n))
      (stdFrame n k)) : A.IsPositiveChart (e ∘ θ) := by
  have hc : ∀ w : Euc n, mfderiv (𝓡 n) (𝓡 n) (e ∘ θ) v w =
      mfderiv (𝓡 n) (𝓡 n) e (θ v) (mfderiv (𝓡 n) (𝓡 n) θ v w) := fun w =>
    mfderiv_comp_apply v ((h.isLocalDiffeomorph _).mdifferentiableAt (by simp))
      ((hθ v).mdifferentiableAt (by simp)) w
  refine isPositiveChart_of_point hk (fun w => (hθ w).comp _ _ (h.isLocalDiffeomorph _))
    (h.injective.comp hi) (fun w => by rw [Function.comp_apply, hL, h.apply_eq]; rfl) hv
    (v := v) ?_ ?_
  · simp only [hc]
    exact ((h.positive (θ v)).iff_sameSide _).2
      ((sameSide_mfderiv_iff (h.isLocalDiffeomorph _)).2 h1)
  · simp only [hc]
    exact ((h.fixedPositive (θ v) (by rw [← hL, hv])).iff_sameSide _).2
      ((sameSide_mfderiv_iff (h.isLocalDiffeomorph _)).2 h2)

/-- The restriction of an invariant chart to a ball with a fixed centre. -/
theorem IsPositiveChart.comp_ballParam (hk : k ≤ n) {e : Euc n → M} (h : A.IsPositiveChart e)
    {c : Euc n} (hc : linInvolution n k c = c) {r : ℝ} (hr : 0 < r) :
    A.IsPositiveChart (e ∘ ballParam c r) := by
  refine h.comp hk (isLocalDiffeomorph_ballParam c hr) (injective_ballParam c r)
    (linInvolution_ballParam hc hr) (map_zero _) ?_ ?_ <;>
  · simp only [mfderiv_ballParam_zero c hr]
    exact sameSide_smul hr _

/-- **Invariant charts exist at each fixed point**, if the fixed set has positive codimension. -/
theorem exists_isPositiveChart (hk : k < n) (A : SmoothInvolution n k M) {x : M}
    (hx : A x = x) : ∃ e, A.IsPositiveChart e ∧ e 0 = x := by
  obtain ⟨ε, h1, h2, h3, h4, h5, h6⟩ := exists_linearizing_chart A.involutive A.contMDiff hx
  obtain ⟨b, hb⟩ := A.fixedOrientation.exists_positive hx
  let D : Euc n →ₗ[ℝ] Euc n := (mfderiv (𝓡 n) (𝓡 n) A x).toLinearMap
  have hD : ∀ v, D (D v) = v := fun v => by
    have h := mfderiv_comp_apply x (A.mdifferentiable _) (A.mdifferentiable x) v
    have h' : mfderiv (𝓡 n) (𝓡 n) (A ∘ A) x = mfderiv (𝓡 n) (𝓡 n) (id : M → M) x :=
      Filter.EventuallyEq.mfderiv_eq (.of_forall A.involutive)
    have h'' : (mfderiv (𝓡 n) (𝓡 n) (A ∘ A) x v : Euc n) = v := by
      rw [h', mfderiv_id]
      rfl
    exact ((mfderiv_apply_congr_point A hx _).symm.trans h.symm).trans h''
  obtain ⟨P, hP, hPL⟩ := SphereInvolution.exists_linearEquiv_of_frame hD hb.isFixedFrame.1
    hb.isFixedFrame.2
  let Q : Euc n ≃L[ℝ] Euc n := P.toContinuousLinearEquiv
  have hQ : ∀ v, Q v = P v := fun _ => rfl
  -- A ball that is mapped into the domain of the chart.
  obtain ⟨r, hr, hrU⟩ : ∃ r > 0, ∀ v ∈ ball (0 : Euc n) r, P v ∈ ε.target := by
    have h7 : (0 : Euc n) ∈ ε.target := h2 ▸ ε.map_source h1
    have h8 := (Q.continuous.isOpen_preimage _ ε.open_target).mem_nhds
      (show Q 0 ∈ ε.target by rwa [map_zero])
    exact Metric.mem_nhds_iff.1 h8
  let θ : Euc n → Euc n := fun v => P (ballParam 0 r v)
  have hθ : ∀ v, θ v ∈ ε.target := fun v => hrU _ (ballParam_mem 0 hr v)
  have hθ0 : θ 0 = 0 := by simp [θ, ballParam]
  let f : Euc n → M := ε.symm ∘ θ
  have hf0 : f 0 = x := by
    change ε.symm (θ 0) = x
    rw [hθ0, ← h2, ε.left_inv h1]
  have hθd : IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ θ := fun v =>
    (isLocalDiffeomorph_ballParam 0 hr v).comp _ _ (Q.toDiffeomorph.isLocalDiffeomorph _)
  have hfd : IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ f := fun v =>
    (hθd v).comp _ _ (SphereInvolution.isLocalDiffeomorphAt_symm h3 h4 (hθ v))
  have hfi : Function.Injective f := fun v w hvw =>
    injective_ballParam 0 r (P.injective (ε.symm.injOn (hθ v) (hθ w) hvw))
  have hfA : ∀ v, f (linInvolution n k v) = A (f v) := fun v => by
    have h7 := h5 _ (ε.map_target (hθ v))
    rw [ε.right_inv (hθ v)] at h7
    have h8 : θ (linInvolution n k v) = D (θ v) := by
      change P (ballParam 0 r _) = _
      rw [linInvolution_ballParam (map_zero _) hr, hPL]
    change ε.symm (θ _) = A (ε.symm (θ v))
    rw [h8, ← ε.left_inv h7.1, h7.2]
    rfl
  have hε : ∀ y : Euc n, y = 0 → ∀ w, (mfderiv (𝓡 n) (𝓡 n) ε.symm y w : Euc n) = w := by
    rintro _ rfl w
    have h7 : (0 : Euc n) ∈ ε.target := hθ0 ▸ hθ 0
    have h8 : ε.symm 0 = x := by rw [← h2, ε.left_inv h1]
    have h9 : ∀ y : M, y = x → MDifferentiableAt (𝓡 n) (𝓡 n) ε y ∧
        ∀ u, (mfderiv (𝓡 n) (𝓡 n) ε y u : Euc n) = u := by
      rintro _ rfl
      exact ⟨h6.mdifferentiableAt, fun u => by rw [h6.mfderiv]; rfl⟩
    have h10 := mfderiv_comp_apply 0 (h9 _ h8).1
      ((SphereInvolution.isLocalDiffeomorphAt_symm h3 h4 h7).mdifferentiableAt (by simp)) w
    have h11 : mfderiv (𝓡 n) (𝓡 n) (ε ∘ ε.symm) 0 = mfderiv (𝓡 n) (𝓡 n) (id : Euc n → Euc n) 0 :=
      Filter.EventuallyEq.mfderiv_eq (ε.eventually_right_inverse h7)
    refine ((h9 _ h8).2 _).symm.trans (h10.symm.trans ?_)
    rw [h11, mfderiv_id]
    rfl
  have hfder : ∀ w : Euc n, (mfderiv (𝓡 n) (𝓡 n) f 0 w : Euc n) = r • P w := fun w => by
    have h7 := mfderiv_comp_apply 0
      ((SphereInvolution.isLocalDiffeomorphAt_symm h3 h4 (hθ 0)).mdifferentiableAt (by simp))
      ((hθd 0).mdifferentiableAt (by simp)) w
    have h8 := mfderiv_comp_apply 0 (g := Q) (((Q.contDiff (n := 1)).contMDiff).mdifferentiable
      (by simp) _) ((isLocalDiffeomorph_ballParam 0 hr 0).mdifferentiableAt (by simp)) w
    refine h7.trans ((hε _ hθ0 _).trans (h8.trans ?_))
    rw [mfderiv_ballParam_zero 0 hr, mfderiv_eq_fderiv, Q.fderiv]
    exact map_smul P r w
  have hfix : A.fixedOrientation.Positive (f 0)
      fun i => mfderiv (𝓡 n) (𝓡 n) f 0 (stdFrame n k i : Euc n) :=
    ((hb.iff_sameSide _).2 (sameSide_smul hr b)).congr_point hf0.symm fun i => by
      rw [hfder, hP]
      rfl
  have : NeZero n := ⟨by omega⟩
  by_cases h : A.orientation.Positive (f 0)
      fun i => mfderiv (𝓡 n) (𝓡 n) f 0 (stdFrame n n i : Euc n)
  · exact ⟨f, isPositiveChart_of_point hk.le hfd hfi hfA (map_zero _) h hfix, hf0⟩
  -- Otherwise the last coordinate is reflected.
  let R := linInvolution n (n - 1)
  have hR : ∀ v w : Euc n, (mfderiv (𝓡 n) (𝓡 n) (f ∘ R) v w : Euc n) =
      mfderiv (𝓡 n) (𝓡 n) f (R v) (R w) := fun v w => by
    refine (mfderiv_comp_apply v ((hfd _).mdifferentiableAt (by simp)) ((R.contDiff.contMDiff
      (n := 1)).mdifferentiable (by simp) v) w).trans ?_
    rw [mfderiv_linInvolution]
  have hR0 : f (R 0) = f 0 := by rw [map_zero]
  have hR' : ∀ y : Euc n, y = 0 → ∀ w : Euc n, (mfderiv (𝓡 n) (𝓡 n) f y w : Euc n) =
      mfderiv (𝓡 n) (𝓡 n) f 0 w := by
    rintro _ rfl w
    rfl
  refine ⟨f ∘ R, isPositiveChart_of_point hk.le
    (fun v => (R.toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph v).comp _ _ (hfd _))
    (hfi.comp R.injective) (fun v => ?_) (map_zero _) (v := 0) ?_ ?_, by
      rw [Function.comp_apply, hR0, hf0]⟩
  · change f (R (linInvolution n k v)) = A (f (R v))
    rw [← hfA]
    congr 1
    ext i
    simp only [R, linInvolution_apply]
    split_ifs <;> rfl
  · have h7 := (FixedOrientation.positive_flipFrame_iff (o := A.orientation) (x := f 0) rfl
      ((isFixedFrame_map_iff (hfd 0) mdifferentiableAt_id mdifferentiableAt_id rfl
        (.of_forall fun _ => rfl)).2 (isFixedFrame_id_stdFrame 0))).2 h
    refine ((h7.iff_sameSide _).2 (SphereInvolution.sameSide_reflect_last
      (mfderiv (𝓡 n) (𝓡 n) f 0).toLinearMap)).congr_point hR0.symm fun i => ?_
    rw [hR]
    exact hR' _ (map_zero _) _
  · refine hfix.congr_point hR0.symm fun i => ?_
    rw [hR, hR' _ (map_zero _)]
    congr 1
    rw [stdFrame_eq hk.le, linInvolution_single, ite_eq_left]
    have := i.2
    change (i : ℕ) < n - 1
    omega

theorem IsPositiveChart.contMDiff {e : Euc n → M} (h : A.IsPositiveChart e) :
    ContMDiff (𝓡 n) (𝓡 n) ∞ e := h.isLocalDiffeomorph.contMDiff

theorem IsPositiveChart.isOpenEmbedding {e : Euc n → M} (h : A.IsPositiveChart e) :
    IsOpenEmbedding e :=
  .of_continuous_injective_isOpenMap h.contMDiff.continuous h.injective
    h.isLocalDiffeomorph.isOpenMap

variable [T2Space M] [PreconnectedSpace M]

omit [IsManifold (𝓡 n) ∞ M] [PreconnectedSpace M] in
/-- **Insertion of a diffeomorphism of `ℝⁿ` of compact support** along an open embedding. -/
theorem exists_diffeomorph_insert {e : Euc n → M} (hi : Function.Injective e)
    (hd : IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ e) (φ : Euc n ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ Euc n) {R : ℝ}
    (hR : ∀ v, R ≤ ‖v‖ → φ v = v) :
    ∃ D : M ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ M, (∀ v, D (e v) = e (φ v)) ∧
      ∀ x ∉ e '' closedBall 0 R, D x = x := by
  let K : Set (Euc n) := closedBall 0 R
  have hKc : IsClosed (e '' K) :=
    ((isCompact_closedBall 0 R).image hd.contMDiff.continuous).isClosed
  have hφK : ∀ v ∉ K, φ v = v := fun v hv =>
    hR v (not_le.1 fun h => hv (mem_closedBall_zero_iff.2 h)).le
  have hφK' : ∀ v ∉ K, φ.symm v = v := fun v hv => by
    conv_lhs => rw [← hφK v hv]
    exact φ.symm_apply_apply v
  have h1 : ∀ v ∉ K, (e ∘ φ) v = id (e v) := fun v hv => congrArg e (hφK v hv)
  have h2 : ∀ v ∉ K, (e ∘ φ.symm) v = id (e v) := fun v hv => congrArg e (hφK' v hv)
  let D : M ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ M :=
    { toFun := graft e (e ∘ φ) id
      invFun := graft e (e ∘ φ.symm) id
      left_inv := fun x => (graft_comm (h := graft e (e ∘ φ.symm) id) (k := id) (f := id) hi h1
        (fun v => (graft_apply hi _).trans (congrArg e (φ.symm_apply_apply v)))
        (fun x hx => graft_of_notMem_image hi h2 hx) x)
      right_inv := fun x => (graft_comm (h := graft e (e ∘ φ) id) (k := id) (f := id) hi h2
        (fun v => (graft_apply hi _).trans (congrArg e (φ.apply_symm_apply v)))
        (fun x hx => graft_of_notMem_image hi h1 hx) x)
      contMDiff_toFun := contMDiff_graft hi hd h1 hKc
        (hd.contMDiff.comp φ.contMDiff) fun _ _ => contMDiffAt_id
      contMDiff_invFun := contMDiff_graft hi hd h2 hKc
        (hd.contMDiff.comp φ.symm.contMDiff) fun _ _ => contMDiffAt_id }
  exact ⟨D, fun v => graft_apply hi v, fun x hx => graft_of_notMem_image hi h1 hx⟩

omit [TopologicalSpace M] [ChartedSpace (Euc n) M] [IsManifold (𝓡 n) ∞ M] [T2Space M]
  [PreconnectedSpace M] in
/-- A fixed vector of large norm lies outside the image of a ball. -/
theorem exists_notMem_image (hk0 : k ≠ 0) (hk : k ≤ n) {e : Euc n → M}
    (hi : Function.Injective e) (R : ℝ) :
    ∃ w : Euc n, linInvolution n k w = w ∧ R < ‖w‖ ∧ e w ∉ e '' closedBall 0 R := by
  obtain ⟨w, hw, hwR⟩ := SphereInvolution.exists_norm_eq_linInvolution hk0 hk (R := |R| + 1)
    (by positivity)
  have h : R < ‖w‖ := by linarith [le_abs_self R]
  refine ⟨w, hw, h, ?_⟩
  rintro ⟨w', hw', h'⟩
  rw [hi h', mem_closedBall_zero_iff] at hw'
  linarith

omit [T2Space M] [PreconnectedSpace M] in
/-- A frame is not changed by a map that is the identity near the point. -/
theorem positive_of_eventuallyEq_id {T : M → M} {j : ℕ} {o : FixedOrientation (𝓡 n) T j}
    {f : M → M} {x : M} (hf : f =ᶠ[𝓝 x] id) {b : Fin j → TangentSpace (𝓡 n) x}
    (hb : o.Positive x b) : o.Positive (f x) fun i => mfderiv (𝓡 n) (𝓡 n) f x (b i) :=
  hb.congr_point hf.eq_of_nhds.symm fun i => by
    rw [hf.mfderiv_eq, mfderiv_id]
    rfl

/-- **Insertion of an equivariant diffeomorphism of `ℝⁿ` of compact support** along an invariant
chart. -/
theorem exists_isEquivalence_insert (hk0 : k ≠ 0) (hk : k ≤ n) (hF : IsPreconnected {x | A x = x})
    {e : Euc n → M} (he : A.IsPositiveChart e) (φ : Euc n ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ Euc n)
    (hφ : ∀ v, φ (linInvolution n k v) = linInvolution n k (φ v)) {R : ℝ}
    (hR : ∀ v, R ≤ ‖v‖ → φ v = v) :
    ∃ D, A.IsEquivalence A D ∧ ∀ v, D (e v) = e (φ v) := by
  obtain ⟨D, hD, hD'⟩ := exists_diffeomorph_insert he.injective he.isLocalDiffeomorph φ hR
  obtain ⟨w, hw, -, hwK⟩ := exists_notMem_image hk0 hk he.injective R
  have hDid : D =ᶠ[𝓝 (e w)] id := by
    filter_upwards [((isCompact_closedBall 0 R).image
      he.contMDiff.continuous).isClosed.isOpen_compl.mem_nhds hwK] with x hx using hD' x hx
  refine ⟨D, isEquivalence_of_point hF (fun x => ?_) (he.positive w)
    (positive_of_eventuallyEq_id hDid (he.positive w)) (he.fixedPositive w hw)
    (positive_of_eventuallyEq_id hDid (he.fixedPositive w hw)), hD⟩
  rcases mem_range_or_notMem_image x e (closedBall 0 R) with ⟨v, rfl⟩ | hx
  · rw [← he.apply_eq, hD, hD, hφ, he.apply_eq]
  · have hx' : A x ∉ e '' closedBall 0 R := by
      rintro ⟨v, hv, h⟩
      refine hx ⟨linInvolution n k v, ?_, by rw [he.apply_eq, h, A.involutive]⟩
      rwa [mem_closedBall_zero_iff, LinearIsometryEquiv.norm_map, ← mem_closedBall_zero_iff]
    rw [hD' _ hx, hD' _ hx']

/-- Near each point of the unit ball an invariant chart can be replaced by a rescaled one. -/
theorem exists_isEquivalence_smul (hk0 : k ≠ 0) (hk : k ≤ n) (hF : IsPreconnected {x | A x = x})
    {e : Euc n → M} (he : A.IsPositiveChart e) {r : ℝ} (hr : 0 < r) :
    ∃ D, A.IsEquivalence A D ∧ ∀ v, ‖v‖ ≤ 1 → D (e v) = e (r • v) := by
  obtain ⟨φ, h1, ⟨R, h2⟩, h3⟩ := realizesGerm_linear hk (r • ContinuousLinearMap.id ℝ (Euc n))
    (fun v => by simp) (sameSide_smul hr _) (sameSide_smul hr _)
  obtain ⟨δ, hδ, h3⟩ := Metric.eventually_nhds_iff_ball.1 h3
  have hc : (2 / δ : ℝ) ≠ 0 := by positivity
  obtain ⟨φ', h4, h5⟩ := exists_diffeomorph_conj_smul φ h1 hc
  obtain ⟨D, hD, h6⟩ := exists_isEquivalence_insert hk0 hk hF he φ' h4 (R := 2 / δ * |R|)
    fun v hv => by
      rw [h5, h2, smul_smul, mul_inv_cancel₀ hc, one_smul]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), ← div_eq_inv_mul,
        le_div_iff₀ (by positivity), mul_comm]
      exact (mul_le_mul_of_nonneg_left (le_abs_self R) (by positivity)).trans hv
  refine ⟨D, hD, fun v hv => ?_⟩
  rw [h6, h5, h3 _ ?_]
  · change e ((2 / δ) • r • ((2 / δ)⁻¹ • v)) = _
    rw [smul_comm r, smul_smul, mul_inv_cancel₀ hc, one_smul]
  · rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), inv_div]
    nlinarith [norm_nonneg v]

/-- **Uniqueness of invariant charts.** Two invariant charts of an involution whose fixed set is
connected agree on the unit ball up to an equivalence of the involution with itself. This is the
equivariant form of the disc theorem. -/
theorem exists_isEquivalence_chart (hk0 : k ≠ 0) (hk : k ≤ n) (hF : IsPreconnected {x | A x = x})
    {e e' : Euc n → M} (he : A.IsPositiveChart e) (he' : A.IsPositiveChart e') :
    ∃ H, A.IsEquivalence A H ∧ ∀ v, ‖v‖ ≤ 1 → H (e v) = e' v := by
  have hfix : ∀ {f : Euc n → M}, A.IsPositiveChart f → A (f 0) = f 0 := fun hf => by
    rw [← hf.apply_eq, map_zero]
  obtain ⟨H₀, h1, h2, -, h3, h4⟩ := exists_equivariant_diffeomorph_apply_eq A.involutive
    A.contMDiff (hfix he) (hfix he') hF
  have hH₀ : A.IsEquivalence A H₀ := ⟨h1, h4 _, h3 _⟩
  have he₁ := he.comp_isEquivalence hH₀
  set e₁ : Euc n → M := H₀ ∘ e with he₁_def
  have he₁0 : e₁ 0 = e' 0 := h2
  -- The change of charts near `0`.
  obtain ⟨ι, hι0, hιd, hιr⟩ : ∃ ι : M → Euc n, ι (e' 0) = 0 ∧
      IsLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞ ι (e' 0) ∧ ∀ᶠ y in 𝓝 (e' 0), e' (ι y) = y :=
    let hl := he'.isLocalDiffeomorph 0
    ⟨hl.localInverse, hl.localInverse_left_inv hl.localInverse_mem_target,
      hl.localInverse_isLocalDiffeomorphAt, hl.localInverse_eventuallyEq_right⟩
  let g : Euc n → Euc n := ι ∘ e₁
  have hg0 : g 0 = 0 := (congrArg ι he₁0).trans hι0
  have hgd : IsLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞ g 0 :=
    (he₁.isLocalDiffeomorph 0).comp _ _ (he₁0 ▸ hιd)
  have he₁t : Tendsto e₁ (𝓝 0) (𝓝 (e' 0)) :=
    he₁0 ▸ he₁.contMDiff.continuous.continuousAt (x := (0 : Euc n))
  have hge : e' ∘ g =ᶠ[𝓝 0] e₁ := he₁t.eventually hιr
  have hder : ∀ w : Euc n, (mfderiv (𝓡 n) (𝓡 n) e₁ 0 w : Euc n) =
      mfderiv (𝓡 n) (𝓡 n) e' (g 0) (mfderiv (𝓡 n) (𝓡 n) g 0 w) := fun w => by
    have h5 := mfderiv_comp_apply 0 ((he'.isLocalDiffeomorph (g 0)).mdifferentiableAt (by simp))
      (hgd.mdifferentiableAt (by simp)) w
    refine Eq.trans ?_ h5
    rw [hge.mfderiv_eq]
    rfl
  have hpt : e₁ 0 = e' (g 0) := by rw [hg0, he₁0]
  obtain ⟨φ, h5, ⟨R, h6⟩, h7⟩ := realizesGerm_linInvolution hk (g := g)
    (by
      filter_upwards [hgd.eventually] with v hv using hv.contMDiffAt.contDiffAt)
    hg0 (by
      have hL : Tendsto (linInvolution n k) (𝓝 0) (𝓝 0) :=
        (linInvolution n k).continuous.tendsto' _ _ (map_zero _)
      filter_upwards [hge, hL.eventually hge] with v h8 h9
      refine he'.injective (h9.trans ?_)
      rw [he₁.apply_eq, he'.apply_eq, ← h8]
      rfl)
    (by
      have h8 := (he₁.positive 0).congr_point hpt fun i => (hder _).symm
      have h9 := (sameSide_mfderiv_iff (he'.isLocalDiffeomorph (g 0))).1
        (((he'.positive (g 0)).iff_sameSide _).1 h8)
      rw [mfderiv_eq_fderiv] at h9
      exact h9)
    (by
      have h8 := (he₁.fixedPositive 0 (map_zero _)).congr_point hpt fun i => (hder _).symm
      have h9 := (sameSide_mfderiv_iff (he'.isLocalDiffeomorph (g 0))).1
        (((he'.fixedPositive (g 0) (by rw [hg0, map_zero])).iff_sameSide _).1 h8)
      rw [mfderiv_eq_fderiv] at h9
      exact h9)
  obtain ⟨D, hD, h8⟩ := exists_isEquivalence_insert hk0 hk hF he' φ h5 h6
  have h9 : ∀ᶠ v in 𝓝 0, D (e' v) = e₁ v := by
    filter_upwards [h7, hge] with v h10 h11
    rw [h8, h10]
    exact h11
  obtain ⟨δ, hδ, h9⟩ := Metric.eventually_nhds_iff_ball.1 h9
  obtain ⟨S, hS, h10⟩ := exists_isEquivalence_smul hk0 hk hF he (half_pos hδ)
  obtain ⟨S', hS', h11⟩ := exists_isEquivalence_smul hk0 hk hF he' (half_pos hδ)
  refine ⟨_, ((hS.trans hH₀).trans hD.symm).trans hS'.symm, fun v hv => ?_⟩
  change S'.symm (D.symm (H₀ (S (e v)))) = e' v
  have h12 : (δ / 2) • v ∈ ball (0 : Euc n) δ := by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    nlinarith [norm_nonneg v]
  have h13 : H₀ (e ((δ / 2) • v)) = D (e' ((δ / 2) • v)) := (h9 _ h12).symm
  rw [h10 v hv, h13, Diffeomorph.symm_apply_apply, ← h11 v hv, Diffeomorph.symm_apply_apply]

end TopComb.SmoothInvolution

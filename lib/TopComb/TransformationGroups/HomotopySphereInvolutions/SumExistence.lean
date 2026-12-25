module

public import TopComb.TransformationGroups.HomotopySphereInvolutions.Gluing

/-!
# Existence of connected sums along given charts

* `TopComb.SmoothInvolution.IsPositiveChart.exists_isSumAlong`: for all invariant charts `φ₁` of `A`
  and `φ₂` of `B` there is a connected sum of `A` and `B` along `φ₁` and `φ₂`;
* `TopComb.SmoothInvolution.IsSumAlong.compactSpace`: connected sums of closed manifolds are
  compact.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Metric Module

open scoped Manifold ContDiff

namespace TopComb

universe u v

open SphereInvolution

namespace SmoothInvolution

variable {n k : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (Euc n) M]
  [IsManifold (𝓡 n) ∞ M] {N : Type v} [TopologicalSpace N] [ChartedSpace (Euc n) N]
  [IsManifold (𝓡 n) ∞ N] {A : SmoothInvolution n k M} {B : SmoothInvolution n k N}
  {φ₁ : Euc n → M} {φ₂ : Euc n → N}

/-- A point that is not the centre of a chart lies outside the image of a small ball. -/
theorem IsPositiveChart.exists_notMem_closedBall (h : A.IsPositiveChart φ₁) {x : M}
    (hx : x ≠ φ₁ 0) : ∃ r > 0, x ∉ φ₁ '' closedBall 0 r := by
  by_cases h1 : x ∈ range φ₁
  · obtain ⟨v, rfl⟩ := h1
    have hv : 0 < ‖v‖ := norm_pos_iff.2 fun h0 => hx (by rw [h0])
    refine ⟨‖v‖ / 2, by positivity, ?_⟩
    rintro ⟨w, hw, hwv⟩
    rw [h.injective hwv, mem_closedBall_zero_iff] at hw
    linarith
  · exact ⟨1, one_pos, fun ⟨v, _, hv⟩ => h1 ⟨v, hv⟩⟩

theorem linInvolution_self (v : Euc n) : linInvolution n n v = v := by
  rw [coe_linInvolution_self, id]

/-- The chart `v ↦ φ(v')`, where `v'` is the inversion of `v`, preserves the orientations. -/
theorem IsPositiveChart.positive_comp_inversion (hk0 : k ≠ 0) (hk : k ≤ n)
    (h : A.IsPositiveChart φ₁) {v : Euc n} (hv : v ≠ 0) :
    A.orientation.Positive (φ₁ (inversion n v))
        (fun i => mfderiv (𝓡 n) (𝓡 n) (φ₁ ∘ inversion n) v (stdFrame n n i : Euc n)) ∧
      (linInvolution n k v = v → A.fixedOrientation.Positive (φ₁ (inversion n v))
        fun i => mfderiv (𝓡 n) (𝓡 n) (φ₁ ∘ inversion n) v (stdFrame n k i : Euc n)) := by
  have hd : ∀ w : Euc n, (mfderiv (𝓡 n) (𝓡 n) (φ₁ ∘ inversion n) v w : Euc n) =
      mfderiv (𝓡 n) (𝓡 n) φ₁ (inversion n v) (fderiv ℝ (inversion n) v w) := fun w => by
    have h1 := mfderiv_comp_apply v ((h.isLocalDiffeomorph (inversion n v)).mdifferentiableAt
      (by simp)) ((isLocalDiffeomorphAt_inversion hv).mdifferentiableAt (by simp)) w
    rw [mfderiv_eq_fderiv] at h1
    exact h1
  constructor
  · rw [(h.positive (inversion n v)).iff_sameSide]
    rw [show (fun i => mfderiv (𝓡 n) (𝓡 n) (φ₁ ∘ inversion n) v (stdFrame n n i : Euc n)) =
      fun i => mfderiv (𝓡 n) (𝓡 n) φ₁ (inversion n v) (fderiv ℝ (inversion n) v (stdFrame n n i))
      from funext fun i => hd _]
    exact (sameSide_mfderiv_iff (h.isLocalDiffeomorph _)).2
      (sameSide_fderiv_inversion (by lia) le_rfl hv (linInvolution_self v))
  · intro hL
    rw [(h.fixedPositive (inversion n v) (by rw [linInvolution_inversion, hL])).iff_sameSide]
    rw [show (fun i => mfderiv (𝓡 n) (𝓡 n) (φ₁ ∘ inversion n) v (stdFrame n k i : Euc n)) =
      fun i => mfderiv (𝓡 n) (𝓡 n) φ₁ (inversion n v) (fderiv ℝ (inversion n) v (stdFrame n k i))
      from funext fun i => hd _]
    exact (sameSide_mfderiv_iff (h.isLocalDiffeomorph _)).2 (sameSide_fderiv_inversion hk0 hk hv hL)

/-- A nonzero fixed vector of the linear involution. -/
theorem exists_ne_zero_linInvolution (hk0 : k ≠ 0) (hk : k ≤ n) :
    ∃ v : Euc n, v ≠ 0 ∧ linInvolution n k v = v := by
  refine ⟨EuclideanSpace.single ⟨0, by lia⟩ 1, fun h => ?_, ?_⟩
  · simpa using congrFun (congrArg (fun w : Euc n => (w : Fin n → ℝ)) h) ⟨0, by lia⟩
  · ext i
    simp only [linInvolution_apply]
    split_ifs with h
    · rfl
    · have : i ≠ ⟨0, by lia⟩ := fun h1 => h (by rw [h1]; exact Nat.pos_of_ne_zero hk0)
      simp [this]

/-- **Connected sums along given charts exist** (Bredon, *Introduction to Compact Transformation
Groups*, pp. 338, 340). For all invariant charts `φ₁` of `A` and `φ₂` of `B` there is a connected
sum of `A` and `B` along `φ₁` and `φ₂`. -/
theorem IsPositiveChart.exists_isSumAlong [T2Space M] [SecondCountableTopology M] [T2Space N]
    [SecondCountableTopology N] (hk0 : k ≠ 0) (hk : k ≤ n) (h₁ : A.IsPositiveChart φ₁)
    (h₂ : B.IsPositiveChart φ₂) :
    ∃ (P : Type (max u v)) (_ : TopologicalSpace P) (_ : ChartedSpace (Euc n) P)
      (_ : IsManifold (𝓡 n) ∞ P), T2Space P ∧ SecondCountableTopology P ∧
        ∃ (C : SmoothInvolution n k P) (j₁ : M → P) (j₂ : N → P),
          A.IsSumAlong B C φ₁ φ₂ j₁ j₂ := by
  obtain ⟨e, he, heL⟩ := exists_ne_zero_linInvolution hk0 hk
  have hO : IsOpen ({0}ᶜ : Set (Euc n)) := isOpen_compl_singleton
  have hU₁ : IsOpen ({φ₁ 0}ᶜ : Set M) := isOpen_compl_singleton
  have hU₂ : IsOpen ({φ₂ 0}ᶜ : Set N) := isOpen_compl_singleton
  have hm₁ : MapsTo φ₁ {0}ᶜ {φ₁ 0}ᶜ := fun v hv h0 => hv (h₁.injective h0)
  have hm₂ : MapsTo (φ₂ ∘ inversion n) {0}ᶜ {φ₂ 0}ᶜ := fun v hv h0 =>
    inversion_ne_zero hv (h₂.injective h0)
  have hd₂ : ∀ v ∈ ({0}ᶜ : Set (Euc n)), IsLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞ (φ₂ ∘ inversion n) v :=
    fun v hv => (isLocalDiffeomorphAt_inversion hv).comp (hg := h₂.isLocalDiffeomorph _)
  obtain ⟨P, i1, i2, hP, hT, hS, j₁, j₂, hG⟩ := exists_gluing (I := 𝓡 n) (I' := 𝓡 n)
    hO hU₁ hU₂ ⟨φ₁ e, hm₁ he⟩ hm₁ hm₂ h₁.injective.injOn
    (fun v _ w _ hvw => by
      rw [← inversion_inversion v, h₂.injective hvw, inversion_inversion])
    (fun v _ => h₁.isLocalDiffeomorph v) hd₂ (by
      intro x hx y hy hxy
      obtain ⟨r, hr, hxr⟩ := h₁.exists_notMem_closedBall hx
      obtain ⟨s, hs, hys⟩ := h₂.exists_notMem_closedBall hy
      have hK : IsCompact (closedBall (0 : Euc n) s⁻¹ \ ball 0 r) :=
        (isCompact_closedBall _ _).diff isOpen_ball
      have hK0 : closedBall (0 : Euc n) s⁻¹ \ ball 0 r ⊆ {0}ᶜ := fun v hv h0 =>
        hv.2 (by rw [mem_singleton_iff.1 h0]; exact mem_ball_self hr)
      obtain ⟨v, hv, hvxy⟩ := exists_of_mem_closure_of_isCompact hxy hK hK0
        (fun v hv => ((h₁.isLocalDiffeomorph v).contMDiffAt.continuousAt.prodMk
          (hd₂ v (hK0 hv)).contMDiffAt.continuousAt).continuousWithinAt) (by
          have h3 := ((isCompact_closedBall (0 : Euc n) r).image
            h₁.isLocalDiffeomorph.contMDiff.continuous).isClosed.isOpen_compl.mem_nhds hxr
          have h4 := ((isCompact_closedBall (0 : Euc n) s).image
            h₂.isLocalDiffeomorph.contMDiff.continuous).isClosed.isOpen_compl.mem_nhds hys
          filter_upwards [prod_mem_nhds h3 h4]
          rintro z ⟨hz1, hz2⟩ v hv rfl
          refine ⟨mem_closedBall_zero_iff.2 ?_, fun hvr => hz1 ⟨v, ball_subset_closedBall hvr, rfl⟩⟩
          by_contra h5
          refine hz2 ⟨inversion n v, mem_closedBall_zero_iff.2 ?_, rfl⟩
          rw [norm_inversion]
          exact inv_le_of_inv_le₀ hs (not_le.1 h5).le)
      exact ⟨v, hv, congrArg Prod.fst hvxy, congrArg Prod.snd hvxy⟩)
  have hA : ∀ x ∈ ({φ₁ 0}ᶜ : Set M), A x ∈ ({φ₁ 0}ᶜ : Set M) := fun x hx h0 =>
    hx (by rw [← A.involutive x, h0, h₁.apply_zero]; rfl)
  have hB : ∀ x ∈ ({φ₂ 0}ᶜ : Set N), B x ∈ ({φ₂ 0}ᶜ : Set N) := fun x hx h0 =>
    hx (by rw [← B.involutive x, h0, h₂.apply_zero]; rfl)
  have hglue : ∀ v, v ≠ 0 → j₁ (φ₁ v) = j₂ (φ₂ (inversion n v)) := fun v hv =>
    (hG.eq_iff _ (hm₁ hv) _ (hm₂ hv)).2 ⟨v, hv, rfl, rfl⟩
  obtain ⟨J, hJ₁, hJ₂⟩ := hG.exists_map (F₁ := j₁ ∘ A) (F₂ := j₂ ∘ B) fun v hv => by
    change j₁ (A (φ₁ v)) = j₂ (B (φ₂ (inversion n v)))
    rw [← h₁.apply_eq, ← h₂.apply_eq, linInvolution_inversion, hglue]
    simpa using hv
  have hJs : ContMDiff (𝓡 n) (𝓡 n) ∞ J := hG.contMDiff hU₁ hU₂ hJ₁ hJ₂
    (fun x hx => (hG.diffeo₁ _ (hA x hx)).contMDiffAt.comp x (A.contMDiff x))
    fun x hx => (hG.diffeo₂ _ (hB x hx)).contMDiffAt.comp x (B.contMDiff x)
  have hJi : Function.Involutive J := fun p => by
    rcases hG.cover p with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩
    · rw [hJ₁ x hx, Function.comp_apply, hJ₁ _ (hA x hx), Function.comp_apply, A.involutive]
    · rw [hJ₂ y hy, Function.comp_apply, hJ₂ _ (hB y hy), Function.comp_apply, B.involutive]
  -- The images of the frames of the charts agree.
  have hfr : ∀ v, v ≠ 0 → ∀ w : Euc n, (mfderiv (𝓡 n) (𝓡 n) j₁ (φ₁ v)
      (mfderiv (𝓡 n) (𝓡 n) φ₁ v w) : Euc n) = mfderiv (𝓡 n) (𝓡 n) j₂ (φ₂ (inversion n v))
        (mfderiv (𝓡 n) (𝓡 n) (φ₂ ∘ inversion n) v w) := fun v hv w => by
    have h3 := mfderiv_comp_apply v ((hG.diffeo₁ _ (hm₁ hv)).mdifferentiableAt (by simp))
      ((h₁.isLocalDiffeomorph v).mdifferentiableAt (by simp)) w
    have h4 := mfderiv_comp_apply v ((hG.diffeo₂ _ (hm₂ hv)).mdifferentiableAt (by simp))
      ((hd₂ v hv).mdifferentiableAt (by simp)) w
    have h5 : j₁ ∘ φ₁ =ᶠ[𝓝 v] j₂ ∘ (φ₂ ∘ inversion n) := by
      filter_upwards [hO.mem_nhds hv] with v' hv' using hglue v' hv'
    have h6 : (mfderiv (𝓡 n) (𝓡 n) (j₁ ∘ φ₁) v w : Euc n) =
        mfderiv (𝓡 n) (𝓡 n) (j₂ ∘ (φ₂ ∘ inversion n)) v w := by
      rw [h5.mfderiv_eq]
      rfl
    exact h3.symm.trans (h6.trans h4)
  obtain ⟨o, ho₁, ho₂⟩ := FixedOrientation.exists_of_cover (J := id) hU₁ hU₂ hG.diffeo₁ hG.diffeo₂
    hG.injOn₁ hG.injOn₂ hG.cover mdifferentiable_id mdifferentiable_id mdifferentiable_id
    (fun _ => id) (fun _ => id) (fun _ _ => rfl) (fun _ _ => rfl) A.orientation B.orientation (by
      intro x hx y hy hxy _
      obtain ⟨v, hv, rfl, rfl⟩ := (hG.eq_iff x hx y hy).1 hxy
      exact ⟨_, _, h₁.positive v, (h₂.positive_comp_inversion hk0 hk hv).1, fun i => hfr v hv _⟩)
  obtain ⟨o', ho₁', ho₂'⟩ := FixedOrientation.exists_of_cover hU₁ hU₂ hG.diffeo₁ hG.diffeo₂
    hG.injOn₁ hG.injOn₂ hG.cover (A.contMDiff.mdifferentiable (by simp))
    (B.contMDiff.mdifferentiable (by simp)) (hJs.mdifferentiable (by simp)) hA hB
    (fun x hx => (hJ₁ x hx).symm) (fun x hx => (hJ₂ x hx).symm) A.fixedOrientation
    B.fixedOrientation (by
      intro x hx y hy hxy hAx
      obtain ⟨v, hv, rfl, rfl⟩ := (hG.eq_iff x hx y hy).1 hxy
      have hL : linInvolution n k v = v := h₁.injective ((h₁.apply_eq v).trans hAx)
      exact ⟨_, _, h₁.fixedPositive v hL, (h₂.positive_comp_inversion hk0 hk hv).2 hL,
        fun i => hfr v hv _⟩)
  refine ⟨P, i1, i2, hP, hT, hS, ⟨J, hJs, hJi, ⟨j₁ (φ₁ e), ?_⟩, o, o'⟩, j₁, j₂, h₁, h₂,
    ⟨hG.diffeo₁, hG.injOn₁, fun x hx => (hJ₁ x hx).symm, ho₁, ho₁'⟩,
    ⟨hG.diffeo₂, hG.injOn₂, fun x hx => (hJ₂ x hx).symm, ho₂, ho₂'⟩, hglue, fun x y hx hy hxy => ?_,
    eq_univ_of_forall hG.cover⟩
  · rw [hJ₁ _ (hm₁ he), Function.comp_apply, ← h₁.apply_eq, heL]
  · obtain ⟨v, hv, h3, h4⟩ := (hG.eq_iff x hx y hy).1 hxy
    exact ⟨v, hv, h3, h4⟩

/-- Connected sums of closed manifolds are compact. -/
theorem IsSumAlong.compactSpace [CompactSpace M] [CompactSpace N] {P : Type*} [TopologicalSpace P]
    [ChartedSpace (Euc n) P] [IsManifold (𝓡 n) ∞ P] {C : SmoothInvolution n k P} {j₁ : M → P}
    {j₂ : N → P} (h : A.IsSumAlong B C φ₁ φ₂ j₁ j₂) : CompactSpace P := by
  have h1 : IsCompact (j₁ '' (φ₁ '' ball 0 (1 / 2))ᶜ) :=
    (h.chart₁.isLocalDiffeomorph.isOpenMap _ isOpen_ball).isClosed_compl.isCompact
      |>.image_of_continuousOn fun x hx => (h.emb₁.isLocalDiffeomorphAt x fun h0 => hx
        ⟨0, by simp, h0.symm⟩).contMDiffAt.continuousAt.continuousWithinAt
  have h2 : IsCompact (j₂ '' (φ₂ '' ball 0 (1 / 2))ᶜ) :=
    (h.chart₂.isLocalDiffeomorph.isOpenMap _ isOpen_ball).isClosed_compl.isCompact
      |>.image_of_continuousOn fun x hx => (h.emb₂.isLocalDiffeomorphAt x fun h0 => hx
        ⟨0, by simp, h0.symm⟩).contMDiffAt.continuousAt.continuousWithinAt
  refine ⟨(h1.union h2).of_isClosed_subset isClosed_univ fun p _ => ?_⟩
  rcases h.exists_preimage p with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩
  · exact .inl ⟨x, fun h3 => hx (image_mono ball_subset_closedBall h3), rfl⟩
  · exact .inr ⟨y, fun h3 => hy (image_mono ball_subset_closedBall h3), rfl⟩

end SmoothInvolution

end TopComb

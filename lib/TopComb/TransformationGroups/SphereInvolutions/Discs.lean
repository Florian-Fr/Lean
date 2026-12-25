module

public import TopComb.TransformationGroups.SphereInvolutions.Charts
public import TopComb.TransformationGroups.SphereInvolutions.Graft

/-!
# Uniqueness of invariant charts up to equivariant diffeomorphisms

* `TopComb.SphereInvolution.isEquivalence_of_point`: preservation of the orientations can be
  checked at one point;
* `TopComb.SphereInvolution.exists_isEquivalence_insert`: the insertion of an equivariant
  diffeomorphism of `ℝⁿ` with compact support along an invariant chart;
* `TopComb.SphereInvolution.exists_isEquivalence_chart`: two invariant charts of an involution with
  connected fixed set agree on the unit ball up to an equivalence of the involution with itself.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Metric Module

open scoped Manifold ContDiff

namespace TopComb

namespace SphereInvolution

variable {n k : ℕ} {A B C : SphereInvolution n k} {h h' : USph n ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ USph n}

theorem IsEquivalence.refl (A : SphereInvolution n k) :
    A.IsEquivalence A (Diffeomorph.refl (𝓡 n) (USph n) ∞) :=
  ⟨fun _ => rfl, .id _, .id _⟩

theorem IsEquivalence.symm (H : A.IsEquivalence B h) : B.IsEquivalence A h.symm where
  apply_eq x := h.injective ((h.apply_symm_apply _).trans
    ((congrArg B (h.apply_symm_apply x)).symm.trans (H.apply_eq _).symm))
  preserves := H.preserves.symm h fun _ => rfl
  preserves_fixed := H.preserves_fixed.symm h H.apply_eq

theorem IsEquivalence.trans (H : A.IsEquivalence B h) (H' : B.IsEquivalence C h') :
    A.IsEquivalence C (h.trans h') where
  apply_eq x := (congrArg h' (H.apply_eq x)).trans (H'.apply_eq _)
  preserves := H'.preserves.comp H.preserves (h'.mdifferentiable (by simp))
    (h.mdifferentiable (by simp))
  preserves_fixed := H'.preserves_fixed.comp H.preserves_fixed (h'.mdifferentiable (by simp))
    (h.mdifferentiable (by simp))

theorem Equivalent.refl (A : SphereInvolution n k) : A.Equivalent A := ⟨_, .refl A⟩

theorem Equivalent.symm (H : A.Equivalent B) : B.Equivalent A :=
  let ⟨_, H⟩ := H
  ⟨_, H.symm⟩

theorem Equivalent.trans (H : A.Equivalent B) (H' : B.Equivalent C) : A.Equivalent C :=
  let ⟨_, H⟩ := H
  let ⟨_, H'⟩ := H'
  ⟨_, H.trans H'⟩

theorem isPreconnected_univ_sph (hn : n ≠ 0) : IsPreconnected (univ : Set (USph n)) := by
  have : PreconnectedSpace (USph n) := Subtype.preconnectedSpace (isPreconnected_sphere (by
    rw [← finrank_eq_rank, finrank_euclideanSpace, Fintype.card_fin]
    exact_mod_cast (by omega : 1 < n + 1)) 0 1)
  exact isPreconnected_univ

/-- **Equivalences and orientations.** An equivariant diffeomorphism preserves the orientations if
it does so at one point of the sphere and at one point of the fixed set, if this set is connected.
-/
theorem isEquivalence_of_point (hn : n ≠ 0) (hF : IsPreconnected {x | A x = x})
    (hc : ∀ x, h (A x) = B (h x)) {x y : USph n} {b : Fin n → TangentSpace (𝓡 n) x}
    (hb : A.orientation.Positive x b)
    (hb' : B.orientation.Positive (h x) fun i => mfderiv (𝓡 n) (𝓡 n) h x (b i))
    {c : Fin k → TangentSpace (𝓡 n) y} (hc₁ : A.fixedOrientation.Positive y c)
    (hc₂ : B.fixedOrientation.Positive (h y) fun i => mfderiv (𝓡 n) (𝓡 n) h y (c i)) :
    A.IsEquivalence B h :=
  ⟨hc, FixedOrientation.preserves_of_isPreconnected h.isLocalDiffeomorph mdifferentiable_id
      mdifferentiable_id (fun _ => rfl)
      (by rw [show {x : USph n | id x = x} = univ from eq_univ_of_forall fun _ => rfl]
          exact isPreconnected_univ_sph hn) hb hb',
    FixedOrientation.preserves_of_isPreconnected h.isLocalDiffeomorph A.mdifferentiable
      B.mdifferentiable hc hF hc₁ hc₂⟩

/-- The composition of an invariant chart with an equivalence. -/
theorem IsPositiveChart.comp_isEquivalence {e : Euc n → USph n} (he : A.IsPositiveChart e)
    (H : A.IsEquivalence B h) : B.IsPositiveChart (h ∘ e) := by
  have hd : ∀ v w, mfderiv (𝓡 n) (𝓡 n) (h ∘ e) v w =
      mfderiv (𝓡 n) (𝓡 n) h (e v) (mfderiv (𝓡 n) (𝓡 n) e v w) := fun v w =>
    mfderiv_comp_apply v (h.mdifferentiable (by simp) _)
      ((he.isLocalDiffeomorph v).mdifferentiableAt (by simp)) w
  refine ⟨fun v => (he.isLocalDiffeomorph v).comp _ _ (h.isLocalDiffeomorph _),
    h.injective.comp he.injective, fun v => ?_, fun v => ?_, fun v hv => ?_⟩
  · exact (congrArg h (he.apply_eq v)).trans (H.apply_eq _)
  · exact (H.preserves _ _ (he.positive v)).congr_point rfl fun i => hd v _
  · exact (H.preserves_fixed _ _ (he.fixedPositive v hv)).congr_point rfl fun i => hd v _

/-- A fixed vector of the linear involution of given norm. -/
theorem exists_norm_eq_linInvolution (hk0 : k ≠ 0) (hk : k ≤ n) {R : ℝ} (hR : 0 ≤ R) :
    ∃ w : Euc n, linInvolution n k w = w ∧ ‖w‖ = R := by
  refine ⟨R • stdFrame n k ⟨0, Nat.pos_of_ne_zero hk0⟩, ?_, ?_⟩
  · rw [map_smul, linInvolution_stdFrame hk]
  · rw [stdFrame_eq hk, norm_smul]
    simp [abs_of_nonneg hR]

/-- **Insertion of a diffeomorphism of `ℝⁿ` of compact support** along an open embedding. -/
theorem exists_diffeomorph_insert {e : Euc n → USph n} (hi : Function.Injective e)
    (hd : IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ e) (φ : Euc n ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ Euc n) {R : ℝ}
    (hR : ∀ v, R ≤ ‖v‖ → φ v = v) :
    ∃ D : USph n ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ USph n, (∀ v, D (e v) = e (φ v)) ∧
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
  let D : USph n ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ USph n :=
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

/-- A fixed vector of large norm lies outside the image of a ball. -/
theorem exists_notMem_image (hk0 : k ≠ 0) (hk : k ≤ n) {e : Euc n → USph n}
    (hi : Function.Injective e) (R : ℝ) :
    ∃ w : Euc n, linInvolution n k w = w ∧ R < ‖w‖ ∧ e w ∉ e '' closedBall 0 R := by
  obtain ⟨w, hw, hwR⟩ := exists_norm_eq_linInvolution hk0 hk (R := |R| + 1) (by positivity)
  have h : R < ‖w‖ := by linarith [le_abs_self R]
  refine ⟨w, hw, h, ?_⟩
  rintro ⟨w', hw', h'⟩
  rw [hi h', mem_closedBall_zero_iff] at hw'
  linarith

/-- A frame is not changed by a map that is the identity near the point. -/
theorem positive_of_eventuallyEq_id {T : USph n → USph n} {j : ℕ} {o : FixedOrientation (𝓡 n) T j}
    {f : USph n → USph n} {x : USph n} (hf : f =ᶠ[𝓝 x] id) {b : Fin j → TangentSpace (𝓡 n) x}
    (hb : o.Positive x b) : o.Positive (f x) fun i => mfderiv (𝓡 n) (𝓡 n) f x (b i) :=
  hb.congr_point hf.eq_of_nhds.symm fun i => by
    rw [hf.mfderiv_eq, mfderiv_id]
    rfl

/-- **Insertion of an equivariant diffeomorphism of `ℝⁿ` of compact support** along an invariant
chart. -/
theorem exists_isEquivalence_insert (hk0 : k ≠ 0) (hk : k ≤ n) (hF : IsPreconnected {x | A x = x})
    {e : Euc n → USph n} (he : A.IsPositiveChart e) (φ : Euc n ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ Euc n)
    (hφ : ∀ v, φ (linInvolution n k v) = linInvolution n k (φ v)) {R : ℝ}
    (hR : ∀ v, R ≤ ‖v‖ → φ v = v) :
    ∃ D, A.IsEquivalence A D ∧ ∀ v, D (e v) = e (φ v) := by
  obtain ⟨D, hD, hD'⟩ := exists_diffeomorph_insert he.injective he.isLocalDiffeomorph φ hR
  obtain ⟨w, hw, -, hwK⟩ := exists_notMem_image hk0 hk he.injective R
  have hDid : D =ᶠ[𝓝 (e w)] id := by
    filter_upwards [((isCompact_closedBall 0 R).image
      he.contMDiff.continuous).isClosed.isOpen_compl.mem_nhds hwK] with x hx using hD' x hx
  refine ⟨D, isEquivalence_of_point (by omega) hF (fun x => ?_) (he.positive w)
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
    {e : Euc n → USph n} (he : A.IsPositiveChart e) {r : ℝ} (hr : 0 < r) :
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
    {e e' : Euc n → USph n} (he : A.IsPositiveChart e) (he' : A.IsPositiveChart e') :
    ∃ H, A.IsEquivalence A H ∧ ∀ v, ‖v‖ ≤ 1 → H (e v) = e' v := by
  have hfix : ∀ {f : Euc n → USph n}, A.IsPositiveChart f → A (f 0) = f 0 := fun hf => by
    rw [← hf.apply_eq, map_zero]
  obtain ⟨H₀, h1, h2, -, h3, h4⟩ := exists_equivariant_diffeomorph_apply_eq A.involutive
    A.contMDiff (hfix he) (hfix he') hF
  have hH₀ : A.IsEquivalence A H₀ := ⟨h1, h4 _, h3 _⟩
  have he₁ := he.comp_isEquivalence hH₀
  set e₁ : Euc n → USph n := H₀ ∘ e with he₁_def
  have he₁0 : e₁ 0 = e' 0 := h2
  -- The change of charts near `0`.
  obtain ⟨ι, hι0, hιd, hιr⟩ : ∃ ι : USph n → Euc n, ι (e' 0) = 0 ∧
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

end SphereInvolution

end TopComb

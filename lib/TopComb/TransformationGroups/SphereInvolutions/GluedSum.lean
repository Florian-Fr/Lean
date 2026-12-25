module

public import TopComb.TransformationGroups.SphereInvolutions.SumClasses

/-!
# Connected sums along invariant charts

* `TopComb.SphereInvolution.isSum_of_isConnectedSum`: a connected sum of `A` and `B` represents the
  sum of the classes;
* `TopComb.SphereInvolution.exists_isConnectedSum`: connected sums exist.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Metric Module

open scoped Manifold ContDiff

namespace TopComb

namespace SphereInvolution

variable {n k : ℕ} {A B C D : SphereInvolution n k} {hk0 : k ≠ 0} {hk : k ≤ n}

/-- **Connected sums represent the sum of the classes.** -/
theorem isSum_of_isConnectedSum (hk' : k < n) (h : IsConnectedSum A B C) :
    IsSum hk0 hk A B C := by
  obtain ⟨φ₁, φ₂, j₁, j₂, h₁, h₂, hj₁, hj₂, hg, hov, hun⟩ := h
  obtain ⟨t, Φ, hΦ, hΦφ⟩ := exists_isEquivalence_cpt hk0 hk hk' B h₂
  have hS := isPositiveChart_stereo hk0 hk
  refine ⟨φ₁, h₁, t, ⟨Φ, hΦ⟩, Equivalent.symm ?_⟩
  let N := rot n (stereo n 0)
  have hN : Φ (φ₂ 0) = N := hΦφ 0 (by simp)
  -- The part of the insertion in the chart is mapped by `j₂`.
  let g : Euc n → USph n := fun v => j₂ (Φ.symm (stereo n v))
  have hne : ∀ v, Φ.symm (stereo n v) ∈ ({φ₂ 0}ᶜ : Set (USph n)) := fun v h => by
    refine rot_stereo_zero ⟨v, ?_⟩
    rw [← Φ.apply_symm_apply (stereo n v), mem_singleton_iff.1 h, hN]
  have hinv : ∀ v : Euc n, 1 ≤ ‖v‖ → Φ.symm (stereo n v) = φ₂ (inversion n v) := fun v hv => by
    have hv0 : v ≠ 0 := by
      rintro rfl
      norm_num at hv
    refine Φ.injective ?_
    change Φ (Φ.symm _) = Φ _
    rw [Φ.apply_symm_apply, hΦφ _ (by rw [norm_inversion]; exact inv_le_one_of_one_le₀ hv),
      rot_stereo (inversion_ne_zero hv0), inversion_inversion]
  have hout : ∀ {v : Euc n}, v ∉ closedBall 0 1 → 1 < ‖v‖ := fun {v} hv =>
    not_le.1 fun h => hv (mem_closedBall_zero_iff.2 h)
  have hgj : ∀ v ∉ closedBall (0 : Euc n) 1, g v = j₁ (φ₁ v) := fun v hv => by
    have hv0 : v ≠ 0 := by
      rintro rfl
      exact hv (mem_closedBall_self zero_le_one)
    rw [hg v hv0]
    exact congrArg j₂ (hinv v (hout hv).le)
  have hx0 : ∀ x ∉ φ₁ '' closedBall 0 1, x ∈ ({φ₁ 0}ᶜ : Set (USph n)) := fun x hx h =>
    hx ⟨0, mem_closedBall_self zero_le_one, (mem_singleton_iff.1 h).symm⟩
  have hgd : IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ g := fun v =>
    ((isLocalDiffeomorph_stereo v).comp _ _ (Φ.symm.isLocalDiffeomorph _)).comp _ _
      (hj₂.isLocalDiffeomorphAt _ (hne v))
  have hgi : Function.Injective g := fun v w h =>
    injective_stereo (Φ.symm.injective (hj₂.injOn (hne v) (hne w) h))
  let F := graft φ₁ g j₁
  have hF₁ : ∀ v, F (φ₁ v) = g v := fun v => graft_apply h₁.injective v
  have hF₂ : ∀ x ∉ φ₁ '' closedBall 0 1, F x = j₁ x := fun x hx =>
    graft_of_notMem_image h₁.injective hgj hx
  have hFd : IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ F :=
    isLocalDiffeomorph_graft h₁.injective h₁.isLocalDiffeomorph hgj (h₁.isClosed_image 1) hgd
      fun x hx => hj₁.isLocalDiffeomorphAt x (hx0 x hx)
  have hFi : Function.Injective F := graft_injective h₁.injective hgj hgi
    (fun x hx y hy => hj₁.injOn (hx0 x hx) (hx0 y hy)) fun v hv x hx h => by
      obtain ⟨u, hu0, hux, hu⟩ := hov x _ (hx0 x hx) (hne v) h.symm
      have hu1 : 1 < ‖u‖ := hout fun hu => hx ⟨u, hu, hux⟩
      rw [← hinv u hu1.le] at hu
      rw [injective_stereo (Φ.symm.injective hu)] at hu1
      exact not_le.2 hu1 (mem_closedBall_zero_iff.1 hv)
  have hFs : Function.Surjective F := fun c => by
    have key : ∀ y, y ≠ φ₂ 0 → ∃ x, F x = j₂ y := fun y hy => by
      obtain ⟨v, hv⟩ := exists_stereo_eq (x := Φ y) fun h => hy (Φ.injective (h.trans hN.symm))
      exact ⟨φ₁ v, by rw [hF₁]; exact congrArg j₂ (by rw [hv, Φ.symm_apply_apply])⟩
    rcases hun.ge (mem_univ c) with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩
    · by_cases h : x ∈ φ₁ '' closedBall 0 1
      · obtain ⟨v, -, rfl⟩ := h
        have hv0 : v ≠ 0 := by
          rintro rfl
          exact hx rfl
        rw [hg v hv0]
        exact key _ fun h => inversion_ne_zero hv0 (h₂.injective h)
      · exact ⟨x, hF₂ x h⟩
    · exact key y hy
  let f : USph n ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ USph n := hFd.diffeomorphOfBijective ⟨hFi, hFs⟩
  have hfF : ⇑f = F := hFd.coe_diffeomorphOfBijective ⟨hFi, hFs⟩
  have hf : ∀ x, f x = F x := congrFun hfF
  obtain ⟨w, hw, -, hwK⟩ := exists_notMem_image hk0 hk h₁.injective 1
  have hFw : F =ᶠ[𝓝 (φ₁ w)] j₁ := eventuallyEq_graft h₁.injective hgj (h₁.isClosed_image 1) hwK
  have hd : ∀ u : Euc n, (mfderiv (𝓡 n) (𝓡 n) j₁ (φ₁ w) u : Euc n) =
      mfderiv (𝓡 n) (𝓡 n) f (φ₁ w) u := fun u => by
    have : mfderiv (𝓡 n) (𝓡 n) f (φ₁ w) = mfderiv (𝓡 n) (𝓡 n) j₁ (φ₁ w) := by
      rw [hfF]
      exact Filter.EventuallyEq.mfderiv_eq hFw
    rw [this]
    rfl
  refine ⟨f, isEquivalence_of_point (by omega) (isPreconnected_fixed hk0 hk' _) (fun x => ?_)
    (h₁.positive w) ((hj₁.positive _ (hx0 _ hwK) _ (h₁.positive w)).congr_point
      ((hf _).trans (hF₂ _ hwK)).symm fun i => (hd _).symm)
    (ins_fixedPositive h₁ hwK (h₁.fixedPositive w hw))
    ((hj₁.fixedPositive _ (hx0 _ hwK) _ (h₁.fixedPositive w hw)).congr_point
      ((hf _).trans (hF₂ _ hwK)).symm fun i => (hd _).symm)⟩
  rw [hf, hf]
  rcases mem_range_or_notMem_image x φ₁ (closedBall 0 1) with ⟨v, rfl⟩ | hx
  · rw [ins_apply, hF₁, hF₁, ← hj₂.apply_eq _ (hne v)]
    refine congrArg j₂ ?_
    rw [← hΦ.symm.apply_eq]
    exact congrArg Φ.symm (ins_apply hS v).symm
  · rw [ins_of_notMem h₁ hx, hF₂ _ hx, hF₂ _ (h₁.notMem_image hx), hj₁.apply_eq _ (hx0 x hx)]

/-! ### Existence -/

theorem isLocalDiffeomorphAt_stereoInv (v : Euc n) :
    IsLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞ (stereoInv n) (stereo n v) := by
  let h := isLocalDiffeomorph_stereo v
  refine isLocalDiffeomorphAt_congr h.localInverse_isLocalDiffeomorphAt ?_
  filter_upwards [h.localInverse_eventuallyEq_right] with x hx
  have h1 : stereo n (h.localInverse x) = x := hx
  conv_lhs => rw [← h1, stereoInv_stereo]

/-- **Embeddings given by a chart.** Let `Φ` be an equivalence of `A` with the normal form of `t`,
and let `c : ℝⁿ → Sⁿ` be an embedding that carries `t` to `C` and preserves the orientations. Then
`c ∘ s⁻¹ ∘ Φ` embeds the complement of the point `Φ⁻¹(1, 0)` of `A` into `C`. -/
theorem isEmbeddingOn_comp_stereoInv {t : LongInvolution n k}
    {Φ : USph n ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ USph n} (hΦ : A.IsEquivalence (cpt hk0 hk t) Φ) {p : USph n}
    (hp : Φ p = rot n (stereo n 0)) {c : Euc n → USph n}
    (hc : IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ c) (hi : Function.Injective c)
    (hcC : ∀ v, c (t v) = C (c v))
    (h₁ : ∀ v, C.orientation.Positive (c v)
      fun i => mfderiv (𝓡 n) (𝓡 n) c v (stdFrame n n i : Euc n))
    (h₂ : ∀ v b, t.fixedOrientation.Positive v b → C.fixedOrientation.Positive (c v)
      fun i => mfderiv (𝓡 n) (𝓡 n) c v (b i)) :
    A.IsEmbeddingOn C {p}ᶜ (c ∘ stereoInv n ∘ Φ) := by
  have hS := isPositiveChart_stereo hk0 hk
  have hex : ∀ x ∈ ({p}ᶜ : Set (USph n)), ∃ v, stereo n v = Φ x := fun x hx =>
    exists_stereo_eq fun h => hx (Φ.injective (h.trans hp.symm))
  have hval : ∀ x v, stereo n v = Φ x → (stereoInv n ∘ Φ) x = v := fun x v h => by
    rw [Function.comp_apply, ← h, stereoInv_stereo]
  have hψ : ∀ x ∈ ({p}ᶜ : Set (USph n)),
      IsLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞ (stereoInv n ∘ Φ) x := fun x hx => by
    obtain ⟨v, hv⟩ := hex x hx
    exact (Φ.isLocalDiffeomorph x).comp _ _ (hv ▸ isLocalDiffeomorphAt_stereoInv v)
  have hs : ∀ x ∈ ({p}ᶜ : Set (USph n)), stereo n ((stereoInv n ∘ Φ) x) = Φ x := fun x hx => by
    obtain ⟨v, hv⟩ := hex x hx
    rw [hval x v hv, hv]
  -- The differentials.
  have hd : ∀ x ∈ ({p}ᶜ : Set (USph n)), ∀ w : TangentSpace (𝓡 n) x,
      (mfderiv (𝓡 n) (𝓡 n) Φ x w : Euc n) = mfderiv (𝓡 n) (𝓡 n) (stereo n)
        ((stereoInv n ∘ Φ) x) (mfderiv (𝓡 n) (𝓡 n) (stereoInv n ∘ Φ) x w) := fun x hx w => by
    refine Eq.trans ?_ (mfderiv_comp_apply x ((isLocalDiffeomorph_stereo _).mdifferentiableAt
      (by simp)) ((hψ x hx).mdifferentiableAt (by simp)) w)
    have : Φ =ᶠ[𝓝 x] stereo n ∘ (stereoInv n ∘ Φ) := by
      filter_upwards [isOpen_compl_singleton.mem_nhds hx] with y hy using (hs y hy).symm
    rw [this.mfderiv_eq]
    rfl
  have hd' : ∀ x ∈ ({p}ᶜ : Set (USph n)), ∀ w : TangentSpace (𝓡 n) x,
      (mfderiv (𝓡 n) (𝓡 n) (c ∘ stereoInv n ∘ Φ) x w : Euc n) = mfderiv (𝓡 n) (𝓡 n) c
        ((stereoInv n ∘ Φ) x) (mfderiv (𝓡 n) (𝓡 n) (stereoInv n ∘ Φ) x w) := fun x hx w =>
    mfderiv_comp_apply x ((hc _).mdifferentiableAt (by simp))
      ((hψ x hx).mdifferentiableAt (by simp)) w
  refine ⟨fun x hx => (hψ x hx).comp _ _ (hc _), fun x hx y hy h => ?_, fun x hx => ?_,
    fun x hx b hb => ?_, fun x hx b hb => ?_⟩
  · exact Φ.injective ((hs x hx).symm.trans ((congrArg (stereo n) (hi h)).trans (hs y hy)))
  · change c (stereoInv n (Φ (A x))) = C (c (stereoInv n (Φ x)))
    obtain ⟨v, hv⟩ := hex x hx
    rw [hΦ.apply_eq, ← hv, show cpt hk0 hk t (stereo n v) = stereo n (t v) from ins_apply hS v,
      stereoInv_stereo, stereoInv_stereo, hcC]
  · have h3 := (hΦ.preserves x b hb).congr_point (hs x hx).symm fun i => (hd x hx _).symm
    have h4 := (sameSide_mfderiv_iff (isLocalDiffeomorph_stereo _)).1
      (((hS.positive _).iff_sameSide _).1 h3)
    exact (((h₁ _).iff_sameSide _).2 ((sameSide_mfderiv_iff (hc _)).2 h4)).congr_point rfl
      fun i => hd' x hx _
  · have h3 := (hΦ.preserves_fixed x b hb).congr_point (hs x hx).symm fun i => (hd x hx _).symm
    have h5 : t ((stereoInv n ∘ Φ) x) = (stereoInv n ∘ Φ) x := by
      refine injective_stereo ((ins_apply (hk0 := hk0) (hk := hk) hS _).symm.trans ?_)
      exact (cpt hk0 hk t).fixedOrientation.apply_eq_of_positive h3
    obtain ⟨b', hb'⟩ := t.fixedOrientation.exists_positive h5
    have h6 := (sameSide_mfderiv_iff (isLocalDiffeomorph_stereo _)).1
      (((ins_fixedPositive_chart (hk0 := hk0) (hk := hk) hS hb').iff_sameSide _).1 h3)
    exact (h₂ _ _ ((hb'.iff_sameSide _).2 h6)).congr_point rfl fun i => hd' x hx _

/-- The rescaled parametrization of a ball. -/
def scaledBall (r s : ℝ) (v : Euc n) : Euc n := ballParam 0 r (s • v)

theorem IsPositiveChart.comp_scaledBall (hk : k ≤ n) {e : Euc n → USph n} (h : A.IsPositiveChart e)
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s) : A.IsPositiveChart (e ∘ scaledBall r s) := by
  have h1 := h.comp_ballParam hk (map_zero _) hr
  let S : Euc n ≃L[ℝ] Euc n := ContinuousLinearEquiv.smulLeft (Units.mk0 s hs.ne')
  have hS : ∀ v, S v = s • v := fun _ => rfl
  have hd : ∀ w : Euc n, (mfderiv (𝓡 n) (𝓡 n) S 0 w : Euc n) = s • w := fun w => by
    rw [mfderiv_eq_fderiv, S.fderiv]
    rfl
  refine h1.comp hk (θ := S) S.toDiffeomorph.isLocalDiffeomorph S.injective
    (fun v => by rw [hS, hS, map_smul]) (map_zero _) ?_ ?_ <;>
  · simp only [hd]
    exact sameSide_smul hs _

theorem scaledBall_eq {r s : ℝ} (hr : 0 < r) (v : Euc n) :
    scaledBall r s v = (r * (√(1 + s ^ 2 * ‖v‖ ^ 2))⁻¹ * s) • v := by
  rw [scaledBall, ballParam_apply 0 hr, zero_add, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    smul_smul, smul_smul]

theorem norm_scaledBall_sq {r s : ℝ} (hr : 0 < r) (v : Euc n) :
    ‖scaledBall r s v‖ ^ 2 = r ^ 2 * s ^ 2 * ‖v‖ ^ 2 / (1 + s ^ 2 * ‖v‖ ^ 2) := by
  have h : 0 < 1 + s ^ 2 * ‖v‖ ^ 2 := by positivity
  rw [scaledBall_eq hr, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, mul_pow, mul_pow, inv_pow,
    Real.sq_sqrt h.le]
  field_simp

theorem injective_scaledBall {r s : ℝ} (hs : 0 < s) :
    Function.Injective (scaledBall r s : Euc n → Euc n) := fun _ _ h =>
  smul_right_injective _ hs.ne' (injective_ballParam 0 r h)

theorem exists_scaledBall_eq {r s : ℝ} (hr : 0 < r) (hs : 0 < s) {u : Euc n} (hu : ‖u‖ < r) :
    ∃ v, scaledBall r s v = u := by
  have h : u ∈ (OpenPartialHomeomorph.univBall (0 : Euc n) r).target := by
    rwa [OpenPartialHomeomorph.univBall_target _ hr, mem_ball_zero_iff]
  refine ⟨s⁻¹ • (OpenPartialHomeomorph.univBall (0 : Euc n) r).symm u, ?_⟩
  rw [scaledBall, smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
  exact (OpenPartialHomeomorph.univBall (0 : Euc n) r).right_inv h

/-- Positive multiples of a vector with the same norm agree. -/
theorem smul_eq_smul_of_norm {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {v : Euc n} (hv : v ≠ 0)
    (h : ‖a • v‖ ^ 2 = ‖b • v‖ ^ 2) : a • v = b • v := by
  have h1 := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos ha, abs_of_pos hb] at h1
  rw [mul_right_cancel₀ (norm_ne_zero_iff.2 hv) h1]

/-- The identity between the radial maps that makes the two copies fit together. -/
theorem scaledBall_inversion {v : Euc n} (hv : v ≠ 0) {s : ℝ} (hs : 0 < s) (hs' : s ^ 2 = 15⁻¹) :
    scaledBall 2 s (inversion n (scaledBall 1 (1 / 2) (inversion n v))) =
      inversion n (scaledBall 2 s (inversion n (scaledBall 1 (1 / 2) v))) := by
  have h0 : 0 < ‖v‖ := norm_pos_iff.2 hv
  have hn₁ := fun u : Euc n => norm_scaledBall_sq (r := 1) (s := 1 / 2) one_pos u
  have hn₂ := fun u : Euc n => norm_scaledBall_sq (r := 2) (s := s) two_pos u
  -- Both sides are positive multiples of `v`.
  have hσ : ∀ r s : ℝ, 0 < r → 0 < s → ∀ u : Euc n, ∃ c : ℝ, 0 < c ∧ scaledBall r s u = c • u :=
    fun r s hr hs u => by
    refine ⟨_, ?_, scaledBall_eq hr u⟩
    exact mul_pos (mul_pos hr (inv_pos.2 (Real.sqrt_pos.2 (by positivity)))) hs
  have hτ : ∀ u : Euc n, u ≠ 0 → ∃ c : ℝ, 0 < c ∧ inversion n u = c • reflectFirst n u :=
    fun u hu =>
    ⟨_, inv_pos.2 (pow_pos (norm_pos_iff.2 hu) 2), inversion_eq u⟩
  have hne : ∀ {c : ℝ} {u : Euc n}, 0 < c → u ≠ 0 → c • u ≠ 0 := fun hc hu =>
    smul_ne_zero hc.ne' hu
  have hR : reflectFirst n v ≠ 0 := by
    rwa [← norm_ne_zero_iff, norm_reflectFirst, norm_ne_zero_iff]
  have key₁ : ∃ c : ℝ, 0 < c ∧ scaledBall 2 s (inversion n (scaledBall 1 (1 / 2) (inversion n v))) =
      c • v := by
    obtain ⟨c₁, h₁, e₁⟩ := hτ v hv
    obtain ⟨c₂, h₂, e₂⟩ := hσ 1 (1 / 2) one_pos (by norm_num) (inversion n v)
    rw [e₁, smul_smul] at e₂
    obtain ⟨c₃, h₃, e₃⟩ := hτ _ (hne (mul_pos h₂ h₁) hR)
    rw [map_smul, reflectFirst_reflectFirst, smul_smul] at e₃
    obtain ⟨c₄, h₄, e₄⟩ := hσ 2 s two_pos hs ((c₃ * (c₂ * c₁)) • v)
    exact ⟨c₄ * (c₃ * (c₂ * c₁)), by positivity, by rw [e₁, e₂, e₃, e₄, smul_smul]⟩
  have key₂ : ∃ c : ℝ, 0 < c ∧ inversion n (scaledBall 2 s (inversion n (scaledBall 1 (1 / 2) v))) =
      c • v := by
    obtain ⟨c₂, h₂, e₂⟩ := hσ 1 (1 / 2) one_pos (by norm_num) v
    obtain ⟨c₃, h₃, e₃⟩ := hτ _ (hne h₂ hv)
    rw [map_smul, smul_smul] at e₃
    obtain ⟨c₄, h₄, e₄⟩ := hσ 2 s two_pos hs ((c₃ * c₂) • reflectFirst n v)
    rw [smul_smul] at e₄
    obtain ⟨c₅, h₅, e₅⟩ := hτ _ (hne (mul_pos h₄ (mul_pos h₃ h₂)) hR)
    rw [map_smul, reflectFirst_reflectFirst, smul_smul] at e₅
    exact ⟨c₅ * (c₄ * (c₃ * c₂)), by positivity, by rw [e₂, e₃, e₄, e₅]⟩
  obtain ⟨a, ha, h₁⟩ := key₁
  obtain ⟨b, hb, h₂⟩ := key₂
  rw [h₁, h₂]
  refine smul_eq_smul_of_norm ha hb hv ?_
  rw [← h₁, ← h₂]
  simp only [hn₂, norm_inversion, inv_pow, hn₁, hs']
  field_simp
  ring

/-- **Connected sums exist** (Bredon, *Introduction to Compact Transformation Groups*, p. 338). -/
theorem exists_isConnectedSum (hk0 : k ≠ 0) (hk' : k < n) (A B : SphereInvolution n k) :
    ∃ C, IsConnectedSum A B C := by
  have hk := hk'.le
  obtain ⟨e₁, he₁⟩ := exists_isPositiveChart' hk' A
  obtain ⟨e₂, he₂⟩ := exists_isPositiveChart' hk' B
  obtain ⟨tA, ΦA, hA, hAe⟩ := exists_isEquivalence_cpt hk0 hk hk' A he₁
  obtain ⟨tB, ΦB, hB, hBe⟩ := exists_isEquivalence_cpt hk0 hk hk' B he₂
  obtain ⟨s, hs, hs'⟩ : ∃ s : ℝ, 0 < s ∧ s ^ 2 = 15⁻¹ :=
    ⟨√15⁻¹, Real.sqrt_pos.2 (by norm_num), Real.sq_sqrt (by norm_num)⟩
  let σ : Euc n → Euc n := scaledBall 2 s
  let α : Euc n → Euc n := scaledBall 1 (1 / 2)
  have hσn : ∀ u : Euc n, ‖σ u‖ ^ 2 = 4 * ‖u‖ ^ 2 / (15 + ‖u‖ ^ 2) := fun u => by
    rw [norm_scaledBall_sq two_pos, hs']
    field_simp
    ring
  have hα1 : ∀ u, ‖α u‖ < 1 := fun u => norm_ballParam_lt _
  have hα0 : ∀ u, u ≠ 0 → α u ≠ 0 := fun u hu h =>
    hu (injective_scaledBall (by norm_num) (h.trans (by simp [scaledBall, ballParam])))
  have hα00 : α 0 = 0 := by simp [α, scaledBall, ballParam]
  have hσ2 : ∀ u : Euc n, ‖σ u‖ ^ 2 < 4 := fun u => by
    rw [hσn, div_lt_iff₀ (by positivity)]
    nlinarith [sq_nonneg ‖u‖]
  have hσi : Function.Injective σ := injective_scaledBall hs
  have h₀ := (isPositiveChart_stereo hk0 hk).comp_scaledBall hk two_pos hs
  have h₁ := (isPositiveChart_rot_stereo hk0 hk).comp_scaledBall hk two_pos hs
  -- The two charts meet only in the annulus.
  have hmeet : ∀ a b : Euc n, stereo n (σ a) = rot n (stereo n (σ b)) →
      σ b ≠ 0 ∧ σ a = inversion n (σ b) ∧ 1 < ‖a‖ ∧ 1 < ‖b‖ := fun a b h => by
    have hb : σ b ≠ 0 := fun h0 => rot_stereo_zero ⟨σ a, by rw [h, h0]⟩
    have h2 : σ a = inversion n (σ b) := injective_stereo (h.trans (rot_stereo hb))
    have h3 : ‖σ a‖ ^ 2 * ‖σ b‖ ^ 2 = 1 := by
      rw [h2, norm_inversion, inv_pow,
        inv_mul_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.2 hb))]
    have h4 : ∀ u w : Euc n, ‖σ u‖ ^ 2 * ‖σ w‖ ^ 2 = 1 → 1 < ‖u‖ := fun u w h => by
      have h5 : 1 / 4 < ‖σ u‖ ^ 2 := by nlinarith [hσ2 w, sq_nonneg ‖σ u‖, sq_nonneg ‖σ w‖]
      rw [hσn, lt_div_iff₀ (by positivity)] at h5
      nlinarith [norm_nonneg u]
    exact ⟨hb, h2, h4 a b h3, h4 b a (by rw [mul_comm]; exact h3)⟩
  have hd : ∀ v, ((rot n ∘ stereo n) ∘ σ) v ∉ (stereo n ∘ σ) '' closedBall 0 1 := by
    rintro v ⟨u, hu, h⟩
    exact not_le.2 (hmeet u v h).2.2.1 (mem_closedBall_zero_iff.1 hu)
  have hd' : ∀ v, (stereo n ∘ σ) v ∉ ((rot n ∘ stereo n) ∘ σ) '' closedBall 0 1 := by
    rintro v ⟨u, hu, h⟩
    exact not_le.2 (hmeet v u h.symm).2.2.2 (mem_closedBall_zero_iff.1 hu)
  let D := ins hk0 hk (linear hk0 hk) _ h₀ tA
  have h₁' : D.IsPositiveChart ((rot n ∘ stereo n) ∘ σ) := h₀.ins h₁ hd
  let C := ins hk0 hk D _ h₁' tB
  have hφ : ∀ {A : SphereInvolution n k} {t} {Φ : USph n ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ USph n} {e},
      A.IsEquivalence (cpt hk0 hk t) Φ → (∀ v, ‖v‖ ≤ 1 → Φ (e v) = rot n (stereo n v)) →
      ∀ v, Φ ((e ∘ α) v) = rot n (stereo n (α v)) := fun _ he v => he _ (hα1 v).le
  have hφ0 : ∀ {A : SphereInvolution n k} {t} {Φ : USph n ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ USph n} {e},
      A.IsEquivalence (cpt hk0 hk t) Φ → (∀ v, ‖v‖ ≤ 1 → Φ (e v) = rot n (stereo n v)) →
      Φ ((e ∘ α) 0) = rot n (stereo n 0) := fun h he => by rw [hφ h he, hα00]
  have hφ' : ∀ {A : SphereInvolution n k} {t} {Φ : USph n ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ USph n} {e},
      A.IsEquivalence (cpt hk0 hk t) Φ → (∀ v, ‖v‖ ≤ 1 → Φ (e v) = rot n (stereo n v)) →
      ∀ v, v ≠ 0 → stereoInv n (Φ ((e ∘ α) v)) = inversion n (α v) := fun h he v hv => by
    rw [hφ h he, rot_stereo (hα0 v hv), stereoInv_stereo]
  have hkey : ∀ v, v ≠ 0 → σ (inversion n (α (inversion n v))) =
      inversion n (σ (inversion n (α v))) := fun v hv => scaledBall_inversion hv hs hs'
  refine ⟨C, e₁ ∘ α, e₂ ∘ α, (stereo n ∘ σ) ∘ stereoInv n ∘ ΦA,
    ((rot n ∘ stereo n) ∘ σ) ∘ stereoInv n ∘ ΦB,
    he₁.comp_scaledBall hk one_pos (by norm_num), he₂.comp_scaledBall hk one_pos (by norm_num),
    isEmbeddingOn_comp_stereoInv hA (hφ0 hA hAe) h₀.isLocalDiffeomorph h₀.injective (fun v => ?_)
      h₀.positive (fun v b hb => ins_fixedPositive h₁' (hd' v) (ins_fixedPositive_chart h₀ hb)),
    isEmbeddingOn_comp_stereoInv hB (hφ0 hB hBe) h₁.isLocalDiffeomorph h₁.injective (fun v => ?_)
      h₁.positive (fun v b hb => ins_fixedPositive_chart h₁' hb), fun v hv => ?_,
    fun x y hx hy hxy => ?_, eq_univ_of_forall fun c => ?_⟩
  · exact (ins_apply h₀ v).symm.trans (ins_of_notMem h₁' (hd' v)).symm
  · exact (ins_apply h₁' v).symm
  · change stereo n (σ (stereoInv n (ΦA _))) = rot n (stereo n (σ (stereoInv n (ΦB _))))
    have hτv := inversion_ne_zero hv
    rw [hφ' hA hAe v hv, hφ' hB hBe _ hτv, rot_stereo, hkey v hv, inversion_inversion]
    exact fun h => inversion_ne_zero (hα0 _ hτv) (hσi (h.trans
      (by simp [σ, scaledBall, ballParam] : (0 : Euc n) = σ 0)))
  · obtain ⟨a, ha⟩ := exists_stereo_eq (x := ΦA x) fun h =>
      hx (ΦA.injective (h.trans (hφ0 hA hAe).symm))
    obtain ⟨b, hb⟩ := exists_stereo_eq (x := ΦB y) fun h =>
      hy (ΦB.injective (h.trans (hφ0 hB hBe).symm))
    have h2 : stereo n (σ a) = rot n (stereo n (σ b)) := by
      have h3 : stereo n (σ (stereoInv n (ΦA x))) = rot n (stereo n (σ (stereoInv n (ΦB y)))) := hxy
      rwa [← ha, ← hb, stereoInv_stereo, stereoInv_stereo] at h3
    obtain ⟨hb0, h3, ha1, -⟩ := hmeet a b h2
    have ha0 : a ≠ 0 := by
      rintro rfl
      norm_num at ha1
    -- The point `v` with `α(v) = τ(a)`.
    obtain ⟨v, hv⟩ : ∃ v, α v = inversion n a := exists_scaledBall_eq one_pos (by norm_num) (by
      rw [norm_inversion]
      exact inv_lt_one_of_one_lt₀ ha1)
    have hv0 : v ≠ 0 := by
      rintro rfl
      exact inversion_ne_zero ha0 (hv.symm.trans hα00)
    refine ⟨v, hv0, ΦA.injective ?_, ΦB.injective ?_⟩
    · refine (hφ hA hAe v).trans ?_
      rw [hv, rot_stereo (inversion_ne_zero ha0), inversion_inversion]
      exact ha
    · refine (hφ hB hBe _).trans ?_
      have hne := hα0 _ (inversion_ne_zero hv0)
      rw [rot_stereo hne]
      refine Eq.trans (congrArg (stereo n) (hσi ?_)) hb
      rw [hkey v hv0, hv, inversion_inversion, h3, inversion_inversion]
  · -- The images cover the sphere.
    have hs2 : ∀ u : Euc n, ‖u‖ < 2 → ∃ a, σ a = u := fun u hu =>
      exists_scaledBall_eq two_pos hs hu
    have hcov : (∃ a, stereo n (σ a) = c) ∨ ∃ b, rot n (stereo n (σ b)) = c := by
      by_cases hc : c = rot n (stereo n 0)
      · obtain ⟨b, hb⟩ := hs2 0 (by simp)
        exact Or.inr ⟨b, by rw [hb, hc]⟩
      obtain ⟨u, rfl⟩ := exists_stereo_eq hc
      by_cases hu : ‖u‖ < 2
      · obtain ⟨a, ha⟩ := hs2 u hu
        exact Or.inl ⟨a, by rw [ha]⟩
      · have hu0 : u ≠ 0 := by
          rintro rfl
          simp at hu
        obtain ⟨b, hb⟩ := hs2 (inversion n u) (by
          rw [norm_inversion]
          exact (inv_le_one_of_one_le₀ (by linarith)).trans_lt one_lt_two)
        exact Or.inr ⟨b, by rw [hb, rot_stereo (inversion_ne_zero hu0), inversion_inversion]⟩
    have hx : ∀ {A : SphereInvolution n k} {t} {Φ : USph n ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ USph n} {e},
        A.IsEquivalence (cpt hk0 hk t) Φ → (∀ v, ‖v‖ ≤ 1 → Φ (e v) = rot n (stereo n v)) →
        ∀ a, Φ.symm (stereo n a) ∈ ({(e ∘ α) 0}ᶜ : Set (USph n)) := fun {_ _ Φ _} h he a h' =>
      rot_stereo_zero ⟨a, by rw [← hφ0 h he, ← mem_singleton_iff.1 h', Φ.apply_symm_apply]⟩
    rcases hcov with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · refine Or.inl ⟨_, hx hA hAe a, ?_⟩
      change stereo n (σ (stereoInv n (ΦA (ΦA.symm _)))) = _
      rw [ΦA.apply_symm_apply, stereoInv_stereo]
    · refine Or.inr ⟨_, hx hB hBe b, ?_⟩
      change rot n (stereo n (σ (stereoInv n (ΦB (ΦB.symm _))))) = _
      rw [ΦB.apply_symm_apply, stereoInv_stereo]

end SphereInvolution

end TopComb

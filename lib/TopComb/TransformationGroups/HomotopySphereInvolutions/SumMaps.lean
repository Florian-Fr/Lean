module

public import TopComb.TransformationGroups.HomotopySphereInvolutions.Charts
public import TopComb.TransformationGroups.SphereInvolutions.GluedSum

/-!
# Maps out of a connected sum

* `TopComb.SmoothInvolution.IsSumAlong`: the object `C` is the connected sum of `A` and `B` along
  the charts `φ₁`, `φ₂`, with the embeddings `j₁`, `j₂` of the punctured manifolds;
* `TopComb.SmoothInvolution.IsSumAlong.exists_map`: equivariant orientation-preserving embeddings of
  parts of `A` and of `B` that agree on the common part define an embedding of the sum;
* `TopComb.SmoothInvolution.IsSumAlong.equivalent`: two connected sums along any charts are
  equivalent.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Metric Module

open scoped Manifold ContDiff

namespace TopComb

open SphereInvolution

section Frames

variable {E E' H H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [TopologicalSpace H] [TopologicalSpace H'] {I : ModelWithCorners ℝ E H}
  {I' : ModelWithCorners ℝ E' H'} {M M' : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 1 M'] {m : ℕ}

/-- If a local diffeomorphism maps positive frames at a fixed point to positive frames, all positive
frames at the image are of this form. -/
theorem FixedOrientation.exists_positive_of_map {T : M → M} {T' : M' → M'}
    {o : FixedOrientation I T m} {o' : FixedOrientation I' T' m} {j : M → M'} {x : M}
    (hj : IsLocalDiffeomorphAt I I' ∞ j x) (hx : T x = x)
    (h : ∀ b, o.Positive x b → o'.Positive (j x) fun i => mfderiv I I' j x (b i))
    {c : Fin m → TangentSpace I' (j x)} (hc : o'.Positive (j x) c) :
    ∃ b, o.Positive x b ∧ c = fun i => mfderiv I I' j x (b i) := by
  obtain ⟨L, hL⟩ := exists_continuousLinearEquiv_mfderiv hj
  obtain ⟨b₀, hb₀⟩ := o.exists_positive hx
  have h1 : c = fun i => mfderiv I I' j x (L.symm (c i)) := funext fun i => by
    rw [← hL, L.apply_symm_apply]
  refine ⟨fun i => L.symm (c i), (hb₀.iff_sameSide _).2 ?_, h1⟩
  rw [← sameSide_mfderiv_iff hj, ← h1]
  exact ((h b₀ hb₀).iff_sameSide c).1 hc

end Frames

namespace SmoothInvolution

variable {n k : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc n) M] [IsManifold (𝓡 n) ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (Euc n) N] [IsManifold (𝓡 n) ∞ N]
  {P : Type*} [TopologicalSpace P] [ChartedSpace (Euc n) P] [IsManifold (𝓡 n) ∞ P]
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace (Euc n) Q] [IsManifold (𝓡 n) ∞ Q]
  {A : SmoothInvolution n k M} {B : SmoothInvolution n k N} {C : SmoothInvolution n k P}
  {D : SmoothInvolution n k Q}

/-! ### Embeddings -/

theorem IsEmbeddingOn.mono {U V : Set M} {j : M → N} (h : A.IsEmbeddingOn B V j) (hU : U ⊆ V) :
    A.IsEmbeddingOn B U j :=
  ⟨fun x hx => h.isLocalDiffeomorphAt x (hU hx), h.injOn.mono hU, fun x hx => h.apply_eq x (hU hx),
    fun x hx => h.positive x (hU hx), fun x hx => h.fixedPositive x (hU hx)⟩

theorem IsEquivalence.isEmbeddingOn {h : M ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ N} (H : A.IsEquivalence B h)
    (U : Set M) : A.IsEmbeddingOn B U h :=
  ⟨fun x _ => h.isLocalDiffeomorph x, h.injective.injOn, fun x _ => H.apply_eq x,
    fun x _ => H.preserves x, fun x _ => H.preserves_fixed x⟩

theorem IsEmbeddingOn.comp {U : Set M} {V : Set N} {j : M → N} {l : N → P}
    (hl : B.IsEmbeddingOn C V l) (hj : A.IsEmbeddingOn B U j) (hUV : MapsTo j U V) :
    A.IsEmbeddingOn C U (l ∘ j) := by
  have hd : ∀ x ∈ U, ∀ v, (mfderiv (𝓡 n) (𝓡 n) (l ∘ j) x v : Euc n) =
      mfderiv (𝓡 n) (𝓡 n) l (j x) (mfderiv (𝓡 n) (𝓡 n) j x v) := fun x hx v =>
    mfderiv_comp_apply x ((hl.isLocalDiffeomorphAt _ (hUV hx)).mdifferentiableAt (by simp))
      ((hj.isLocalDiffeomorphAt x hx).mdifferentiableAt (by simp)) v
  refine ⟨fun x hx => (hj.isLocalDiffeomorphAt x hx).comp
      (hg := hl.isLocalDiffeomorphAt _ (hUV hx)), hl.injOn.comp hj.injOn hUV, fun x hx => ?_,
    fun x hx b hb => ?_, fun x hx b hb => ?_⟩
  · rw [Function.comp_apply, hj.apply_eq x hx, hl.apply_eq _ (hUV hx)]
    rfl
  · exact (hl.positive _ (hUV hx) _ (hj.positive x hx b hb)).congr_point rfl fun i => hd x hx _
  · exact (hl.fixedPositive _ (hUV hx) _ (hj.fixedPositive x hx b hb)).congr_point rfl
      fun i => hd x hx _

/-- **Factorization of embeddings.** If `F ∘ j = f` on the open invariant set `U` for equivariant
orientation-preserving embeddings `j` and `f`, then `F` is an embedding on `j(U)`. -/
theorem IsEmbeddingOn.of_comp {U : Set M} {j : M → P} {f : M → Q} {F : P → Q}
    (hj : A.IsEmbeddingOn C U j) (hf : A.IsEmbeddingOn D U f) (hU : IsOpen U)
    (hAU : ∀ x ∈ U, A x ∈ U) (hF : ∀ x ∈ U, F (j x) = f x) : C.IsEmbeddingOn D (j '' U) F := by
  have he : ∀ x ∈ U, F ∘ j =ᶠ[𝓝 x] f := fun x hx => by
    filter_upwards [hU.mem_nhds hx] with y hy using hF y hy
  have hl : ∀ x ∈ U, IsLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞ F (j x) := fun x hx =>
    (isLocalDiffeomorphAt_congr (hf.isLocalDiffeomorphAt x hx) (he x hx)).of_comp_right
      (hj.isLocalDiffeomorphAt x hx)
  have hd : ∀ x ∈ U, ∀ v, (mfderiv (𝓡 n) (𝓡 n) F (j x) (mfderiv (𝓡 n) (𝓡 n) j x v) : Euc n) =
      mfderiv (𝓡 n) (𝓡 n) f x v := fun x hx v => by
    have h1 := mfderiv_comp_apply x ((hl x hx).mdifferentiableAt (by simp))
      ((hj.isLocalDiffeomorphAt x hx).mdifferentiableAt (by simp)) v
    rw [(he x hx).mfderiv_eq] at h1
    exact h1.symm
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact hl x hx
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ h
    rw [hF x hx, hF y hy] at h
    rw [hf.injOn hx hy h]
  · rintro _ ⟨x, hx, rfl⟩
    rw [← hj.apply_eq x hx, hF _ (hAU x hx), hF x hx, hf.apply_eq x hx]
  · rintro _ ⟨x, hx, rfl⟩ c hc
    obtain ⟨b, hb, rfl⟩ := FixedOrientation.exists_positive_of_map (hj.isLocalDiffeomorphAt x hx)
      rfl (hj.positive x hx) hc
    exact (hf.positive x hx b hb).congr_point (hF x hx).symm fun i => hd x hx _
  · rintro _ ⟨x, hx, rfl⟩ c hc
    have hx' : A x = x := hj.injOn (hAU x hx) hx
      ((hj.apply_eq x hx).trans (C.fixedOrientation.apply_eq_of_positive hc))
    obtain ⟨b, hb, rfl⟩ := FixedOrientation.exists_positive_of_map (hj.isLocalDiffeomorphAt x hx)
      hx' (hj.fixedPositive x hx) hc
    exact (hf.fixedPositive x hx b hb).congr_point (hF x hx).symm fun i => hd x hx _

/-! ### Sums along charts -/

variable {φ₁ φ₁' : Euc n → M} {φ₂ φ₂' : Euc n → N} {j₁ : M → P} {j₂ : N → P}

/-- **Connected sums along given charts.** The object `C` is the connected sum of `A` and `B` along
the invariant charts `φ₁` and `φ₂`, with the embeddings `j₁` and `j₂` of the manifolds without the
centres of the charts. -/
structure IsSumAlong (A : SmoothInvolution n k M) (B : SmoothInvolution n k N)
    (C : SmoothInvolution n k P) (φ₁ : Euc n → M) (φ₂ : Euc n → N) (j₁ : M → P) (j₂ : N → P) :
    Prop where
  chart₁ : A.IsPositiveChart φ₁
  chart₂ : B.IsPositiveChart φ₂
  emb₁ : A.IsEmbeddingOn C {φ₁ 0}ᶜ j₁
  emb₂ : B.IsEmbeddingOn C {φ₂ 0}ᶜ j₂
  glue : ∀ v, v ≠ 0 → j₁ (φ₁ v) = j₂ (φ₂ (inversion n v))
  eq_imp : ∀ x y, x ≠ φ₁ 0 → y ≠ φ₂ 0 → j₁ x = j₂ y →
    ∃ v, v ≠ 0 ∧ φ₁ v = x ∧ φ₂ (inversion n v) = y
  cover : j₁ '' {φ₁ 0}ᶜ ∪ j₂ '' {φ₂ 0}ᶜ = univ

theorem isConnectedSum_iff : A.IsConnectedSum B C ↔
    ∃ φ₁ φ₂ j₁ j₂, A.IsSumAlong B C φ₁ φ₂ j₁ j₂ :=
  ⟨fun ⟨φ₁, φ₂, j₁, j₂, h1, h2, h3, h4, h5, h6, h7⟩ =>
    ⟨φ₁, φ₂, j₁, j₂, ⟨h1, h2, h3, h4, h5, h6, h7⟩⟩,
    fun ⟨φ₁, φ₂, j₁, j₂, h⟩ => ⟨φ₁, φ₂, j₁, j₂, h.1, h.2, h.3, h.4, h.5, h.6, h.7⟩⟩

theorem IsSumAlong.isConnectedSum (h : A.IsSumAlong B C φ₁ φ₂ j₁ j₂) : A.IsConnectedSum B C :=
  isConnectedSum_iff.2 ⟨_, _, _, _, h⟩

/-- **Commutativity**: the inversion is an involution. -/
theorem IsSumAlong.symm (h : A.IsSumAlong B C φ₁ φ₂ j₁ j₂) : B.IsSumAlong A C φ₂ φ₁ j₂ j₁ where
  chart₁ := h.chart₂
  chart₂ := h.chart₁
  emb₁ := h.emb₂
  emb₂ := h.emb₁
  glue v hv := by rw [h.glue _ (inversion_ne_zero hv), inversion_inversion]
  eq_imp y x hy hx hxy := by
    obtain ⟨v, hv, h1, h2⟩ := h.eq_imp x y hx hy hxy.symm
    exact ⟨_, inversion_ne_zero hv, h2, by rw [inversion_inversion, h1]⟩
  cover := by rw [union_comm, h.cover]

theorem IsConnectedSum.symm (h : A.IsConnectedSum B C) : B.IsConnectedSum A C := by
  obtain ⟨_, _, _, _, h⟩ := isConnectedSum_iff.1 h
  exact h.symm.isConnectedSum

theorem IsPositiveChart.apply_zero (h : A.IsPositiveChart φ₁) : A (φ₁ 0) = φ₁ 0 := by
  rw [← h.apply_eq, map_zero]

/-- The complement of the image of a closed ball in an invariant chart is invariant. -/
theorem IsPositiveChart.apply_notMem (h : A.IsPositiveChart φ₁) {r : ℝ} {x : M}
    (hx : x ∉ φ₁ '' closedBall 0 r) : A x ∉ φ₁ '' closedBall 0 r := by
  rintro ⟨v, hv, hvx⟩
  refine hx ⟨linInvolution n k v, ?_, ?_⟩
  · rwa [mem_closedBall_zero_iff, LinearIsometryEquiv.norm_map, ← mem_closedBall_zero_iff]
  · rw [h.apply_eq, hvx, A.involutive]

/-- **Maps out of a connected sum.** Let `U₁`, `U₂` be open invariant subsets of the punctured
manifolds, and let `f₁`, `f₂` be equivariant orientation-preserving embeddings of them in `D` such
that `f₁(x) = f₂(y)` if and only if `x` and `y` give the same point of the sum. Then there is an
embedding `F` of the corresponding part of the sum with `F ∘ j₁ = f₁` and `F ∘ j₂ = f₂`. -/
theorem IsSumAlong.exists_map (h : A.IsSumAlong B C φ₁ φ₂ j₁ j₂) {U₁ : Set M} {U₂ : Set N}
    (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂) (hs₁ : U₁ ⊆ {φ₁ 0}ᶜ) (hs₂ : U₂ ⊆ {φ₂ 0}ᶜ)
    (hi₁ : ∀ x ∈ U₁, A x ∈ U₁) (hi₂ : ∀ y ∈ U₂, B y ∈ U₂) {f₁ : M → Q} {f₂ : N → Q}
    (hf₁ : A.IsEmbeddingOn D U₁ f₁) (hf₂ : B.IsEmbeddingOn D U₂ f₂)
    (hf : ∀ x ∈ U₁, ∀ y ∈ U₂, f₁ x = f₂ y ↔ j₁ x = j₂ y) :
    ∃ F : P → Q, (∀ x ∈ U₁, F (j₁ x) = f₁ x) ∧ (∀ y ∈ U₂, F (j₂ y) = f₂ y) ∧
      C.IsEmbeddingOn D (j₁ '' U₁ ∪ j₂ '' U₂) F := by
  classical
  obtain ⟨q, -⟩ := D.exists_apply_eq
  let F : P → Q := fun p => if h : ∃ x ∈ U₁, j₁ x = p then f₁ h.choose else
    if h : ∃ y ∈ U₂, j₂ y = p then f₂ h.choose else q
  have hF₁ : ∀ x ∈ U₁, F (j₁ x) = f₁ x := fun x hx => by
    have h1 : ∃ x' ∈ U₁, j₁ x' = j₁ x := ⟨x, hx, rfl⟩
    change dite _ _ _ = _
    rw [dite_eq_left h1]
    exact congrArg f₁ (h.emb₁.injOn (hs₁ h1.choose_spec.1) (hs₁ hx) h1.choose_spec.2)
  have hF₂ : ∀ y ∈ U₂, F (j₂ y) = f₂ y := fun y hy => by
    by_cases h1 : ∃ x ∈ U₁, j₁ x = j₂ y
    · obtain ⟨x, hx, hxy⟩ := h1
      rw [← hxy, hF₁ x hx]
      exact (hf x hx y hy).2 hxy
    · have h2 : ∃ y' ∈ U₂, j₂ y' = j₂ y := ⟨y, hy, rfl⟩
      change dite _ _ _ = _
      rw [dite_eq_right h1, dite_eq_left h2]
      exact congrArg f₂ (h.emb₂.injOn (hs₂ h2.choose_spec.1) (hs₂ hy) h2.choose_spec.2)
  have h₁ := (h.emb₁.mono hs₁).of_comp hf₁ hU₁ hi₁ hF₁
  have h₂ := (h.emb₂.mono hs₂).of_comp hf₂ hU₂ hi₂ hF₂
  refine ⟨F, hF₁, hF₂, fun p hp => hp.elim (h₁.isLocalDiffeomorphAt p) (h₂.isLocalDiffeomorphAt p),
    ?_, fun p hp => hp.elim (h₁.apply_eq p) (h₂.apply_eq p),
    fun p hp => hp.elim (h₁.positive p) (h₂.positive p),
    fun p hp => hp.elim (h₁.fixedPositive p) (h₂.fixedPositive p)⟩
  rintro p (hp | hp) p' (hp' | hp') hpp
  · exact h₁.injOn hp hp' hpp
  · obtain ⟨x, hx, rfl⟩ := hp
    obtain ⟨y, hy, rfl⟩ := hp'
    rw [hF₁ x hx, hF₂ y hy] at hpp
    exact (hf x hx y hy).1 hpp
  · obtain ⟨x, hx, rfl⟩ := hp'
    obtain ⟨y, hy, rfl⟩ := hp
    rw [hF₁ x hx, hF₂ y hy] at hpp
    exact ((hf x hx y hy).1 hpp.symm).symm
  · exact h₂.injOn hp hp' hpp

/-- A bijective embedding is an equivalence. -/
theorem IsEmbeddingOn.equivalent {F : M → N} (h : A.IsEmbeddingOn B univ F)
    (hs : Function.Surjective F) : A.Equivalent B := by
  have hl : IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ F := fun x => h.isLocalDiffeomorphAt x (mem_univ x)
  have hb : Function.Bijective F := ⟨injOn_univ.1 h.injOn, hs⟩
  have hF : ⇑(hl.diffeomorphOfBijective hb) = F := hl.coe_diffeomorphOfBijective hb
  refine ⟨hl.diffeomorphOfBijective hb, fun x => ?_, ?_, ?_⟩
  · rw [hF]
    exact h.apply_eq x (mem_univ x)
  · rw [hF]
    exact fun x => h.positive x (mem_univ x)
  · rw [hF]
    exact fun x => h.fixedPositive x (mem_univ x)

/-- Two invariant charts agree on the ball of radius `2` up to an equivalence. -/
theorem exists_isEquivalence_chart_two [T2Space M] [PreconnectedSpace M] (hk0 : k ≠ 0)
    (hk : k ≤ n) (hF : IsPreconnected {x | A x = x}) (h : A.IsPositiveChart φ₁)
    (h' : A.IsPositiveChart φ₁') :
    ∃ H, A.IsEquivalence A H ∧ ∀ v, ‖v‖ ≤ 2 → H (φ₁ v) = φ₁' v := by
  obtain ⟨D, hD, h1⟩ := exists_isEquivalence_smul hk0 hk hF h (two_pos (α := ℝ))
  obtain ⟨D', hD', h2⟩ := exists_isEquivalence_smul hk0 hk hF h' (two_pos (α := ℝ))
  obtain ⟨H, hH, h3⟩ := exists_isEquivalence_chart hk0 hk hF h h'
  refine ⟨_, (hD.symm.trans hH).trans hD', fun v hv => ?_⟩
  have h4 : ‖(2 : ℝ)⁻¹ • v‖ ≤ 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
    linarith
  have h5 : (2 : ℝ) • (2 : ℝ)⁻¹ • v = v := by rw [smul_smul]; norm_num
  change D' (H (D.symm (φ₁ v))) = _
  rw [← h5, ← h1 _ h4, D.symm_apply_apply, h3 _ h4, h2 _ h4]

theorem norm_inversion_le_two {v : Euc n} (h : 1 / 2 ≤ ‖v‖) : ‖inversion n v‖ ≤ 2 := by
  rw [norm_inversion]
  exact (inv_anti₀ (by norm_num) h).trans_eq (by norm_num)

theorem norm_inversion_le_half {v : Euc n} (h : 2 ≤ ‖v‖) : ‖inversion n v‖ ≤ 1 / 2 := by
  rw [norm_inversion]
  exact (inv_anti₀ (by norm_num) h).trans_eq (by norm_num)

theorem two_le_norm_inversion {v : Euc n} (hv : v ≠ 0) (h : ‖v‖ ≤ 1 / 2) :
    2 ≤ ‖inversion n v‖ := by
  rw [norm_inversion]
  exact (by norm_num : (2 : ℝ) = (1 / 2)⁻¹).trans_le (inv_anti₀ (norm_pos_iff.2 hv) h)

/-- The complements of small balls cover a connected sum. -/
theorem IsSumAlong.exists_preimage (h : A.IsSumAlong B C φ₁ φ₂ j₁ j₂) (p : P) :
    (∃ x ∉ φ₁ '' closedBall 0 (1 / 2), j₁ x = p) ∨
      ∃ y ∉ φ₂ '' closedBall 0 (1 / 2), j₂ y = p := by
  rcases (h.cover ▸ mem_univ p : p ∈ j₁ '' {φ₁ 0}ᶜ ∪ j₂ '' {φ₂ 0}ᶜ) with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩
  · by_cases h1 : x ∈ φ₁ '' closedBall 0 (1 / 2)
    · obtain ⟨v, hv, rfl⟩ := h1
      have hv0 : v ≠ 0 := fun h0 => hx (by rw [h0]; rfl)
      refine .inr ⟨_, ?_, (h.glue v hv0).symm⟩
      rintro ⟨w, hw, hw'⟩
      rw [h.chart₂.injective hw', mem_closedBall_zero_iff] at hw
      linarith [two_le_norm_inversion hv0 (mem_closedBall_zero_iff.1 hv)]
    · exact .inl ⟨x, h1, rfl⟩
  · by_cases h1 : y ∈ φ₂ '' closedBall 0 (1 / 2)
    · obtain ⟨v, hv, rfl⟩ := h1
      have hv0 : v ≠ 0 := fun h0 => hy (by rw [h0]; rfl)
      refine .inl ⟨φ₁ (inversion n v), ?_, by
        rw [h.glue _ (inversion_ne_zero hv0), inversion_inversion]⟩
      rintro ⟨w, hw, hw'⟩
      rw [h.chart₁.injective hw', mem_closedBall_zero_iff] at hw
      linarith [two_le_norm_inversion hv0 (mem_closedBall_zero_iff.1 hv)]
    · exact .inr ⟨y, h1, rfl⟩

/-- **Connected sums do not depend on the charts**: two sums of the same objects are equivalent. -/
theorem IsSumAlong.equivalent [T2Space M] [PreconnectedSpace M] [T2Space N] [PreconnectedSpace N]
    (hk0 : k ≠ 0) (hk : k ≤ n) (hA : IsPreconnected {x | A x = x})
    (hB : IsPreconnected {x | B x = x}) {l₁ : M → Q} {l₂ : N → Q}
    (h : A.IsSumAlong B C φ₁ φ₂ j₁ j₂) (h' : A.IsSumAlong B D φ₁' φ₂' l₁ l₂) : C.Equivalent D := by
  obtain ⟨H, hH, hφ⟩ := exists_isEquivalence_chart_two hk0 hk hA h.chart₁ h'.chart₁
  obtain ⟨G, hG, hψ⟩ := exists_isEquivalence_chart_two hk0 hk hB h.chart₂ h'.chart₂
  have hsub₁ : ∀ {x}, x ∉ φ₁ '' closedBall 0 (1 / 2) → x ≠ φ₁ 0 := fun hx h0 =>
    hx ⟨0, by simp, h0.symm⟩
  have hsub₂ : ∀ {x}, x ∉ φ₂ '' closedBall 0 (1 / 2) → x ≠ φ₂ 0 := fun hx h0 =>
    hx ⟨0, by simp, h0.symm⟩
  have hH0 : ∀ {x}, x ≠ φ₁ 0 → H x ≠ φ₁' 0 := fun hx h0 => hx (H.injective
    (show H _ = H (φ₁ 0) by rw [h0, hφ 0 (by simp)]))
  have hG0 : ∀ {x}, x ≠ φ₂ 0 → G x ≠ φ₂' 0 := fun hx h0 => hx (G.injective
    (show G _ = G (φ₂ 0) by rw [h0, hψ 0 (by simp)]))
  have hopen₁ : IsOpen (φ₁ '' closedBall 0 (1 / 2))ᶜ :=
    ((isCompact_closedBall _ _).image h.chart₁.contMDiff.continuous).isClosed.isOpen_compl
  have hopen₂ : IsOpen (φ₂ '' closedBall 0 (1 / 2))ᶜ :=
    ((isCompact_closedBall _ _).image h.chart₂.contMDiff.continuous).isClosed.isOpen_compl
  obtain ⟨F, hF₁, hF₂, hF⟩ := h.exists_map (D := D) hopen₁ hopen₂ (fun x hx => hsub₁ hx)
    (fun x hx => hsub₂ hx) (fun x hx => h.chart₁.apply_notMem hx)
    (fun x hx => h.chart₂.apply_notMem hx)
    (h'.emb₁.comp (hH.isEmbeddingOn _) fun x hx => hH0 (hsub₁ hx))
    (h'.emb₂.comp (hG.isEmbeddingOn _) fun x hx => hG0 (hsub₂ hx)) fun x hx y hy => by
      constructor
      · intro hxy
        obtain ⟨v, hv, h1, h2⟩ := h'.eq_imp _ _ (hH0 (hsub₁ hx)) (hG0 (hsub₂ hy)) hxy
        have h3 : ‖v‖ ≤ 2 → x = φ₁ v := fun hv2 => H.injective
          (show H _ = H _ by rw [← h1, hφ v hv2])
        have h4 : 1 / 2 ≤ ‖v‖ → y = φ₂ (inversion n v) := fun hv2 => G.injective
          (show G _ = G _ by rw [← h2, hψ _ (norm_inversion_le_two hv2)])
        have h5 : ‖v‖ ≤ 2 := by
          by_contra h6
          rw [not_le] at h6
          exact hy ⟨_, mem_closedBall_zero_iff.2 (norm_inversion_le_half h6.le),
            (h4 (by linarith)).symm⟩
        have h6 : 1 / 2 ≤ ‖v‖ := by
          by_contra h7
          exact hx ⟨v, mem_closedBall_zero_iff.2 (not_le.1 h7).le, (h3 h5).symm⟩
        rw [h3 h5, h4 h6, h.glue v hv]
      · intro hxy
        obtain ⟨v, hv, rfl, rfl⟩ := h.eq_imp _ _ (hsub₁ hx) (hsub₂ hy) hxy
        have h5 : 1 / 2 ≤ ‖v‖ := by
          by_contra h7
          exact hx ⟨v, mem_closedBall_zero_iff.2 (not_le.1 h7).le, rfl⟩
        have h6 : ‖v‖ ≤ 2 := by
          by_contra h7
          exact hy ⟨_, mem_closedBall_zero_iff.2 (norm_inversion_le_half (not_le.1 h7).le), rfl⟩
        change l₁ (H (φ₁ v)) = l₂ (G (φ₂ (inversion n v)))
        rw [hφ v h6, h'.glue v hv, hψ _ (norm_inversion_le_two h5)]
  have huniv : j₁ '' (φ₁ '' closedBall 0 (1 / 2))ᶜ ∪ j₂ '' (φ₂ '' closedBall 0 (1 / 2))ᶜ = univ :=
    eq_univ_of_forall h.exists_preimage
  rw [huniv] at hF
  refine hF.equivalent fun q => ?_
  rcases h'.exists_preimage q with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩
  · refine ⟨j₁ (H.symm x), (hF₁ _ ?_).trans (congrArg l₁ (H.apply_symm_apply x))⟩
    rintro ⟨v, hv, hv'⟩
    refine hx ⟨v, hv, ?_⟩
    rw [← hφ v ((mem_closedBall_zero_iff.1 hv).trans (by norm_num)), hv', H.apply_symm_apply]
  · refine ⟨j₂ (G.symm y), (hF₂ _ ?_).trans (congrArg l₂ (G.apply_symm_apply y))⟩
    rintro ⟨v, hv, hv'⟩
    refine hy ⟨v, hv, ?_⟩
    rw [← hψ v ((mem_closedBall_zero_iff.1 hv).trans (by norm_num)), hv', G.apply_symm_apply]

end SmoothInvolution

end TopComb

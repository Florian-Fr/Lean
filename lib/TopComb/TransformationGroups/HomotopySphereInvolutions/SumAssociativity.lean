module

public import TopComb.TransformationGroups.HomotopySphereInvolutions.SumExistence
public import TopComb.TransformationGroups.SphereInvolutions.Model

/-!
# Connected sums: associativity and the linear object

* `TopComb.SmoothInvolution.IsSumAlong.congr_left`: equivalent summands give the same sums;
* `TopComb.SmoothInvolution.IsSumAlong.assoc`: associativity of the connected sum along two
  disjoint invariant charts of the second summand;
* `TopComb.SmoothInvolution.IsPositiveChart.isSumAlong_linear`: the connected sum with the linear
  involution of `Sⁿ`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Metric Module Function

open scoped Manifold ContDiff

namespace TopComb.SmoothInvolution

open SphereInvolution (inversion)

variable {n k : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc n) M] [IsManifold (𝓡 n) ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (Euc n) N] [IsManifold (𝓡 n) ∞ N]
  {P : Type*} [TopologicalSpace P] [ChartedSpace (Euc n) P] [IsManifold (𝓡 n) ∞ P]
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace (Euc n) Q] [IsManifold (𝓡 n) ∞ Q]
  {R : Type*} [TopologicalSpace R] [ChartedSpace (Euc n) R] [IsManifold (𝓡 n) ∞ R]
  {S : Type*} [TopologicalSpace S] [ChartedSpace (Euc n) S] [IsManifold (𝓡 n) ∞ S]
  {A : SmoothInvolution n k M} {B : SmoothInvolution n k N} {C : SmoothInvolution n k P}
  {D : SmoothInvolution n k Q} {E : SmoothInvolution n k R} {C' : SmoothInvolution n k S}
  {φ : Euc n → M} {ψ : Euc n → N}

/-! ### Invariant charts as embeddings -/

/-- The object on `ℝⁿ` that is induced by an invariant chart. -/
def IsPositiveChart.object (h : A.IsPositiveChart φ) : SmoothInvolution n k (Euc n) where
  toFun := linInvolution n k
  contMDiff := (linInvolution n k).contDiff.contMDiff
  involutive := linInvolution_linInvolution
  exists_apply_eq := ⟨0, map_zero _⟩
  orientation := A.orientation.comap h.isLocalDiffeomorph mdifferentiable_id mdifferentiable_id
    fun _ => rfl
  fixedOrientation := A.fixedOrientation.comap h.isLocalDiffeomorph
    ((linInvolution n k).contDiff.contMDiff.mdifferentiable (n := ∞) (by simp)) A.mdifferentiable
    h.apply_eq

/-- Two invariant charts, of any two objects, are embeddings of the same object on `ℝⁿ`. -/
theorem IsPositiveChart.isEmbeddingOn (h : A.IsPositiveChart φ) (h' : B.IsPositiveChart ψ) :
    h.object.IsEmbeddingOn B univ ψ := by
  refine ⟨fun x _ => h'.isLocalDiffeomorph x, h'.injective.injOn, fun x _ => h'.apply_eq x,
    fun v _ b hb => ?_, fun v _ b hb => ?_⟩
  · exact ((h'.positive v).iff_sameSide _).2 ((sameSide_mfderiv_iff (h'.isLocalDiffeomorph v)).2
      ((sameSide_mfderiv_iff (h.isLocalDiffeomorph v)).1 (((h.positive v).iff_sameSide _).1 hb.2)))
  · exact ((h'.fixedPositive v hb.1).iff_sameSide _).2
      ((sameSide_mfderiv_iff (h'.isLocalDiffeomorph v)).2
        ((sameSide_mfderiv_iff (h.isLocalDiffeomorph v)).1
          (((h.fixedPositive v hb.1).iff_sameSide _).1 hb.2)))

/-- The composition of an invariant chart with an equivariant orientation-preserving embedding. -/
theorem IsPositiveChart.comp_isEmbeddingOn (h : A.IsPositiveChart φ) {U : Set M} {j : M → P}
    (hj : A.IsEmbeddingOn C U j) (hU : ∀ v, φ v ∈ U) : C.IsPositiveChart (j ∘ φ) := by
  have h1 := hj.comp (h.isEmbeddingOn h) (fun v _ => hU v)
  have hd : ∀ v (w : Euc n), (mfderiv (𝓡 n) (𝓡 n) (j ∘ φ) v w : Euc n) =
      mfderiv (𝓡 n) (𝓡 n) j (φ v) (mfderiv (𝓡 n) (𝓡 n) φ v w) := fun v w =>
    mfderiv_comp_apply v ((hj.isLocalDiffeomorphAt _ (hU v)).mdifferentiableAt (by simp))
      ((h.isLocalDiffeomorph v).mdifferentiableAt (by simp)) w
  refine ⟨fun v => h1.isLocalDiffeomorphAt v (mem_univ v), injOn_univ.1 h1.injOn,
    fun v => h1.apply_eq v (mem_univ v), fun v => ?_, fun v hv => ?_⟩
  · exact (hj.positive _ (hU v) _ (h.positive v)).congr_point rfl fun i => hd v _
  · exact (hj.fixedPositive _ (hU v) _ (h.fixedPositive v hv)).congr_point rfl fun i => hd v _

/-- **Disjoint invariant charts exist** at two fixed points, if the fixed set has positive
dimension. -/
theorem IsPositiveChart.exists_disjoint (hk0 : k ≠ 0) (hk : k ≤ n) (h : A.IsPositiveChart φ) :
    ∃ φ₁ φ₂ : Euc n → M, A.IsPositiveChart φ₁ ∧ A.IsPositiveChart φ₂ ∧ ∀ v w, φ₁ v ≠ φ₂ w := by
  obtain ⟨e, he, heL⟩ := exists_ne_zero_linInvolution (n := n) hk0 hk
  have hr : 0 < ‖e‖ / 2 := half_pos (norm_pos_iff.2 he)
  refine ⟨_, _, h.comp_ballParam hk (map_zero _) hr, h.comp_ballParam hk heL hr,
    fun v w hvw => ?_⟩
  have h1 := mem_ball_zero_iff.1 (ballParam_mem (0 : Euc n) hr v)
  have h2 := mem_ball_iff_norm.1 (ballParam_mem e hr w)
  rw [h.injective hvw] at h1
  have h3 := norm_sub_norm_le e (ballParam e (‖e‖ / 2) w)
  rw [norm_sub_rev] at h3
  linarith

/-! ### Sums -/

/-- **Sums of equivalent objects**: a sum of `A` and `B` is a sum of `A'` and `B`, if `A ≈ A'`. -/
theorem IsSumAlong.congr_left {A' : SmoothInvolution n k Q} {g : M ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ Q} {j₁ : M → P}
    {j₂ : N → P} (h : A.IsSumAlong B C φ ψ j₁ j₂) (H : A.IsEquivalence A' g) :
    A'.IsSumAlong B C (g ∘ φ) ψ (j₁ ∘ g.symm) j₂ := by
  have hs : ∀ {x}, x ≠ g (φ 0) → g.symm x ≠ φ 0 := fun hx h0 =>
    hx (by rw [← h0, g.apply_symm_apply])
  refine ⟨h.chart₁.comp_isEquivalence H, h.chart₂,
    h.emb₁.comp (H.symm.isEmbeddingOn _) fun x hx => hs hx, h.emb₂, fun v hv => ?_,
    fun x y hx hy hxy => ?_, ?_⟩
  · exact (congrArg j₁ (g.symm_apply_apply _)).trans (h.glue v hv)
  · obtain ⟨v, hv, h1, h2⟩ := h.eq_imp _ y (hs hx) hy hxy
    exact ⟨v, hv, (congrArg g h1).trans (g.apply_symm_apply x), h2⟩
  · refine eq_univ_of_forall fun p => Or.imp_left ?_ (h.cover.symm ▸ mem_univ p :
      p ∈ j₁ '' {φ 0}ᶜ ∪ j₂ '' {ψ 0}ᶜ)
    rintro ⟨x, hx, rfl⟩
    exact ⟨g x, fun h0 => hx (g.injective h0), congrArg j₁ (g.symm_apply_apply x)⟩

/-- **Associativity of the connected sum.** Let `ψ₁`, `ψ₂` be invariant charts of `B` with disjoint
images. If `C = A # B` along `φ`, `ψ₁` and `E = C # D` along `ψ₂` and `χ`, then `E = A # C'` for
`C' = B # D` along `ψ₂` and `χ`. -/
theorem IsSumAlong.assoc [T1Space N] [T1Space Q] {ψ₁ ψ₂ : Euc n → N} {χ : Euc n → Q} {j₁ : M → P}
    {j₂ : N → P} {l₁ : P → R} {l₂ : Q → R} {i₁ : N → S} {i₂ : Q → S}
    (h : A.IsSumAlong B C φ ψ₁ j₁ j₂) (g : C.IsSumAlong D E (j₂ ∘ ψ₂) χ l₁ l₂)
    (h' : B.IsSumAlong D C' ψ₂ χ i₁ i₂) (hd : ∀ v w, ψ₁ v ≠ ψ₂ w) :
    ∃ F : S → R, A.IsSumAlong C' E φ (i₁ ∘ ψ₁) (l₁ ∘ j₁) F := by
  let U : Set N := {ψ₁ 0}ᶜ ∩ {ψ₂ 0}ᶜ
  have hU : IsOpen U := isOpen_compl_singleton.inter isOpen_compl_singleton
  have hfix : ∀ {ψ : Euc n → N}, B.IsPositiveChart ψ → ∀ {x}, x ≠ ψ 0 → B x ≠ ψ 0 :=
    fun hψ x hx h0 => hx (by rw [← B.involutive x, h0, hψ.apply_zero])
  have hj₂ : ∀ {x}, x ∈ U → j₂ x ≠ (j₂ ∘ ψ₂) 0 := fun hx h0 =>
    hx.2 (h.emb₂.injOn hx.1 (fun h1 => hd 0 0 h1.symm) h0)
  have hj₁ : ∀ {x}, x ≠ φ 0 → ∀ v, j₁ x ≠ j₂ (ψ₂ v) := fun hx v h0 => by
    obtain ⟨w, -, -, h1⟩ := h.eq_imp _ _ hx (fun h1 => hd 0 v h1.symm) h0
    exact hd _ _ h1
  have hψU : ∀ v, v ≠ 0 → ψ₁ v ∈ U := fun v hv => ⟨fun h0 => hv (h.chart₂.injective h0), hd v 0⟩
  obtain ⟨F, hF₁, hF₂, hF⟩ := h'.exists_map (D := E) (U₁ := U) (U₂ := {χ 0}ᶜ) (f₁ := l₁ ∘ j₂)
    (f₂ := l₂) hU isOpen_compl_singleton inter_subset_right subset_rfl
    (fun x hx => ⟨hfix h.chart₂ hx.1, hfix h'.chart₁ hx.2⟩)
    (fun x hx h0 => hx (by
      rw [mem_singleton_iff] at h0 ⊢
      rw [← D.involutive x, h0, g.chart₂.apply_zero]))
    (g.emb₁.comp (h.emb₂.mono inter_subset_left) fun x hx => hj₂ hx) g.emb₂ (by
      intro x hx y hy
      constructor
      · intro hxy
        obtain ⟨v, hv, h1, h2⟩ := g.eq_imp _ y (hj₂ hx) hy hxy
        have h3 : ψ₂ v = x := h.emb₂.injOn (fun h0 => hd 0 v h0.symm) hx.1 h1
        rw [← h3, ← h2]
        exact h'.glue v hv
      · intro hxy
        obtain ⟨v, hv, rfl, rfl⟩ := h'.eq_imp x y hx.2 hy hxy
        exact g.glue v hv)
  have hV : i₁ '' U ∪ i₂ '' {χ 0}ᶜ = {(i₁ ∘ ψ₁) 0}ᶜ := by
    ext c
    constructor
    · rintro (⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩) h0
      · exact hx.1 (h'.emb₁.injOn hx.2 (hd 0 0) h0)
      · obtain ⟨v, -, h1, -⟩ := h'.eq_imp (ψ₁ 0) y (hd 0 0) hy (Eq.symm h0)
        exact hd 0 v h1.symm
    · intro hc
      rcases (h'.cover.symm ▸ mem_univ c : c ∈ i₁ '' {ψ₂ 0}ᶜ ∪ i₂ '' {χ 0}ᶜ) with ⟨x, hx, rfl⟩ | h1
      · exact .inl ⟨x, ⟨fun h0 => hc (congrArg i₁ h0), hx⟩, rfl⟩
      · exact .inr h1
  refine ⟨F, h.chart₁, h.chart₂.comp_isEmbeddingOn h'.emb₁ fun v => hd v 0,
    g.emb₁.comp h.emb₁ fun x hx => hj₁ hx 0, hV ▸ hF, fun v hv => ?_, fun x c hx hc hxc => ?_, ?_⟩
  · exact (congrArg l₁ (h.glue v hv)).trans (hF₁ _ (hψU _ (inversion_ne_zero hv))).symm
  · rcases (hV ▸ hc : c ∈ i₁ '' U ∪ i₂ '' {χ 0}ᶜ) with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
    · rw [hF₁ y hy] at hxc
      obtain ⟨v, hv, h1, h2⟩ := h.eq_imp x y hx hy.1 (g.emb₁.injOn (hj₁ hx 0) (hj₂ hy) hxc)
      exact ⟨v, hv, h1, congrArg i₁ h2⟩
    · rw [hF₂ y hy] at hxc
      obtain ⟨v, -, h1, -⟩ := g.eq_imp _ y (hj₁ hx 0) hy hxc
      exact absurd h1.symm (hj₁ hx v)
  · refine eq_univ_of_forall fun e => ?_
    rw [← hV]
    rcases (g.cover.symm ▸ mem_univ e : e ∈ l₁ '' {(j₂ ∘ ψ₂) 0}ᶜ ∪ l₂ '' {χ 0}ᶜ) with
      ⟨p, hp, rfl⟩ | ⟨y, hy, rfl⟩
    · rcases (h.cover.symm ▸ mem_univ p : p ∈ j₁ '' {φ 0}ᶜ ∪ j₂ '' {ψ₁ 0}ᶜ) with
        ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
      · exact .inl ⟨x, hx, rfl⟩
      · have hxU : x ∈ U := ⟨hx, fun h0 => hp (congrArg j₂ h0)⟩
        exact .inr ⟨i₁ x, .inl ⟨x, hxU, rfl⟩, hF₁ x hxU⟩
    · exact .inr ⟨i₂ y, .inr ⟨y, hy, rfl⟩, hF₂ y hy⟩

/-- **The sum with the linear object.** Every object `A` is the connected sum of `A` and the linear
involution of `Sⁿ`, along each invariant chart of `A` and the stereographic chart. -/
theorem IsPositiveChart.isSumAlong_linear (hk0 : k ≠ 0) (hk : k ≤ n) (h : A.IsPositiveChart φ) :
    A.IsSumAlong (SphereInvolution.linear hk0 hk).toSmoothInvolution A φ (stereo n) id
      (φ ∘ stereoInv n ∘ rot n) := by
  have h₁ : (SphereInvolution.linear hk0 hk).toSmoothInvolution.IsPositiveChart (stereo n) :=
    let H := SphereInvolution.isPositiveChart_stereo (n := n) hk0 hk
    ⟨H.1, H.2, H.3, H.4, H.5⟩
  have h₂ : (SphereInvolution.linear hk0 hk).toSmoothInvolution.IsPositiveChart
      (rot n ∘ stereo n) :=
    let H := SphereInvolution.isPositiveChart_rot_stereo (n := n) hk0 hk
    ⟨H.1, H.2, H.3, H.4, H.5⟩
  have hF : ∀ v, (φ ∘ stereoInv n ∘ rot n) ((rot n ∘ stereo n) v) = φ v := fun v => by
    simp only [comp_apply]
    rw [rot_rot, stereoInv_stereo]
  have hr : ∀ {x}, x ≠ stereo n 0 → ∃ v, (rot n ∘ stereo n) v = x := fun {x} hx => by
    rcases mem_range_stereo x with ⟨v, rfl⟩ | h1
    · have hv : v ≠ 0 := fun h0 => hx (by rw [h0])
      exact ⟨inversion n v, (rot_stereo (inversion_ne_zero hv)).trans
        (congrArg _ (inversion_inversion v))⟩
    · exact h1
  have hrange : (rot n ∘ stereo n) '' univ = {stereo n 0}ᶜ := by
    ext x
    refine ⟨?_, fun hx => (hr hx).imp fun v hv => ⟨mem_univ v, hv⟩⟩
    rintro ⟨v, -, rfl⟩ h0
    refine rot_stereo_zero ⟨v, ?_⟩
    rw [← mem_singleton_iff.1 h0]
    exact (rot_rot _).symm
  refine ⟨h, h₁, (IsEquivalence.refl A).isEmbeddingOn _, ?_, fun v hv => ?_,
    fun x y hx hy hxy => ?_, ?_⟩
  · rw [← hrange]
    exact (h₂.isEmbeddingOn h₂).of_comp (h₂.isEmbeddingOn h) isOpen_univ (fun _ _ => mem_univ _)
      fun v _ => hF v
  · rw [← rot_stereo hv]
    exact (hF v).symm
  · obtain ⟨v, rfl⟩ := hr hy
    obtain rfl : x = φ v := hxy.trans (hF v)
    have hv : v ≠ 0 := fun h0 => hx (by rw [h0])
    exact ⟨v, hv, rfl, (rot_stereo hv).symm⟩
  · refine eq_univ_of_forall fun x => ?_
    by_cases hx : x = φ 0
    · refine .inr ⟨(rot n ∘ stereo n) 0, hrange ▸ mem_image_of_mem _ (mem_univ 0), ?_⟩
      rw [hF, hx]
    · exact .inl ⟨x, hx, rfl⟩

end TopComb.SmoothInvolution

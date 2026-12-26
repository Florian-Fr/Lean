module

public import TopComb.FiniteOrder.SumBoundary
public import TopComb.FramedSurgery.Collar

@[expose] public section

/-!
# The collar of a connected sum

* `TopComb.FiniteOrder.exists_collar_connectedSum`: if the ball `e₁(E)` lies in `{ε ≤ f}` for the
  distance `f` of an open collar of `M`, and `N` is compact, then the points of `M` with `f < ε` are
  an open collar of `M # N`.
-/

noncomputable section

open Set Function Topology Manifold TauCeti Metric TopologicalSpace TauCeti.ConnectedSum
open EuclideanGeometry

open scoped ContDiff Manifold

namespace TopComb.FiniteOrder

variable {E M N : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [TopologicalSpace N] [T2Space N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N] [CompactSpace N]
  {e₁ : E → M} {e₂ : E → N}
  {F H S : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  {J : ModelWithCorners ℝ F H} [TopologicalSpace S] [ChartedSpace H S]

/-- **The collar of a connected sum.** If the ball `e₁(E)` lies in `{ε ≤ f}` for the distance `f` of
an open collar of `M`, and if `N` is compact, then the points of `M` with `f < ε` are an open collar
of `M # N`. -/
theorem exists_collar_connectedSum [Nontrivial E] (h₁ : IsOpenEmbedding e₁)
    (h₂ : IsOpenEmbedding e₂) (d₁ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ e₁)
    (d₂ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ e₂)
    (c : OpenCollar M S) (hc : c.IsSmooth (E := E) J) {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ c.size)
    (hK : ∀ v, ε ≤ c.dist (e₁ v)) :
    letI := chartedSpace (H := E) h₁ h₂
    ∃ c' : OpenCollar (ConnectedSum e₁ e₂) S, c'.size = ε ∧ c'.IsSmooth (E := E) J ∧
      (∀ x, c'.dist (inl e₁ e₂ x) = min (c.dist x) ε) ∧ (∀ y, c'.dist (inr e₁ e₂ y) = ε) ∧
      (∀ x, c'.proj (inl e₁ e₂ x) = c.proj x) ∧
      ∀ t y, 0 < t → t < ε → ∃ hx : c.param (t, y) ∈ puncture e₁,
        c'.param (t, y) = inl e₁ e₂ ⟨c.param (t, y), hx⟩ := by
  classical
  let _ := chartedSpace (H := E) h₁ h₂
  have o₁ := isOpenEmbedding_inl h₁ h₂
  have o₂ := isOpenEmbedding_inr h₁ h₂
  have l₁ := isLocalDiffeomorph_inl (n := ⊤) h₁ h₂ d₁ d₂
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E)
  let x₀ : puncture e₁ := ⟨e₁ v₀, mem_puncture.2 fun h ↦ hv₀ (h₁.injective h)⟩
  have mem : ∀ x : M, c.dist x < ε → x ∈ puncture e₁ := fun x hx ↦ mem_puncture.2 fun h ↦
    absurd (hK 0) (not_le.2 (h ▸ hx))
  let g : ConnectedSum e₁ e₂ → ℝ := extend (inl e₁ e₂) (fun x ↦ min (c.dist x) ε) fun _ ↦ ε
  let pr : ConnectedSum e₁ e₂ → S := extend (inl e₁ e₂) (fun x ↦ c.proj x) fun _ ↦ c.proj x₀
  let pa : ℝ × S → ConnectedSum e₁ e₂ := fun q ↦
    if hx : c.param q ∈ puncture e₁ then inl e₁ e₂ ⟨c.param q, hx⟩ else inl e₁ e₂ x₀
  have i₁ : Injective (inl e₁ e₂) := o₁.injective
  have g₁ : ∀ x, g (inl e₁ e₂ x) = min (c.dist x) ε := fun x ↦ i₁.extend_apply _ _ _
  have p₁ : ∀ x, pr (inl e₁ e₂ x) = c.proj x := fun x ↦ i₁.extend_apply _ _ _
  have g₂ : ∀ y, g (inr e₁ e₂ y) = ε := fun y ↦ by
    by_cases hy : inr e₁ e₂ y ∈ range (inl e₁ e₂)
    · obtain ⟨x, hx⟩ := hy
      obtain ⟨v, -, hv, -⟩ := (inl_eq_inr_iff h₁.injective h₂.injective).1 hx
      rw [← hx, g₁, ← hv]
      exact min_eq_right (hK v)
    · exact extend_apply' _ _ _ hy
  have ex : ∀ z, g z < ε → ∃ x : puncture e₁, inl e₁ e₂ x = z ∧ c.dist x < ε ∧ g z = c.dist x := by
    intro z hz
    obtain ⟨x, rfl⟩ | ⟨y, rfl⟩ := mem_range_inl_or_inr z
    · rw [g₁] at hz
      have h1 : c.dist x < ε := by
        by_contra h'
        exact absurd (min_eq_right (not_lt.1 h')) hz.ne
      exact ⟨x, rfl, h1, (g₁ x).trans (min_eq_left h1.le)⟩
    · exact absurd (g₂ y) hz.ne
  have pa₁ : ∀ t y, 0 < t → t < ε → ∃ hx : c.param (t, y) ∈ puncture e₁,
      pa (t, y) = inl e₁ e₂ ⟨c.param (t, y), hx⟩ := fun t y h0 h1 ↦ by
    have h2 := mem (c.param (t, y)) (by rwa [c.dist_param t y h0 (h1.trans_le hε')])
    exact ⟨h2, dite_eq_left h2⟩
  have hg : Continuous g := by
    refine continuous_iff_continuousAt.2 fun z ↦ ?_
    obtain ⟨x, rfl⟩ | ⟨y, rfl⟩ := mem_range_inl_or_inr z
    · rw [← o₁.continuousAt_iff, show g ∘ inl e₁ e₂ = _ from funext g₁]
      exact ((c.continuous_dist.comp continuous_subtype_val).min continuous_const).continuousAt
    · rw [← o₂.continuousAt_iff, show g ∘ inr e₁ e₂ = _ from funext g₂]
      exact continuousAt_const
  have sg : ∀ z, g z < ε → ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ g z ∧ ContMDiffAt 𝓘(ℝ, E) J ∞ pr z := by
    intro z hz
    obtain ⟨x, rfl, hx, -⟩ := ex z hz
    have hx' : c.collarSet ∈ 𝓝 (x : M) := c.isOpen_collarSet.mem_nhds (hx.trans_le hε')
    constructor
    · refine ((l₁ x).contMDiffAt_comp_iff (g := g) le_rfl).1 ?_
      refine ((hc.dist.contMDiffAt hx').comp x
        contMDiff_subtype_val.contMDiffAt).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt (c.continuous_dist.comp continuous_subtype_val)
        continuous_const).mem_nhds hx] with y hy
      exact (g₁ y).trans (min_eq_left (le_of_lt hy))
    · refine ((l₁ x).contMDiffAt_comp_iff (g := pr) le_rfl).1 ?_
      exact ((hc.proj.contMDiffAt hx').comp x
        contMDiff_subtype_val.contMDiffAt).congr_of_eventuallyEq (.of_forall p₁)
  have sp : ∀ q : ℝ × S, 0 < q.1 → q.1 < ε →
      ContMDiffAt (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, E) ∞ pa q := by
    rintro ⟨t, y⟩ h0 h1
    let pc : ℝ × S → puncture e₁ := fun q ↦
      if hx : c.param q ∈ puncture e₁ then ⟨c.param q, hx⟩ else x₀
    have h2 : pa = inl e₁ e₂ ∘ pc := funext fun q ↦ (apply_dite (inl e₁ e₂) _ _ _).symm
    have ho : IsOpen {q : ℝ × S | 0 < q.1 ∧ q.1 < ε} :=
      (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_fst continuous_const)
    have h3 : ContMDiffAt (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, E) ∞ pc (t, y) := by
      refine (TauCeti.ContMDiffAt.subtypeVal_comp_iff _ _ _).1 ?_
      have ho' : IsOpen {q : ℝ × S | 0 < q.1 ∧ q.1 < c.size} :=
        (isOpen_lt continuous_const continuous_fst).inter
          (isOpen_lt continuous_fst continuous_const)
      refine (hc.param.contMDiffAt (ho'.mem_nhds ⟨h0, h1.trans_le hε'⟩)).congr_of_eventuallyEq ?_
      filter_upwards [ho.mem_nhds ⟨h0, h1⟩] with q hq
      obtain ⟨hx, -⟩ := pa₁ q.1 q.2 hq.1 hq.2
      exact congrArg Subtype.val (dite_eq_left hx)
    rw [h2]
    exact (l₁ _).contMDiffAt.comp _ h3
  -- a compact set that contains the points outside of the collar
  have hcomp : ∀ δ, 0 < δ → δ ≤ ε → IsCompact {z | δ ≤ g z} := by
    intro δ hδ hδ'
    have hB₁ : IsOpen (e₁ '' ball 0 1) := h₁.isOpenMap _ isOpen_ball
    have hB₂ : IsOpen (e₂ '' ball 0 1) := h₂.isOpenMap _ isOpen_ball
    have hz₁ : ∀ x ∉ e₁ '' ball 0 1, x ∈ puncture e₁ := fun x hx ↦ mem_puncture.2 fun h ↦
      hx ⟨0, mem_ball_self one_pos, h.symm⟩
    have hz₂ : ∀ x ∉ e₂ '' ball 0 1, x ∈ puncture e₂ := fun x hx ↦ mem_puncture.2 fun h ↦
      hx ⟨0, mem_ball_self one_pos, h.symm⟩
    have k₁ : IsCompact (Subtype.val ⁻¹' ({x | δ ≤ c.dist x} \ e₁ '' ball 0 1) :
        Set (puncture e₁)) := by
      refine IsInducing.subtypeVal.isCompact_iff.2
        ((congrArg IsCompact (image_preimage_eq_of_subset ?_)).mpr ((c.isCompact δ hδ).diff hB₁))
      exact fun x hx ↦ ⟨⟨x, hz₁ x hx.2⟩, rfl⟩
    have k₂ : IsCompact (Subtype.val ⁻¹' (e₂ '' ball 0 1)ᶜ : Set (puncture e₂)) := by
      refine IsInducing.subtypeVal.isCompact_iff.2
        ((congrArg IsCompact (image_preimage_eq_of_subset ?_)).mpr hB₂.isClosed_compl.isCompact)
      exact fun x hx ↦ ⟨⟨x, hz₂ x hx⟩, rfl⟩
    refine ((k₁.image o₁.continuous).union (k₂.image o₂.continuous)).of_isClosed_subset
      (isClosed_le continuous_const hg) fun z hz ↦ ?_
    have hn : ∀ v : E, ‖v‖ < 1 → v ≠ 0 → ¬‖inversion 0 1 v‖ < 1 := fun v hv hv' h ↦ by
      rw [norm_inversion_zero_one] at h
      exact absurd ((one_lt_inv₀ (norm_pos_iff.2 hv')).2 hv) (not_lt.2 h.le)
    obtain ⟨x, rfl⟩ | ⟨y, rfl⟩ := mem_range_inl_or_inr z
    · by_cases hx : (x : M) ∈ e₁ '' ball 0 1
      · obtain ⟨v, hv, hvx⟩ := hx
        have hv₀ : v ≠ 0 := fun h ↦ mem_puncture.1 x.2 (by rw [← hvx, h])
        refine .inr ⟨⟨e₂ (inversion 0 1 v), mem_puncture.2 fun h ↦
          inversion_ne_zero hv₀ (h₂.injective h)⟩, ?_, ?_⟩
        · rintro ⟨w, hw, hw'⟩
          rw [h₂.injective hw'] at hw
          exact hn v (mem_ball_zero_iff.1 hv) hv₀ (mem_ball_zero_iff.1 hw)
        · exact ((inl_eq_inr_iff h₁.injective h₂.injective).2 ⟨v, hv₀, hvx, rfl⟩).symm
      · exact .inl ⟨x, ⟨(show δ ≤ g _ from hz).trans ((g₁ x).trans_le (min_le_left _ _)), hx⟩, rfl⟩
    · by_cases hy : (y : N) ∈ e₂ '' ball 0 1
      · obtain ⟨w, hw, hwy⟩ := hy
        have hw₀ : w ≠ 0 := fun h ↦ mem_puncture.1 y.2 (by rw [← hwy, h])
        have hi : inversion 0 1 (inversion 0 1 w) = w := inversion_inversion _ one_ne_zero _
        refine .inl ⟨⟨e₁ (inversion 0 1 w), mem_puncture.2 fun h ↦
          inversion_ne_zero hw₀ (h₁.injective h)⟩, ⟨hδ'.trans (hK _), ?_⟩, ?_⟩
        · rintro ⟨v, hv, hv'⟩
          rw [h₁.injective hv'] at hv
          exact hn w (mem_ball_zero_iff.1 hw) hw₀ (mem_ball_zero_iff.1 hv)
        · exact (inl_eq_inr_iff h₁.injective h₂.injective).2
            ⟨_, inversion_ne_zero hw₀, rfl, by rw [hi, hwy]⟩
      · exact .inr ⟨y, hy, rfl⟩
  let c' : OpenCollar (ConnectedSum e₁ e₂) S :=
    { dist := g
      proj := pr
      size := ε
      param := pa
      continuous_dist := hg
      dist_pos := fun z ↦ by
        obtain ⟨x, rfl⟩ | ⟨y, rfl⟩ := mem_range_inl_or_inr z
        · rw [g₁]
          exact lt_min (c.dist_pos x) hε
        · exact hε.trans_eq (g₂ y).symm
      size_pos := hε
      continuousOn_proj := fun z hz ↦ (sg z hz).2.continuousAt.continuousWithinAt
      continuousOn_param := fun q hq ↦ (sp q hq.1 hq.2).continuousAt.continuousWithinAt
      dist_param := fun t y h0 h1 ↦ by
        obtain ⟨hx, h2⟩ := pa₁ t y h0 h1
        rw [h2, g₁, c.dist_param t y h0 (h1.trans_le hε'), min_eq_left h1.le]
      proj_param := fun t y h0 h1 ↦ by
        obtain ⟨hx, h2⟩ := pa₁ t y h0 h1
        rw [h2, p₁, c.proj_param t y h0 (h1.trans_le hε')]
      param_dist := fun z hz ↦ by
        obtain ⟨x, rfl, hx, h2⟩ := ex z hz
        obtain ⟨hx', h3⟩ := pa₁ (c.dist x) (c.proj x) (c.dist_pos x) hx
        rw [h2, p₁, h3]
        exact congrArg (inl e₁ e₂) (Subtype.ext (c.param_dist x (hx.trans_le hε')))
      isCompact := fun δ hδ ↦ by
        rcases lt_or_ge ε δ with hδ' | hδ'
        · refine (congrArg IsCompact (eq_empty_of_forall_notMem fun z hz ↦ ?_)).mpr isCompact_empty
          have h1 : g z ≤ ε := by
            obtain ⟨x, rfl⟩ | ⟨y, rfl⟩ := mem_range_inl_or_inr z
            · exact (g₁ x).trans_le (min_le_right _ _)
            · exact (g₂ y).le
          exact absurd (hδ'.trans_le (show δ ≤ g z from hz)) (not_lt.2 h1)
        · exact hcomp δ hδ hδ' }
  exact ⟨c', rfl, ⟨fun z hz ↦ (sg z hz).1.contMDiffWithinAt,
    fun z hz ↦ (sg z hz).2.contMDiffWithinAt,
    fun q hq ↦ (sp q hq.1 hq.2).contMDiffWithinAt⟩, g₁, g₂, p₁, pa₁⟩

end TopComb.FiniteOrder

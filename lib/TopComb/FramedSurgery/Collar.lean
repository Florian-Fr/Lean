module

public import TopComb.FramedSurgery.Operation

@[expose] public section

/-!
# The collar of the replacement of a tube

* `TopComb.FramedSurgery.IsReplacement.exists_collar`: if the tube `φ` lies in `{ε ≤ f}` for the
  distance `f` of an open collar of `X`, then the points of `X` with `f < ε` are an open collar of
  `X_φ`.
-/

noncomputable section

open Set Function Topology Manifold TauCeti Metric TopologicalSpace

open scoped ContDiff Manifold EuclideanSpace

namespace TopComb.FramedSurgery

variable {E X Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]
  [ChartedSpace E X] [T2Space X] [TopologicalSpace Y] [ChartedSpace E Y] {i l : ℕ}
  {φ : UnitSphere i × EuclideanSpace ℝ (Fin (l + 1)) → X} {h : IsSphereTube (E := E) φ}
  {s₁ : h.compl → Y} {s₂ : EuclideanSpace ℝ (Fin (i + 1)) × UnitSphere l → Y}

/-- A point `φ(p)` with `p = (x, v)`, `v ≠ 0`, in the two pieces. -/
theorem IsReplacement.left_toCompl (r : IsReplacement h s₁ s₂)
    {p : UnitSphere i × EuclideanSpace ℝ (Fin (l + 1))} (hp : p.2 ≠ 0) :
    s₁ (h.toCompl p) = s₂ (polarMap i l p) :=
  (r.eq_iff _ _).2 ⟨p, hp, (h.coe_toCompl hp).symm, rfl⟩

/-- Every point of `X_φ` lies in `X ∖ φ(Sⁱ × Bˡ⁺¹)` or in `Dⁱ⁺¹ × Sˡ`, where `Bˡ⁺¹` is the open and
`Dⁱ⁺¹` the closed unit ball. -/
theorem IsReplacement.exists_or (r : IsReplacement h s₁ s₂) (z : Y) :
    (∃ x : h.compl, s₁ x = z ∧ ∀ p, φ p = x → 1 ≤ ‖p.2‖) ∨ ∃ q, s₂ q = z ∧ ‖q.1‖ ≤ 1 := by
  obtain ⟨x, rfl⟩ | ⟨q, rfl⟩ := r.mem_range_or z
  · by_cases hx : ∀ p, φ p = x → 1 ≤ ‖p.2‖
    · exact .inl ⟨x, rfl, hx⟩
    · push Not at hx
      obtain ⟨p, hp, h1⟩ := hx
      have h0 : p.2 ≠ 0 := h.apply_mem_compl.1 (hp ▸ x.2)
      refine .inr ⟨polarMap i l p, ((r.eq_iff _ _).2 ⟨p, h0, hp, rfl⟩).symm, ?_⟩
      change ‖‖p.2‖ • (p.1 : EuclideanSpace ℝ (Fin (i + 1)))‖ ≤ 1
      rw [norm_smul, mem_sphere_zero_iff_norm.1 p.1.2, mul_one, norm_norm]
      exact h1.le
  · by_cases hq : ‖q.1‖ ≤ 1
    · exact .inr ⟨q, rfl, hq⟩
    · push Not at hq
      have h0 : q.1 ≠ 0 := norm_pos_iff.1 (one_pos.trans hq)
      have h1 : (polarInv i l q).2 ≠ 0 := polarMap_fst_ne_zero (p := q.swap) h0
      have h2 : polarMap i l (polarInv i l q) = q :=
        congrArg Prod.swap (polarInv_polarMap (p := q.swap) h0)
      refine .inl ⟨h.toCompl (polarInv i l q), (r.left_toCompl h1).trans (congrArg s₂ h2),
        fun p hp ↦ ?_⟩
      rw [h.coe_toCompl h1] at hp
      rw [h.isOpenEmbedding.injective hp]
      change 1 ≤ ‖‖q.1‖ • (q.2 : EuclideanSpace ℝ (Fin (l + 1)))‖
      rw [norm_smul, mem_sphere_zero_iff_norm.1 q.2.2, mul_one, norm_norm]
      exact hq.le

variable {S F H : Type} [TopologicalSpace S] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] {J : ModelWithCorners ℝ F H} [ChartedSpace H S]

/-- **The collar of the replacement.** Let `X` have a smooth open collar over `S` with distance `f`,
and let the image of the tube `φ` lie in `{ε ≤ f}`. Then `X_φ` has a smooth open collar over `S` of
length `ε`, given by the points `(t, y)`, `t < ε`, of the collar of `X`. -/
theorem IsReplacement.exists_collar (r : IsReplacement h s₁ s₂) (c : OpenCollar X S)
    (hc : c.IsSmooth (E := E) J) {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ c.size)
    (hK : ∀ p, ε ≤ c.dist (φ p)) :
    ∃ c' : OpenCollar Y S, c'.size = ε ∧ c'.IsSmooth (E := E) J ∧
      (∀ x : h.compl, c'.dist (s₁ x) = min (c.dist x) ε) ∧
      (∀ x : h.compl, c'.proj (s₁ x) = c.proj x) ∧
      ∀ t y, 0 < t → t < ε →
        ∃ hx : c.param (t, y) ∈ h.compl, c'.param (t, y) = s₁ ⟨c.param (t, y), hx⟩ := by
  classical
  let x₀ : h.compl := h.nonempty_compl.some
  have mem : ∀ x : X, c.dist x < ε → x ∈ h.compl := fun x hx ⟨y, hy⟩ ↦
    absurd (hK (y, 0)) (not_le.2 (by rw [show φ (y, 0) = x from hy]; exact hx))
  let g : Y → ℝ := extend s₁ (fun x ↦ min (c.dist x) ε) fun _ ↦ ε
  let pr : Y → S := extend s₁ (fun x ↦ c.proj x) fun _ ↦ c.proj x₀
  let pa : ℝ × S → Y := fun q ↦
    if hx : c.param q ∈ h.compl then s₁ ⟨c.param q, hx⟩ else s₁ x₀
  have i₁ : Injective s₁ := r.isOpenEmbedding_left.injective
  have g₁ : ∀ x, g (s₁ x) = min (c.dist x) ε := fun x ↦ i₁.extend_apply _ _ _
  have p₁ : ∀ x, pr (s₁ x) = c.proj x := fun x ↦ i₁.extend_apply _ _ _
  have g₂ : ∀ q, g (s₂ q) = ε := fun q ↦ by
    by_cases hq : s₂ q ∈ range s₁
    · obtain ⟨x, hx⟩ := hq
      obtain ⟨p, -, hp, -⟩ := (r.eq_iff x q).1 hx
      rw [← hx, g₁, ← hp]
      exact min_eq_right (hK p)
    · exact extend_apply' _ _ _ hq
  have ex : ∀ z, g z < ε → ∃ x : h.compl, s₁ x = z ∧ c.dist x < ε ∧ g z = c.dist x := by
    intro z hz
    obtain ⟨x, rfl⟩ | ⟨q, rfl⟩ := r.mem_range_or z
    · rw [g₁] at hz
      have h1 : c.dist x < ε := by
        by_contra h'
        exact absurd (min_eq_right (not_lt.1 h')) hz.ne
      exact ⟨x, rfl, h1, (g₁ x).trans (min_eq_left h1.le)⟩
    · exact absurd (g₂ q) hz.ne
  have pa₁ : ∀ t y, 0 < t → t < ε → ∃ hx : c.param (t, y) ∈ h.compl,
      pa (t, y) = s₁ ⟨c.param (t, y), hx⟩ := fun t y h0 h1 ↦ by
    have h2 := mem (c.param (t, y)) (by rwa [c.dist_param t y h0 (h1.trans_le hε')])
    exact ⟨h2, dite_eq_left h2⟩
  have hg : Continuous g := by
    refine continuous_iff_continuousAt.2 fun z ↦ ?_
    obtain ⟨x, rfl⟩ | ⟨q, rfl⟩ := r.mem_range_or z
    · rw [← r.isOpenEmbedding_left.continuousAt_iff, show g ∘ s₁ = _ from funext g₁]
      exact ((c.continuous_dist.comp continuous_subtype_val).min continuous_const).continuousAt
    · rw [← r.isOpenEmbedding_right.continuousAt_iff, show g ∘ s₂ = _ from funext g₂]
      exact continuousAt_const
  have sg : ∀ z, g z < ε → ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ g z ∧ ContMDiffAt 𝓘(ℝ, E) J ∞ pr z := by
    intro z hz
    obtain ⟨x, rfl, hx, -⟩ := ex z hz
    have hx' : c.collarSet ∈ 𝓝 (x : X) := c.isOpen_collarSet.mem_nhds (hx.trans_le hε')
    constructor
    · refine ((r.isLocalDiffeomorph_left x).contMDiffAt_comp_iff (g := g) le_rfl).1 ?_
      refine ((hc.dist.contMDiffAt hx').comp x
        contMDiff_subtype_val.contMDiffAt).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt (c.continuous_dist.comp continuous_subtype_val)
        continuous_const).mem_nhds hx] with y hy
      exact (g₁ y).trans (min_eq_left (le_of_lt hy))
    · refine ((r.isLocalDiffeomorph_left x).contMDiffAt_comp_iff (g := pr) le_rfl).1 ?_
      exact ((hc.proj.contMDiffAt hx').comp x
        contMDiff_subtype_val.contMDiffAt).congr_of_eventuallyEq (.of_forall p₁)
  have sp : ∀ q : ℝ × S, 0 < q.1 → q.1 < ε →
      ContMDiffAt (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, E) ∞ pa q := by
    rintro ⟨t, y⟩ h0 h1
    let pc : ℝ × S → h.compl := fun q ↦ if hx : c.param q ∈ h.compl then ⟨c.param q, hx⟩ else x₀
    have h2 : pa = s₁ ∘ pc := funext fun q ↦ (apply_dite s₁ _ _ _).symm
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
    exact (r.isLocalDiffeomorph_left _).contMDiffAt.comp _ h3
  let c' : OpenCollar Y S :=
    { dist := g
      proj := pr
      size := ε
      param := pa
      continuous_dist := hg
      dist_pos := fun z ↦ by
        obtain ⟨x, rfl⟩ | ⟨q, rfl⟩ := r.mem_range_or z
        · rw [g₁]
          exact lt_min (c.dist_pos x) hε
        · exact hε.trans_eq (g₂ q).symm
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
        exact congrArg s₁ (Subtype.ext (c.param_dist x (hx.trans_le hε')))
      isCompact := fun δ hδ ↦ by
        rcases lt_or_ge ε δ with hδ' | hδ'
        · refine (congrArg IsCompact (eq_empty_of_forall_notMem fun z hz ↦ ?_)).mpr isCompact_empty
          have h1 : g z ≤ ε := by
            obtain ⟨x, rfl⟩ | ⟨q, rfl⟩ := r.mem_range_or z
            · exact (g₁ x).trans_le (min_le_right _ _)
            · exact (g₂ q).le
          exact absurd (hδ'.trans_le (show δ ≤ g z from hz)) (not_lt.2 h1)
        · have hB : IsOpen (φ '' {p | ‖p.2‖ < 1}) := h.isOpenEmbedding.isOpenMap _
            (isOpen_lt (continuous_norm.comp continuous_snd) continuous_const)
          have h1 : IsCompact (Subtype.val ⁻¹' ({x | δ ≤ c.dist x} \ φ '' {p | ‖p.2‖ < 1}) :
              Set h.compl) := by
            refine Topology.IsInducing.subtypeVal.isCompact_iff.2
              ((congrArg IsCompact (image_preimage_eq_of_subset ?_)).mpr
                ((c.isCompact δ hδ).diff hB))
            rintro x ⟨-, hx⟩
            refine ⟨⟨x, fun ⟨y, hy⟩ ↦ hx ⟨(y, 0), ?_, hy⟩⟩, rfl⟩
            exact (norm_zero (E := EuclideanSpace ℝ (Fin (l + 1)))).trans_lt one_pos
          have h2 : IsCompact (closedBall (0 : EuclideanSpace ℝ (Fin (i + 1))) 1 ×ˢ
              (univ : Set (UnitSphere l))) := (isCompact_closedBall _ _).prod isCompact_univ
          refine ((h1.image r.isOpenEmbedding_left.continuous).union
            (h2.image r.isOpenEmbedding_right.continuous)).of_isClosed_subset
            (isClosed_le continuous_const hg) fun z hz ↦ ?_
          obtain ⟨x, rfl, hx⟩ | ⟨q, rfl, hq⟩ := r.exists_or z
          · refine .inl ⟨x, ⟨?_, ?_⟩, rfl⟩
            · exact (show δ ≤ g (s₁ x) from hz).trans ((g₁ x).trans_le (min_le_left _ _))
            · rintro ⟨p, hp, hpx⟩
              exact absurd (show ‖p.2‖ < 1 from hp) (not_lt.2 (hx p hpx))
          · exact .inr ⟨q, ⟨mem_closedBall_zero_iff.2 hq, mem_univ _⟩, rfl⟩ }
  exact ⟨c', rfl, ⟨fun z hz ↦ (sg z hz).1.contMDiffWithinAt,
    fun z hz ↦ (sg z hz).2.contMDiffWithinAt,
    fun q hq ↦ (sp q hq.1 hq.2).contMDiffWithinAt⟩, g₁, p₁, pa₁⟩

end TopComb.FramedSurgery

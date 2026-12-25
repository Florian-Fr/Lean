module

public import TopComb.TransformationGroups.InvolutionOrder.SumsGluing
public import TopComb.TransformationGroups.InvolutionOrder.SumsTopClass

@[expose] public section

/-!
# The collapse maps of a connected sum

Let `S` be a connected sum of `S₁` and `S₂` along charts adapted to functions `γ₁`, `γ₂`. The
collapse map `p : S → S₁` is the identity on the part of `S₁`, and on the part of `S₂` it is a map
into the chart of `S₁` that preserves the phases (`TopComb.IsSumCollapse`).

* `TopComb.IsSumGluing.exists_isSumCollapse`: existence of `p`;
* `TopComb.IsSumCollapse.isPhasedMap`: `p` is a map of phased spaces;
* `TopComb.IsSumCollapse.homotopic`: the collapse of `S₁` to `Sⁿ` after `p` is homotopic to the
  rotated collapse of `S₂` to `Sⁿ` after `q : S → S₂`, so that both define the same class of `S`;
* `TopComb.IsSumCollapse.exists_ev`: a common linear form on the top cohomology.
-/

noncomputable section

open Set Filter Topology Metric Module unitInterval

open scoped Manifold ContDiff

namespace TopComb

open SphereInvolution (inversion)

/-- Maps that preserve the complex functions up to positive factors are maps of phased spaces. -/
theorem PhasedSpace.IsGivenBy.isPhasedMap_of_mul {X X' : Type} [TopologicalSpace X]
    [TopologicalSpace X'] {P : PhasedSpace X} {P' : PhasedSpace X'} {γ : X → ℂ} {G : X' → ℂ}
    (h : P.IsGivenBy γ) (h' : P'.IsGivenBy G) (f : C(X, X'))
    (hf : ∀ x, ∃ c : ℝ, 0 < c ∧ G (f x) = c * γ x) : IsPhasedMap P P' f where
  mem_binding_iff x := by
    obtain ⟨c, hc, hx⟩ := hf x
    rw [h'.mem_binding_iff, h.mem_binding_iff, hx, mul_eq_zero]
    exact or_iff_right (Complex.ofReal_ne_zero.2 hc.ne')
  phase_eq x hx := by
    obtain ⟨c, hc, hx'⟩ := hf x
    have h0 : γ x ≠ 0 := fun h1 => hx ((h.mem_binding_iff x).2 h1)
    refine h'.phase_eq (mul_pos hc (norm_pos_iff.2 h0)) ?_
    rw [hx', ← h.phase_mul_norm x h0]
    push_cast
    rw [norm_mul, Circle.norm_coe, one_mul, Complex.norm_real, norm_norm]
    ring

section Inverted

variable {n : ℕ} {S : Type*} [TopologicalSpace S] [T2Space S] {φ : Euc n → S}

/-- The inversion in a chart, extended by `0` to the complement of the chart; inside of the unit
ball it is replaced by a reflection. -/
def chartInversion (hφ : IsOpenEmbedding φ) : C(S, Euc n) :=
  ⟨Function.extend φ (fun v => (max 1 (‖v‖ ^ 2))⁻¹ • reflectFirst n v) fun _ => 0, by
    have h0 : ∀ v : Euc n, max 1 (‖v‖ ^ 2) ≠ 0 := fun v =>
      (lt_max_of_lt_left one_pos).ne'
    refine continuous_extend_of_tendsto hφ
      (((continuous_const.max (by fun_prop)).inv₀ h0).smul (reflectFirst n).continuous) ?_
    refine (tendsto_inversion (n := n)).congr' ?_
    filter_upwards [(tendsto_norm_cocompact_atTop (E := Euc n)).eventually_ge_atTop 1] with v hv
    change _ = (max 1 (‖v‖ ^ 2))⁻¹ • reflectFirst n v
    rw [inversion_eq, max_eq_right (one_le_pow₀ hv)]⟩

theorem chartInversion_apply (hφ : IsOpenEmbedding φ) {v : Euc n} (hv : 1 ≤ ‖v‖) :
    chartInversion hφ (φ v) = inversion n v := by
  refine (hφ.injective.extend_apply
    (fun v => (max 1 (‖v‖ ^ 2))⁻¹ • reflectFirst n v) (fun _ => 0) v).trans ?_
  rw [inversion_eq, max_eq_right (one_le_pow₀ hv)]

theorem chartCollapse_eq (hφ : IsOpenEmbedding φ) {x : S} (hx : x ∈ ballCompl φ) :
    chartCollapse hφ x = rot n (stereo n (chartInversion hφ x)) := by
  by_cases h : x ∈ range φ
  · obtain ⟨v, rfl⟩ := h
    have hv : 1 ≤ ‖v‖ := by
      by_contra h1
      exact hx ⟨v, mem_ball_zero_iff.2 (not_le.1 h1), rfl⟩
    have hv0 : v ≠ 0 := norm_pos_iff.1 (one_pos.trans_le hv)
    rw [chartCollapse_apply, chartInversion_apply hφ hv, rot_stereo (inversion_ne_zero hv0),
      inversion_inversion]
  · rw [chartCollapse_of_notMem hφ h]
    exact congrArg (fun z => rot n (stereo n z)) (Function.extend_apply'
      (fun v => (max 1 (‖v‖ ^ 2))⁻¹ • reflectFirst n v) (fun _ => 0) x h).symm

end Inverted

variable {n : ℕ} {S₁ S₂ S : Type} [TopologicalSpace S₁] [ChartedSpace (Euc n) S₁]
  [TopologicalSpace S₂] [ChartedSpace (Euc n) S₂] [TopologicalSpace S] [ChartedSpace (Euc n) S]
  {φ₁ : Euc n → S₁} {φ₂ : Euc n → S₂} {j₁ : S₁ → S} {j₂ : S₂ → S}

/-- **The collapse of a connected sum onto the first summand**: a map `p : S → S₁` that is the
identity on the part of `S₁` and `φ₁ ∘ w` on the part of `S₂`, where `w : S₂ → ℝⁿ` is the inversion
on the unit sphere of the chart. -/
structure IsSumCollapse (φ₁ : Euc n → S₁) (φ₂ : Euc n → S₂) (j₁ : S₁ → S) (j₂ : S₂ → S)
    (w : C(S₂, Euc n)) (p : C(S, S₁)) : Prop where
  apply₁ : ∀ x ∈ ballCompl φ₁, p (j₁ x) = x
  apply₂ : ∀ y ∈ ballCompl φ₂, p (j₂ y) = φ₁ (w y)
  apply_chart : ∀ v, ‖v‖ = 1 → w (φ₂ v) = inversion n v

section Collapse

variable [CompactSpace S₁] [CompactSpace S₂] [T2Space S] [T2Space S₂] {γ₁ : S₁ → ℂ} {γ₂ : S₂ → ℂ}
  {ℓ : Euc n →L[ℝ] ℂ}

/-- **Existence of the collapse map.** -/
theorem IsSumGluing.exists_isSumCollapse (h : IsSumGluing φ₁ φ₂ j₁ j₂) (hγ₂ : Continuous γ₂)
    (h₂ : IsAdaptedChart γ₂ ℓ φ₂) (hℓ : Function.Surjective ℓ)
    (hℓ' : ∀ v, ℓ (reflectFirst n v) = ℓ v) :
    ∃ w p, IsSumCollapse φ₁ φ₂ j₁ j₂ w p ∧ ∀ y, ∃ c : ℝ, 0 < c ∧ ℓ (w y) = c * γ₂ y := by
  obtain ⟨w, hw, hw'⟩ := h₂.exists_fill hγ₂ hℓ hℓ'
  obtain ⟨p, hp₁, hp₂⟩ := h.exists_glue (f₁ := id) (f₂ := fun y => φ₁ (w y)) continuousOn_id
    (h.isOpenEmbedding₁.continuous.comp w.continuous).continuousOn fun v hv => by
      rw [hw _ (by rw [norm_inversion, hv, inv_one]), inversion_inversion]
      rfl
  exact ⟨w, p, ⟨hp₁, hp₂, hw⟩, hw'⟩

omit [CompactSpace S₁] [CompactSpace S₂] [T2Space S] [T2Space S₂] in
/-- **The collapse map preserves the phases.** -/
theorem IsSumCollapse.isPhasedMap {w : C(S₂, Euc n)} {p : C(S, S₁)}
    (H : IsSumCollapse φ₁ φ₂ j₁ j₂ w p) (h : IsSumGluing φ₁ φ₂ j₁ j₂) (h₁ : IsAdaptedChart γ₁ ℓ φ₁)
    (hw : ∀ y, ∃ c : ℝ, 0 < c ∧ ℓ (w y) = c * γ₂ y) {γ : S → ℂ}
    (hγ₁ : ∀ x ∈ ballCompl φ₁, ∃ c : ℝ, 0 < c ∧ γ (j₁ x) = c * γ₁ x)
    (hγ₂ : ∀ y ∈ ballCompl φ₂, ∃ c : ℝ, 0 < c ∧ γ (j₂ y) = c * γ₂ y) {P : PhasedSpace S}
    {P₁ : PhasedSpace S₁} (hP : P.IsGivenBy γ) (hP₁ : P₁.IsGivenBy γ₁) : IsPhasedMap P P₁ p := by
  refine hP.isPhasedMap_of_mul hP₁ p fun s => ?_
  rcases h.image_union_image.ge (mem_univ s) with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩
  · obtain ⟨c, hc, hx'⟩ := hγ₁ x hx
    refine ⟨c⁻¹, inv_pos.2 hc, ?_⟩
    rw [H.apply₁ x hx, hx', ← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hc.ne',
      Complex.ofReal_one, one_mul]
  · obtain ⟨c, hc, hy'⟩ := hγ₂ y hy
    obtain ⟨d, hd, hy''⟩ := hw y
    obtain ⟨r, -, hr, hφ⟩ := h₁.exists_factor
    refine ⟨r (w y) * d * c⁻¹, mul_pos (mul_pos (hr _) hd) (inv_pos.2 hc), ?_⟩
    rw [H.apply₂ y hy, hφ, hy'', hy', ← mul_assoc, ← mul_assoc, ← Complex.ofReal_mul,
      ← Complex.ofReal_mul, inv_mul_cancel_right₀ hc.ne']

variable [T2Space S₁]

/-- **The two collapse maps to the sphere are homotopic**, up to the rotation of the sphere that
corresponds to the inversion. -/
theorem IsSumCollapse.homotopic {w₂ : C(S₂, Euc n)} {p : C(S, S₁)} {w₁ : C(S₁, Euc n)}
    {q : C(S, S₂)} (H₁ : IsSumCollapse φ₁ φ₂ j₁ j₂ w₂ p) (H₂ : IsSumCollapse φ₂ φ₁ j₂ j₁ w₁ q)
    (h : IsSumGluing φ₁ φ₂ j₁ j₂) :
    ((chartCollapse h.isOpenEmbedding₁).comp p).Homotopic
      ((rotMap n).comp ((chartCollapse h.symm.isOpenEmbedding₁).comp q)) := by
  let k₁ := chartInversion h.isOpenEmbedding₁
  let k₂ := chartInversion h.symm.isOpenEmbedding₁
  have hst := continuous_stereo (n := n)
  have hrot : Continuous (rot n) := (rotMap n).continuous
  let F₁ : C(S₁, C(I, USph n)) := ContinuousMap.curry
    ⟨fun z => rot n (stereo n ((1 - (z.2 : ℝ)) • k₁ z.1 + (z.2 : ℝ) • w₁ z.1)), by fun_prop⟩
  let F₂ : C(S₂, C(I, USph n)) := ContinuousMap.curry
    ⟨fun z => stereo n ((1 - (z.2 : ℝ)) • w₂ z.1 + (z.2 : ℝ) • k₂ z.1), by fun_prop⟩
  have hs : ∀ (t : ℝ) (v : Euc n), (1 - t) • v + t • v = v := fun t v => by module
  obtain ⟨F, hF₁, hF₂⟩ := h.exists_glue F₁.continuous.continuousOn F₂.continuous.continuousOn
    fun v hv => ContinuousMap.ext fun t => by
      have hv0 : v ≠ 0 := norm_pos_iff.1 (hv ▸ one_pos)
      have hv' : ‖inversion n v‖ = 1 := by rw [norm_inversion, hv, inv_one]
      change rot n (stereo n ((1 - (t : ℝ)) • k₁ (φ₁ v) + (t : ℝ) • w₁ (φ₁ v))) =
        stereo n ((1 - (t : ℝ)) • w₂ (φ₂ (inversion n v)) + (t : ℝ) • k₂ (φ₂ (inversion n v)))
      rw [chartInversion_apply _ hv.ge, H₂.apply_chart v hv, H₁.apply_chart _ hv',
        chartInversion_apply _ hv'.ge, hs, hs, rot_stereo (inversion_ne_zero hv0)]
  refine ⟨⟨⟨fun z => F z.2 z.1, by fun_prop⟩, fun s => ?_, fun s => ?_⟩⟩
  · change F s 0 = chartCollapse h.isOpenEmbedding₁ (p s)
    rcases h.image_union_image.ge (mem_univ s) with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩
    · rw [hF₁ x hx, H₁.apply₁ x hx, chartCollapse_eq _ hx]
      change rot n (stereo n ((1 - (0 : ℝ)) • k₁ x + (0 : ℝ) • w₁ x)) = _
      rw [sub_zero, one_smul, zero_smul, add_zero]
    · rw [hF₂ y hy, H₁.apply₂ y hy, chartCollapse_apply]
      change stereo n ((1 - (0 : ℝ)) • w₂ y + (0 : ℝ) • k₂ y) = _
      rw [sub_zero, one_smul, zero_smul, add_zero]
  · change F s 1 = rot n (chartCollapse h.symm.isOpenEmbedding₁ (q s))
    rcases h.image_union_image.ge (mem_univ s) with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩
    · rw [hF₁ x hx, H₂.apply₂ x hx, chartCollapse_apply]
      change rot n (stereo n ((1 - (1 : ℝ)) • k₁ x + (1 : ℝ) • w₁ x)) = _
      rw [sub_self, one_smul, zero_smul, zero_add]
    · rw [hF₂ y hy, H₂.apply₁ y hy, chartCollapse_eq _ hy, rot_rot]
      change stereo n ((1 - (1 : ℝ)) • w₂ y + (1 : ℝ) • k₂ y) = _
      rw [sub_self, one_smul, zero_smul, zero_add]

end Collapse

/-! ### The linear form on the top cohomology -/

section Chart

variable {χ : Euc n → S₂}

/-- A chart of the second summand that is disjoint from the chart `φ₂` is a chart of the sum. -/
theorem IsSumGluing.isLocalDiffeomorph_comp (h : IsSumGluing φ₁ φ₂ j₁ j₂)
    (hχ : IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ χ) (hd : Disjoint (range χ) (range φ₂)) :
    IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ (j₂ ∘ χ) := fun v =>
  (hχ v).comp _ _ (h.isLocalDiffeomorphAt₂ _ fun hv =>
    hd.le_bot ⟨mem_range_self v, hv ▸ mem_range_self 0⟩)

theorem IsSumGluing.injective_comp (h : IsSumGluing φ₁ φ₂ j₁ j₂) (hχ : Function.Injective χ)
    (hd : Disjoint (range χ) (range φ₂)) : Function.Injective (j₂ ∘ χ) := fun v w hvw =>
  have hne : ∀ v, χ v ≠ φ₂ 0 := fun v hv => hd.le_bot ⟨mem_range_self v, hv ▸ mem_range_self 0⟩
  hχ (h.injOn₂ (hne v) (hne w) hvw)

theorem isOpenEmbedding_of_isLocalDiffeomorph (hχ : IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ χ)
    (hi : Function.Injective χ) : IsOpenEmbedding χ :=
  .of_continuous_injective_isOpenMap hχ.contMDiff.continuous hi hχ.isOpenMap

/-- **Charts of the second summand and the collapse map**: the collapse of `S` to `Sⁿ` along
`j₂ ∘ χ` is the collapse of `S₂` along `χ` after the map `q : S → S₂`. -/
theorem IsSumCollapse.chartCollapse_comp [T2Space S] [T2Space S₂] {w₁ : C(S₁, Euc n)}
    {q : C(S, S₂)} (H : IsSumCollapse φ₂ φ₁ j₂ j₁ w₁ q) (h : IsSumGluing φ₁ φ₂ j₁ j₂)
    (hχ : IsOpenEmbedding χ) (hd : Disjoint (range χ) (range φ₂)) (hj : IsOpenEmbedding (j₂ ∘ χ))
    (s : S) : chartCollapse hχ (q s) = chartCollapse hj s := by
  have hne : ∀ v, χ v ≠ φ₂ 0 := fun v hv => hd.le_bot ⟨mem_range_self v, hv ▸ mem_range_self 0⟩
  rcases h.image_union_image.ge (mem_univ s) with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩
  · rw [H.apply₂ x hx, chartCollapse_of_notMem hχ fun hx => hd.le_bot ⟨hx, mem_range_self _⟩,
      chartCollapse_of_notMem hj]
    rintro ⟨v, hv⟩
    obtain ⟨u, -, -, hu⟩ := h.exists_of_eq x (χ v) (ne_of_mem_ballCompl hx) (hne v) hv.symm
    exact hd.le_bot ⟨mem_range_self v, hu ▸ mem_range_self _⟩
  · rw [H.apply₁ y hy]
    by_cases hy' : y ∈ range χ
    · obtain ⟨v, rfl⟩ := hy'
      exact (chartCollapse_apply hχ v).trans (chartCollapse_apply hj v).symm
    · rw [chartCollapse_of_notMem hχ hy', chartCollapse_of_notMem hj]
      rintro ⟨v, hv⟩
      exact hy' ⟨v, h.injOn₂ (hne v) (ne_of_mem_ballCompl hy) hv⟩

/-- **A common linear form on the top cohomology.** Let `ev₁`, `ev₂` be linear forms on the top
cohomology of the summands that agree on the class of the sphere for the charts `φ₁`, `φ₂` and `χ`.
Then there is a linear form `ev` on the top cohomology of the sum with `ev ∘ p^* = ev₁` and
`ev ∘ q^* = ev₂`, which agrees with them for the chart `j₂ ∘ χ`. -/
theorem IsSumCollapse.exists_ev [CompactSpace S₁] [CompactSpace S₂] [CompactSpace S] [T2Space S₁]
    [T2Space S₂] [T2Space S] [PreconnectedSpace S₁] [PreconnectedSpace S₂] [PreconnectedSpace S]
    (hn : 1 ≤ n) (hS : Nonempty (ContinuousMap.HomotopyEquiv S (USph n))) {w₂ : C(S₂, Euc n)}
    {p : C(S, S₁)} {w₁ : C(S₁, Euc n)} {q : C(S, S₂)} (H₁ : IsSumCollapse φ₁ φ₂ j₁ j₂ w₂ p)
    (H₂ : IsSumCollapse φ₂ φ₁ j₂ j₁ w₁ q) (h : IsSumGluing φ₁ φ₂ j₁ j₂)
    (hχ : IsOpenEmbedding χ) (hd : Disjoint (range χ) (range φ₂)) (hj : IsOpenEmbedding (j₂ ∘ χ))
    {ν : FieldCohomology ℚ n (USph n) →ₗ[ℚ] ℚ} {ev₁ : FieldCohomology ℚ n S₁ →ₗ[ℚ] ℚ}
    {ev₂ : FieldCohomology ℚ n S₂ →ₗ[ℚ] ℚ}
    (h₁ : ∀ z, ev₁ (pullClass ℚ n (chartCollapse h.isOpenEmbedding₁) z) = ν z)
    (h₂ : ∀ z, ev₂ (pullClass ℚ n (chartCollapse h.symm.isOpenEmbedding₁) z) = ν z)
    (h₃ : ∀ z, ev₂ (pullClass ℚ n (chartCollapse hχ) z) = ν z) :
    ∃ ev : FieldCohomology ℚ n S →ₗ[ℚ] ℚ, (∀ z, ev (pullClass ℚ n (chartCollapse hj) z) = ν z) ∧
      (∀ x, ev (pullClass ℚ n p x) = ev₁ x) ∧ ∀ y, ev (pullClass ℚ n q y) = ev₂ y := by
  let e := LinearEquiv.ofBijective _ (bijective_pullClass_chartCollapse hn hS hj)
  let ev : FieldCohomology ℚ n S →ₗ[ℚ] ℚ := ν ∘ₗ e.symm
  have hev : ∀ z, ev (pullClass ℚ n (chartCollapse hj) z) = ν z := fun z =>
    congrArg ν (e.symm_apply_apply z)
  have hq : ∀ y, ev (pullClass ℚ n q y) = ev₂ y := fun y => by
    obtain ⟨z, rfl⟩ := surjective_pullClass_chartCollapse hn hχ y
    rw [pullClass_pullClass (h := chartCollapse hj) (H₂.chartCollapse_comp h hχ hd hj), hev, h₃]
  refine ⟨ev, hev, fun x => ?_, hq⟩
  obtain ⟨z, rfl⟩ := surjective_pullClass_chartCollapse hn h.isOpenEmbedding₁ x
  rw [pullClass_pullClass (h := (chartCollapse h.isOpenEmbedding₁).comp p) (fun _ => rfl),
    pullClass_eq_of_homotopic (H₁.homotopic H₂ h), h₁,
    ← pullClass_pullClass (f := (chartCollapse h.symm.isOpenEmbedding₁).comp q) (g := rotMap n)
      (fun _ => rfl), pullClass_eq_of_homotopic (rotMap_homotopic_id hn),
    pullClass_eq_self (fun _ => rfl), ← pullClass_pullClass (f := q)
      (g := chartCollapse h.symm.isOpenEmbedding₁) (fun _ => rfl), hq, h₂]

end Chart

end TopComb

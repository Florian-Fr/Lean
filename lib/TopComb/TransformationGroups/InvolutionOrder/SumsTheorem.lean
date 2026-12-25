module

public import TopComb.TransformationGroups.InvolutionOrder.FillingTheorem
public import TopComb.TransformationGroups.InvolutionOrder.SumsFunction
public import TopComb.TransformationGroups.InvolutionOrder.SumsPages

@[expose] public section

/-!
# Page data of connected sums

Let `T` be an involution of a closed manifold `S` of dimension `n = 2m + 1` with fixed set of
codimension two. `TopComb.HasPageData T ℓ m a θ β ν ι X` states that the fixed set has a defining
function `γ` whose pages have page data with index set `ι`, normalized by a linear form `ν` on the
top cohomology of `Sⁿ` for all charts in the set `X`.

* `TopComb.HasPageData.of_chart`: page data give this statement for the two disjoint charts that
  are the unit balls of an adapted chart with the centres `c` and `-c`;
* `TopComb.IsSumGluing.hasPageData`: the index set of a connected sum is `ι₁ ⊕ ι₂`, and a chart of
  the second summand that is disjoint from the gluing chart is a chart for the next sum;
* `TopComb.HasPageData.subsingleton_of_involution`: if `S` is diffeomorphic to `Sⁿ` and `T` extends
  to a smooth involution of `ℝⁿ⁺¹` which is `T` in the radial directions near infinity on its fixed
  set, then `ι → V` is zero.
-/

noncomputable section

open Set Filter Topology Metric Module

open scoped Manifold ContDiff

namespace TopComb

open SphereInvolution (inversion)

variable {n : ℕ}


/-- **Unit balls of adapted charts**: if `ℓ(c) = 0`, the parametrization of the unit ball with
centre `c` in an adapted chart is an adapted chart. -/
theorem IsAdaptedChart.comp_ballParam {S : Type*} [TopologicalSpace S] [ChartedSpace (Euc n) S]
    {γ : S → ℂ} {ℓ : Euc n →L[ℝ] ℂ} {φ : Euc n → S} (h : IsAdaptedChart γ ℓ φ) {c : Euc n}
    (hc : ℓ c = 0) : IsAdaptedChart γ ℓ (φ ∘ ballParam c 1) where
  isLocalDiffeomorph v :=
    (isLocalDiffeomorph_ballParam c one_pos v).comp _ _ (h.isLocalDiffeomorph _)
  injective := h.injective.comp (injective_ballParam c 1)
  exists_factor := by
    obtain ⟨r, hr, hr0, hφ⟩ := h.exists_factor
    have h1 : ∀ v : Euc n, 0 < 1 + ‖v‖ ^ 2 := fun v => by positivity
    refine ⟨fun v => r (ballParam c 1 v) * (√(1 + ‖v‖ ^ 2))⁻¹, ?_, fun v => ?_, fun v => ?_⟩
    · exact (hr.comp (isLocalDiffeomorph_ballParam c one_pos).contMDiff.contDiff).mul
        (((contDiff_const.add (contDiff_norm_sq ℝ)).sqrt fun v => (h1 v).ne').inv
          fun v => (Real.sqrt_pos.2 (h1 v)).ne')
    · exact mul_pos (hr0 _) (inv_pos.2 (Real.sqrt_pos.2 (h1 v)))
    · have h2 : ℓ (ballParam c 1 v) = ((√(1 + ‖v‖ ^ 2))⁻¹ : ℝ) * ℓ v := by
        rw [ballParam_apply c one_pos, map_add, hc, zero_add, one_smul, map_smul, Complex.real_smul]
      rw [Function.comp_apply, hφ, h2]
      push_cast
      ring

/-- The unit balls with centres `c` and `-c`, `|c| ≥ 1`, are disjoint. -/
theorem disjoint_range_ballParam {S : Type*} {φ : Euc n → S} (hφ : Function.Injective φ)
    {c : Euc n} (hc : 1 ≤ ‖c‖) :
    Disjoint (range (φ ∘ ballParam c 1)) (range (φ ∘ ballParam (-c) 1)) := by
  have h : Disjoint (ball c 1) (ball (-c) 1) := ball_disjoint_ball (by
    rw [dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ c, norm_smul, Real.norm_two]
    linarith)
  rw [disjoint_left]
  rintro _ ⟨v, rfl⟩ ⟨w, hw⟩
  have h1 := hφ hw
  exact disjoint_left.1 h (ballParam_mem c one_pos v) (h1 ▸ ballParam_mem (-c) one_pos w)

/-- **Page data of an involution.** The fixed set of `T : S → S` has a defining function `γ` whose
phased space has page data with index set `ι`, for the vector space `V` with the endomorphism `θ`
and the bilinear form `β`. All charts in the set `X` are adapted to `γ`, and for the collapse map
`c_φ : S → Sⁿ` along such a chart `φ` the linear form `ev` on `Ȟⁿ(S; ℚ)` satisfies `ev ∘ c_φ^* = ν`
with a given linear form `ν` on `Ȟⁿ(Sⁿ; ℚ)`, `n = 2m + 1`. -/
def HasPageData {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S]
    [ChartedSpace (Euc n) S] (T : S → S) (ℓ : Euc n →L[ℝ] ℂ) (m : ℕ) (a : ℝ) {V : Type*}
    [AddCommGroup V] [Module ℚ V] (θ : V →ₗ[ℚ] V) (β : V →ₗ[ℚ] V →ₗ[ℚ] ℚ)
    (ν : FieldCohomology ℚ (m + m + 1) (USph n) →ₗ[ℚ] ℚ) (ι : Type*) [Fintype ι]
    (X : Set (Euc n → S)) : Prop :=
  ∃ γ : C(S, ℂ), IsDefiningFunction (n := n) T γ ∧
    ∃ D : PageData (phasedSpaceOf γ) m a θ β ι, ∀ φ ∈ X, ∃ hφ : IsAdaptedChart γ ℓ φ,
      ∀ z, D.ev (pullClass ℚ (m + m + 1) (chartCollapse hφ.isOpenEmbedding) z) = ν z

section Single

variable {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S] [ChartedSpace (Euc n) S]
  {T : S → S} {ℓ : Euc n →L[ℝ] ℂ} {m : ℕ} {a : ℝ} {V : Type*} [AddCommGroup V] [Module ℚ V]
  {θ : V →ₗ[ℚ] V} {β : V →ₗ[ℚ] V →ₗ[ℚ] ℚ} {ι : Type*} [Fintype ι]

theorem HasPageData.mono {ν : FieldCohomology ℚ (m + m + 1) (USph n) →ₗ[ℚ] ℚ}
    {X Y : Set (Euc n → S)} (h : HasPageData T ℓ m a θ β ν ι X) (hY : Y ⊆ X) :
    HasPageData T ℓ m a θ β ν ι Y := by
  obtain ⟨γ, hγ, D, hD⟩ := h
  exact ⟨γ, hγ, D, fun φ hφ => hD φ (hY hφ)⟩

/-- **Page data with two disjoint charts.** Page data for a defining function `γ` of the fixed set
of `T` and an adapted chart `φ` give page data with the two charts that are the unit balls of `φ`
with centres `c` and `-c`, `ℓ(c) = 0`, and with the same linear form `ν`. -/
theorem HasPageData.of_chart {γ : C(S, ℂ)} (hγ : IsDefiningFunction (n := n) T γ)
    (D : PageData (phasedSpaceOf γ) m a θ β ι) {φ : Euc n → S} (hφ : IsAdaptedChart γ ℓ φ)
    {c : Euc n} (hc : ℓ c = 0) :
    ∃ ν, HasPageData T ℓ m a θ β ν ι {φ ∘ ballParam c 1, φ ∘ ballParam (-c) 1} := by
  have h₁ := hφ.comp_ballParam hc
  have h₂ := hφ.comp_ballParam (c := -c) (by rw [map_neg, hc, neg_zero])
  refine ⟨D.ev ∘ₗ pullClass ℚ (m + m + 1) (chartCollapse h₁.isOpenEmbedding), γ, hγ, D, ?_⟩
  rintro _ (rfl | rfl)
  · exact ⟨h₁, fun z => rfl⟩
  · exact ⟨h₂, fun z => congrArg D.ev (pullClass_eq_of_homotopic
      (homotopic_chartCollapse_ballParam hφ.isOpenEmbedding (-c) c) z)⟩

/-- **Page data of involutions that extend over `ℝⁿ⁺¹`.** Let `S` be diffeomorphic to `Sⁿ`,
`n = 2m + 1`, by `h`, and let `J` be a smooth involution of `ℝⁿ⁺¹` such that for large `r` the point
`r h(s)` is fixed by `J` if and only if `s` is fixed by `T`. If the involution `T` has page data
with index set `ι` for a vector space `V` with an irreducible automorphism `θ` of finite order and
an invariant bilinear form `β ≠ 0`, then `ι → V` is zero. -/
theorem HasPageData.subsingleton_of_involution [FiniteDimensional ℚ V] (hm : 1 ≤ m)
    (hn : n = 2 * m + 1) {ν : FieldCohomology ℚ (m + m + 1) (USph n) →ₗ[ℚ] ℚ}
    {X : Set (Euc n → S)} (H : HasPageData T ℓ m a θ β ν ι X) (h : S ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ USph n)
    {J : Euc (n + 1) → Euc (n + 1)} (hJ : ContDiff ℝ ∞ J) (hi : Function.Involutive J)
    (hJT : ∃ R : ℝ, ∀ s, ∀ r > R,
      (J (r • (h s : Euc (n + 1))) = r • (h s : Euc (n + 1)) ↔ T s = s))
    {N : ℕ} (hN : 0 < N) (hθ : θ ^ N = 1)
    (hirr : ∀ W : Submodule ℚ V, (∀ x ∈ W, θ x ∈ W) → W = ⊥ ∨ W = ⊤)
    (hβ : ∀ x y, β (θ x) (θ y) = β x y) (hβ₀ : β ≠ 0) : Subsingleton (ι → V) := by
  obtain ⟨γ, hγ, D, -⟩ := H
  obtain ⟨R, hR⟩ := hJT
  have := subsingleton_page_of_involution hm hn h (P := phasedSpaceOf γ)
    ⟨γ, hγ.contMDiff, isGivenBy_phasedSpaceOf γ, hγ.surjective_mfderiv⟩ hγ.isConnected hJ hi
    ⟨R, fun s r hr => (hR s r hr).trans (hγ.eq_zero_iff s).symm⟩ a D.coord
    D.bijective_restrictSector hN hθ hirr hβ hβ₀ D.monodromy D.ev D.ev_pairing
  exact D.coord.symm.injective.subsingleton

end Single

section Sum

variable {S₁ S₂ S : Type} [TopologicalSpace S₁] [ChartedSpace (Euc n) S₁]
  [TopologicalSpace S₂] [ChartedSpace (Euc n) S₂] [TopologicalSpace S] [ChartedSpace (Euc n) S]
  [CompactSpace S₁] [CompactSpace S₂] [CompactSpace S] [T2Space S₁] [T2Space S₂] [T2Space S]
  [PreconnectedSpace S₁] [PreconnectedSpace S₂] [PreconnectedSpace S]
  {φ₁ : Euc n → S₁} {φ₂ χ : Euc n → S₂} {j₁ : S₁ → S} {j₂ : S₂ → S} {T₁ : S₁ → S₁} {T₂ : S₂ → S₂}
  {T : S → S} {ℓ : Euc n →L[ℝ] ℂ} {m : ℕ} {a : ℝ} {V : Type*} [AddCommGroup V] [Module ℚ V]
  {θ : V →ₗ[ℚ] V} {β : V →ₗ[ℚ] V →ₗ[ℚ] ℚ} {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]

/-- **Page data of a connected sum.** Let `S` be a homotopy sphere of dimension `n = 2m + 1`,
`m ≥ 2`, that is a connected sum of `S₁` and `S₂` along `φ₁` and `φ₂`, with a map `T` that extends
`T₁` and `T₂` and has a connected fixed set. Page data of `T₁` with the chart `φ₁` and index set
`ι₁` and page data of `T₂` with the charts `φ₂` and `χ` and index set `ι₂`, where the images of `φ₂`
and `χ` are disjoint, give page data of `T` with the chart `j₂ ∘ χ` and index set `ι₁ ⊕ ι₂`. -/
theorem IsSumGluing.hasPageData (hm : 2 ≤ m) (hn : n = 2 * m + 1)
    (h : IsSumGluing φ₁ φ₂ j₁ j₂) (hS : Nonempty (ContinuousMap.HomotopyEquiv S (USph n)))
    (hT₁ : ∀ x ≠ φ₁ 0, T₁ x ≠ φ₁ 0 ∧ j₁ (T₁ x) = T (j₁ x))
    (hT₂ : ∀ y ≠ φ₂ 0, T₂ y ≠ φ₂ 0 ∧ j₂ (T₂ y) = T (j₂ y)) (hT : IsConnected {s | T s = s})
    (hℓ : Function.Surjective ℓ) (hℓ' : ∀ v, ℓ (reflectFirst n v) = ℓ v)
    {ν : FieldCohomology ℚ (m + m + 1) (USph n) →ₗ[ℚ] ℚ}
    (H₁ : HasPageData T₁ ℓ m a θ β ν ι₁ {φ₁}) (H₂ : HasPageData T₂ ℓ m a θ β ν ι₂ {φ₂, χ})
    (hd : Disjoint (range χ) (range φ₂)) :
    HasPageData T ℓ m a θ β ν (ι₁ ⊕ ι₂) {j₂ ∘ χ} := by
  obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 + 1 := ⟨m - 2, by omega⟩
  obtain rfl : n = m + 1 + 1 + (m + 1 + 1) + 1 := by omega
  obtain ⟨γ₁, hγ₁, D₁, hD₁⟩ := H₁
  obtain ⟨γ₂, hγ₂, D₂, hD₂⟩ := H₂
  obtain ⟨h₁, ho₁⟩ := hD₁ φ₁ rfl
  obtain ⟨h₂, ho₂⟩ := hD₂ φ₂ (Or.inl rfl)
  obtain ⟨hχ, ho₃⟩ := hD₂ χ (Or.inr rfl)
  obtain ⟨γ, a₁, a₂, hγ, hr, ha₂, ha₁0, ha₂0, hγj₁, hγj₂⟩ := h.exists_function hℓ' hγ₁ hγ₂ h₁ h₂
  have hχ' : ∀ v, χ v ∈ ballCompl φ₂ := fun v ⟨u, _, hu⟩ =>
    hd.le_bot ⟨mem_range_self v, hu ▸ mem_range_self u⟩
  have hzero : ∀ s, γ s = 0 ↔ T s = s := fun s => by
    rcases h.image_union_image.ge (mem_univ s) with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩
    · have hx' := ne_of_mem_ballCompl hx
      obtain ⟨h3, h4⟩ := hT₁ x hx'
      rw [hγj₁ x hx, mul_eq_zero, or_iff_right (Complex.ofReal_ne_zero.2 (ha₁0 x).ne'),
        hγ₁.eq_zero_iff, ← h4, h.injOn₁.eq_iff h3 hx']
    · have hy' := ne_of_mem_ballCompl hy
      obtain ⟨h3, h4⟩ := hT₂ y hy'
      rw [hγj₂ y hy, mul_eq_zero, or_iff_right (Complex.ofReal_ne_zero.2 (ha₂0 y).ne'),
        hγ₂.eq_zero_iff, ← h4, h.injOn₂.eq_iff h3 hy']
  have hadapted : IsAdaptedChart γ ℓ (j₂ ∘ χ) := by
    refine ⟨h.isLocalDiffeomorph_comp hχ.isLocalDiffeomorph hd,
      h.injective_comp hχ.injective hd, ?_⟩
    obtain ⟨r, hr, hr0, hrχ⟩ := hχ.exists_factor
    refine ⟨fun v => a₂ (χ v) * r v, ?_, fun v => mul_pos (ha₂0 _) (hr0 v), fun v => ?_⟩
    · exact (ha₂.comp hχ.isLocalDiffeomorph.contMDiff).contDiff.mul hr
    · rw [Function.comp_apply, hγj₂ _ (hχ' v), hrχ]
      push_cast
      ring
  obtain ⟨w₂, p, Hp, hw₂⟩ := h.exists_isSumCollapse γ₂.continuous h₂ hℓ hℓ'
  obtain ⟨w₁, q, Hq, hw₁⟩ := h.symm.exists_isSumCollapse γ₁.continuous h₁ hℓ hℓ'
  have hc₁ : ∀ x ∈ ballCompl φ₁, ∃ c : ℝ, 0 < c ∧ γ (j₁ x) = c * γ₁ x := fun x hx =>
    ⟨_, ha₁0 x, hγj₁ x hx⟩
  have hc₂ : ∀ y ∈ ballCompl φ₂, ∃ c : ℝ, 0 < c ∧ γ (j₂ y) = c * γ₂ y := fun y hy =>
    ⟨_, ha₂0 y, hγj₂ y hy⟩
  have hp := Hp.isPhasedMap h h₁ hw₂ hc₁ hc₂ (isGivenBy_phasedSpaceOf γ)
    (isGivenBy_phasedSpaceOf γ₁)
  have hq := Hq.isPhasedMap h.symm h₂ hw₁ hc₂ hc₁ (isGivenBy_phasedSpaceOf γ)
    (isGivenBy_phasedSpaceOf γ₂)
  obtain ⟨ev, hev, hev₁, hev₂⟩ := Hp.exists_ev (by omega) hS Hq h hχ.isOpenEmbedding hd
    hadapted.isOpenEmbedding ho₁ ho₂ ho₃
  obtain ⟨D, rfl⟩ := Hp.exists_pageData h h₁ (isGivenBy_phasedSpaceOf γ₁) Hq hp h₂
    (isGivenBy_phasedSpaceOf γ₂) hq hℓ D₁ D₂ hev₁ hev₂
  refine ⟨γ, ⟨hγ, hzero, hr, ?_⟩, D, ?_⟩
  · simpa only [hzero] using hT
  · rintro _ rfl
    exact ⟨hadapted, hev⟩

end Sum

end TopComb

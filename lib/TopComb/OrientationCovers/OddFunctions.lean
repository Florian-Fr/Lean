module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Topology.Covering.Basic

@[expose] public section

/-!
# Odd functions on a double cover

Let `p : Y' → Y` be a local homeomorphism whose fibres are the orbits of a free involution `τ`. A
real function `β` on `Y` with a closed support contained in the image of an open set on which `p` is
injective gives an odd function on `Y'` that is locally equal to `β ∘ p` or to `-β ∘ p`
(`TopComb.OrientationCovers.exists_odd_lift`). If `Y` is a compact subset of a finite-dimensional
space, there are finitely many smooth functions `β_i` of this kind on the space, without a common
zero in `Y` (`TopComb.OrientationCovers.exists_odd_family`).
-/

noncomputable section

open Set Topology Filter

open scoped ContDiff

namespace TopComb.OrientationCovers

/-- **Double covers with their free involution**: `p` is a covering map of `Y'` onto `Y`, and the
fibres are the orbits of an involution `τ` without fixed points. -/
structure IsFreeDoubleCover {Y' Y : Type*} [TopologicalSpace Y'] [TopologicalSpace Y] (p : C(Y', Y))
    (τ : C(Y', Y')) : Prop where
  isCoveringMap : IsCoveringMap p
  surjective : Function.Surjective p
  invol : ∀ x, τ (τ x) = x
  proj_invol : ∀ x, p (τ x) = p x
  eq_or_eq : ∀ x y, p x = p y → y = x ∨ y = τ x
  ne_self : ∀ x, τ x ≠ x

variable {Y' Y : Type*} [TopologicalSpace Y'] [TopologicalSpace Y] {p : C(Y', Y)} {τ : C(Y', Y')}

namespace IsFreeDoubleCover

variable (h : IsFreeDoubleCover p τ)

include h

/-- Each point has an open neighbourhood on which `p` is injective. -/
theorem exists_injOn (x : Y') : ∃ U : Set Y', IsOpen U ∧ x ∈ U ∧ InjOn p U := by
  obtain ⟨e, hx, he⟩ := h.isCoveringMap.isLocalHomeomorph x
  exact ⟨e.source, e.open_source, hx, he ▸ e.injOn⟩

/-- A set on which `p` is injective contains at most one point of each orbit. -/
theorem invol_notMem {U : Set Y'} (hU : InjOn p U) {x : Y'} (hx : x ∈ U) : τ x ∉ U :=
  fun hx' => h.ne_self x (hU hx' hx (h.proj_invol x))

open Classical in
/-- **The odd function given by a function on the base**: if `p` is injective on the open set `U`
and `β` vanishes outside of a closed subset of `p(U)`, there is an odd function on `Y'` that is
locally equal to `β ∘ p` or to `-β ∘ p`. -/
theorem exists_odd_lift {U : Set Y'} (hUo : IsOpen U) (hU : InjOn p U) {K : Set Y}
    (hK : IsClosed K) (hKU : K ⊆ p '' U) {β : Y → ℝ} (hβ : Continuous β) (h₀ : ∀ y ∉ K, β y = 0) :
    ∃ γ : C(Y', ℝ), (∀ x, γ (τ x) = -γ x) ∧
      ∀ x, ∃ s : ℤˣ, ∀ᶠ z in 𝓝 x, γ z = ((s : ℤ) : ℝ) * β (p z) := by
  let γ : Y' → ℝ := fun x => if x ∈ U then β (p x) else if τ x ∈ U then -β (p x) else 0
  have h₁ {x} (hx : x ∈ U) : γ x = β (p x) := ite_eq_left hx
  have h₂ {x} (hx : τ x ∈ U) : γ x = -β (p x) := by
    have hx' : x ∉ U := fun h' => h.invol_notMem hU h' hx
    exact (ite_eq_right hx').trans (ite_eq_left hx)
  have h₃ {x} (hx : x ∉ U) (hx' : τ x ∉ U) : γ x = 0 :=
    (ite_eq_right hx).trans (ite_eq_right hx')
  have hl (x : Y') : ∃ s : ℤˣ, ∀ᶠ z in 𝓝 x, γ z = ((s : ℤ) : ℝ) * β (p z) := by
    by_cases hx : p x ∈ p '' U
    · obtain ⟨y, hy, hyx⟩ := hx
      rcases h.eq_or_eq y x hyx with rfl | rfl
      · refine ⟨1, ?_⟩
        filter_upwards [hUo.mem_nhds hy] with z hz
        rw [h₁ hz]
        simp
      · refine ⟨-1, ?_⟩
        have hy' : τ (τ y) ∈ U := by rwa [h.invol]
        filter_upwards [(hUo.preimage τ.continuous).mem_nhds hy'] with z hz
        rw [h₂ hz]
        simp
    · refine ⟨1, ?_⟩
      have hx' : p x ∉ K := fun h' => hx (hKU h')
      filter_upwards [(hK.isOpen_compl.preimage p.continuous).mem_nhds hx'] with z hz
      have hz' : β (p z) = 0 := h₀ _ hz
      rw [hz', mul_zero]
      by_cases h4 : z ∈ U
      · rw [h₁ h4, hz']
      · by_cases h5 : τ z ∈ U
        · rw [h₂ h5, hz', neg_zero]
        · exact h₃ h4 h5
  refine ⟨⟨γ, continuous_iff_continuousAt.2 fun x => ?_⟩, fun x => ?_, hl⟩
  · obtain ⟨s, hs⟩ := hl x
    exact (by fun_prop : ContinuousAt (fun z => ((s : ℤ) : ℝ) * β (p z)) x).congr
      (hs.mono fun _ hz => hz.symm)
  · change γ (τ x) = -γ x
    by_cases h4 : x ∈ U
    · have h5 : τ (τ x) ∈ U := by rwa [h.invol]
      rw [h₂ h5, h₁ h4, h.proj_invol]
    · by_cases h5 : τ x ∈ U
      · rw [h₁ h5, h₂ h5, h.proj_invol, neg_neg]
      · rw [h₃ h4 h5, h₃ h5 (by rwa [h.invol]), neg_zero]

end IsFreeDoubleCover

/-- **Odd functions on a double cover of a compact subset** `Y` of a finite-dimensional space: there
are finitely many smooth functions `β_i` on the space, without a common zero in `Y`, and odd
functions `γ_i` on the double cover that are locally equal to `β_i ∘ p` or to `-β_i ∘ p`. -/
theorem exists_odd_family {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {Y : Set V} (hY : IsCompact Y) {p : C(Y', Y)}
    (h : IsFreeDoubleCover p τ) :
    ∃ (n : ℕ) (β : Fin n → V → ℝ) (γ : Fin n → C(Y', ℝ)), (∀ i, ContDiff ℝ ∞ (β i)) ∧
      (∀ y ∈ Y, ∃ i, β i y ≠ 0) ∧ (∀ i x, γ i (τ x) = -γ i x) ∧
      ∀ i x, ∃ s : ℤˣ, ∀ᶠ z in 𝓝 x, γ i z = ((s : ℤ) : ℝ) * β i (p z) := by
  have := isCompact_iff_compactSpace.1 hY
  have key (y : Y) : ∃ (β : V → ℝ) (γ : C(Y', ℝ)), ContDiff ℝ ∞ β ∧
      (∀ᶠ z : Y in 𝓝 y, β z ≠ 0) ∧ (∀ x, γ (τ x) = -γ x) ∧
      ∀ x, ∃ s : ℤˣ, ∀ᶠ z in 𝓝 x, γ z = ((s : ℤ) : ℝ) * β (p z) := by
    obtain ⟨x, rfl⟩ := h.surjective y
    obtain ⟨U, hUo, hxU, hU⟩ := h.exists_injOn x
    have h₁ : p '' U ∈ 𝓝 (p x) :=
      (h.isCoveringMap.isLocalHomeomorph.isOpenMap U hUo).mem_nhds ⟨x, hxU, rfl⟩
    obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.1 h₁
    let b : ContDiffBump (p x : V) := ⟨r / 4, r / 2, by linarith, by linarith⟩
    obtain ⟨γ, h₂, h₃⟩ := h.exists_odd_lift hUo hU (K := Metric.closedBall (p x) (r / 2))
      Metric.isClosed_closedBall ((Metric.closedBall_subset_ball (by linarith)).trans hrU)
      (β := fun y => b y) (b.continuous.comp continuous_subtype_val) fun y hy => by
        refine b.zero_of_le_dist ?_
        exact (not_le.1 hy).le
    refine ⟨b, γ, b.contDiff, ?_, h₂, h₃⟩
    filter_upwards [Metric.ball_mem_nhds (p x) (half_pos hr)] with z hz
    exact (b.pos_of_mem_ball hz).ne'
  choose β γ h₁ h₂ h₃ h₄ using key
  obtain ⟨t, ht⟩ := CompactSpace.elim_nhds_subcover (fun y => {z : Y | β y z ≠ 0}) h₂
  let e := t.equivFin.symm
  refine ⟨t.card, fun i => β (e i), fun i => γ (e i), fun i => h₁ _, fun y hy => ?_,
    fun i => h₃ _, fun i => h₄ _⟩
  have h₅ : (⟨y, hy⟩ : Y) ∈ ⋃ z ∈ t, {w : Y | β z w ≠ 0} := ht ▸ mem_univ _
  obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.1 h₅
  refine ⟨e.symm ⟨z, hz⟩, ?_⟩
  change β (e (e.symm ⟨z, hz⟩)) y ≠ 0
  rwa [Equiv.apply_symm_apply]

end TopComb.OrientationCovers

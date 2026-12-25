module

public import TopComb.LeraySchauder.SubmanifoldFixedPoints
import Mathlib.Analysis.Normed.Module.Connected
import TopComb.LeraySchauder.NearbySubspace

/-!
# Chapter 4, §4.2. Boundaries that are M-manifolds

A. Kushkuley and Z. Balanov, *Geometric Methods in Degree Theory for Equivariant Maps*,
§4.2.1, p. 81.

The boundary of a bounded open region is an M-manifold if its intersection with every sufficiently
large finite-dimensional subspace is a connected smooth submanifold. The unit sphere of a Euclidean
space of dimension at least two is an example.

A linear isometry that preserves such a boundary and fixes the points of a nonempty relatively open
part of it is the identity.
-/

@[expose] public section

open Set Module Metric Manifold TopComb TopComb.LeraySchauder
open scoped ContDiff

namespace KushkuleyBalanov

/-- The boundary of the region `Ω` is an **M-manifold** (p. 81): for every sufficiently large
finite-dimensional subspace `E₁` the intersection of `E₁` with the boundary is a connected smooth
submanifold of `E₁` (`TopComb.IsSmoothSubmanifold`). Orientability, also part of the printed
definition, is not required here. The empty set counts as connected. -/
def IsMManifoldBoundary {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (Ω : Set E) : Prop :=
  ∃ E₀ : Submodule ℝ E, FiniteDimensional ℝ E₀ ∧
    ∀ E₁ : Submodule ℝ E, FiniteDimensional ℝ E₁ → E₀ ≤ E₁ →
      IsPreconnected ((↑) ⁻¹' frontier Ω : Set E₁) ∧
        IsSmoothSubmanifold 𝓘(ℝ, E₁) ((↑) ⁻¹' frontier Ω : Set E₁)

/-- The boundary of the unit ball of a Euclidean space of dimension at least two, finite or
infinite, is an M-manifold. -/
theorem isMManifoldBoundary_ball {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (h : 2 ≤ Module.rank ℝ E) : IsMManifoldBoundary (ball (0 : E) 1) := by
  obtain ⟨v, hv⟩ := (Module.le_rank_iff (n := 2)).1 (by exact_mod_cast h)
  refine ⟨Submodule.span ℝ (range v), .span_of_finite ℝ (finite_range v), fun E₁ hf h₁ => ?_⟩
  have hr : 2 ≤ finrank ℝ E₁ := by
    have h1 : finrank ℝ (Submodule.span ℝ (range v)) = 2 := by
      rw [finrank_span_eq_card hv, Fintype.card_fin]
    exact h1 ▸ Submodule.finrank_mono h₁
  have he : ((↑) ⁻¹' frontier (ball (0 : E) 1) : Set E₁) = sphere (0 : E₁) 1 := by
    rw [frontier_ball (0 : E) one_ne_zero]
    ext x
    simp
  rw [he]
  have : CompleteSpace E₁ := FiniteDimensional.completeSpace ℝ E₁
  refine ⟨(isConnected_sphere ?_ 0 zero_le_one).isPreconnected, isSmoothSubmanifold_unitSphere⟩
  rw [← finrank_eq_rank]
  exact_mod_cast hr

/-- If a linear isometry fixes the boundary of a nonempty bounded open set pointwise, it is the
identity. -/
theorem linearIsometryEquiv_eq_one_of_frontier {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set E} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hne : Ω.Nonempty) (h : E ≃ₗᵢ[ℝ] E)
    (hf : ∀ x ∈ frontier Ω, h x = x) : h = 1 := by
  obtain ⟨y, hy⟩ := hne
  have key (v : E) (hv : v ≠ 0) : ∃ t : ℝ, 0 < t ∧ y + t • v ∈ frontier Ω := by
    let r : Set E := (fun t : ℝ => y + t • v) '' Ici 0
    have hr : IsPreconnected r := isPreconnected_Ici.image _ (by fun_prop)
    obtain ⟨R, hR⟩ := hb.exists_norm_le
    have hv' : 0 < ‖v‖ := norm_pos_iff.2 hv
    have h1 : (r ∩ Ωᶜ).Nonempty := by
      refine ⟨y + ((R + ‖y‖ + 1) / ‖v‖) • v, ⟨_, ?_, rfl⟩, fun hm => ?_⟩
      · have := (norm_nonneg y).trans (hR y hy)
        exact div_nonneg (by linarith [norm_nonneg y]) hv'.le
      · have h2 := hR _ hm
        have h3 : ‖((R + ‖y‖ + 1) / ‖v‖) • v‖ = R + ‖y‖ + 1 := by
          have := (norm_nonneg y).trans (hR y hy)
          rw [norm_smul, Real.norm_of_nonneg
            (div_nonneg (by linarith [norm_nonneg y]) hv'.le), div_mul_cancel₀ _ hv'.ne']
        have h4 : ‖((R + ‖y‖ + 1) / ‖v‖) • v‖ ≤ ‖y + ((R + ‖y‖ + 1) / ‖v‖) • v‖ + ‖y‖ := by
          calc _ = ‖(y + ((R + ‖y‖ + 1) / ‖v‖) • v) - y‖ := by rw [add_sub_cancel_left]
            _ ≤ _ := norm_sub_le _ _
        linarith
    obtain ⟨x, ⟨t, ht, rfl⟩, hx⟩ : (r ∩ frontier Ω).Nonempty := by
      by_contra hemp
      have h2 (x : E) (hx : x ∈ r) (hxΩ : x ∉ Ω) : x ∈ (closure Ω)ᶜ := fun hxc =>
        hemp ⟨x, hx, hΩ.frontier_eq ▸ ⟨hxc, hxΩ⟩⟩
      obtain ⟨z, hz, hzΩ⟩ := h1
      obtain ⟨w, -, hw, hw'⟩ := hr Ω (closure Ω)ᶜ hΩ isClosed_closure.isOpen_compl
        (fun x hx => or_iff_not_imp_left.2 (h2 x hx)) ⟨y, ⟨0, self_mem_Ici, by simp⟩, hy⟩
        ⟨z, hz, h2 z hz hzΩ⟩
      exact hw' (subset_closure hw)
    refine ⟨t, lt_of_le_of_ne ht fun h0 => ?_, hx⟩
    subst h0
    rw [hΩ.frontier_eq] at hx
    exact hx.2 (by simpa using hy)
  refine LinearIsometryEquiv.ext fun v => ?_
  rcases eq_or_ne v 0 with rfl | hv
  · exact map_zero _
  obtain ⟨t, ht, h1⟩ := key v hv
  obtain ⟨s, hs, h2⟩ := key (-v) (neg_ne_zero.2 hv)
  have h3 : h ((t + s) • v) = (t + s) • v := by
    have h4 : (t + s) • v = (y + t • v) - (y + s • -v) := by module
    rw [h4, map_sub, hf _ h1, hf _ h2]
  rw [map_smul] at h3
  exact smul_right_injective E (by positivity : t + s ≠ 0) h3

/-- **Actions on a region bounded by an M-manifold.** Let a finite group act on a Euclidean space by
linear isometries, let `Ω` be a bounded open invariant region whose boundary is an M-manifold and
let `N` be a closed set. A group element that fixes all points of the nonempty set
`frontier Ω \ N` acts trivially. -/
theorem IsMManifoldBoundary.eq_one_of_fixed {G E : Type*} [Group G] [Finite G]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {Ω N : Set E} (hM : IsMManifoldBoundary Ω)
    (τ : G →* (E ≃ₗᵢ[ℝ] E)) (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hΩi : ∀ g, ∀ x ∈ frontier Ω, τ g x ∈ frontier Ω) (hN : IsClosed N)
    (hne : (frontier Ω \ N).Nonempty) {g : G} (hg : ∀ x ∈ frontier Ω \ N, τ g x = x) :
    τ g = 1 := by
  obtain ⟨E₀, hE₀, hM⟩ := hM
  obtain ⟨x₀, hx₀, hx₀N⟩ := hne
  have hΩne : Ω.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.1 h, frontier_empty] at hx₀
    exact hx₀
  refine linearIsometryEquiv_eq_one_of_frontier hΩ hb hΩne _ fun x hx => ?_
  have hc (g : G) : IsCompactOperator (fun x => τ g x - τ g x) := by
    simp only [sub_self]
    exact isCompactOperator_zero
  have : FiniteDimensional ℝ (Submodule.span ℝ {x₀, x}) :=
    .span_of_finite ℝ (by simp)
  obtain ⟨Q, hQ, hle, hQi, -⟩ := exists_invariant_finiteDimensional τ τ hc
    (E₀ ⊔ Submodule.span ℝ {x₀, x}) one_pos
  have hxs := le_sup_right.trans hle
  have hx₀Q : x₀ ∈ Q := hxs (Submodule.subset_span (by simp))
  have hxQ : x ∈ Q := hxs (Submodule.subset_span (by simp))
  obtain ⟨hcon, hsm⟩ := hM Q hQ (le_sup_left.trans hle)
  let h : Q ≃ₗᵢ[ℝ] Q := LinearIsometry.toLinearIsometryEquiv
    { toLinearMap := ((τ g).toLinearEquiv : E →ₗ[ℝ] E).restrict
        fun y hy => hQi g ▸ ⟨y, hy, rfl⟩
      norm_map' := fun y => (τ g).norm_map y } rfl
  have hfix := eqOn_id_of_isSmoothSubmanifold hsm hcon h (fun y hy => hΩi g y hy)
    (hN.isOpen_compl.preimage continuous_subtype_val) ⟨⟨x₀, hx₀Q⟩, hx₀, hx₀N⟩
    fun y hy => Subtype.ext (hg y hy)
  exact congrArg Subtype.val (hfix ⟨x, hxQ⟩ hx)

end KushkuleyBalanov

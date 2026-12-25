module

public import TopComb.LeraySchauder.NearbySubspace
public import TopComb.LeraySchauder.WindingNumber
import TopComb.LeraySchauder.Degree
import TopComb.LeraySchauder.EquivariantComparison
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Winding numbers of equivariant compact vector fields under a finite group

Let a finite cyclic group `Γ` act on an inner product space `E` in two ways by linear isometries,
`τ` on the source and `ρ` on the target. Let `Ω` be a bounded open set invariant under `τ`, and let
`N` be a closed invariant set such that `Γ` acts freely on `frontier Ω \ N`. Two equivariant compact
vector fields on the closure of `Ω` that are equivariantly homotopic on `N ∩ frontier Ω`, through
compact fields without zeros, have winding numbers that agree modulo the order of `Γ`
(`TopComb.LeraySchauder.card_dvd_windingNumber_sub`).

This is Theorem 4.1 of A. Kushkuley and Z. Balanov, *Geometric Methods in Degree Theory for
Equivariant Maps* (1996), for an action that is free outside `N`, without a hypothesis on the
frontier of `Ω`. The space need not be complete.

Following the source, one chooses a finite-dimensional subspace `Q` that contains approximations of
the values of all compact maps, is invariant under `τ` and almost invariant under `ρ`. An isometry
of `Q` of finite order close to `ρ` generates a second action on `Q`. Averaging the projected fields
over the group gives equivariant fields on `Ω ∩ Q`, and the finite-dimensional comparison principle
applies to them.

The argument needs of the group only that such subspaces `Q` exist
(`TopComb.LeraySchauder.HasInvariantApproximations`). They also exist for an arbitrary finite group
if the differences of the two actions have finite rank, in particular if the two actions agree
(`TopComb.LeraySchauder.hasInvariantApproximations_of_finite_rank`). For a free action on the
frontier of a region that contains zero the winding number is congruent to one
(`TopComb.LeraySchauder.card_dvd_windingNumber_sub_one`).
-/

@[expose] public section

noncomputable section

open Set Metric Module TauCeti
open scoped Topology

namespace TopComb.LeraySchauder

variable {Γ E : Type*} [Group Γ] [NormedAddCommGroup E]

/-- If a compact vector field on a neighbourhood of a point is equivariant for two isometric
actions, the difference of the two actions is a compact operator. -/
theorem isCompactOperator_sub_of_equivariant [NormedSpace ℝ E] (τ ρ : E ≃ₗᵢ[ℝ] E) {s : Set E}
    {x₀ : E} (hs : s ∈ 𝓝 x₀) (hτ : MapsTo τ s s) {Φ : E → E} (hΦ : IsCompactField Φ s)
    (he : ∀ x ∈ s, Φ (τ x) = ρ (Φ x)) : IsCompactOperator (fun x => τ x - ρ x) := by
  have h1 : IsCompactMapOn (fun x => τ x - ρ x) s := by
    refine ((IsCompactMapOn.comp hΦ τ.continuous.continuousOn hτ).sub
      (IsCompactMapOn.continuous_comp ρ.continuous hΦ)).congr fun x hx => ?_
    simp only [he x hx, map_sub]
    abel
  obtain ⟨K, hK, hm⟩ := h1.2
  refine ⟨(fun y => y - (τ x₀ - ρ x₀)) '' K, hK.image (by fun_prop), ?_⟩
  have h2 : (fun y => x₀ + y) ⁻¹' s ∈ 𝓝 (0 : E) :=
    (continuous_const.add continuous_id).continuousAt.preimage_mem_nhds (by simpa using hs)
  refine Filter.mem_of_superset h2 fun y hy => ⟨_, hm hy, ?_⟩
  simp only [map_add]
  abel

/-- The actions `τ` and `ρ` have finite-dimensional invariant approximations: every
finite-dimensional subspace lies in a finite-dimensional subspace `Q` that is invariant under `τ`
and carries an isometric action `ρ₀` as close to `ρ` as desired. -/
def HasInvariantApproximations [NormedSpace ℝ E] (τ ρ : Γ →* (E ≃ₗᵢ[ℝ] E)) : Prop :=
  ∀ Q₁ : Submodule ℝ E, FiniteDimensional ℝ Q₁ → ∀ ⦃κ : ℝ⦄, 0 < κ →
    ∃ Q : Submodule ℝ E, FiniteDimensional ℝ Q ∧ Q₁ ≤ Q ∧ (∀ g, ∀ x ∈ Q, τ g x ∈ Q) ∧
      ∃ ρ₀ : Γ →* (Q ≃ₗᵢ[ℝ] Q), ∀ g (q : Q), ‖ρ g q - ρ₀ g q‖ ≤ κ * ‖q‖

/-- Two isometric actions of a finite group whose differences `τ g - ρ g` have finite rank have
common finite-dimensional invariant subspaces. This includes the case `τ = ρ`. -/
theorem hasInvariantApproximations_of_finite_rank [NormedSpace ℝ E] [Finite Γ]
    (τ ρ : Γ →* (E ≃ₗᵢ[ℝ] E)) (h : ∀ g, ∃ T : Submodule ℝ E, FiniteDimensional ℝ T ∧
      ∀ x, τ g x - ρ g x ∈ T) : HasInvariantApproximations τ ρ := by
  intro Q₁ hQ₁ κ hκ
  choose T hT hTm using h
  have hc (g : Γ) : IsCompactOperator (fun x => τ g x - τ g x) := by
    simp only [sub_self]
    exact isCompactOperator_zero
  obtain ⟨Q, hQ, hle, hQτ, -⟩ := exists_invariant_finiteDimensional τ τ hc (Q₁ ⊔ ⨆ g, T g) one_pos
  have hτ (g : Γ) (x : E) (hx : x ∈ Q) : τ g x ∈ Q := by
    rw [← hQτ g]; exact ⟨x, hx, rfl⟩
  have hρ (g : Γ) (x : E) (hx : x ∈ Q) : ρ g x ∈ Q := by
    have h1 : τ g x - ρ g x ∈ Q :=
      hle ((le_sup_right : (⨆ g, T g) ≤ Q₁ ⊔ ⨆ g, T g) (Submodule.mem_iSup_of_mem g (hTm g x)))
    have h2 := Q.sub_mem (hτ g x hx) h1
    rwa [sub_sub_cancel] at h2
  refine ⟨Q, hQ, le_sup_left.trans hle, hτ,
    { toFun := fun g => LinearIsometry.toLinearIsometryEquiv
        { toLinearMap := ((ρ g).toLinearEquiv : E →ₗ[ℝ] E).restrict (hρ g)
          norm_map' := fun x => (ρ g).norm_map x } rfl
      map_one' := LinearIsometryEquiv.ext fun x => Subtype.ext (by
        change ρ 1 (x : E) = x
        rw [map_one]; rfl)
      map_mul' := fun g h => LinearIsometryEquiv.ext fun x => Subtype.ext (by
        change ρ (g * h) (x : E) = ρ g (ρ h x)
        rw [map_mul]; rfl) }, fun g q => ?_⟩
  change ‖ρ g q - ρ g q‖ ≤ _
  rw [sub_self, norm_zero]
  positivity

variable [InnerProductSpace ℝ E]

/-- Two isometric actions of a finite cyclic group whose differences `τ g - ρ g` are compact
operators have finite-dimensional invariant approximations. The second action on the subspace is
generated by an isometry of finite order close to the given one. -/
theorem hasInvariantApproximations_of_isCyclic [Finite Γ] [IsCyclic Γ] (τ ρ : Γ →* (E ≃ₗᵢ[ℝ] E))
    (hD : ∀ g, IsCompactOperator (fun x => τ g x - ρ g x)) : HasInvariantApproximations τ ρ := by
  classical
  intro Q₁ hQ₁ κ hκ
  set p := Nat.card Γ with hp
  have hp0 : p ≠ 0 := Nat.card_pos.ne'
  have hpR : (0 : ℝ) < p := Nat.cast_pos.2 Nat.card_pos
  let δ : ℝ := κ / (p * (2 * (2 * p + 1)))
  have hδ : 0 < δ := by positivity
  obtain ⟨Q, hQ, hle, hQτ, hQρ⟩ := exists_invariant_finiteDimensional τ ρ hD Q₁ hδ
  obtain ⟨g₀, hg₀⟩ := IsCyclic.exists_generator (α := Γ)
  have hord : orderOf g₀ = p := orderOf_eq_card_of_forall_mem_zpowers hg₀
  have hVp : ρ g₀ ^ p = 1 := by rw [← map_pow, ← hord, pow_orderOf_eq_one, map_one]
  obtain ⟨V₀, c, hV₀, hc, hVc⟩ := exists_isometry_finiteOrder_of_isCloseTo (ρ g₀) hp0 hVp Q hδ
    (hQρ g₀)
  let ρ₀ : Γ →* (Q ≃ₗᵢ[ℝ] Q) := monoidHomOfForallMemZpowers hg₀
    (by rw [hord]; exact orderOf_dvd_of_pow_eq_one hV₀)
  have hρ₀g : ρ₀ g₀ = V₀ := monoidHomOfForallMemZpowers_apply_gen hg₀ _
  have hρ₀ (g : Γ) (q : Q) : ‖ρ g q - ρ₀ g q‖ ≤ κ * ‖q‖ := by
    obtain ⟨k, hk, rfl⟩ : ∃ k < p, g₀ ^ k = g := by
      have h1 : g ∈ Submonoid.powers g₀ := mem_powers_iff_mem_zpowers.2 (hg₀ g)
      rw [(isOfFinOrder_of_finite g₀).mem_powers_iff_mem_range_orderOf, Finset.mem_image] at h1
      obtain ⟨k, hk, h⟩ := h1
      exact ⟨k, hord ▸ Finset.mem_range.1 hk, h⟩
    have h1 := norm_pow_sub_pow_le (ρ g₀) V₀ (c := max c 0) (fun x => by
      rw [norm_sub_rev]
      exact (hVc x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))) k q
    rw [map_pow, map_pow, hρ₀g, norm_sub_rev]
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    have h2 : max c 0 ≤ κ / p := by
      refine max_le (hc.le.trans_eq ?_) (by positivity)
      simp only [δ]
      field_simp
    calc (k : ℝ) * max c 0 ≤ p * (κ / p) := mul_le_mul (Nat.cast_le.2 hk.le) h2
          (le_max_right _ _) hpR.le
      _ = κ := by field_simp
  exact ⟨Q, hQ, hle, fun g x hx => hQτ g ▸ ⟨x, hx, rfl⟩, ρ₀, hρ₀⟩

section Average

variable [Fintype Γ] {Q : Submodule ℝ E} [FiniteDimensional ℝ Q]

/-- The average over the group of the projection of a field to the finite-dimensional subspace
`Q`. -/
private def average (τ₀ ρ₀ : Γ →* (Q ≃ₗᵢ[ℝ] Q)) (f : E → E) (q : Q) : Q :=
  (Fintype.card Γ : ℝ)⁻¹ • ∑ g : Γ, ρ₀ g⁻¹ (Q.orthogonalProjectionOnto (f (τ₀ g q)))

omit [InnerProductSpace ℝ E] in
private theorem isometry_mul_apply [NormedSpace ℝ E] (a b : E ≃ₗᵢ[ℝ] E) (x : E) :
    (a * b) x = a (b x) := rfl

private theorem average_equivariant (τ₀ ρ₀ : Γ →* (Q ≃ₗᵢ[ℝ] Q)) (f : E → E) (h : Γ) (q : Q) :
    average τ₀ ρ₀ f (τ₀ h q) = ρ₀ h (average τ₀ ρ₀ f q) := by
  simp only [average, map_smul, map_sum]
  congr 1
  rw [← Equiv.sum_comp (Equiv.mulRight h)
    fun g => ρ₀ h (ρ₀ g⁻¹ (Q.orthogonalProjectionOnto (f (τ₀ g q))))]
  refine Finset.sum_congr rfl fun g _ => ?_
  simp only [Equiv.coe_mulRight, mul_inv_rev, map_mul, isometry_mul_apply]
  rw [← isometry_mul_apply (ρ₀ h), ← map_mul, mul_inv_cancel, map_one]
  rfl

private theorem continuousOn_average (τ₀ ρ₀ : Γ →* (Q ≃ₗᵢ[ℝ] Q)) {X : Type*} [TopologicalSpace X]
    {s : Set X} {f : X → E → E} {u : X → Q}
    (hf : ∀ g, ContinuousOn (fun x => f x (τ₀ g (u x))) s) :
    ContinuousOn (fun x => average τ₀ ρ₀ (f x) (u x)) s := by
  have h (g : Γ) : ContinuousOn
      (fun x => ρ₀ g⁻¹ (Q.orthogonalProjectionOnto (f x (τ₀ g (u x))))) s :=
    (ρ₀ g⁻¹).continuous.comp_continuousOn
      (Q.orthogonalProjectionOnto.continuous.comp_continuousOn (hf g))
  exact (continuousOn_finsetSum Finset.univ fun g _ => h g).const_smul (Fintype.card Γ : ℝ)⁻¹

private theorem norm_average_sub_le (τ ρ : Γ →* (E ≃ₗᵢ[ℝ] E)) (τ₀ ρ₀ : Γ →* (Q ≃ₗᵢ[ℝ] Q))
    (hτ₀ : ∀ g (q : Q), (τ₀ g q : E) = τ g q) {κ : ℝ}
    (hρ₀ : ∀ g (q : Q), ‖ρ g q - ρ₀ g q‖ ≤ κ * ‖q‖) (hκ : 0 ≤ κ) {f : E → E} {q : Q} {M ε : ℝ}
    (hfe : ∀ g, f (τ g q) = ρ g (f q)) (hM : ‖f q‖ ≤ M)
    (hε : ∀ g, ‖(Q.orthogonalProjectionOnto (f (τ g q)) : E) - f (τ g q)‖ ≤ ε) :
    ‖(average τ₀ ρ₀ f q : E) - f q‖ ≤ κ * M + ε := by
  have hcard : (0 : ℝ) < Fintype.card Γ := Nat.cast_pos.2 Fintype.card_pos
  have h1 (g : Γ) : ‖(ρ₀ g⁻¹ (Q.orthogonalProjectionOnto (f (τ₀ g q))) : E) - f q‖ ≤
      κ * M + ε := by
    set y : Q := Q.orthogonalProjectionOnto (f (τ₀ g q)) with hy
    have h2 : f q = ρ g⁻¹ (f (τ g q)) := by
      rw [hfe, ← isometry_mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl
    have h3 : ‖(y : E) - f (τ g q)‖ ≤ ε := by rw [hy, hτ₀]; exact hε g
    have h4 : ‖y‖ ≤ M := by
      refine (Q.norm_orthogonalProjectionOnto_apply_le _).trans ?_
      rw [hτ₀, hfe, LinearIsometryEquiv.norm_map]
      exact hM
    have h5 : (ρ₀ g⁻¹ y : E) - f q =
        -(ρ g⁻¹ (y : E) - ρ₀ g⁻¹ y) + ρ g⁻¹ ((y : E) - f (τ g q)) := by
      rw [map_sub, ← h2]; abel
    rw [h5]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_neg]
      exact (hρ₀ g⁻¹ y).trans (mul_le_mul_of_nonneg_left h4 hκ)
    · rw [LinearIsometryEquiv.norm_map]; exact h3
  have h6 : (average τ₀ ρ₀ f q : E) - f q = (Fintype.card Γ : ℝ)⁻¹ •
      ∑ g : Γ, ((ρ₀ g⁻¹ (Q.orthogonalProjectionOnto (f (τ₀ g q))) : E) - f q) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, smul_sub,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hcard.ne', one_smul]
    simp only [average, Submodule.coe_smul, Submodule.coe_sum]
  rw [h6, norm_smul, norm_inv, Real.norm_of_nonneg hcard.le, inv_mul_le_iff₀ hcard]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun g _ => h1 g).trans_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end Average

/-- **Comparison of winding numbers under a finite group.** Let `Γ` be a finite group acting on the
inner product space `E` by linear isometries `τ` on the source and `ρ` on the target, with
finite-dimensional invariant approximations. Let `Ω` be a bounded open invariant set and `N` a
closed invariant set such that `Γ` acts freely on `frontier Ω \ N`. Let `Φ` and `Ψ` be equivariant
compact vector fields on the closure of `Ω` without zeros on the frontier, and let `K` be an
equivariant homotopy between them on `N ∩ frontier Ω`, compact and without zeros. The winding
numbers of `Φ` and `Ψ` agree modulo the order of `Γ`. -/
theorem card_dvd_windingNumber_sub_of_approx [Finite Γ] (τ ρ : Γ →* (E ≃ₗᵢ[ℝ] E))
    (happ : HasInvariantApproximations τ ρ)
    {Ω N : Set E} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hΩi : ∀ g, ∀ x ∈ Ω, τ g x ∈ Ω)
    (hN : IsClosed N) (hNi : ∀ g, ∀ x ∈ N, τ g x ∈ N)
    (hfree : ∀ x ∈ frontier Ω, x ∉ N → ∀ g, τ g x = x → g = 1) {Φ Ψ : E → E}
    (hΦ : IsCompactField Φ (closure Ω)) (hΨ : IsCompactField Ψ (closure Ω))
    (hΦe : ∀ g, ∀ x ∈ closure Ω, Φ (τ g x) = ρ g (Φ x))
    (hΨe : ∀ g, ∀ x ∈ closure Ω, Ψ (τ g x) = ρ g (Ψ x))
    (hΦ0 : ∀ x ∈ frontier Ω, Φ x ≠ 0) (hΨ0 : ∀ x ∈ frontier Ω, Ψ x ≠ 0) {K : ℝ × E → E}
    (hK : IsCompactMapOn (fun p => p.2 - K p) (Icc 0 1 ×ˢ (N ∩ frontier Ω)))
    (hKe : ∀ g, ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ N ∩ frontier Ω, K (t, τ g x) = ρ g (K (t, x)))
    (hK0 : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ N ∩ frontier Ω, K (t, x) ≠ 0)
    (hKΦ : ∀ x ∈ N ∩ frontier Ω, K (0, x) = Φ x) (hKΨ : ∀ x ∈ N ∩ frontier Ω, K (1, x) = Ψ x) :
    (Nat.card Γ : ℤ) ∣ windingNumber Φ Ω - windingNumber Ψ Ω := by
  classical
  have := Fintype.ofFinite Γ
  rcases Ω.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · rw [windingNumber_eq_zero_of_forall_ne hΩ hb hΦ (by simp),
      windingNumber_eq_zero_of_forall_ne hΩ hb hΨ (by simp), sub_self]
    exact dvd_zero _
  -- Invariance of the closure and the frontier.
  have hpre (g : Γ) : (τ g).toHomeomorph ⁻¹' Ω = Ω := by
    ext x
    refine ⟨fun h => ?_, hΩi g x⟩
    have h1 := hΩi g⁻¹ _ h
    change τ g⁻¹ (τ g x) ∈ Ω at h1
    rw [← isometry_mul_apply, ← map_mul, inv_mul_cancel, map_one] at h1
    exact h1
  have hci (g : Γ) (x : E) (hx : x ∈ closure Ω) : τ g x ∈ closure Ω := by
    rw [← hpre g, ← (τ g).toHomeomorph.preimage_closure] at hx
    exact hx
  have hfi (g : Γ) (x : E) (hx : x ∈ frontier Ω) : τ g x ∈ frontier Ω := by
    rw [← hpre g, ← (τ g).toHomeomorph.preimage_frontier] at hx
    exact hx
  -- A common lower bound `m` on the frontier and a common upper bound `M`.
  obtain ⟨m, hm, hmΦ, hmΨ, hmK⟩ : ∃ m > 0, (∀ x ∈ frontier Ω, m ≤ ‖Φ x‖) ∧
      (∀ x ∈ frontier Ω, m ≤ ‖Ψ x‖) ∧
        ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ N ∩ frontier Ω, m ≤ ‖K (t, x)‖ := by
    obtain ⟨a, ha, ha'⟩ := (hΦ.mono frontier_subset_closure).exists_pos_forall_le_norm
      isClosed_frontier hΦ0
    obtain ⟨b, hb, hb'⟩ := (hΨ.mono frontier_subset_closure).exists_pos_forall_le_norm
      isClosed_frontier hΨ0
    obtain ⟨c, hc, hc'⟩ := exists_pos_forall_le_norm_sub (A := fun p : ℝ × E => p.2 - K p)
      isCompact_Icc (hN.inter isClosed_frontier) hK fun t ht x hx h =>
        hK0 t ht x hx (by simpa using sub_eq_zero.2 h)
    simp only [sub_sub_cancel] at hc'
    exact ⟨min a (min b c), lt_min ha (lt_min hb hc),
      fun x hx => (min_le_left _ _).trans (ha' x hx),
      fun x hx => ((min_le_right _ _).trans (min_le_left _ _)).trans (hb' x hx),
      fun t ht x hx => ((min_le_right _ _).trans (min_le_right _ _)).trans (hc' t ht x hx)⟩
  -- One compact set containing the values of the three compact maps.
  obtain ⟨C, hC, hCΦ, hCΨ, hCK⟩ : ∃ C : Set E, IsCompact C ∧ (∀ x ∈ closure Ω, x - Φ x ∈ C) ∧
      (∀ x ∈ closure Ω, x - Ψ x ∈ C) ∧
        ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ N ∩ frontier Ω, x - K (t, x) ∈ C := by
    obtain ⟨C₁, h₁, h₁'⟩ := hΦ.2
    obtain ⟨C₂, h₂, h₂'⟩ := hΨ.2
    obtain ⟨C₃, h₃, h₃'⟩ := hK.2
    exact ⟨C₁ ∪ (C₂ ∪ C₃), h₁.union (h₂.union h₃), fun x hx => Or.inl (h₁' hx),
      fun x hx => Or.inr (Or.inl (h₂' hx)),
      fun t ht x hx => Or.inr (Or.inr (h₃' (x := (t, x)) ⟨ht, hx⟩))⟩
  obtain ⟨M, hM0, hMf⟩ : ∃ M > 0, ∀ x ∈ closure Ω, ∀ y, x - y ∈ C → ‖y‖ ≤ M := by
    obtain ⟨a, ha⟩ := hb.closure.exists_norm_le
    obtain ⟨b, hb⟩ := hC.isBounded.exists_norm_le
    refine ⟨max 1 (a + b), lt_max_of_lt_left one_pos, fun x hx y hy => ?_⟩
    calc ‖y‖ = ‖x - (x - y)‖ := by rw [sub_sub_cancel]
      _ ≤ a + b := (norm_sub_le _ _).trans (add_le_add (ha x hx) (hb _ hy))
      _ ≤ _ := le_max_right _ _
  -- The finite-dimensional subspace.
  let ε : ℝ := m / 8
  have hε : 0 < ε := by positivity
  let κ : ℝ := ε / M
  have hκ : 0 < κ := div_pos hε hM0
  have hκM : κ * M = ε := div_mul_cancel₀ ε hM0.ne'
  obtain ⟨Q₁, hQ₁, P, -, hP⟩ := exists_schauderProjection hC hε
  obtain ⟨Q, hQ, hle, hQi, ρ₀, hρ₀⟩ := happ Q₁ hQ₁ hκ
  have hproj (y : E) (hy : y ∈ C) : ‖(Q.orthogonalProjectionOnto y : E) - y‖ ≤ ε := by
    rw [norm_sub_rev]
    have h1 := Q.dist_starProjection_eq_infDist y
    rw [dist_eq_norm] at h1
    refine h1.trans_le ((infDist_le_dist_of_mem (hle (P y).2)).trans ?_)
    rw [dist_comm, dist_eq_norm]
    exact hP y hy
  have hprojf (y : Q) (z : E) (hz : (y : E) - z ∈ C) :
      ‖(Q.orthogonalProjectionOnto z : E) - z‖ ≤ ε := by
    have h1 : (Q.orthogonalProjectionOnto z : E) - z =
        -((Q.orthogonalProjectionOnto ((y : E) - z) : E) - ((y : E) - z)) := by
      rw [map_sub, Q.orthogonalProjectionOnto_mem_subspace_eq_self, Submodule.coe_sub]
      abel
    rw [h1, norm_neg]
    exact hproj _ hz
  -- The two actions on `Q`.
  let τ₀ : Γ →* (Q ≃ₗᵢ[ℝ] Q) :=
    { toFun := fun g => LinearIsometry.toLinearIsometryEquiv
        { toLinearMap := ((τ g).toLinearEquiv : E →ₗ[ℝ] E).restrict (hQi g)
          norm_map' := fun x => (τ g).norm_map x } rfl
      map_one' := LinearIsometryEquiv.ext fun x => Subtype.ext (by
        change τ 1 (x : E) = x
        rw [map_one]; rfl)
      map_mul' := fun g h => LinearIsometryEquiv.ext fun x => Subtype.ext (by
        change τ (g * h) (x : E) = τ g (τ h x)
        rw [map_mul]; rfl) }
  have hτ₀ (g : Γ) (q : Q) : (τ₀ g q : E) = τ g q := rfl
  -- Averages of the fields and their distance from the fields.
  have hest (f : E → E) (q : Q) (hq : (q : E) ∈ closure Ω) (hfe : ∀ g, f (τ g q) = ρ g (f q))
      (hfC : ∀ g, τ g q - f (τ g q) ∈ C) : ‖(average τ₀ ρ₀ f q : E) - f q‖ ≤ 2 * ε := by
    have h0 : (q : E) - f q ∈ C := by simpa using hfC 1
    refine (norm_average_sub_le τ ρ τ₀ ρ₀ hτ₀ hρ₀ hκ.le hfe (hMf q hq _ h0)
      fun g => hprojf (τ₀ g q) _ (hfC g)).trans_eq ?_
    rw [hκM]; ring
  let W : Set Q := (↑) ⁻¹' Ω
  have hWc (q : Q) (hq : q ∈ closure W) : (q : E) ∈ closure Ω :=
    continuous_subtype_val.closure_preimage_subset Ω hq
  have hWf (q : Q) (hq : q ∈ frontier W) : (q : E) ∈ frontier Ω :=
    continuous_subtype_val.frontier_preimage_subset Ω hq
  have hWo : IsOpen W := hΩ.preimage continuous_subtype_val
  have hWb : Bornology.IsBounded W := isBounded_preimage_linearIsometry Q.subtypeₗᵢ hb
  have havc (Ξ : E → E) (hΞ : IsCompactField Ξ (closure Ω)) :
      ContinuousOn (average τ₀ ρ₀ Ξ) (closure W) :=
    continuousOn_average τ₀ ρ₀ (f := fun _ => Ξ) (u := fun q => q) fun g =>
      hΞ.continuousOn.comp (continuous_subtype_val.comp (τ₀ g).continuous).continuousOn
        fun q hq => hci g q (hWc q hq)
  -- The winding number is the degree of the averaged field.
  have hdeg (Ξ : E → E) (hΞ : IsCompactField Ξ (closure Ω))
      (hΞe : ∀ g, ∀ x ∈ closure Ω, Ξ (τ g x) = ρ g (Ξ x)) (hΞm : ∀ x ∈ frontier Ω, m ≤ ‖Ξ x‖)
      (hΞC : ∀ x ∈ closure Ω, x - Ξ x ∈ C) :
      windingNumber Ξ Ω = brouwerDegree (average τ₀ ρ₀ Ξ) W 0 := by
    have hG : ContinuousOn (fun x => Q.orthogonalProjectionOnto (x - Ξ x)) (closure Ω) :=
      Q.orthogonalProjectionOnto.continuous.comp_continuousOn (IsCompactMapOn.continuousOn hΞ)
    rw [windingNumber_eq_traceDegree hΩ hb Q.subtypeₗᵢ hG fun x hx =>
      (hproj _ (hΞC x (frontier_subset_closure hx))).trans_lt (by
        have := hΞm x hx
        simp only [ε]; linarith)]
    have hG' : ContinuousOn (fun q : Q => q - Q.orthogonalProjectionOnto ((q : E) - Ξ q))
        (closure W) := continuousOn_id.sub (hG.comp continuous_subtype_val.continuousOn hWc)
    refine brouwerDegree_eq_of_norm_sub_lt hWo hWb hG' (havc Ξ hΞ) fun q hq => ?_
    have hqf := hWf q hq
    have hqc := frontier_subset_closure hqf
    have h1 := hest Ξ q hqc (fun g => hΞe g q hqc) fun g => hΞC _ (hci g _ hqc)
    have h2 := hproj _ (hΞC q hqc)
    have h3 := hΞm q hqf
    set y : Q := q - Q.orthogonalProjectionOnto ((q : E) - Ξ q) with hy
    have h4 : ‖(y : E) - Ξ q‖ ≤ ε := by
      have : (y : E) - Ξ q =
          -((Q.orthogonalProjectionOnto ((q : E) - Ξ q) : E) - ((q : E) - Ξ q)) := by
        rw [hy, Submodule.coe_sub]; abel
      rw [this, norm_neg]; exact h2
    have h5 : ‖Ξ q‖ ≤ ‖y‖ + ε := by
      calc ‖Ξ q‖ = ‖(y : E) - ((y : E) - Ξ q)‖ := by rw [sub_sub_cancel]
        _ ≤ ‖(y : E)‖ + ‖(y : E) - Ξ q‖ := norm_sub_le _ _
        _ ≤ ‖y‖ + ε := add_le_add le_rfl h4
    have h6 : ‖average τ₀ ρ₀ Ξ q - y‖ ≤ 3 * ε := by
      calc ‖average τ₀ ρ₀ Ξ q - y‖ = ‖((average τ₀ ρ₀ Ξ q : E) - Ξ q) - ((y : E) - Ξ q)‖ := by
            rw [sub_sub_sub_cancel_right]; rfl
        _ ≤ _ := (norm_sub_le _ _).trans (add_le_add h1 h4)
        _ = 3 * ε := by ring
    rw [sub_zero]
    refine h6.trans_lt ?_
    change 3 * ε < ‖y‖
    have h7 : 8 * ε = m := by simp only [ε]; ring
    linarith
  have hne (f : E → E) (q : Q) (hq : (q : E) ∈ closure Ω) (hfe : ∀ g, f (τ g q) = ρ g (f q))
      (hfC : ∀ g, τ g q - f (τ g q) ∈ C) (hfm : m ≤ ‖f q‖) : average τ₀ ρ₀ f q ≠ 0 := fun h => by
    have h1 := hest f q hq hfe hfC
    rw [h, Submodule.coe_zero, zero_sub, norm_neg] at h1
    simp only [ε] at h1
    linarith
  rw [hdeg Φ hΦ hΦe hmΦ hCΦ, hdeg Ψ hΨ hΨe hmΨ hCΨ]
  refine card_dvd_brouwerDegree_sub τ₀ ρ₀ hWo hWb (fun g q hq => hΩi g q hq)
    (hN.preimage continuous_subtype_val) (fun g q hq => hNi g q hq)
    (fun q hq h g hg => hfree q (hWf q hq) h g (congrArg Subtype.val hg)) (havc Φ hΦ) (havc Ψ hΨ)
    (fun g q _ => average_equivariant τ₀ ρ₀ Φ g q) (fun g q _ => average_equivariant τ₀ ρ₀ Ψ g q)
    (fun q hq => ?_) (fun q hq => ?_) (K := fun r => average τ₀ ρ₀ (fun x => K (r.1, x)) r.2)
    ?_ (fun g t _ q _ => average_equivariant τ₀ ρ₀ (fun x => K (t, x)) g q)
    (fun t ht q hq => ?_) (fun q hq => ?_) fun q hq => ?_
  · have hqc := frontier_subset_closure (hWf q hq)
    exact hne Φ q hqc (fun g => hΦe g q hqc) (fun g => hCΦ _ (hci g _ hqc)) (hmΦ q (hWf q hq))
  · have hqc := frontier_subset_closure (hWf q hq)
    exact hne Ψ q hqc (fun g => hΨe g q hqc) (fun g => hCΨ _ (hci g _ hqc)) (hmΨ q (hWf q hq))
  · have hKc : ContinuousOn K (Icc 0 1 ×ˢ (N ∩ frontier Ω)) :=
      (continuousOn_snd.sub hK.continuousOn).congr fun p _ => by simp
    refine continuousOn_average τ₀ ρ₀ (f := fun (r : ℝ × Q) x => K (r.1, x)) (u := Prod.snd)
      fun g => hKc.comp (by fun_prop) fun r hr => ?_
    exact ⟨hr.1, hNi g _ hr.2.1, hfi g _ (hWf _ hr.2.2)⟩
  · have hq' : (q : E) ∈ N ∩ frontier Ω := ⟨hq.1, hWf q hq.2⟩
    exact hne (fun x => K (t, x)) q (frontier_subset_closure hq'.2) (fun g => hKe g t ht q hq')
      (fun g => hCK t ht _ ⟨hNi g _ hq'.1, hfi g _ hq'.2⟩) (hmK t ht q hq')
  · have hq' (g : Γ) : τ g (q : E) ∈ N ∩ frontier Ω := ⟨hNi g _ hq.1, hfi g _ (hWf q hq.2)⟩
    simp only [average, hτ₀, hKΦ _ (hq' _)]
  · have hq' (g : Γ) : τ g (q : E) ∈ N ∩ frontier Ω := ⟨hNi g _ hq.1, hfi g _ (hWf q hq.2)⟩
    simp only [average, hτ₀, hKΨ _ (hq' _)]

/-- **Comparison of winding numbers under a finite cyclic group.** Let `Γ` be a finite cyclic group
acting on the inner product space `E` by linear isometries `τ` on the source and `ρ` on the target.
Let `Ω` be a bounded open invariant set and `N` a closed invariant set such that `Γ` acts freely on
`frontier Ω \ N`. Let `Φ` and `Ψ` be equivariant compact vector fields on the closure of `Ω`
without zeros on the frontier, and let `K` be an equivariant homotopy between them on
`N ∩ frontier Ω`, compact and without zeros. The winding numbers of `Φ` and `Ψ` agree modulo the
order of `Γ`. -/
theorem card_dvd_windingNumber_sub [Finite Γ] [IsCyclic Γ] (τ ρ : Γ →* (E ≃ₗᵢ[ℝ] E))
    {Ω N : Set E} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hΩi : ∀ g, ∀ x ∈ Ω, τ g x ∈ Ω)
    (hN : IsClosed N) (hNi : ∀ g, ∀ x ∈ N, τ g x ∈ N)
    (hfree : ∀ x ∈ frontier Ω, x ∉ N → ∀ g, τ g x = x → g = 1) {Φ Ψ : E → E}
    (hΦ : IsCompactField Φ (closure Ω)) (hΨ : IsCompactField Ψ (closure Ω))
    (hΦe : ∀ g, ∀ x ∈ closure Ω, Φ (τ g x) = ρ g (Φ x))
    (hΨe : ∀ g, ∀ x ∈ closure Ω, Ψ (τ g x) = ρ g (Ψ x))
    (hΦ0 : ∀ x ∈ frontier Ω, Φ x ≠ 0) (hΨ0 : ∀ x ∈ frontier Ω, Ψ x ≠ 0) {K : ℝ × E → E}
    (hK : IsCompactMapOn (fun p => p.2 - K p) (Icc 0 1 ×ˢ (N ∩ frontier Ω)))
    (hKe : ∀ g, ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ N ∩ frontier Ω, K (t, τ g x) = ρ g (K (t, x)))
    (hK0 : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ N ∩ frontier Ω, K (t, x) ≠ 0)
    (hKΦ : ∀ x ∈ N ∩ frontier Ω, K (0, x) = Φ x) (hKΨ : ∀ x ∈ N ∩ frontier Ω, K (1, x) = Ψ x) :
    (Nat.card Γ : ℤ) ∣ windingNumber Φ Ω - windingNumber Ψ Ω := by
  rcases Ω.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · rw [windingNumber_eq_zero_of_forall_ne hΩ hb hΦ (by simp),
      windingNumber_eq_zero_of_forall_ne hΩ hb hΨ (by simp), sub_self]
    exact dvd_zero _
  refine card_dvd_windingNumber_sub_of_approx τ ρ (hasInvariantApproximations_of_isCyclic τ ρ
    fun g => ?_) hΩ hb hΩi hN hNi hfree hΦ hΨ hΦe hΨe hΦ0 hΨ0 hK
    hKe hK0 hKΦ hKΨ
  have hcl : MapsTo (τ g) (closure Ω) (closure Ω) :=
    MapsTo.closure (fun x hx => hΩi g x hx) (τ g).continuous
  exact isCompactOperator_sub_of_equivariant (τ g) (ρ g)
    (Filter.mem_of_superset (hΩ.mem_nhds hx₀) subset_closure) hcl hΦ (hΦe g)

/-- **Free actions of finite groups.** Let a finite group act on the inner product space `E` by
linear isometries. Let `Ω` be a bounded open invariant set that contains zero and let the action be
free on the frontier of `Ω`. The winding number of an equivariant compact vector field on the
closure of `Ω`, without zeros on the frontier, is congruent to one modulo the order of the
group. -/
theorem card_dvd_windingNumber_sub_one [Finite Γ] (τ : Γ →* (E ≃ₗᵢ[ℝ] E)) {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hΩi : ∀ g, ∀ x ∈ Ω, τ g x ∈ Ω) (h0 : 0 ∈ Ω)
    (hfree : ∀ x ∈ frontier Ω, ∀ g, τ g x = x → g = 1) {Φ : E → E}
    (hΦ : IsCompactField Φ (closure Ω)) (hΦe : ∀ g, ∀ x ∈ closure Ω, Φ (τ g x) = τ g (Φ x))
    (hΦ0 : ∀ x ∈ frontier Ω, Φ x ≠ 0) : (Nat.card Γ : ℤ) ∣ windingNumber Φ Ω - 1 := by
  have h1 : windingNumber (fun x : E => x) Ω = 1 := by
    rw [← degree_zero, degree_id_of_mem hΩ hb h0]
  have h2 : HasInvariantApproximations τ τ := hasInvariantApproximations_of_finite_rank τ τ
    fun g => ⟨⊥, inferInstance, fun x => by rw [sub_self]; exact zero_mem _⟩
  have h := card_dvd_windingNumber_sub_of_approx τ τ h2 hΩ hb hΩi (N := ∅) isClosed_empty
    (fun _ _ hx => hx.elim) (fun x hx _ => hfree x hx) hΦ IsCompactField.id hΦe (fun _ _ _ => rfl)
    hΦ0 (fun x hx h3 => ?_) (K := fun p => p.2) ?_ (fun _ _ _ _ hx => hx.1.elim)
    (fun _ _ _ hx => hx.1.elim) (fun _ hx => hx.1.elim) (fun _ hx => hx.1.elim)
  · rwa [h1] at h
  · rw [hΩ.frontier_eq, h3] at hx
    exact hx.2 h0
  · simp only [sub_self]
    exact .const 0

end TopComb.LeraySchauder

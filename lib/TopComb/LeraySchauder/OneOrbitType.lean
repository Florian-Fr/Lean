module

public import TopComb.LeraySchauder.WindingNumber
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
import TopComb.LeraySchauder.CyclicComparison
import TopComb.LeraySchauder.Degree

/-!
# Comparison of winding numbers for actions with one orbit type

Let a finite cyclic group `Γ` act on an inner product space `E` in two ways by linear isometries,
`τ` on the source and `ρ` on the target. Suppose that the subgroup `H` acts trivially under `τ` and
that all points of `frontier Ω \ N` have the stabilizer `H`. Equivariant compact vector fields that
are equivariantly homotopic on `N ∩ frontier Ω` have winding numbers that agree modulo the index of
`H` (`TopComb.LeraySchauder.index_dvd_windingNumber_sub`).

If `H` acts trivially under `ρ` too, the quotient `Γ ⧸ H` acts, freely outside `N`. Otherwise both
fields take their values in the proper subspace of fixed points of `H` and their winding numbers are
zero (`TopComb.LeraySchauder.windingNumber_eq_zero_of_forall_mem`).

See Theorem 4.1 of A. Kushkuley and Z. Balanov, *Geometric Methods in Degree Theory for Equivariant
Maps* (1996).
-/

@[expose] public section

open Set Module

namespace TopComb.LeraySchauder

/-- A compact vector field with values in a proper subspace has winding number zero. -/
theorem windingNumber_eq_zero_of_forall_mem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set E} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) {Φ : E → E}
    (hΦ : IsCompactField Φ (closure Ω)) (h0 : ∀ x ∈ frontier Ω, Φ x ≠ 0) {F : Submodule ℝ E}
    (hF : F ≠ ⊤) (hv : ∀ x ∈ closure Ω, Φ x ∈ F) : windingNumber Φ Ω = 0 := by
  obtain ⟨p, hp⟩ : ∃ p, p ∉ F := by
    by_contra! h
    exact hF (Submodule.eq_top_iff'.2 h)
  have h1 := degree_eq_of_path hΩ hb (hΦ.mono frontier_subset_closure) (γ := fun t => t • p)
    (by fun_prop) fun t _ => by
      rintro ⟨x, hx, hxt⟩
      have h2 : t • p ∈ F := hxt ▸ hv x (frontier_subset_closure hx)
      rcases eq_or_ne t 0 with rfl | ht
      · exact h0 x hx (hxt.trans (zero_smul ℝ p))
      · exact hp ((F.smul_mem_iff ht).1 h2)
  simp only [zero_smul, one_smul, degree_zero] at h1
  rw [h1]
  refine windingNumber_eq_zero_of_forall_ne hΩ hb (hΦ.sub_const p) fun x hx h => ?_
  exact hp (sub_eq_zero.1 h ▸ hv x hx)

/-- **Comparison of winding numbers for one orbit type.** Let `Γ` be a finite cyclic group acting on
the inner product space `E` by linear isometries `τ` on the source and `ρ` on the target. Let `Ω` be
a bounded open invariant set, `N` a closed invariant set and `H` a subgroup that acts trivially
under `τ` and that is the stabilizer of every point of `frontier Ω \ N`. If `Φ` and `Ψ` are
equivariant compact vector fields on the closure of `Ω` without zeros on the frontier, and if they
are equivariantly homotopic on `N ∩ frontier Ω` through compact fields without zeros, their winding
numbers agree modulo the index of `H`. -/
theorem index_dvd_windingNumber_sub {Γ E : Type*} [Group Γ] [Finite Γ] [IsCyclic Γ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (τ ρ : Γ →* (E ≃ₗᵢ[ℝ] E)) (H : Subgroup Γ)
    (hH : ∀ g ∈ H, τ g = 1) {Ω N : Set E} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hΩi : ∀ g, ∀ x ∈ Ω, τ g x ∈ Ω) (hN : IsClosed N) (hNi : ∀ g, ∀ x ∈ N, τ g x ∈ N)
    (hstab : ∀ x ∈ frontier Ω, x ∉ N → ∀ g, τ g x = x → g ∈ H) {Φ Ψ : E → E}
    (hΦ : IsCompactField Φ (closure Ω)) (hΨ : IsCompactField Ψ (closure Ω))
    (hΦe : ∀ g, ∀ x ∈ closure Ω, Φ (τ g x) = ρ g (Φ x))
    (hΨe : ∀ g, ∀ x ∈ closure Ω, Ψ (τ g x) = ρ g (Ψ x))
    (hΦ0 : ∀ x ∈ frontier Ω, Φ x ≠ 0) (hΨ0 : ∀ x ∈ frontier Ω, Ψ x ≠ 0) {K : ℝ × E → E}
    (hK : IsCompactMapOn (fun p => p.2 - K p) (Icc 0 1 ×ˢ (N ∩ frontier Ω)))
    (hKe : ∀ g, ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ N ∩ frontier Ω, K (t, τ g x) = ρ g (K (t, x)))
    (hK0 : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ N ∩ frontier Ω, K (t, x) ≠ 0)
    (hKΦ : ∀ x ∈ N ∩ frontier Ω, K (0, x) = Φ x) (hKΨ : ∀ x ∈ N ∩ frontier Ω, K (1, x) = Ψ x) :
    (H.index : ℤ) ∣ windingNumber Φ Ω - windingNumber Ψ Ω := by
  have hnorm : H.Normal := ⟨fun n hn g => by
    rwa [IsCyclic.commGroup.mul_comm g n, mul_inv_cancel_right]⟩
  by_cases hρ : ∀ g ∈ H, ρ g = 1
  · let τ' : Γ ⧸ H →* (E ≃ₗᵢ[ℝ] E) := QuotientGroup.lift H τ hH
    let ρ' : Γ ⧸ H →* (E ≃ₗᵢ[ℝ] E) := QuotientGroup.lift H ρ hρ
    have : IsCyclic (Γ ⧸ H) := isCyclic_of_surjective _ (QuotientGroup.mk'_surjective H)
    rw [Subgroup.index]
    refine card_dvd_windingNumber_sub τ' ρ' hΩ hb ?_ hN ?_ ?_ hΦ hΨ ?_ ?_ hΦ0 hΨ0 hK ?_ hK0 hKΦ hKΨ
    · exact fun q => QuotientGroup.induction_on q hΩi
    · exact fun q => QuotientGroup.induction_on q hNi
    · exact fun x hx hxN q => QuotientGroup.induction_on q fun g hg =>
        (QuotientGroup.eq_one_iff g).2 (hstab x hx hxN g hg)
    · exact fun q => QuotientGroup.induction_on q hΦe
    · exact fun q => QuotientGroup.induction_on q hΨe
    · exact fun q => QuotientGroup.induction_on q hKe
  · push Not at hρ
    obtain ⟨g, hg, hne⟩ := hρ
    let F : Submodule ℝ E :=
      LinearMap.eqLocus ((ρ g).toLinearEquiv : E →ₗ[ℝ] E) (LinearMap.id : E →ₗ[ℝ] E)
    have hF : F ≠ ⊤ := fun h => hne (LinearIsometryEquiv.ext fun x =>
      (h ▸ Submodule.mem_top : x ∈ F))
    have hv {Ξ : E → E} (hΞ : ∀ g, ∀ x ∈ closure Ω, Ξ (τ g x) = ρ g (Ξ x)) :
        ∀ x ∈ closure Ω, Ξ x ∈ F := fun x hx => by
      have h1 := hΞ g x hx
      rw [hH g hg] at h1
      exact h1.symm
    rw [windingNumber_eq_zero_of_forall_mem hΩ hb hΦ hΦ0 hF (hv hΦe),
      windingNumber_eq_zero_of_forall_mem hΩ hb hΨ hΨ0 hF (hv hΨe), sub_self]
    exact dvd_zero _

end TopComb.LeraySchauder

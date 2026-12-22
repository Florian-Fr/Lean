module

public import TopComb.Cech.TorusCharacters

/-!
# Kernels determine real circle characters

The kernel argument of tom Dieck II(5.16), p. 137, applies to compact connected groups.
A nontrivial circle character is surjective, so a second character with larger kernel
factors through the circle by an integral power. Equal kernels give exponents ±1.
-/

@[expose] public section

namespace TopComb.TorusWeights

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [PreconnectedSpace G]
  {χ ψ : G →ₜ* Circle}

/-- A nontrivial continuous circle character on a compact connected group is onto. -/
theorem surjective_of_ne_one (h : χ ≠ 1) : Function.Surjective χ := by
  by_contra hs
  have hn : χ.toMonoidHom.range ≠ ⊤ := fun he => hs (MonoidHom.range_eq_top.mp he)
  have hc : IsClosed (χ.toMonoidHom.range : Set Circle) := (isCompact_range χ.continuous).isClosed
  obtain ⟨m, hm, hpow⟩ := Cech.exists_pow_eq_one_of_isClosed_circle hc hn
  have hf : (Set.range χ).Finite :=
    (Set.finite_coe_iff.mp (Cech.finite_circleRoots hm)).subset
      (fun z hz => Cech.mem_circleRoots.mpr (hpow z hz))
  have hsub := (isPreconnected_range χ.continuous).isDiscrete_iff_subsingleton.mp hf.isDiscrete
  apply h
  ext g : 1
  exact hsub (Set.mem_range_self g) ⟨1, map_one χ⟩

/-- Inclusion of kernels gives an integral power of a nontrivial character. -/
theorem power_of_ker_le (h : χ ≠ 1) (hle : χ.toMonoidHom.ker ≤ ψ.toMonoidHom.ker) :
    ∃ m : ℤ, ∀ g, ψ g = χ g ^ m := by
  have hs := surjective_of_ne_one h
  let f := χ.toMonoidHom.liftOfSurjective hs ⟨ψ.toMonoidHom, hle⟩
  have hf (g : G) : f (χ g) = ψ g :=
    χ.toMonoidHom.liftOfRightInverse_comp_apply _ _ ⟨ψ.toMonoidHom, hle⟩ g
  have hq := Topology.IsQuotientMap.of_surjective_continuous hs χ.continuous
  have hc : Continuous f := hq.continuous_iff.mpr (by
    rw [show f ∘ χ = ψ from funext hf]
    exact ψ.continuous)
  obtain ⟨m, hm, -⟩ := (⟨f, hc⟩ : Circle →ₜ* Circle).existsUnique_circle_eq_zpow
  exact ⟨m, fun g => (hf g).symm.trans (hm (χ g))⟩

/-- Two circle characters with the same kernel coincide up to inversion. -/
theorem eq_or_inv_of_ker_eq (h : χ.toMonoidHom.ker = ψ.toMonoidHom.ker) :
    ψ = χ ∨ ψ = χ⁻¹ := by
  by_cases hχ : χ = 1
  · left
    ext g : 1
    have he : g ∈ χ.toMonoidHom.ker := by rw [hχ]; exact rfl
    exact (show ψ g = 1 from h.le he).trans (show χ g = 1 from he).symm
  have hψ : ψ ≠ 1 := by
    intro he
    exact hχ (by ext g : 1; exact h.ge (show g ∈ ψ.toMonoidHom.ker by rw [he]; exact rfl))
  obtain ⟨m, hm⟩ := power_of_ker_le hχ h.le
  obtain ⟨n, hn⟩ := power_of_ker_le hψ h.ge
  have hmn : m * n = 1 := by
    apply Cech.eq_of_forall_zpow_eq_circle
    intro z
    obtain ⟨g, rfl⟩ := surjective_of_ne_one hχ z
    rw [zpow_mul, ← hm, ← hn, zpow_one]
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hmn with h1 | h1
  · left
    ext g : 1
    simpa only [h1, zpow_one] using hm g
  · right
    ext g : 1
    change ψ g = (χ g)⁻¹
    simpa only [h1, zpow_neg_one] using hm g

/-- Equal kernels give the same contribution to a real character. -/
theorem re_eq_of_ker_eq (h : χ.toMonoidHom.ker = ψ.toMonoidHom.ker) (g : G) :
    (χ g : ℂ).re = (ψ g : ℂ).re := by
  rcases eq_or_inv_of_ker_eq h with rfl | rfl
  · rfl
  · change _ = ((χ g)⁻¹ : Circle).val.re
    rw [Circle.coe_inv_eq_conj, Complex.conj_re]

end TopComb.TorusWeights

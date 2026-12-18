module

public import TransversalEquipartitions.TransverseHomotopy
public import TransversalEquipartitions.TransverseJoinCutoff

@[expose] public section

/-! # An everywhere-smooth version of the transverse homotopy -/

noncomputable section

open Filter Function Set TopComb.Dihedral
open scoped ContDiff

namespace TransversalEquipartitions

variable {n m e : ℕ}

/-- **Proposition 6.7 with a smooth initial join representative.** Cutting off the radial factor
near the axes leaves the joined map unchanged near all its zeros. There is a globally smooth
transverse homotopy from this representative, in the dimension range for the non-free-locus
homotopy or when both product maps satisfy the shielding sign condition. -/
theorem proposition_6_7_smooth (hm : 0 < m)
    {f₁ f₂ : Pt n → Fin m → (Fin 2 → ZMod 2) → ℝ}
    {g₁ g₂ : Pt n → Fin 2 → Fin e → ℝ}
    (h₁ : IsD4Map f₁ g₁) (h₂ : IsD4Map f₂ g₂)
    (hcase : n + 1 < 2 * m + e ∨ (IsShielded f₁ ∧ IsShielded f₂))
    (h₁nz : ∀ x : Pt n, x 1 = x 0 → x ∉ zeroSet f₁ g₁) (h₂nz : ∀ x, x ∉ zeroSet f₂ g₂)
    (hsm : ∀ z ∈ joinFactorDomain n, ContDiffAt ℝ ∞ (joinMap f₁ g₁) z)
    (hreg : ∀ z, jn z = 1 → joinMap f₁ g₁ z = 0 →
      Surjective (fderiv ℝ (fun x => (jn x - 1, joinMap f₁ g₁ x)) z)) :
    ∃ H : ℝ × Amb n → Tgt m e,
      IsTransverseJoinHomotopy (cutoffJoinMap (joinMap f₁ g₁)) H ∧ ContDiff ℝ ∞ H := by
  obtain ⟨G, hG, hfst⟩ : ∃ G : ℝ × Amb n → Tgt m e, IsJoinHomotopy f₁ f₂ g₁ g₂ G ∧
      ∀ t z, (G (t, z)).1 = ‖z 0‖ ^ 2 - ‖z 1‖ ^ 2 := by
    rcases hcase with hdim | ⟨h₁s, h₂s⟩
    · exact exists_joinHomotopy_unshielded_fst h₁ h₂ hdim h₁nz (fun x _ => h₂nz x)
    · exact ⟨homotopy f₁ f₂ g₁ g₂,
        isJoinHomotopy_shielded hm h₁ h₂ h₁s h₂s h₁nz (fun x _ => h₂nz x), fun _ _ => rfl⟩
  let K : ℝ × Amb n → Tgt m e := fun p => cutoffJoinMap (fun z => G (p.1, z)) p.2
  have hA : (fun z => K (0, z)) = cutoffJoinMap (joinMap f₁ g₁) :=
    congrArg cutoffJoinMap (funext hG.at_zero)
  have hsmooth : ContDiff ℝ ∞ (cutoffJoinMap (joinMap f₁ g₁)) := by
    apply contDiff_cutoffJoinMap
    · exact (((contDiff_norm_sq ℝ).comp (contDiff_apply ℝ _ 0)).sub
        ((contDiff_norm_sq ℝ).comp (contDiff_apply ℝ _ 1)))
    · exact fun z hz₀ hz₁ => (hsm z ⟨hz₀, hz₁⟩).snd
  have hregK (z : Amb n) (hz : jn z = 1) (hK : K (0, z) = 0) :
      Surjective (fderiv ℝ (fun x => (jn x - 1, K (0, x))) z) := by
    have hzero := (cutoffJoinMap_eq_zero_iff hz (hfst 0 z)).mp hK
    have hdiff : ‖z 0‖ ^ 2 - ‖z 1‖ ^ 2 = 0 := (hfst 0 z).symm.trans (congrArg Prod.fst hzero)
    have hEq : (fun x => (jn x - 1, K (0, x))) =ᶠ[nhds z]
        (fun x => (jn x - 1, joinMap f₁ g₁ x)) := by
      filter_upwards [cutoffJoinMap_eventuallyEq (J := fun x => G (0, x)) hz hdiff] with x hx
      exact Prod.ext rfl (hx.trans (hG.at_zero x))
    rw [hEq.fderiv_eq]
    exact hreg z hz (hG.at_zero z ▸ hzero)
  obtain ⟨H, hH, hHs⟩ := exists_transverse_join_homotopy_smooth
    (G := K) (continuous_cutoffJoinMap_homotopy hG.continuous) (cutoffJoinMap_equivariant hG.equivariant)
    (hA.symm ▸ hsmooth) hregK
    (fun z hz hK => h₂nz _ ((joinMap_eq_zero_iff h₂.sum_eq_zero hz).mp
      (hG.at_one z ▸ (cutoffJoinMap_eq_zero_iff hz (hfst 1 z)).mp hK)).2)
    (fun t ht z hz hK => hG.nonfree ht hz.1 hz.2
      ((cutoffJoinMap_eq_zero_iff hz.1 (hfst t z)).mp hK))
  exact ⟨H, hA ▸ hH, hHs⟩

end TransversalEquipartitions

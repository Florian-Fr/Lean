module

public import TopComb.TransformationGroups.CompactNonprincipalTube.IncreaseDirection
public import TopComb.TransformationGroups.CompactNonprincipalTube.FlatFunctions
public import TopComb.TransformationGroups.CompactNonprincipalTube.RadialField

/-!
# The regularized distance to a conic set is a radial function

Let `R : W → N` be a smooth equivariant retraction to a compact set in an orthogonal representation
and let `Z ⊆ N` be a closed invariant subset whose preimage under `R` is conic at every point of
`N`. Then the regularized power `regDist Z η` of the distance to `Z` is a radial function for small
`η` with the distance as weight (`exists_isRadialFunction_regDist`). The gradient estimate combines
the directions of increase of the distance (`exists_inner_ge`, `exists_infDist_add_le`) with
`le_fderiv_regDist`.
-/

@[expose] public section

noncomputable section

open Set Topology Filter Metric Module TopComb.NonprincipalTube
open scoped ContDiff

namespace TopComb.CompactNonprincipalTube

variable {G : Type*} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {Z : Set V}

/-- The derivatives of the logarithmic derivative of the regularized distance. -/
theorem weightedBound_logDeriv_regDist (hZ : IsClosed Z) (hne : Z.Nonempty) {η : ℝ} (hη : 0 < η)
    (hη' : η ≤ 1 / 2) (n : ℕ) : WeightedBound Zᶜ (fun x => infDist x Z) n (-1)
      (fun x => (regDist Z η x)⁻¹ • fderiv ℝ (regDist Z η) x) := by
  have hO := hZ.isOpen_compl
  have hs := contDiffOn_regDist hZ hne hη hη'
  have h0 : ∀ x ∈ Zᶜ, regDist Z η x ≠ 0 := fun x hx =>
    ((regDist_pos_iff hZ hne hη hη').mpr hx).ne'
  have ha : ∀ x ∈ Zᶜ, 0 < infDist x Z := fun x hx => infDist_pos_of_notMem hZ hne hx
  obtain ⟨c, hc, hcf⟩ := exists_le_regDist hZ hne hη hη'
  have h1 := (WeightedBound.inv hO Subset.rfl hs h0 ha hc (fun x _ => by
      rw [zpow_natCast, abs_of_nonneg (regDist_nonneg x)]
      exact hcf x) (weightedBound_regDist hZ hne hη hη' n)).bilinear (ContinuousLinearMap.lsmul ℝ ℝ)
    (weightedBound_regDist hZ hne hη hη' (n + 1)).fderiv hO Subset.rfl (hs.inv h0)
    (hs.fderiv_of_isOpen hO (by simp)) ha
  rwa [show -((finrank ℝ V + 1 : ℕ) : ℤ) + (((finrank ℝ V + 1 : ℕ) : ℤ) - 1) = -1 by ring] at h1

variable [Group G] {ρ : G →* (V ≃L[ℝ] V)} {N W : Set V} {R : V → V} {U : Ultrafilter ℕ}

/-- **The regularized distance is a radial function.** -/
theorem exists_isRadialFunction_regDist (hU : (U : Filter ℕ) ≤ atTop)
    (h : InvariantRetraction ρ N W R) (hZ : IsClosed Z) (hne : Z.Nonempty) (hZN : Z ⊆ N)
    (hmap : ∀ g, ∀ z ∈ Z, ρ g z ∈ Z) (hc : ∀ t ∈ N, ConicAt U (W ∩ R ⁻¹' Z) t) :
    ∃ η, 0 < η ∧ η ≤ 1 / 2 ∧ ∃ c₁,
      IsRadialFunction ρ (regDist Z η) (fun x => infDist x Z) R N c₁ := by
  have hZc : IsCompact Z := h.isCompact.of_isClosed_subset hZ hZN
  obtain ⟨c, hc0, ε, hε, r, hr, hdir⟩ := exists_inner_ge hU h hZN hc
  obtain ⟨q, hq⟩ := h.isCompact.exists_bound_of_continuousOn
    ((h.smooth.fderiv_of_isOpen (m := ∞) h.isOpen (by simp)).continuousOn.mono h.subset)
  obtain ⟨δ, hδ, hδ1, hinc⟩ := exists_infDist_add_le hZc hne hc0 hε (le_max_right q 0)
  have hη : 0 < δ / 2 := half_pos hδ
  have hη' : δ / 2 ≤ 1 / 2 := by linarith
  obtain ⟨b, hb, hbf⟩ := exists_le_regDist hZ hne hη hη'
  set f := regDist Z (δ / 2) with hf
  set d : ℕ := finrank ℝ V + 1 with hd
  set l : ℝ := min r 1 / 2 with hl
  have hl0 : 0 < l := half_pos (lt_min hr one_pos)
  have hlr : l < min r 1 := half_lt_self (lt_min hr one_pos)
  have hpos : ∀ x, 0 < f x ↔ x ∉ Z := fun x => regDist_pos_iff hZ hne hη hη'
  have hset : {x | 0 < f x} = Zᶜ := by
    ext x
    exact hpos x
  -- points of small values are close to `Z`
  have hnear : ∀ x ∈ levelPart f N (b * l ^ d), 0 < infDist x Z ∧ infDist x Z ≤ l := by
    intro x hx
    refine ⟨infDist_pos_of_notMem hZ hne ((hpos x).mp hx.2.1), ?_⟩
    exact le_of_pow_le_pow_left₀ (Nat.succ_ne_zero _) hl0.le
      (le_of_mul_le_mul_left ((hbf x).trans hx.2.2) hb)
  have hsub : levelPart f N (b * l ^ d) ⊆ Zᶜ := fun x hx => (hpos x).mp hx.2.1
  refine ⟨δ / 2, hη, hη', b * l ^ d, ?_⟩
  refine
    { pos := by positivity
      continuous := continuous_regDist hZ hne hη hη'
      nonneg := regDist_nonneg
      smooth := hset ▸ contDiffOn_regDist hZ hne hη hη'
      map := fun g x => ?_
      weight_pos := fun x hx => (hnear x hx).1
      weight_le_one := fun x hx =>
        (hnear x hx).2.trans (hlr.le.trans (min_le_right _ _))
      weight_le := ?_
      bound := fun n k hk => ?_
      lower := ⟨c / 16, by positivity, fun x hx => ?_⟩ }
  · let L : V ≃ₗᵢ[ℝ] V := ⟨(ρ g).toLinearEquiv, h.norm_map g⟩
    refine regDist_map L (Subset.antisymm (image_subset_iff.mpr (hmap g)) fun z hz => ?_) x
    refine ⟨ρ g⁻¹ z, hmap g⁻¹ z hz, ?_⟩
    change (ρ g * ρ g⁻¹) z = z
    rw [← map_mul, mul_inv_cancel, map_one]
    rfl
  · refine ⟨(b⁻¹) ^ ((d : ℝ)⁻¹), by positivity, (d : ℝ)⁻¹, by positivity, fun x hx => ?_⟩
    have h1 := (hnear x hx).1.le
    rw [← Real.mul_rpow (by positivity) hx.2.1.le]
    calc infDist x Z = (infDist x Z ^ d) ^ ((d : ℝ)⁻¹) :=
          (Real.pow_rpow_inv_natCast h1 (Nat.succ_ne_zero _)).symm
      _ ≤ (b⁻¹ * f x) ^ ((d : ℝ)⁻¹) := by
          refine Real.rpow_le_rpow (pow_nonneg h1 _) ?_ (by positivity)
          rw [le_inv_mul_iff₀ hb]
          exact hbf x
  · obtain ⟨C, hC, h1⟩ := weightedBound_logDeriv_regDist hZ hne hη hη' n k hk
    exact ⟨C, hC, fun x hx => h1 x (hsub hx)⟩
  · obtain ⟨h1, h2⟩ := hnear x hx
    obtain ⟨v, hv, hvx⟩ := hdir x hx.1 h1 (h2.trans_lt (hlr.trans_le (min_le_left _ _)))
    have h3 : ‖fderiv ℝ R x v‖ ≤ max q 0 := by
      refine ((fderiv ℝ R x).le_opNorm v).trans ?_
      calc ‖fderiv ℝ R x‖ * ‖v‖ ≤ max q 0 * 1 :=
            mul_le_mul ((hq x hx.1).trans (le_max_left _ _)) hv (norm_nonneg _) (le_max_right _ _)
        _ = max q 0 := mul_one _
    have h4 := le_fderiv_regDist (u := fderiv ℝ R x v) (κ := c / 8) (δ := δ) hZ hne hη hη'
      (by positivity) (by linarith) (hsub hx) (hinc x _ h3 h1 hvx)
    have h5 : c / 16 * (infDist x Z)⁻¹ ≤ logForm f R x v := by
      rw [logForm, ContinuousLinearMap.comp_apply, _root_.smul_apply, smul_eq_mul,
        le_inv_mul_iff₀ hx.2.1]
      refine le_of_eq_of_le ?_ h4
      rw [← hf]
      field_simp
      ring
    calc c / 16 * (infDist x Z)⁻¹ ≤ ‖logForm f R x v‖ := h5.trans (Real.le_norm_self _)
      _ ≤ ‖logForm f R x‖ * ‖v‖ := (logForm f R x).le_opNorm v
      _ ≤ ‖logForm f R x‖ := mul_le_of_le_one_right (norm_nonneg _) hv

end TopComb.CompactNonprincipalTube

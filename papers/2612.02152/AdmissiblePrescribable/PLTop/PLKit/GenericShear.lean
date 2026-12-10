module

public import AdmissiblePrescribable.PLTop.PLKit.GenericTranslate

@[expose] public section

/-!
# Generic sheared pieces (lemma GT′)

On the ramps of the taper, the pieces of the U-turn are not translates of fixed pieces. Their
direction moves with the shift `v`: they are `H + ℝ (u₀ + c v)`, where `H` is a fixed affine
subspace (the junction crease) and `c ≠ 0` is the slope of the taper.

GT′: let `A ⊆ E × F` be an affine subspace of dimension `≤ s`. For generic `v`, the points of
`A` over `H + ℝ^× (u₀ + c v)` (off `H`, which is handled separately) form a set of dimension
`≤ s - (dim E - k)`, where `dim H + 1 ≤ k`.

Proof. Put `K = dir (fst A) ⊔ dir H`, `w = u₀ + c v`, and `x = z₀ - h₀` for base points
`z₀ ∈ fst A`, `h₀ ∈ H`.
* If `K ⊔ ℝ w = ⊤`, apply the transverse case of GT to the affine subspace `h₀ + (dir H ⊔ ℝ w)`.
* Otherwise, a point of the set makes `w ∈ K ⊔ ℝ x`. A generic `w` lies outside every proper
  subspace, so `K ⊔ ℝ x = ⊤` and `w ∉ K` (if `K ≠ ⊤`). Then `x ∈ K ⊔ ℝ w`, so
  `K ⊔ ℝ w = ⊤`, a contradiction.
-/

noncomputable section

open Set Filter Module

namespace AdmissiblePrescribable

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

omit [FiniteDimensional ℝ E] in
/-- For `c ≠ 0`, a generic `v` puts `u₀ + c v` outside a given proper subspace. -/
theorem eventually_add_smul_not_mem (W : Submodule ℝ E) (hW : W ≠ ⊤) (u₀ : E) {c : ℝ}
    (hc : c ≠ 0) : ∀ᶠ v in genericFilter E, u₀ + c • v ∉ W := by
  filter_upwards [eventually_genericFilter_not_mem (AffineSubspace.mk' (-(c⁻¹ • u₀)) W)
    (by rwa [AffineSubspace.direction_mk'])] with v hv hw
  apply hv
  rw [AffineSubspace.mem_mk', vsub_eq_sub, sub_neg_eq_add]
  have : v + c⁻¹ • u₀ = c⁻¹ • (u₀ + c • v) := by
    rw [smul_add, smul_smul, inv_mul_cancel₀ hc, one_smul, add_comm]
  rw [this]
  exact W.smul_mem _ hw

/-- **GT′ for one affine subspace.** -/
theorem eventually_dimLE_affine_over_sheared (A : AffineSubspace ℝ (E × F))
    (H : AffineSubspace ℝ E) (u₀ : E) {c : ℝ} (hc : c ≠ 0) {s k : ℤ}
    (hA : (finrank ℝ A.direction : ℤ) ≤ s) (hH : (finrank ℝ H.direction : ℤ) + 1 ≤ k) :
    ∀ᶠ v in genericFilter E, DimLE {z : E × F | z ∈ A ∧
      ∃ h ∈ H, ∃ t : ℝ, t ≠ 0 ∧ z.1 = h + t • (u₀ + c • v)} (s - (finrank ℝ E - k)) := by
  -- empty cases
  rcases (A : Set (E × F)).eq_empty_or_nonempty with hAe | ⟨z₀, hz₀⟩
  · refine Filter.Eventually.of_forall fun v => ?_
    convert dimLE_empty (E := E × F) _ using 1
    ext z
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
    intro hz
    exact absurd (show z ∈ (A : Set (E × F)) from hz) (by rw [hAe]; exact id)
  rcases (H : Set E).eq_empty_or_nonempty with hHe | ⟨h₀, hh₀⟩
  · refine Filter.Eventually.of_forall fun v => ?_
    convert dimLE_empty (E := E × F) _ using 1
    ext z
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_exists]
    intro _ h hh
    exact absurd (show h ∈ (H : Set E) from hh) (by rw [hHe]; exact id)
  set K := A.direction.map (LinearMap.fst ℝ E F) ⊔ H.direction with hK
  set K' := K ⊔ ℝ ∙ (z₀.1 - h₀) with hK'
  have gen : ∀ W : Submodule ℝ E, ∀ᶠ v in genericFilter E, W ≠ ⊤ → u₀ + c • v ∉ W := by
    intro W
    by_cases hW : W = ⊤
    · exact Filter.Eventually.of_forall fun _ h => absurd hW h
    · filter_upwards [eventually_add_smul_not_mem W hW u₀ hc] with v hv _ using hv
  filter_upwards [gen K, gen K'] with v hvK hvK'
  set w := u₀ + c • v with hw
  by_cases hD : K ⊔ ℝ ∙ w = ⊤
  · -- transverse: the line `h₀ + (dir H ⊔ ℝ w)`
    have hfin : (finrank ℝ ↥(H.direction ⊔ ℝ ∙ w) : ℤ) ≤ k := by
      have h1 := Submodule.finrank_sup_add_finrank_inf_eq H.direction (ℝ ∙ w)
      have h2 : finrank ℝ ↥(ℝ ∙ w) ≤ 1 := by
        simpa using finrank_span_le_card (R := ℝ) ({w} : Set E)
      have : finrank ℝ ↥(H.direction ⊔ ℝ ∙ w) ≤ finrank ℝ H.direction + 1 := by omega
      omega
    refine (dimLE_affine_over_of_sup_eq_top A (AffineSubspace.mk' h₀ (H.direction ⊔ ℝ ∙ w))
      hA (by rwa [AffineSubspace.direction_mk']) ?_ 0).mono ?_ le_rfl
    · rw [AffineSubspace.direction_mk', ← sup_assoc]
      exact hD
    · rintro z ⟨hzA, h, hh, t, -, hz⟩
      refine ⟨hzA, ?_⟩
      rw [sub_zero, AffineSubspace.mem_mk', vsub_eq_sub, hz,
        show h + t • w - h₀ = (h - h₀) + t • w by abel]
      exact Submodule.add_mem _ (Submodule.mem_sup_left
        (by simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction hh hh₀))
        (Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self w)))
  · -- otherwise the set is empty
    convert dimLE_empty (E := E × F) _ using 1
    ext z
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_exists]
    intro hzA h hh t ht hz
    -- `w ∈ K'`
    have hwK' : w ∈ K' := by
      have e : w = t⁻¹ • ((z.1 - z₀.1) + (z₀.1 - h₀) - (h - h₀)) := by
        rw [show (z.1 - z₀.1) + (z₀.1 - h₀) - (h - h₀) = z.1 - h by abel, hz, add_sub_cancel_left,
          smul_smul, inv_mul_cancel₀ ht, one_smul]
      rw [e]
      refine K'.smul_mem _ (K'.sub_mem (K'.add_mem ?_ ?_) ?_)
      · refine Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_map.2
          ⟨z - z₀, AffineSubspace.vsub_mem_direction hzA hz₀, by simp⟩))
      · exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
      · exact Submodule.mem_sup_left (Submodule.mem_sup_right
          (by simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction hh hh₀))
    have hK'top : K' = ⊤ := by
      by_contra hne
      exact hvK' hne hwK'
    have hKtop : K ≠ ⊤ := fun hKt => hD (by rw [hKt, top_sup_eq])
    have hwK : w ∉ K := hvK hKtop
    -- `x ∈ K ⊔ ℝ w`, hence `K ⊔ ℝ w ⊇ K' = ⊤`
    apply hD
    obtain ⟨y, hy, a, ha, hya⟩ := Submodule.mem_sup.1 hwK'
    obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.1 ha
    have hb : b ≠ 0 := by
      rintro rfl
      rw [zero_smul, add_zero] at hya
      exact hwK (hya ▸ hy)
    have hx : z₀.1 - h₀ ∈ K ⊔ ℝ ∙ w := by
      have : z₀.1 - h₀ = b⁻¹ • (w - y) := by
        rw [← hya, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hb, one_smul]
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.sub_mem _
        (Submodule.mem_sup_right (Submodule.mem_span_singleton_self w))
        (Submodule.mem_sup_left hy))
    refine eq_top_iff.2 (hK'top ▸ sup_le le_sup_left ?_)
    rw [Submodule.span_le, Set.singleton_subset_iff]
    exact hx

/-- **GT′.** If `T ⊆ E × F` has dimension `≤ s`, then for a generic `v` the points of `T` over
`H + ℝ^× (u₀ + c v)` form a set of dimension `≤ s - (dim E - k)`, where `dim H + 1 ≤ k`. -/
theorem DimLE.eventually_dimLE_over_sheared {T : Set (E × F)} {s k : ℤ} (hT : DimLE T s)
    (H : AffineSubspace ℝ E) (u₀ : E) {c : ℝ} (hc : c ≠ 0)
    (hH : (finrank ℝ H.direction : ℤ) + 1 ≤ k) :
    ∀ᶠ v in genericFilter E, DimLE {z : E × F | z ∈ T ∧
      ∃ h ∈ H, ∃ t : ℝ, t ≠ 0 ∧ z.1 = h + t • (u₀ + c • v)} (s - (finrank ℝ E - k)) := by
  obtain ⟨n, A, hTA, hA⟩ := hT
  filter_upwards [Filter.eventually_all.2 fun i =>
    eventually_dimLE_affine_over_sheared (A i) H u₀ hc (hA i) hH] with v hv
  refine (DimLE.biUnion Set.finite_univ fun i (_ : i ∈ Set.univ) => hv i).mono ?_ le_rfl
  rintro z ⟨hzT, hz⟩
  obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hTA hzT)
  exact Set.mem_biUnion (Set.mem_univ i) ⟨hi, hz⟩

end AdmissiblePrescribable

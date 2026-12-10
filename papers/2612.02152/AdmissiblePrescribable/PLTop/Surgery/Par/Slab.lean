module

public import AdmissiblePrescribable.PLTop.GenericCone

@[expose] public section

/-!
# The slab direction for clause 6, `k ≥ 2` (C1♭)

At each end the bad slab directions are `{m | ∃ a ≥ 0, B m + a • g ∈ V}`. If `V` meets the range of
`B` only in `0`, they lie in the line `comap B (V ⊔ ℝ g)` (`finrank_comap_sup_span_le_one`).
For `k ≥ 2`, a matrix `R = ½ · transvection j i₀ ε`, with `ε ∈ (0, 1)` off two points, has
`det R > 0` and `‖R m‖ ≤ ‖m‖`. It moves `m₀ = Pi.single i₀ (1/4)` off both lines (`exists_slab`).
-/

noncomputable section

open Set Module Matrix

namespace AdmissiblePrescribable

namespace C6

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The bad slab directions span at most a line. -/
theorem finrank_comap_sup_span_le_one {k : ℕ} (B : (Fin k → ℝ) →ₗ[ℝ] E) {V : Submodule ℝ E}
    (hVB : ∀ m, B m ∈ V → m = 0) (g : E) :
    finrank ℝ ((V ⊔ Submodule.span ℝ {g}).comap B) ≤ 1 := by
  have hB : Function.Injective B := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro m hm
    exact hVB m (by rw [LinearMap.mem_ker.1 hm]; exact V.zero_mem)
  set U := V ⊔ Submodule.span ℝ {g}
  have hVR : V ⊓ LinearMap.range B = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨hxV, m, rfl⟩
    rw [hVB m hxV, map_zero]; exact Submodule.zero_mem _
  have h4 : finrank ℝ (U.comap B) = finrank ℝ ↥(U ⊓ LinearMap.range B) := by
    rw [LinearEquiv.finrank_eq (Submodule.equivMapOfInjective B hB (U.comap B)),
      Submodule.map_comap_eq, inf_comm]
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq (U ⊓ LinearMap.range B) V
  have h2 : (U ⊓ LinearMap.range B) ⊓ V = ⊥ := by
    rw [eq_bot_iff, ← hVR]
    exact le_inf inf_le_right (inf_le_left.trans inf_le_right)
  rw [h2, finrank_bot] at h1
  have h3 : finrank ℝ ↥((U ⊓ LinearMap.range B) ⊔ V) ≤ finrank ℝ U :=
    Submodule.finrank_mono (sup_le (inf_le_left) le_sup_left)
  have h5 : finrank ℝ U ≤ finrank ℝ V + 1 := by
    show finrank ℝ ↥(V ⊔ Submodule.span ℝ {g}) ≤ _
    have h := Submodule.finrank_sup_add_finrank_inf_eq V (Submodule.span ℝ {g})
    have h1 : finrank ℝ (Submodule.span ℝ {g}) ≤ 1 :=
      (finrank_span_le_card ({g} : Set E)).trans (by simp)
    omega
  omega

/-- A line through `0` meets the affine line `e + ℝ f` (`e`, `f` distinct standard basis vectors)
in at most one point. -/
theorem subsingleton_line {k : ℕ} {W : Submodule ℝ (Fin k → ℝ)} (hW : finrank ℝ W ≤ 1)
    {i j : Fin k} (hij : i ≠ j) :
    {ε : ℝ | Pi.single i 1 + ε • Pi.single j 1 ∈ W}.Subsingleton := by
  intro ε₁ h₁ ε₂ h₂
  by_contra hne
  have hf : (Pi.single j 1 : Fin k → ℝ) ∈ W := by
    have h := W.sub_mem h₁ h₂
    rw [add_sub_add_left_eq_sub, ← sub_smul] at h
    have hne' : ε₁ - ε₂ ≠ 0 := sub_ne_zero.2 hne
    simpa [smul_smul, inv_mul_cancel₀ hne'] using W.smul_mem (ε₁ - ε₂)⁻¹ h
  have he : (Pi.single i 1 : Fin k → ℝ) ∈ W := by
    have := W.sub_mem h₁ (W.smul_mem ε₁ hf)
    simpa using this
  obtain ⟨v, hv⟩ := (finrank_le_one_iff (K := ℝ) (V := W)).1 hW
  obtain ⟨c₁, hc₁⟩ := hv ⟨_, he⟩
  obtain ⟨c₂, hc₂⟩ := hv ⟨_, hf⟩
  have e1 : c₁ • (v : Fin k → ℝ) = Pi.single i 1 := congrArg Subtype.val hc₁
  have e2 : c₂ • (v : Fin k → ℝ) = Pi.single j 1 := congrArg Subtype.val hc₂
  have h3 : c₂ • (Pi.single i 1 : Fin k → ℝ) = c₁ • Pi.single j 1 := by
    rw [← e1, ← e2, smul_smul, smul_smul, mul_comm]
  have hi := congrFun h3 i
  have hj := congrFun h3 j
  simp [hij, hij.symm] at hi hj
  rw [hi] at e2
  have := congrFun e2 j
  simp at this

theorem transvection_mulVec {k : ℕ} (i j : Fin k) (c : ℝ) (m : Fin k → ℝ) :
    transvection i j c *ᵥ m = m + Pi.single i (c * m j) := by
  ext a
  simp only [transvection, add_mulVec, one_mulVec, Pi.add_apply]
  congr 1
  simp only [mulVec, dotProduct, single_apply, Pi.single_apply]
  by_cases ha : a = i
  · subst ha; simp
  · have hia : i ≠ a := fun h => ha h.symm
    simp only [hia, false_and, ↓reduceIte]
    simp [ha]

/-- **The slab matrix.** For `k ≥ 2`, if `V_X` and `V_Y` meet the ranges of `B_X` and `B_Y` only
in `0`, there is `R` with `det R > 0` and `‖R m‖ ≤ ‖m‖` such that `R m₀` is on the good side at both
ends. -/
theorem exists_slab {k : ℕ} (hk : 2 ≤ k) (BX BY : (Fin k → ℝ) →ₗ[ℝ] E)
    {VX VY : Submodule ℝ E} (hVX : ∀ m, BX m ∈ VX → m = 0) (hVY : ∀ m, BY m ∈ VY → m = 0)
    (gX gY : E) (i₀ : Fin k) :
    ∃ R : Matrix (Fin k) (Fin k) ℝ, 0 < R.det ∧ (∀ m, ‖R *ᵥ m‖ ≤ ‖m‖) ∧
      (∀ a : ℝ, 0 ≤ a → BX (R *ᵥ Pi.single i₀ (1 / 4)) + a • gX ∉ VX) ∧
      (∀ a : ℝ, 0 ≤ a → BY (R *ᵥ Pi.single i₀ (1 / 4)) + a • gY ∉ VY) := by
  classical
  -- a second index
  obtain ⟨j, hj⟩ : ∃ j : Fin k, j ≠ i₀ := by
    by_contra h
    simp only [not_exists, not_not] at h
    have : Fintype.card (Fin k) ≤ 1 := Fintype.card_le_one_iff.2 fun a b => (h a).trans (h b).symm
    simp at this; omega
  set WX := (VX ⊔ Submodule.span ℝ {gX}).comap BX
  set WY := (VY ⊔ Submodule.span ℝ {gY}).comap BY
  have hWX := finrank_comap_sup_span_le_one BX hVX gX
  have hWY := finrank_comap_sup_span_le_one BY hVY gY
  -- choose `ε ∈ (0, 1)` off the two bad points
  have hfin : ({ε : ℝ | Pi.single i₀ 1 + ε • Pi.single j 1 ∈ WX} ∪
      {ε : ℝ | Pi.single i₀ 1 + ε • Pi.single j 1 ∈ WY}).Finite :=
    ((subsingleton_line hWX hj.symm).finite).union (subsingleton_line hWY hj.symm).finite
  obtain ⟨ε, ⟨hε0, hε1⟩, hεbad⟩ := ((Set.Ioo_infinite (zero_lt_one' ℝ)).sdiff hfin).nonempty
  simp only [mem_union, mem_ofPred_eq, not_or] at hεbad
  refine ⟨(1 / 2 : ℝ) • transvection j i₀ ε, ?_, ?_, ?_, ?_⟩
  · rw [det_smul, det_transvection_of_ne _ _ hj, mul_one]; positivity
  · intro m
    rw [smul_mulVec, transvection_mulVec, norm_smul]
    have h1 : ‖(Pi.single j (ε * m i₀) : Fin k → ℝ)‖ ≤ ‖m‖ := by
      rw [Pi.norm_single, norm_mul, Real.norm_of_nonneg hε0.le]
      calc ε * ‖m i₀‖ ≤ 1 * ‖m i₀‖ := mul_le_mul_of_nonneg_right hε1.le (norm_nonneg _)
        _ ≤ ‖m‖ := by rw [one_mul]; exact norm_le_pi_norm m i₀
    have h2 := norm_add_le m (Pi.single j (ε * m i₀))
    rw [Real.norm_of_nonneg (by norm_num)]
    linarith
  -- `R m₀ = 1/8 (e_{i₀} + ε e_j)`
  all_goals
    have hRm : ((1 / 2 : ℝ) • transvection j i₀ ε) *ᵥ Pi.single i₀ (1 / 4) =
        (1 / 8 : ℝ) • (Pi.single i₀ 1 + ε • Pi.single j 1) := by
      rw [smul_mulVec, transvection_mulVec]
      ext a
      simp only [Pi.smul_apply, Pi.add_apply, Pi.single_apply, smul_eq_mul]
      by_cases ha : a = i₀ <;> by_cases hb : a = j <;> simp_all <;> ring
    intro a ha hmem
    rw [hRm] at hmem
  · refine hεbad.1 ?_
    have : BX ((1 / 8 : ℝ) • (Pi.single i₀ 1 + ε • Pi.single j 1)) ∈ VX ⊔ Submodule.span ℝ {gX} := by
      have h := Submodule.sub_mem _ (Submodule.mem_sup_left hmem)
        (Submodule.mem_sup_right (Submodule.smul_mem _ a (Submodule.mem_span_singleton_self gX)))
      simpa using h
    have h8 := WX.smul_mem (8 : ℝ) (show (1 / 8 : ℝ) • (Pi.single i₀ 1 + ε • Pi.single j 1) ∈ WX
      from this)
    simpa [smul_smul] using h8
  · refine hεbad.2 ?_
    have : BY ((1 / 8 : ℝ) • (Pi.single i₀ 1 + ε • Pi.single j 1)) ∈ VY ⊔ Submodule.span ℝ {gY} := by
      have h := Submodule.sub_mem _ (Submodule.mem_sup_left hmem)
        (Submodule.mem_sup_right (Submodule.smul_mem _ a (Submodule.mem_span_singleton_self gY)))
      simpa using h
    have h8 := WY.smul_mem (8 : ℝ) (show (1 / 8 : ℝ) • (Pi.single i₀ 1 + ε • Pi.single j 1) ∈ WY
      from this)
    simpa [smul_smul] using h8

end C6

end AdmissiblePrescribable

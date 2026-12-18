module

public import TransversalEquipartitions.DiagonalDefs

/-!
# Restriction of non-free homotopies to the diagonal

On the diagonal the swap forces the image into its fixed subspace. For the join this forces
the `W₂` coordinate to vanish throughout the homotopy, even if the coordinate is allowed to
vary away from the diagonal. Thus restriction gives the same necessary condition in the
product and in the join.
-/

@[expose] public section

noncomputable section

open Set TopComb TopComb.Dihedral

namespace TransversalEquipartitions

variable {N m e : ℕ} {f₁ f₂ : Pt N → Fin m → (Fin 2 → ZMod 2) → ℝ}
  {g₁ g₂ : Pt N → Fin 2 → Fin e → ℝ}

/-- Restriction of a product homotopy to the non-free part. -/
theorem ProductHomotopic.on_nonfree (h : ProductHomotopic f₁ f₂ g₁ g₂) :
    ProductHomotopicOn f₁ f₂ g₁ g₂ := by
  obtain ⟨K, hc, h0, h1, hn, hs, hz⟩ := h
  exact ⟨K, hc.continuousOn, fun x _ => h0 x, fun x _ => h1 x, fun t _ x _ => hn t x,
    fun t _ x _ => hs t x, hz⟩

/-- Restriction of a join homotopy to the non-free part. -/
theorem JoinHomotopic.on_nonfree (h : JoinHomotopic f₁ f₂ g₁ g₂) :
    JoinHomotopicOn f₁ f₂ g₁ g₂ := by
  obtain ⟨H, hH⟩ := h
  refine ⟨H, hH.continuous.continuousOn, fun z _ => hH.at_zero z, fun z _ => hH.at_one z,
    fun t _ z _ i => ?_, fun t _ z _ => hH.equivariant.map_Aτ t z,
    fun _ ht _ hz => hH.nonfree ht hz.1 hz.2⟩
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · exact hH.equivariant.map_A₀ t z
  · exact hH.equivariant.map_A₁ t z

/-- Restrict a homotopy on the non-free part of the product to the diagonal. -/
theorem ProductHomotopicOn.diag (h : ProductHomotopicOn f₁ f₂ g₁ g₂) :
    DiagHomotopic (diagRestriction f₁ g₁) (diagRestriction f₂ g₂) := by
  obtain ⟨K, hc, h0, h1, hn, hs, hz⟩ := h
  let d : unitInterval × Examples.Sphere N → ℝ × Pt N := fun p => (p.1, nonFreeDiag p.2)
  have hd : Continuous d := by unfold d nonFreeDiag; fun_prop
  have hK : Continuous (K ∘ d) :=
    hc.comp_continuous hd (fun p => ⟨p.1.property, nonFreeDiag_mem p.2⟩)
  refine ⟨fun p => diagCrdProj m e (K (p.1, nonFreeDiag p.2)),
    (diagCrdProj m e).continuous.comp hK, fun x => ?_, fun x => ?_, fun t x => ?_, fun t x => ?_⟩
  · simp only [Icc.coe_zero, h0 _ (nonFreeDiag_mem x), diagRestriction]
  · simp only [Icc.coe_one, h1 _ (nonFreeDiag_mem x), diagRestriction]
  · have hneg := hn t t.property (nonFreeDiag x) (nonFreeDiag_mem x) 1
    have hneg' := hn t t.property (nonFreeAnti x) (nonFreeAnti_mem x) 0
    rw [show Function.update (nonFreeDiag x) 1 (-(nonFreeDiag x) 1) = nonFreeAnti x by
      funext i; fin_cases i <;> simp [nonFreeDiag, nonFreeAnti]] at hneg
    rw [show Function.update (nonFreeAnti x) 0 (-(nonFreeAnti x) 0) = nonFreeDiag (-x) by
      funext i; fin_cases i <;> simp [nonFreeDiag, nonFreeAnti]] at hneg'
    simp only
    rw [hneg', hneg, diagCrdProj_crdNeg_both]
  · exact (diagCrdProj_eq_zero_iff (hs t t.property _ (nonFreeDiag_mem x)).symm).not.mpr
      (hz t t.property _ (nonFreeDiag_mem x))

/-- The diagonal of the join consists of points `(x,x)/√2`. -/
private def joinDiagonal (x : Examples.Sphere N) : Amb N :=
  fun _ => (Real.sqrt 2)⁻¹ • (x : EuclideanSpace ℝ _)

private theorem norm_joinDiagonal (x : Examples.Sphere N) (i : Fin 2) :
    ‖joinDiagonal x i‖ = (Real.sqrt 2)⁻¹ := by
  simp [joinDiagonal, norm_smul]

private theorem joinDiagonal_mem (x : Examples.Sphere N) :
    joinDiagonal x ∈ joinNonFreePart N := by
  refine ⟨?_, Or.inr (Or.inr (Or.inl rfl))⟩
  norm_num [norm_joinDiagonal, inv_pow]

private theorem joinDiagonal_endpoint (f : Pt N → Fin m → (Fin 2 → ZMod 2) → ℝ)
    (g : Pt N → Fin 2 → Fin e → ℝ) (x : Examples.Sphere N) :
    (2 : ℝ) • diagCrdProj m e (joinMap f g (joinDiagonal x)).2 = diagRestriction f g x := by
  have hp : ptOf (joinDiagonal x) = nonFreeDiag x := by
    funext i
    simp only [ptOf, joinDiagonal, nonFreeDiag]
    rw [normalize_smul (inv_pos.mpr (Real.sqrt_pos.mpr two_pos)), normalize_of_norm_eq_one]
  simp only [joinMap, norm_joinDiagonal, hp, map_smul, smul_smul, ← mul_inv, diagRestriction,
    Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

/-- Restrict a homotopy on the non-free part of the join to the diagonal.
The swap acts by `−1` on the scalar coordinate of the join target. -/
theorem JoinHomotopicOn.diag (h : JoinHomotopicOn f₁ f₂ g₁ g₂) :
    DiagHomotopic (diagRestriction f₁ g₁) (diagRestriction f₂ g₂) := by
  obtain ⟨H, hc, h0, h1, hn, hs, hz⟩ := h
  let d : unitInterval × Examples.Sphere N → ℝ × Amb N := fun p => (p.1, joinDiagonal p.2)
  have hd : Continuous d := by unfold d joinDiagonal; fun_prop
  have hH : Continuous (H ∘ d) :=
    hc.comp_continuous hd (fun p => ⟨p.1.property, joinDiagonal_mem p.2⟩)
  refine ⟨fun p => (2 : ℝ) • diagCrdProj m e (H (p.1, joinDiagonal p.2)).2,
    (continuous_const (y := (2 : ℝ))).smul ((diagCrdProj m e).continuous.comp hH.snd),
    fun x => ?_, fun x => ?_, fun t x => ?_, fun t x => ?_⟩
  · simp only [Icc.coe_zero, h0 _ (joinDiagonal_mem x), joinDiagonal_endpoint]
  · simp only [Icc.coe_one, h1 _ (joinDiagonal_mem x), joinDiagonal_endpoint]
  · let z := joinDiagonal x
    let w := Function.update z 1 (-z 1)
    have hw : w ∈ joinNonFreePart N := by
      refine ⟨?_, Or.inr (Or.inr (Or.inr ?_))⟩
      · simpa [w] using (joinDiagonal_mem x).1
      · simp [w, z, joinDiagonal]
    have hw' : Function.update w 0 (-w 0) = joinDiagonal (-x) := by
      funext i
      fin_cases i <;> simp [w, z, joinDiagonal]
    simp only
    rw [← hw', hn t t.property w hw 0, show w = Function.update z 1 (-z 1) from rfl,
      hn t t.property z (joinDiagonal_mem x) 1]
    simp only [tgtNeg_apply, diagCrdProj_crdNeg_both, map_smul, z]
  · have hswap : tgtSwap m e (H (t, joinDiagonal x)) = H (t, joinDiagonal x) :=
      (hs t t.property _ (joinDiagonal_mem x)).symm
    have hfst : -(H (t, joinDiagonal x)).1 = (H (t, joinDiagonal x)).1 := congrArg Prod.fst hswap
    have hsnd : crdSwap m e (H (t, joinDiagonal x)).2 = (H (t, joinDiagonal x)).2 :=
      congrArg Prod.snd hswap
    intro hzero
    apply hz t t.property _ (joinDiagonal_mem x)
    refine Prod.ext ?_ ((diagCrdProj_eq_zero_iff hsnd).mp ((smul_eq_zero.mp hzero).resolve_left
      two_ne_zero))
    change (H (t, joinDiagonal x)).1 = 0
    linarith

/-- A homotopy on the product restricts to one in the swap-fixed target. -/
theorem ProductHomotopic.diag (h : ProductHomotopic f₁ f₂ g₁ g₂) :
    DiagHomotopic (diagRestriction f₁ g₁) (diagRestriction f₂ g₂) :=
  h.on_nonfree.diag

/-- A homotopy on the join restricts to one in the swap-fixed target. -/
theorem JoinHomotopic.diag (h : JoinHomotopic f₁ f₂ g₁ g₂) :
    DiagHomotopic (diagRestriction f₁ g₁) (diagRestriction f₂ g₂) :=
  h.on_nonfree.diag

end TransversalEquipartitions

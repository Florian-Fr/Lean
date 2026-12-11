module

public import TopComb.MW.Global.Contraction
public import TopComb.Homotopy.LowConn

@[expose] public section

/-!
# Low connectivity on a product of cubes

`lowConnProd` is `TopComb.lowConnStmt` (`TopComb.Homotopy.LowConn`) in the form the globalization
uses: on the product `N^× = CubeProd n` of cubes (the closed unit ball of `CubeSp n`, sup norm),
with values in `([-1,1]^d)^r − δ_r`. The product is identified with `[-1,1]^{∑ nᵢ}` by the
isometry `cubeSpEquiv` (`finSigmaFinEquiv`); the homotopy is pushed into the cube by the
contraction `contr 0 1 1`, which fixes `([-1,1]^d)^r − δ_r`.
-/

namespace TopComb.MW

open Set Metric

variable {r d : ℕ} {n : Fin r → ℕ}

/-- `CubeSp n → ℝ^{∑ nᵢ}`. -/
def cubeSpTo (u : CubeSp n) : Fin (∑ i, n i) → ℝ :=
  fun k => u (finSigmaFinEquiv.symm k).1 (finSigmaFinEquiv.symm k).2

/-- `ℝ^{∑ nᵢ} → CubeSp n`. -/
def cubeSpFrom (v : Fin (∑ i, n i) → ℝ) : CubeSp n :=
  fun i j => v (finSigmaFinEquiv ⟨i, j⟩)

theorem cubeSpFrom_to (u : CubeSp n) : cubeSpFrom (cubeSpTo u) = u := by
  funext i j
  have h := (finSigmaFinEquiv (n := n)).symm_apply_apply ⟨i, j⟩
  simp only [cubeSpFrom, cubeSpTo]
  rw [h]

theorem cubeSpTo_from (v : Fin (∑ i, n i) → ℝ) : cubeSpTo (cubeSpFrom (n := n) v) = v := by
  funext k; simp only [cubeSpFrom, cubeSpTo, Sigma.eta, Equiv.apply_symm_apply]

theorem norm_cubeSpTo (u : CubeSp n) : ‖cubeSpTo u‖ = ‖u‖ := by
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun k => ?_)
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i =>
      (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => ?_)
  · exact (norm_le_pi_norm (u (finSigmaFinEquiv.symm k).1) _).trans (norm_le_pi_norm u _)
  · have := norm_le_pi_norm (cubeSpTo u) (finSigmaFinEquiv ⟨i, j⟩)
    have h := (finSigmaFinEquiv (n := n)).symm_apply_apply ⟨i, j⟩
    simp only [cubeSpTo] at this
    rw [h] at this
    exact this

theorem continuous_cubeSpTo : Continuous (cubeSpTo (n := n)) :=
  continuous_pi fun _ => (continuous_apply _).comp (continuous_apply _)

theorem contr_eq_self {y : Fin r → Fin d → ℝ} (hy : y ∈ OffDiag r d (Cube d)) :
    contr 0 1 1 y = y := by
  have hR : radiusFrom 0 y = ‖y‖ := by simp [radiusFrom]
  have hle : ‖y‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i =>
    mem_closedBall_zero_iff.1 (hy.1 i)
  have hpos : 0 < ‖y‖ := hR ▸ radiusFrom_pos hy.2
  have hmin : min 1 ‖y‖⁻¹ = 1 := min_eq_left (by rw [one_le_inv₀ hpos]; exact hle)
  funext i
  simp [contr, contrFactor, hR, hmin]

theorem contr_mem_offDiag_cube {y : Fin r → Fin d → ℝ} (hy : y ∈ OffDiag r d univ) :
    contr 0 1 1 y ∈ OffDiag r d (Cube d) := by
  have hY : y ∈ Ydel r d := hy.2
  refine ⟨fun i => ?_, contr_mem_Ydel one_pos ⟨zero_le_one, le_rfl⟩ hY⟩
  have := contr_one_mem (q := 0) one_pos hY i
  simpa using this

/-- **Low connectivity on a product of cubes.** -/
theorem lowConnProd (hn : ∑ i, n i + 1 < (r - 1) * d) {Ψ₀ Ψ₁ : CubeSp n → Fin r → Fin d → ℝ}
    (h₀ : ContinuousOn Ψ₀ (CubeProd n)) (h₁ : ContinuousOn Ψ₁ (CubeProd n))
    (m₀ : MapsTo Ψ₀ (CubeProd n) (OffDiag r d (Cube d)))
    (m₁ : MapsTo Ψ₁ (CubeProd n) (OffDiag r d (Cube d))) (hb : EqOn Ψ₀ Ψ₁ (CubeProdBd n)) :
    ∃ G : ℝ → CubeSp n → Fin r → Fin d → ℝ,
      ContinuousOn (fun p : ℝ × CubeSp n => G p.1 p.2) (Icc 0 1 ×ˢ CubeProd n) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, MapsTo (G t) (CubeProd n) (OffDiag r d (Cube d)) ∧
        EqOn (G t) Ψ₀ (CubeProdBd n)) ∧
      EqOn (G 0) Ψ₀ (CubeProd n) ∧ EqOn (G 1) Ψ₁ (CubeProd n) := by
  have hfrom : MapsTo (cubeSpFrom (n := n)) (Cube (∑ i, n i)) (CubeProd n) := fun v hv => by
    rw [CubeProd, mem_closedBall_zero_iff, ← norm_cubeSpTo, cubeSpTo_from]
    exact mem_closedBall_zero_iff.1 hv
  have hfromS : MapsTo (cubeSpFrom (n := n)) (CubeBd (∑ i, n i)) (CubeProdBd n) := fun v hv => by
    rw [CubeProdBd, mem_sphere_zero_iff_norm, ← norm_cubeSpTo, cubeSpTo_from]
    exact mem_sphere_zero_iff_norm.1 hv
  have hto : MapsTo (cubeSpTo (n := n)) (CubeProd n) (Cube (∑ i, n i)) := fun u hu => by
    rw [Cube, mem_closedBall_zero_iff, norm_cubeSpTo]; exact mem_closedBall_zero_iff.1 hu
  have htoS : MapsTo (cubeSpTo (n := n)) (CubeProdBd n) (CubeBd (∑ i, n i)) := fun u hu => by
    rw [CubeBd, mem_sphere_zero_iff_norm, norm_cubeSpTo]; exact mem_sphere_zero_iff_norm.1 hu
  have hcf : Continuous (cubeSpFrom (n := n)) :=
    continuous_pi fun _ => continuous_pi fun _ => continuous_apply _
  obtain ⟨G, hGc, hGm, hG0, hG1⟩ := lowConnStmt r d (∑ i, n i) hn (Ψ₀ ∘ cubeSpFrom)
    (Ψ₁ ∘ cubeSpFrom) (h₀.comp hcf.continuousOn hfrom) (h₁.comp hcf.continuousOn hfrom)
    (fun v hv => ⟨fun _ => mem_univ _, (m₀ (hfrom hv)).2⟩)
    (fun v hv => ⟨fun _ => mem_univ _, (m₁ (hfrom hv)).2⟩) (fun v hv => hb (hfromS hv))
  refine ⟨fun t u => contr 0 1 1 (G t (cubeSpTo u)), ?_, fun t ht => ⟨fun u hu =>
    contr_mem_offDiag_cube ((hGm t ht).1 (hto hu)), fun u hu => ?_⟩, fun u hu => ?_,
    fun u hu => ?_⟩
  · refine (continuousOn_contr (r := r) 0 1).comp (continuousOn_const.prodMk (hGc.comp
      (continuous_fst.prodMk (continuous_cubeSpTo.comp continuous_snd)).continuousOn
      fun (p : ℝ × CubeSp n) (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ CubeProd n) => ⟨hp.1, hto hp.2⟩))
      fun (p : ℝ × CubeSp n) (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ CubeProd n) =>
        ⟨mem_univ _, ((hGm p.1 hp.1).1 (hto hp.2)).2⟩
  · show contr 0 1 1 (G t (cubeSpTo u)) = Ψ₀ u
    rw [(hGm t ht).2 (htoS hu), Function.comp_apply, cubeSpFrom_to]
    exact contr_eq_self (m₀ (sphere_subset_closedBall hu))
  · show contr 0 1 1 (G 0 (cubeSpTo u)) = Ψ₀ u
    rw [hG0 (hto hu), Function.comp_apply, cubeSpFrom_to]
    exact contr_eq_self (m₀ hu)
  · show contr 0 1 1 (G 1 (cubeSpTo u)) = Ψ₁ u
    rw [hG1 (hto hu), Function.comp_apply, cubeSpFrom_to]
    exact contr_eq_self (m₁ hu)

end TopComb.MW

module

public import TopComb.Index.Dihedral.Avoid

@[expose] public section

/-! # Smooth approximation of dihedral homotopies -/

noncomputable section

namespace TopComb.Dihedral.D4Act

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] (D : D4Act X Y)

/-- Symmetrizing a map preserves its degree of smoothness. -/
theorem contDiff_sym {n : ℕ∞} {f : ℝ × X → Y} (hf : ContDiff ℝ n f) :
    ContDiff ℝ n (D.sym f) := by
  have hc (A : X →L[ℝ] X) : ContDiff ℝ n (fun p : ℝ × X => f (p.1, A p.2)) :=
    hf.comp (contDiff_fst.prodMk (A.contDiff.comp contDiff_snd))
  have h₁ : ContDiff ℝ n (D.sym₁ f) := by
    unfold sym₁
    exact ((hf.add (D.T₀.contDiff.comp (hc D.A₀))).add
      (D.T₁.contDiff.comp (hc D.A₁))).add
      (D.T₀.contDiff.comp (D.T₁.contDiff.comp (hc (D.A₀.comp D.A₁))))
  unfold sym
  exact h₁.add (D.Tτ.contDiff.comp (h₁.comp
    (contDiff_fst.prodMk (D.Aτ.contDiff.comp contDiff_snd))))

/-- A continuous equivariant homotopy can be uniformly approximated by equivariant homotopies
of any specified degree of smoothness. -/
theorem exists_contDiff_equivariant_near [FiniteDimensional ℝ X] (n : ℕ∞) {H : ℝ × X → Y}
    (hH : Continuous H) (he : D.Equivariant H) {η : ℝ} (hη : 0 < η) :
    ∃ h : ℝ × X → Y, ContDiff ℝ n h ∧ D.Equivariant h ∧ ∀ p, ‖h p - H p‖ < η := by
  have hK := D.one_le_K
  obtain ⟨g, hg, hgH, -⟩ := hH.exists_contDiff_approx n (ε := fun _ => η / D.K)
    continuous_const fun _ => by positivity
  refine ⟨fun p => (8 : ℝ)⁻¹ • D.sym g p,
    (D.contDiff_sym hg).const_smul _, ⟨fun t z => ?_,
      fun t z => ?_, fun t z => ?_⟩, fun p => ?_⟩
  · rw [(D.sym_equivariant g).map_A₀, map_smul]
  · rw [(D.sym_equivariant g).map_A₁, map_smul]
  · rw [(D.sym_equivariant g).map_Aτ, map_smul]
  · have hb : ∀ q, ‖g q - H q‖ ≤ η / D.K := fun q => by
      rw [← dist_eq_norm]; exact (hgH q).le
    have := D.norm_sym_le hb p
    rw [D.sym_sub, D.sym_of_equivariant he] at this
    have h8 : (8 : ℝ)⁻¹ • D.sym g p - H p = (8 : ℝ)⁻¹ • (D.sym g p - (8 : ℝ) • H p) := by
      rw [smul_sub, smul_smul]; norm_num
    rw [h8, norm_smul, mul_div_cancel₀ _ (by positivity : D.K ≠ 0)] at *
    rw [Real.norm_of_nonneg (by norm_num)]
    linarith

end TopComb.Dihedral.D4Act

module

public import AdmissiblePrescribable.PLTop.Whitney.BoxPL

@[expose] public section

/-!
# From the box map to the new sheet (C2♭)

`F' u = F u + D (ψ⁻¹ u)` with `D x = Q (cl x) - F (ψ (cl x))`, `cl` the clamp to the box. Since
`Q = F ∘ ψ` on the boundary of the box, `D` vanishes off the box, and `F'` is PL. `exists_sheet`
turns three facts about the box (it lies in `{h ∘ F < 0}`, `h ∘ Q < 0`, and `Q` misses `G(b_G)`)
into the four conclusions of `WhitneyCone`.
-/

noncomputable section

open Set Matrix

namespace AdmissiblePrescribable

namespace Box

namespace Data

variable {p' d : ℕ} (D : Data p' d)

/-- The clamp to the box. -/
def cl (x : ℝ × (Fin p' → ℝ)) : ℝ × (Fin p' → ℝ) :=
  (max (-D.T) (min x.1 (1 + D.T)), fun i => clampS 1 (x.2 i))

/-- The inverse chart. -/
def ψinv (u : Fin (p' + 1) → ℝ) : ℝ × (Fin p' → ℝ) :=
  ((D.M⁻¹ *ᵥ (u - D.uX)) 0, D.ε₁⁻¹ • Fin.tail (D.M⁻¹ *ᵥ (u - D.uX)))

/-- The correction. -/
def corr (x : ℝ × (Fin p' → ℝ)) : Fin d → ℝ := D.Q (D.cl x).1 (D.cl x).2 - D.F (D.ψ (D.cl x).1 (D.cl x).2)

/-- The new sheet. -/
def F' (u : Fin (p' + 1) → ℝ) : Fin d → ℝ := D.F u + D.corr (D.ψinv u)

variable {D}

theorem ψ_ψinv (hM : D.M.det ≠ 0) (hε₁ : D.ε₁ ≠ 0) (u : Fin (p' + 1) → ℝ) :
    D.ψ (D.ψinv u).1 (D.ψinv u).2 = u := by
  have hu : IsUnit D.M.det := isUnit_iff_ne_zero.2 hM
  simp only [ψ, ψinv, smul_smul, mul_inv_cancel₀ hε₁, one_smul, Fin.cons_self_tail,
    mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec]
  abel

theorem ψinv_ψ (hM : D.M.det ≠ 0) (hε₁ : D.ε₁ ≠ 0) (t : ℝ) (y : Fin p' → ℝ) :
    D.ψinv (D.ψ t y) = (t, y) := by
  have hu : IsUnit D.M.det := isUnit_iff_ne_zero.2 hM
  simp only [ψinv, ψ, add_sub_cancel_left, mulVec_mulVec, nonsing_inv_mul _ hu, one_mulVec,
    Fin.cons_zero, Fin.tail_cons, smul_smul, inv_mul_cancel₀ hε₁, one_smul]

theorem cl_mem (hT : 0 ≤ D.T) (x : ℝ × (Fin p' → ℝ)) : D.cl x ∈ D.box := by
  refine ⟨⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩, ?_⟩
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩

theorem cl_of_mem {x : ℝ × (Fin p' → ℝ)} (hx : x ∈ D.box) : D.cl x = x := by
  obtain ⟨⟨h1, h2⟩, h3⟩ := hx
  refine Prod.ext (by simp [cl, min_eq_left h2, max_eq_right h1]) (funext fun i => ?_)
  exact clampS_of_abs_le (by rw [← Real.norm_eq_abs]; exact (norm_le_pi_norm _ i).trans h3)

/-- Off the box, the clamp lands on its boundary. -/
theorem cl_boundary (hT : 0 ≤ D.T) {x : ℝ × (Fin p' → ℝ)} (hx : x ∉ D.box) :
    (D.cl x).1 = -D.T ∨ (D.cl x).1 = 1 + D.T ∨ ‖(D.cl x).2‖ = 1 := by
  by_cases h1 : x.1 ∈ Icc (-D.T) (1 + D.T)
  · have h2 : 1 < ‖x.2‖ := by
      by_contra h; exact hx ⟨h1, not_lt.1 h⟩
    right; right
    refine le_antisymm (cl_mem hT x).2 ?_
    obtain ⟨i, hi⟩ : ∃ i, 1 < |x.2 i| := by
      by_contra hc
      simp only [not_exists, not_lt] at hc
      exact absurd ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by
        rw [Real.norm_eq_abs]; exact hc i) (not_le.2 h2)
    refine le_trans ?_ (norm_le_pi_norm (D.cl x).2 i)
    rw [Real.norm_eq_abs]
    simp only [cl, clampS]
    rcases lt_abs.1 hi with h | h
    · rw [min_eq_right h.le, max_eq_right (by norm_num)]; norm_num
    · rw [min_eq_left (by linarith), max_eq_left (by linarith)]; norm_num
  · rw [mem_Icc, not_and_or, not_le, not_le] at h1
    rcases h1 with h | h
    · left; simp only [cl]; rw [max_eq_left ((min_le_left _ _).trans h.le)]
    · right; left; simp only [cl]; rw [min_eq_right h.le, max_eq_right (by linarith)]

variable {X Y : Fin d → ℝ} (hD : D.Good X Y)
include hD

theorem corr_eq_zero {x : ℝ × (Fin p' → ℝ)} (hx : x ∉ D.box) : D.corr x = 0 := by
  have hT := hD.hT.le
  rw [corr, sub_eq_zero]
  have hm := cl_mem hT x
  rcases cl_boundary hT hx with h | h | h
  · rw [h]; exact Q_left hD hm.2
  · rw [h]; exact Q_right hD hm.2
  · exact Q_of_norm_eq_one hD hm.1 h

omit hD in
theorem F'_of_mem (hM : D.M.det ≠ 0) (hε₁ : D.ε₁ ≠ 0) {u : Fin (p' + 1) → ℝ}
    (hu : D.ψinv u ∈ D.box) : D.F' u = D.Q (D.ψinv u).1 (D.ψinv u).2 := by
  rw [F', corr, cl_of_mem hu, ψ_ψinv hM hε₁]
  abel

theorem F'_of_not_mem {u : Fin (p' + 1) → ℝ} (hu : D.ψinv u ∉ D.box) : D.F' u = D.F u := by
  rw [F', corr_eq_zero hD hu, add_zero]

/-- **The new sheet.** -/
theorem exists_sheet {q : ℕ} {h : (Fin d → ℝ) → ℝ} {G : (Fin q → ℝ) → Fin d → ℝ}
    (hM : D.M.det ≠ 0) (hε₁ : 0 < D.ε₁)
    (hF : TauCeti.IsPiecewiseAffineOn D.F (unitCube (p' + 1)))
    (hβ : TauCeti.IsPiecewiseAffineOn D.β (Icc 0 1))
    (hbox : ∀ x ∈ D.box, D.ψ x.1 x.2 ∈ unitCube (p' + 1) ∧ h (D.F (D.ψ x.1 x.2)) < 0)
    (hQh : ∀ x ∈ D.box, h (D.Q x.1 x.2) ≤ 0)
    (hQG : ∀ x ∈ D.box, ∀ v ∈ unitCube q, h (G v) ≤ 0 → D.Q x.1 x.2 ≠ G v)
    (hmeet : ∀ u ∈ unitCube (p' + 1), h (D.F u) ≤ 0 → ∀ v ∈ unitCube q, h (G v) ≤ 0 →
      D.F u = G v → u = D.ψ 0 0 ∨ u = D.ψ 1 0) :
    ∃ F' : (Fin (p' + 1) → ℝ) → Fin d → ℝ,
      TauCeti.IsPiecewiseAffineOn F' {u | u ∈ unitCube (p' + 1) ∧ h (D.F u) ≤ 0} ∧
      (∀ u ∈ unitCube (p' + 1), h (D.F u) = 0 → F' u = D.F u) ∧
      (∀ u ∈ unitCube (p' + 1), h (D.F u) ≤ 0 → h (F' u) ≤ 0) ∧
      (∀ u ∈ unitCube (p' + 1), h (D.F u) ≤ 0 → ∀ v ∈ unitCube q, h (G v) ≤ 0 →
        F' u ≠ G v) := by
  have hε₁' := hε₁.ne'
  have hT := hD.hT.le
  refine ⟨D.F', ?_, fun u _ hu => ?_, fun u _ hu => ?_, fun u huc hu v hv hGv => ?_⟩
  · -- PL
    have hψc : ∀ x ∈ D.box, D.ψ x.1 x.2 ∈ unitCube (p' + 1) := fun x hx => (hbox x hx).1
    have hQ := isPL_Q hD hF hβ fun t ht y hy => hψc (t, y) ⟨ht, hy⟩
    have hcl : TauCeti.IsPiecewiseAffineOn D.cl univ := by
      refine TauCeti.IsPiecewiseAffineOn.prodMk ?_ (pl_pi fun i => ?_)
      · exact (TauCeti.isPiecewiseAffineOn_const _ _).max
          (pl_t.min (TauCeti.isPiecewiseAffineOn_const _ _))
      · exact (TauCeti.isPiecewiseAffineOn_const 1 _).clampS
          (TauCeti.isPiecewiseAffineOn_continuousAffineMap
            ((ContinuousLinearMap.proj i).comp
              (ContinuousLinearMap.snd ℝ ℝ (Fin p' → ℝ))).toContinuousAffineMap univ)
    have hFψ : TauCeti.IsPiecewiseAffineOn (fun x : ℝ × (Fin p' → ℝ) => D.F (D.ψ x.1 x.2))
        D.box := hF.comp ((pl_ψ (D := D) pl_t pl_y).mono (subset_univ _)) hψc
    have hcorr : TauCeti.IsPiecewiseAffineOn D.corr univ :=
      pl_vsub (hQ.comp hcl fun x _ => cl_mem hT x) (hFψ.comp hcl fun x _ => cl_mem hT x)
    have hinv : TauCeti.IsPiecewiseAffineOn D.ψinv univ := by
      have hv : TauCeti.IsPiecewiseAffineOn (fun u : Fin (p' + 1) → ℝ => D.M⁻¹ *ᵥ (u - D.uX))
          univ :=
        (pl_vsub (TauCeti.isPiecewiseAffineOn_continuousAffineMap
          (ContinuousLinearMap.id ℝ _).toContinuousAffineMap univ)
          (TauCeti.isPiecewiseAffineOn_vconst _ _)).clm_comp
          (LinearMap.toContinuousLinearMap (mulVecLin D.M⁻¹))
      refine TauCeti.IsPiecewiseAffineOn.prodMk (hv.clm_comp (ContinuousLinearMap.proj 0)) ?_
      exact pl_vsmul (pl_pi fun i => hv.clm_comp (ContinuousLinearMap.proj i.succ)) _
    have hsub : {u | u ∈ unitCube (p' + 1) ∧ h (D.F u) ≤ 0} ⊆ unitCube (p' + 1) :=
      fun u hu => hu.1
    exact (hF.mono hsub).vadd ((hcorr.comp hinv (mapsTo_univ _ _)).mono (subset_univ _))
  · -- unchanged where `h ∘ F = 0`
    refine F'_of_not_mem hD fun hin => ?_
    have := (hbox _ hin).2
    rw [ψ_ψinv hM hε₁'] at this
    linarith
  · by_cases hin : D.ψinv u ∈ D.box
    · rw [F'_of_mem hM hε₁' hin]; exact hQh _ hin
    · rw [F'_of_not_mem hD hin]; exact hu
  · by_cases hin : D.ψinv u ∈ D.box
    · rw [F'_of_mem hM hε₁' hin]; exact hQG _ hin v hv hGv
    · rw [F'_of_not_mem hD hin]
      intro heq
      have h0 : (0 : ℝ) ∈ Icc (-D.T) (1 + D.T) := ⟨by linarith, by linarith⟩
      have h1 : (1 : ℝ) ∈ Icc (-D.T) (1 + D.T) := ⟨by linarith, by linarith⟩
      rcases hmeet u huc hu v hv hGv heq with rfl | rfl
      · exact hin (by rw [ψinv_ψ hM hε₁']; exact ⟨h0, by simp⟩)
      · exact hin (by rw [ψinv_ψ hM hε₁']; exact ⟨h1, by simp⟩)

end Data

end Box

end AdmissiblePrescribable

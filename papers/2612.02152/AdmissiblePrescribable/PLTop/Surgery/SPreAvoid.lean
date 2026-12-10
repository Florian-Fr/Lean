module

public import AdmissiblePrescribable.PLTop.Surgery.SPreSetup
public import AdmissiblePrescribable.PLTop.Whitney.Choices
public import AdmissiblePrescribable.PLTop.Whitney.Proof

@[expose] public section

/-!
# The instantiation: the scale facts of the avoidance bundle (C1♭)

For `Pre.data A` (`A` admissible, so `ε₁ ∈ (0, ε₀]`): `0 < ε₁`; `|z₀| ≤ εc` on the box;
`τ > 0 ⇒ D = 1`; `τ ≤ cc · (1/4 − ρ₁)⁺`; `0 ≤ τ ≤ T/2`.
-/

noncomputable section

open Set Metric Matrix

namespace AdmissiblePrescribable

namespace SBox

namespace Pre

variable {k nN q d p : ℕ} (P : Pre k nN q d p)

theorem τ_nonneg {A : Params k q d} (hA : Params.Ok P A) (m : Fin k → ℝ) : 0 ≤ (P.data A).τ m :=
  τfun_nonneg (by linarith [P.hT]) (div_nonneg (by linarith [P.hT]) hA.hr.1.le) m

theorem τ_le (A : Params k q d) (m : Fin k → ℝ) : (P.data A).τ m ≤ P.T / 2 :=
  τfun_le m

theorem τD {A : Params k q d} (hA : Params.Ok P A) (m : Fin k → ℝ) (h : 0 < (P.data A).τ m) :
    (P.data A).D m = 1 :=
  D_of_tau_pos (by linarith [P.hT])
    (by rw [Pi.norm_single, Real.norm_of_nonneg (by norm_num)]; linarith [hA.hr.2]) h

theorem τcc (A : Params k q d) (m : Fin k → ℝ) :
    (P.data A).τ m ≤ (P.data A).cc * max 0 (1 / 4 - (P.data A).ρ₁) := by
  have h := P.τ_le A m
  show _ ≤ 8 * P.T * max 0 (1 / 4 - 1 / 8)
  rw [max_eq_right (by norm_num)]
  linarith [P.hT]

theorem dep_mem (A : Params k q d) {t : ℝ} (ht : t ∈ Icc (-P.T) (1 + P.T)) :
    (P.data A).dep t ∈ Icc (-P.T) P.μ := by
  show min t (min P.μ (1 - t)) ∈ _
  have := P.μ_le_T
  have := P.μ_pos
  constructor
  · exact le_min ht.1 (le_min (by linarith) (by linarith [ht.2]))
  · exact (min_le_right _ _).trans (min_le_left _ _)

theorem abs_z0_le {A : Params k q d} (hA : Params.Ok P A) {t : ℝ} (ht : t ∈ Icc (-P.T) (1 + P.T))
    (m : Fin k → ℝ) {ρ : ℝ} : |(P.data A).z0 t m ρ| ≤ P.εc := by
  have hd := P.dep_mem A ht
  have hτ := P.τ_le A m
  have hcc : 0 ≤ (P.data A).cc := by show (0 : ℝ) ≤ 8 * P.T; linarith [P.hT]
  set M := max 0 (min ((P.data A).τ m - (P.data A).cc * max 0 (ρ - (P.data A).ρ₁))
    (min ((P.data A).κ' * max 0 (t + 2 * (P.data A).a))
      ((P.data A).κ' * max 0 (1 + 2 * (P.data A).a - t)))) with hM
  have hM0 : 0 ≤ M := le_max_left _ _
  have hM1 : M ≤ P.T / 2 := by
    refine max_le (by linarith [P.hT]) ((min_le_left _ _).trans ?_)
    have := mul_nonneg hcc (le_max_left 0 (ρ - (P.data A).ρ₁))
    linarith
  have hz : (P.data A).z0 t m ρ = -(P.data A).dep t + A.lam * M := rfl
  have hl := hA.hlam
  have hLM0 : 0 ≤ A.lam * M := mul_nonneg (by linarith [hl.1]) hM0
  have hLM1 : A.lam * M ≤ P.T := by nlinarith [hl.2]
  rw [hz, abs_le]
  have := P.hTεc; have := P.μ_le_T; have := P.hT
  constructor <;> linarith [hd.1, hd.2]

variable {P}

/-- The chart moves by `O(ε₁)` off the core. -/
theorem norm_Ψ_sub_le {CB : ℝ} (hCB0 : 0 ≤ CB) (hCB : ∀ v, ‖P.B *ᵥ v‖ ≤ CB * ‖v‖) {ε₁ : ℝ}
    (hε : ε₁ ∈ Ioc 0 P.ε₀) (t : ℝ) {m m' : Fin k → ℝ} {z z' : Fin nN → ℝ} (hm : ‖m‖ ≤ 1)
    (hz : ‖z‖ ≤ 1) (hm' : ‖m'‖ ≤ 1) (hz' : ‖z'‖ ≤ 1) :
    ‖P.Ψ ε₁ (t, m, z) - P.Ψ ε₁ (t, m', z')‖ ≤ CB * (2 * |P.Ktw| * ε₁ + 2 * ε₁) := by
  set y := SChart.pack P.hp rfl ε₁ (t, m, z)
  set y' := SChart.pack P.hp rfl ε₁ (t, m', z')
  have hy : ‖y - Shear.ι P.hp t 0‖ ≤ ε₁ :=
    (GBase.norm_ι_sub_le P.hp t _).trans (SBox.Pre.smul_catV_norm hε.1 hm hz)
  have hy' : ‖y' - Shear.ι P.hp t 0‖ ≤ ε₁ :=
    (GBase.norm_ι_sub_le P.hp t _).trans (SBox.Pre.smul_catV_norm hε.1 hm' hz')
  have hd := P.hΦdisp ε₁ hε y
  have hd' := P.hΦdisp ε₁ hε y'
  have hK : P.Ktw * ε₁ ≤ |P.Ktw| * ε₁ := mul_le_mul_of_nonneg_right (le_abs_self _) hε.1.le
  have e1 : P.Ψ ε₁ (t, m, z) - P.Ψ ε₁ (t, m', z') = P.B *ᵥ (P.Φ ε₁ y - P.Φ ε₁ y') := by
    simp only [Ψ, SChart.fbox, mulVec_sub]; abel
  rw [e1]
  refine (hCB _).trans (mul_le_mul_of_nonneg_left ?_ hCB0)
  have e2 : P.Φ ε₁ y - P.Φ ε₁ y' = (P.Φ ε₁ y - y) - (P.Φ ε₁ y' - y') +
      ((y - Shear.ι P.hp t 0) - (y' - Shear.ι P.hp t 0)) := by abel
  rw [e2]
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add (norm_sub_le _ _) (norm_sub_le _ _)).trans ?_
  linarith

/-- **The `M`-offsets and the transverse part are small** (the bounds `Lo`, `Ly` of
`Data.Avoid`). -/
theorem exists_offsets {η : ℝ} (hη : 0 < η) :
    ∃ ε' > 0, ∀ A' : Params k q d, Params.Ok P A' → A'.ε₁ ≤ ε' →
      ∀ t ∈ Icc (-P.T) (1 + P.T), ∀ m : Fin k → ℝ, ‖m‖ ≤ 1 → ∀ z : Fin nN → ℝ, ‖z‖ ≤ 1 →
        ‖(P.data A').oA t m‖ ≤ η ∧ ‖(P.data A').oB t m‖ ≤ η ∧
          ‖(P.data A').yv t m z‖ ≤ η ∧ ‖(P.data A').Fψ t m z - (P.data A').α t m‖ ≤ η := by
  have hFc : ContinuousOn P.F (unitCube p) := P.hFpl.continuousOn
  have hGc : ContinuousOn P.G (unitCube q) := P.hGpl.continuousOn
  obtain ⟨δF, hδF, hFu⟩ := exists_unif (isCompact_unitCube p) hFc (show 0 < η / 2 by positivity)
  obtain ⟨δG, hδG, hGu⟩ := exists_unif (isCompact_unitCube q) hGc (show 0 < η / 2 by positivity)
  obtain ⟨CB, hCB0, hCB⟩ := exists_mulVec_bound P.B
  obtain ⟨CS, hCS0, hCS⟩ := P.S.exists_disp_bound P.hab
  obtain ⟨L, hL0, hL⟩ := P.S.exists_disp_lip P.hab
  obtain ⟨Lπ, hLπ0, hLπ⟩ := exists_pathParam_lip P.vX P.cg P.vY
  set Ab := CB * (2 * |P.Ktw| + 2) with hAb
  obtain ⟨ε', hε', hε'l⟩ := exists_small [δF / (Ab + 1), δG / (2 * P.KG + 1),
    η / (2 * (CS + 1)), η / (2 * (P.εc * L * Lπ * 2 * (|P.KG| + 1) + 1))]
    (by simp only [List.mem_cons, List.not_mem_nil, or_false]
        have := P.hεc
        rintro x (rfl | rfl | rfl | rfl) <;> first | positivity | exact div_pos hδG (by
          linarith [P.hKG0]))
  refine ⟨ε', hε', fun A' hA' hε₁' t ht m hm₀ z hz => ?_⟩
  set ε₁ := A'.ε₁ with hε₁def
  have hε := hA'.hε
  have hε₁ := hε.1
  have hm : ‖A'.R *ᵥ m‖ ≤ 1 := (hA'.hR m).trans hm₀
  have h0 : A'.R *ᵥ (0 : Fin k → ℝ) = 0 := mulVec_zero _
  have hlt : ∀ x ∈ [δF / (Ab + 1), δG / (2 * P.KG + 1), η / (2 * (CS + 1)),
      η / (2 * (P.εc * L * Lπ * 2 * (|P.KG| + 1) + 1))], ε₁ < x :=
    fun x hx => lt_of_le_of_lt hε₁' (hε'l x hx)
  have hbox : ∀ m' : Fin k → ℝ, ‖m'‖ ≤ 1 → ∀ z' : Fin nN → ℝ, ‖z'‖ ≤ 1 →
      P.Ψ ε₁ (t, m', z') ∈ unitCube p := fun m' hm' z' hz' =>
    interior_subset (P.hbox ε₁ hε (t, m', z') ⟨ht, hm', hz'⟩).1
  have hΨsmall : ∀ m' : Fin k → ℝ, ‖m'‖ ≤ 1 → ∀ z' : Fin nN → ℝ, ‖z'‖ ≤ 1 →
      ∀ m'' : Fin k → ℝ, ‖m''‖ ≤ 1 → ∀ z'' : Fin nN → ℝ, ‖z''‖ ≤ 1 →
      dist (P.F (P.Ψ ε₁ (t, m', z'))) (P.F (P.Ψ ε₁ (t, m'', z''))) < η / 2 := by
    intro m' hm' z' hz' m'' hm'' z'' hz''
    refine hFu _ (hbox m' hm' z' hz') _ (hbox m'' hm'' z'' hz'') ?_
    rw [dist_eq_norm]
    refine lt_of_le_of_lt (norm_Ψ_sub_le hCB0 hCB hε t hm' hz' hm'' hz'') ?_
    have h1 := hlt (δF / (Ab + 1)) (by simp)
    rw [lt_div_iff₀ (by positivity)] at h1
    have : CB * (2 * |P.Ktw| * ε₁ + 2 * ε₁) = Ab * ε₁ := by rw [hAb]; ring
    rw [this]; nlinarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- `oA`
    show ‖P.F (P.Ψ ε₁ (t, A'.R *ᵥ m, 0)) - P.F (P.Ψ ε₁ (t, A'.R *ᵥ 0, 0))‖ ≤ η
    rw [h0, ← dist_eq_norm]
    exact (hΨsmall _ hm 0 (by simp) _ (by simp) 0 (by simp)).le.trans (by linarith)
  · -- `oB`
    have hW : ∀ m' : Fin k → ℝ, ‖m'‖ ≤ 1 →
        dist (P.W ε₁ t m') (apexPath P.vX P.cg P.vY (P.sP t)) ≤ P.KG * ε₁ := fun m' hm' =>
      P.hΨGdist ε₁ hε _ _ (smul_catV0_norm hε.1 hm')
    have hWW : dist (P.W ε₁ t (A'.R *ᵥ m)) (P.W ε₁ t 0) ≤ 2 * P.KG * ε₁ := by
      have := dist_triangle_right (P.W ε₁ t (A'.R *ᵥ m)) (P.W ε₁ t 0) (apexPath P.vX P.cg P.vY (P.sP t))
      linarith [hW _ hm, hW 0 (by simp)]
    have hWc : ∀ m' : Fin k → ℝ, ‖m'‖ ≤ 1 → P.W ε₁ t m' ∈ unitCube q := fun m' hm' =>
      (P.htube _ (W_mem_tube hε t hm')).1
    have hG2 : dist (P.G (P.W ε₁ t (A'.R *ᵥ m))) (P.G (P.W ε₁ t 0)) < η / 2 := by
      refine hGu _ (hWc _ hm) _ (hWc _ (by simp)) (lt_of_le_of_lt hWW ?_)
      have h1 := hlt _ (by simp : δG / (2 * P.KG + 1) ∈ _)
      rw [lt_div_iff₀ (by linarith [P.hKG0])] at h1
      nlinarith [P.hKG0]
    set a : Fin (nN + 1) → ℝ := Fin.cons (-(P.data A').dep t / P.εc) 0
    have hD2 : ‖P.εc • P.S.disp (P.π (P.W ε₁ t (A'.R *ᵥ m))) a - P.εc • P.S.disp (P.π (P.W ε₁ t 0)) a‖ ≤
        η / 2 := by
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg P.hεc.le]
      have h1 := hL (P.π (P.W ε₁ t (A'.R *ᵥ m))) (P.π (P.W ε₁ t 0)) a
      have h2 : |P.π (P.W ε₁ t (A'.R *ᵥ m)) - P.π (P.W ε₁ t 0)| ≤ Lπ * (2 * P.KG * ε₁) := by
        refine (hLπ _ _).trans (mul_le_mul_of_nonneg_left ?_ hLπ0)
        rw [← dist_eq_norm]; exact hWW
      have h3 := hlt _ (by simp : η / (2 * (P.εc * L * Lπ * 2 * (|P.KG| + 1) + 1)) ∈ _)
      have hεcL : 0 ≤ P.εc * L * Lπ := by have := P.hεc.le; positivity
      rw [lt_div_iff₀ (by positivity)] at h3
      have hKabs : P.KG ≤ |P.KG| + 1 := by linarith [le_abs_self P.KG]
      calc P.εc * ‖P.S.disp (P.π (P.W ε₁ t (A'.R *ᵥ m))) a - P.S.disp (P.π (P.W ε₁ t 0)) a‖
          ≤ P.εc * (L * (Lπ * (2 * P.KG * ε₁))) :=
            mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 hL0)) P.hεc.le
        _ = (P.εc * L * Lπ) * 2 * P.KG * ε₁ := by ring
        _ ≤ (P.εc * L * Lπ) * 2 * (|P.KG| + 1) * ε₁ := by
            have := mul_le_mul_of_nonneg_left hKabs (by positivity : 0 ≤ P.εc * L * Lπ * 2)
            nlinarith
        _ ≤ η / 2 := by nlinarith
    show ‖(P.G (P.W ε₁ t (A'.R *ᵥ m)) + P.εc • P.S.disp (P.π (P.W ε₁ t (A'.R *ᵥ m))) a) -
        (P.G (P.W ε₁ t (A'.R *ᵥ 0)) + P.εc • P.S.disp (P.π (P.W ε₁ t (A'.R *ᵥ 0))) a)‖ ≤ η
    rw [h0]
    have e : (P.G (P.W ε₁ t (A'.R *ᵥ m)) + P.εc • P.S.disp (P.π (P.W ε₁ t (A'.R *ᵥ m))) a) -
        (P.G (P.W ε₁ t 0) + P.εc • P.S.disp (P.π (P.W ε₁ t 0)) a) =
        (P.G (P.W ε₁ t (A'.R *ᵥ m)) - P.G (P.W ε₁ t 0)) +
          (P.εc • P.S.disp (P.π (P.W ε₁ t (A'.R *ᵥ m))) a - P.εc • P.S.disp (P.π (P.W ε₁ t 0)) a) := by
      abel
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [← dist_eq_norm]
    linarith
  · -- `yv`
    have hl : 0 ≤ (P.data A').D m := (Dfun_mem m).1
    have hg := (norm_gy_le hl hz).trans hz
    have hg' := (norm_sub_gy_le hl hz).trans hz
    show ‖P.F (P.Ψ ε₁ (t, A'.R *ᵥ m, gy ((P.data A').D m) z)) - P.F (P.Ψ ε₁ (t, A'.R *ᵥ m, 0)) +
      P.εc • P.S.disp (P.π (P.Ws A' t m ‖z‖))
        (Fin.cons 0 ((ε₁ / P.εc) • (z - gy ((P.data A').D m) z)))‖ ≤ η
    refine (norm_add_le _ _).trans ?_
    have h1 := (hΨsmall _ hm _ hg _ hm 0 (by simp)).le
    rw [dist_eq_norm] at h1
    have hv : ∀ i, |(Fin.cons 0 ((ε₁ / P.εc) • (z - gy ((P.data A').D m) z)) :
        Fin (nN + 1) → ℝ) i| ≤ 1 :=
      Box.abs_cons_le (by simp) (norm_scale_le hε hg')
    have h2 := hCS (P.π (P.Ws A' t m ‖z‖)) _ hv
    have hnorm : ‖(Fin.cons 0 ((ε₁ / P.εc) • (z - gy ((P.data A').D m) z)) :
        Fin (nN + 1) → ℝ)‖ ≤ ε₁ / P.εc := by
      have hq : 0 ≤ ε₁ / P.εc := div_nonneg hε.1.le P.hεc.le
      refine Box.norm_cons_le (by simpa using hq) ?_
      rw [norm_smul, Real.norm_of_nonneg (by have := P.hεc; positivity)]
      exact mul_le_of_le_one_right (by have := P.hεc; positivity) hg'
    have h3 : ‖P.εc • P.S.disp (P.π (P.Ws A' t m ‖z‖))
        (Fin.cons 0 ((ε₁ / P.εc) • (z - gy ((P.data A').D m) z)))‖ ≤ CS * ε₁ := by
      rw [norm_smul, Real.norm_of_nonneg P.hεc.le]
      calc P.εc * ‖_‖ ≤ P.εc * (CS * (ε₁ / P.εc)) :=
            mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left hnorm hCS0))
              P.hεc.le
        _ = CS * ε₁ := by field_simp [P.hεc.ne']
    have h4 := hlt _ (by simp : η / (2 * (CS + 1)) ∈ _)
    rw [lt_div_iff₀ (by positivity)] at h4
    nlinarith
  · -- `Fψ - α`
    show ‖P.F (P.Ψ ε₁ (t, A'.R *ᵥ m, z)) - P.F (P.Ψ ε₁ (t, A'.R *ᵥ m, 0))‖ ≤ η
    rw [← dist_eq_norm]
    exact (hΨsmall _ hm _ hz _ hm 0 (by simp)).le.trans (by linarith)

end Pre

end SBox

end AdmissiblePrescribable

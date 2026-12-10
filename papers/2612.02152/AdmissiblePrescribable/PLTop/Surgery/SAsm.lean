module

public import AdmissiblePrescribable.PLTop.Surgery.SAsmNeg
public import AdmissiblePrescribable.PLTop.Surgery.Par.AsmApex
public import AdmissiblePrescribable.PLTop.Surgery.Par.AsmOff
public import AdmissiblePrescribable.PLTop.Surgery.Par.AsmDelta
public import AdmissiblePrescribable.PLTop.Surgery.Par.AsmClause6
public import AdmissiblePrescribable.PLTop.Surgery.Par.S9Late
public import AdmissiblePrescribable.PLTop.Surgery.Par.Clause3
public import AdmissiblePrescribable.PLTop.Surgery.SClause1
public import AdmissiblePrescribable.PLTop.Surgery.SPreBd
public import AdmissiblePrescribable.PLTop.Surgery.SPrePL
public import AdmissiblePrescribable.PLTop.Surgery.Par.S6Delta
public import AdmissiblePrescribable.PLTop.Surgery.Par.Clause6Setup
public import AdmissiblePrescribable.PLTop.Surgery.Par.IntOrPre
public import AdmissiblePrescribable.PLTop.Surgery.Par.AsmApexC6

@[expose] public section

/-!
# C1♭: `surgeryCone`

The assembly. From the hypotheses bundled as `H : ConeHyp d p q k` (`SAsmHyp`):
* `exists_pre_apex_c6` (`Par/AsmApexC6`, from `exists_pre_apex` in `Par/AsmApex`): the choices
  `P : Pre` with `P.Fits H`, clause-6 data `C6OK` and the apex `ApexOK`;
* the late-choice forms: `late_avoid` (avoidance, `SAsmAvoid`), `late_neg` (`h ∘ Q < 0` on the
  box, `SAsmNeg`), `late_delta` (the new ball `δ`, `Par/AsmDelta`), `late_clause6` (clause 6,
  `Par/AsmClause6`), `late_gp` (clause 3♭ on `P`, `Par/S9Late`) and `late_off` (clause 3♭ off
  `P`, `Par/AsmOff`).

`ConeHyp.concl` picks `ε₁`, then `(R, rτ)` (from `late_clause6`), then a residual shift
`v' = (v, (λ - 1) / εc)` (from `late_gp`) in a small ball, builds `A : Params` and
`P.setup A hA`, and assembles clauses 1–6.
-/

noncomputable section

open Set Filter Topology

namespace AdmissiblePrescribable

set_option maxHeartbeats 2000000 in
/-- **The assembly**: `SurgeryCone`'s conclusion for every bundle. -/
theorem ConeHyp.concl {d p q k : ℕ} (H : ConeHyp d p q k) : H.Concl := by
  classical
  obtain ⟨P, hP, hc6, c', δ, hc⟩ := SBox.Pre.exists_pre_apex_c6 H
  obtain ⟨VX, VY, hVX, hVY, hVXF, hVYF, hgX, hgY, hP2⟩ := hc6.h
  obtain ⟨e5, he5, h5⟩ := SBox.Pre.late_avoid hP hc
  obtain ⟨e1, he1, h1⟩ := SBox.Pre.late_neg hP hc
  obtain ⟨eD, heD, hD⟩ := SBox.Pre.late_delta hP hc
  obtain ⟨eE, heE, hE⟩ := SBox.Pre.late_clause6 hP hc hVX hVY hgX hgY hP2 hVXF hVYF
  obtain ⟨eG, heG, hG⟩ := SBox.Pre.late_off hP hc
  have hF := SBox.Pre.late_gp hP hc
  obtain ⟨ε₁, hε₁⟩ : ∃ ε₁, ε₁ = min (min e5 e1) (min (min eD eE) (min eG P.ε₀)) := ⟨_, rfl⟩
  have hε₁0 : 0 < ε₁ := by
    simp only [hε₁, lt_min_iff]; exact ⟨⟨he5, he1⟩, ⟨heD, heE⟩, heG, P.hε₀⟩
  have hle : ε₁ ≤ e5 ∧ ε₁ ≤ e1 ∧ ε₁ ≤ eD ∧ ε₁ ≤ eE ∧ ε₁ ≤ eG ∧ ε₁ ≤ P.ε₀ := by
    simp only [hε₁, min_le_iff, le_refl, true_or, or_true, and_self]
  obtain ⟨R, rτ, hRT, sE, hsE, hE'⟩ := hE ε₁ ⟨hε₁0, hle.2.2.2.1⟩
  obtain ⟨s5, hs5, h5'⟩ := h5 ε₁ ⟨hε₁0, hle.1⟩ R rτ hRT
  obtain ⟨s1, hs1, h1'⟩ := h1 ε₁ ⟨hε₁0, hle.2.1⟩ R rτ hRT
  obtain ⟨sD, hsD, hD'⟩ := hD ε₁ ⟨hε₁0, hle.2.2.1⟩ R rτ hRT
  obtain ⟨sG, hsG, hG'⟩ := hG ε₁ ⟨hε₁0, hle.2.2.2.2.1⟩ R rτ hRT
  obtain ⟨sF, hsF, hF'⟩ := hF ε₁ ⟨hε₁0, hle.2.2.2.2.2⟩ R rτ hRT
  obtain ⟨s, hs⟩ : ∃ s, s = min (min (min s5 s1) (min sD sE)) (min (min sG sF) (min P.ε₀ (1 / 4))) :=
    ⟨_, rfl⟩
  have hs0 : 0 < s := by
    simp only [hs, lt_min_iff]
    exact ⟨⟨⟨hs5, hs1⟩, hsD, hsE⟩, ⟨hsG, hsF⟩, P.hε₀, by norm_num⟩
  have hsle : s ≤ s5 ∧ s ≤ s1 ∧ s ≤ sD ∧ s ≤ sE ∧ s ≤ sG ∧ s ≤ sF ∧ s ≤ P.ε₀ ∧ s ≤ 1 / 4 := by
    simp only [hs, min_le_iff, le_refl, true_or, or_true, and_self]
  have hO : IsOpen {v' : (Fin q → ℝ) × ℝ | ‖v'.1‖ < s ∧ |P.εc * v'.2| < s} :=
    (isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).inter
      (isOpen_lt (continuous_abs.comp (continuous_const.mul continuous_snd)) continuous_const)
  obtain ⟨v', ⟨hv1, hv2⟩, hv'⟩ := Clause3.exists_mem_of_eventually_residual hO
    ⟨0, by simp [hs0]⟩ hF'
  obtain ⟨A, hAdef⟩ : ∃ A : SBox.Pre.Params k q d, A = ⟨c', ε₁, v'.1, 1 + P.εc * v'.2, R, rτ⟩ :=
    ⟨_, rfl⟩
  have hl1 : |A.lam - 1| < s := by rw [hAdef]; simp only [add_sub_cancel_left]; exact hv2
  have hv : ‖A.v‖ < s := by rw [hAdef]; exact hv1
  have hAc : A.c = c' := by rw [hAdef]
  have hAε : A.ε₁ = ε₁ := by rw [hAdef]
  have hAR : A.R = R := by rw [hAdef]
  have hAr : A.rτ = rτ := by rw [hAdef]
  have hAv : A.v = v'.1 := by rw [hAdef]
  have hAl : A.lam = 1 + P.εc * v'.2 := by rw [hAdef]
  have hA : SBox.Pre.Params.Ok P A := by
    have hl := abs_lt.1 hl1
    have := hsle.2.2.2.2.2.2.2
    refine ⟨⟨?_, ?_⟩, (hv.trans_le hsle.2.2.2.2.2.2.1).le,
      ⟨by linarith [hl.1], by linarith [hl.2]⟩, ?_, ?_, ?_⟩ <;> rw [hAdef]
    exacts [hε₁0, hle.2.2.2.2.2, hRT.1, hRT.2.1, hRT.2.2]
  obtain ⟨Lo, Ly, g5⟩ := h5' A hA hAc hAε hAR hAr (hv.trans_le hsle.1) (hl1.trans_le hsle.1)
  have hS5 : P.S5Any A hA := ⟨Lo, Ly, δ, g5⟩
  have g1 := h1' A hA hAc hAε hAR hAr (hv.trans_le hsle.2.1) (hl1.trans_le hsle.2.1)
  obtain ⟨δ', g2, g4, gcov⟩ :=
    hD' A hA hAc hAε hAR hAr (hv.trans_le hsle.2.2.1) (hl1.trans_le hsle.2.2.1)
  have g6 := hE' A hA hAc hAε hAR hAr (hv.trans_le hsle.2.2.2.1) (hl1.trans_le hsle.2.2.2.1) hS5
  obtain ⟨gPpoly, gPsub, KO, gKc, gKsub, gcover, gdisj⟩ :=
    hG' A hA hAc hAε hAR hAr (hv.trans_le hsle.2.2.2.2.1) (hl1.trans_le hsle.2.2.2.2.1) hS5
  have g3 := hv' A hA hAc hAε hAR hAr hAv hAl (hv.trans_le hsle.2.2.2.2.2.1)
    (hl1.trans_le hsle.2.2.2.2.2.1)
  have hQpl := P.isPL_Q hA
  have hX0 := P.F'_near_uX hA (t₀ := 0) (Or.inl rfl)
  have hX1 := P.F'_near_uX hA (t₀ := 1) (Or.inr rfl)
  rw [zero_smul, add_zero] at hX0
  have hbd : (P.setup A hA).Hbd := fun x hx => P.hbd hA x hx
  have hQ' : TauCeti.IsPiecewiseAffineOn (fun x : ℝ × (Fin k → ℝ) × (Fin (d - q - 1) → ℝ) =>
      (P.setup A hA).D.Q x.1 x.2.1 x.2.2) (SBox.Data.box (P.setup A hA).tlo (P.setup A hA).thi) :=
    hQpl
  have g1' : ∀ x ∈ SBox.Data.box (P.setup A hA).tlo (P.setup A hA).thi,
      (P.setup A hA).h ((P.setup A hA).D.Q x.1 x.2.1 x.2.2) < 0 := g1
  have hX0' : ∀ᶠ u in 𝓝 P.uX, (P.setup A hA).F' u = (P.setup A hA).F u := hX0
  have hX1' : ∀ᶠ u in 𝓝 (P.uX + (1 : ℝ) • P.e), (P.setup A hA).F' u = (P.setup A hA).F u := hX1
  have c1 := SBox.Setup.clause1 hbd hQ' g1' hX0' hX1'
  have hF'c : ContinuousOn (P.setup A hA).F' (P.setup A hA).bF :=
    (SBox.Setup.isPL_F' hQ').continuousOn
  have c5 := (P.setup A hA).clause5 g5 hF'c δ' gcov
  have huY : H.uY = P.uX + (1 : ℝ) • P.e := by rw [one_smul, hP.e, hP.uX]; abel
  unfold ConeHyp.Concl ConeHyp.bF ConeHyp.bG
  rw [huY, ← hP.uX, ← hP.h, ← hP.F, ← hP.G, ← hP.X, ← hP.Y, ← hP.LFX, ← hP.LFY, ← hP.LGX,
    ← hP.LGY]
  exact ⟨(P.setup A hA).F', δ', c1, g2, ⟨(P.setup A hA).Pset (1 / 8), KO, gPpoly, gPsub, gKc, gKsub, gcover, gdisj, g3⟩,
    g4, c5, g6⟩

/-- **C1♭** (`SurgeryCone`). -/
theorem surgeryCone (d : ℕ) : SurgeryCone d :=
  surgeryCone_of_concl fun _ _ _ H => H.concl

end AdmissiblePrescribable

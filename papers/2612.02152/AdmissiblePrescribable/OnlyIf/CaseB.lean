module

public import AdmissiblePrescribable.OnlyIf.StaircaseComplex
public import TopComb.Basic.Continuity

@[expose] public section

/-!
# "Only if", Case B: `r` is not a prime power (Blueprint §7, Prop. 7.1)

The input (AKS) (`AKSStatement r`, Blueprint §7.0) is applied to the staircase complex
`𝒦 = stairFaces r N k₁` on the vertex set `U = Fin r → Fin (N + 1)` with the action
`tupMulAction` (`π • w = tupAct π w`). Lemma 6.2(a, f) are exactly its hypotheses. This gives an
`𝔖_r`-map `a : |𝒦| → (ℝ²)^r ∖ D_r(ℝ²)`, where `𝔖_r` acts on `ℝ^U` by
`(π • p)(u) = p(π⁻¹ • u) = p(tupAct π⁻¹ u)`; by `Theta_tupAct_apply` this is exactly how the
staircase coordinates transform, `Θ(π • A) = π • Θ(A)`. We put

`F(A, B) = ι₂₃ (h(A)) + ι₁ (∑_φ B_φ g(φ))`, with
`h(A) = ω₁(A) · pr (a (Θ(A) / ω₁(A)))` if `ω₁(A) > 0` and `h(A) = 0` otherwise.

* `embFirst`, `embSecondThird`: the coordinate embeddings `ι₁`, `ι₂₃` (needs `d ≥ 3`);
* `caseBg`, `caseBh`, `caseBMap`: the pieces of `F`;
* `Hocolim.exists_Theta_div_eq`: on `𝓗`, `Θ(A) / ω₁(A) = Θ(x)` with `x ∈ X_{N,k₁}`;
* `exists_srMap_caseB`: **Prop. 7.1**.
-/

noncomputable section

open Finset

namespace AdmissiblePrescribable
open TopComb

variable {r d N : ℕ}

/-- `ι₁ : W_r → W_r^{⊕d}`: the first coordinate (Blueprint Prop. 7.1, step 2). -/
def embFirst (hd : 3 ≤ d) : Fin 1 ↪ Fin d :=
  ⟨fun _ => ⟨0, by omega⟩, fun a b _ => Subsingleton.elim a b⟩

/-- `ι₂₃ : W_r^{⊕2} → W_r^{⊕d}`: the second and third coordinates (Blueprint Prop. 7.1,
step 2). -/
def embSecondThird (hd : 3 ≤ d) : Fin 2 ↪ Fin d :=
  ⟨fun k => ⟨k + 1, by omega⟩, fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩

theorem embSecondThird_ne_embFirst (hd : 3 ≤ d) (k : Fin 2) (k' : Fin 1) :
    embSecondThird hd k ≠ embFirst hd k' := by
  intro h
  have := congrArg Fin.val h
  simp [embSecondThird, embFirst] at this

/-- `∑_φ B_φ g(φ) ∈ W_r^{⊕1}`, with `g` from Lemma 6.4. -/
def caseBg (B : (Fin r → Fin (r + 1)) → ℝ) : Fin r → Fin 1 → ℝ :=
  ∑ φ, B φ • fun i (_ : Fin 1) => gvert φ i

theorem continuous_caseBg : Continuous (caseBg : ((Fin r → Fin (r + 1)) → ℝ) → _) :=
  continuous_finsetSum _ fun φ _ => (continuous_apply φ).smul continuous_const

theorem caseBg_mem_W (B : (Fin r → Fin (r + 1)) → ℝ) : caseBg B ∈ W r 1 :=
  sum_mem_W _ fun φ _ => smul_mem_W _ (mem_W_iff_forall.2 fun _ => sum_gvert φ)

theorem caseBg_qAct (π : Equiv.Perm (Fin r)) (B : (Fin r → Fin (r + 1)) → ℝ) :
    caseBg (qAct π B) = tupAct π (caseBg B) := by
  refine sum_qAct_smul π B fun φ => ?_
  funext i j
  simp only [gvert_tupAct, tupAct_apply]

/-- `h(A) = ω₁(A) · pr (a (Θ(A) / ω₁(A)))` if `ω₁(A) > 0`, and `0` otherwise (Blueprint
Prop. 7.1, step 2; the projection `pr` lands in `W_r^{⊕2}`). -/
def caseBh (a : ((Fin r → Fin (N + 1)) → ℝ) → Fin r → Fin 2 → ℝ)
    (A : Fin r → Fin (N + 1) → ℝ) : Fin r → Fin 2 → ℝ :=
  if 0 < omega1 A then omega1 A • pr (a fun w => Theta A w / omega1 A) else 0

theorem caseBh_mem_W (a : ((Fin r → Fin (N + 1)) → ℝ) → Fin r → Fin 2 → ℝ)
    (A : Fin r → Fin (N + 1) → ℝ) : caseBh a A ∈ W r 2 := by
  unfold caseBh
  split_ifs
  · exact smul_mem_W _ (pr_mem_W _)
  · exact zero_mem_W

/-- The map `F(A, B) = ι₂₃ (h(A)) + ι₁ (∑_φ B_φ g(φ))` of Blueprint Prop. 7.1. -/
def caseBMap (hd : 3 ≤ d) (a : ((Fin r → Fin (N + 1)) → ℝ) → Fin r → Fin 2 → ℝ)
    (p : (Fin r → Fin (N + 1) → ℝ) × ((Fin r → Fin (r + 1)) → ℝ)) : Fin r → Fin d → ℝ :=
  blockEmbed (embSecondThird hd) (caseBh a p.1) + blockEmbed (embFirst hd) (caseBg p.2)

/-- On `𝓗`, `ω₁(A) ≥ 0`. -/
theorem Hocolim.omega1_nonneg (hr : 1 ≤ r) {dd : Fin r → ℕ}
    {p : (Fin r → Fin (N + 1) → ℝ) × ((Fin r → Fin (r + 1)) → ℝ)} (hp : p ∈ Hocolim r N dd) :
    0 ≤ omega1 p.1 := by
  have h := (Hocolim.coords hr hp).2.1
  have hsum : omega1 p.1 + omega2 p.2 = 1 := hp.2.2
  linarith

/-- On `𝓗`, if `ω₁(A) > 0` then `Θ(A) / ω₁(A) = Θ(x)` for some `x ∈ X_{N,k₁}` (by Lemma 3.4 and
the homogeneity of `Θ`). -/
theorem Hocolim.exists_Theta_div_eq (hr : 1 ≤ r) {dd : Fin r → ℕ}
    {p : (Fin r → Fin (N + 1) → ℝ) × ((Fin r → Fin (r + 1)) → ℝ)} (hp : p ∈ Hocolim r N dd)
    (hpos : 0 < omega1 p.1) :
    ∃ x ∈ X r N (k1 dd), (fun w => Theta p.1 w / omega1 p.1) = Theta x := by
  obtain ⟨-, -, hA, -, -, -⟩ := Hocolim.coords hr hp
  have hsum : omega1 p.1 + omega2 p.2 = 1 := hp.2.2
  obtain ⟨x, hx, hpx⟩ := hA (by linarith)
  refine ⟨x, hx, funext fun w => ?_⟩
  have h1 : omega1 p.1 = 1 - omega2 p.2 := by linarith
  rw [h1, hpx, Theta_smul (by linarith) x w, mul_div_cancel_left₀ _ (by linarith)]

/-- **Proposition 7.1 (Case B).** If `r` is not a prime power, `d ≥ 3`, and (AKS_r) holds, then
there is an `𝔖_r`-map `𝓗 → W_r^{⊕d} ∖ {0}`. Here `N` is arbitrary. -/
theorem exists_srMap_caseB {r d N : ℕ} (hr : 2 ≤ r) (hd : 3 ≤ d) (dd : Fin r → ℕ)
    (hnpp : ¬ IsPrimePow r) (aks : AKSStatement r) :
    ∃ f : (Fin r → Fin (N + 1) → ℝ) × ((Fin r → Fin (r + 1)) → ℝ) → Fin r → Fin d → ℝ,
      IsSrMap hAct tupAct (Hocolim r N dd) (Wne r d) f := by
  classical
  have hr0 : 0 < r := by omega
  have hr1 : 1 ≤ r := by omega
  -- Step 1: (AKS) for the staircase complex, with `π • w = tupAct π w`.
  let _ : MulAction (Equiv.Perm (Fin r)) (Fin r → Fin (N + 1)) := tupMulAction
  obtain ⟨a, ha⟩ := aks hr hnpp (Fin r → Fin (N + 1)) (stairFaces r N (k1 dd))
    (fun c hc => hc.1) (fun c hc c' h hne => IsStairFace.mono hc h hne)
    (fun π c hc => IsStairFace.map hc π) (fun π c hc h => IsStairFace.eq_one_of_map_eq hc h)
  have hreal : ∀ x ∈ X r N (k1 dd), Theta x ∈ Realization (stairFaces r N (k1 dd)) :=
    fun x hx => Theta_mem_realization hr0 hx
  -- `a` is bounded on `Θ(X_{N,k₁})`, since `X_{N,k₁}` is compact.
  obtain ⟨C, hC⟩ := norm_le_of_isCompact_continuousOn (isCompact_X N (k1 dd))
    (g := fun x => pr (a (Theta x)))
    (continuous_pr.comp_continuousOn
      (ha.1.comp (continuous_pi fun w => continuous_Theta w).continuousOn hreal))
  -- Step 3: continuity of `h` on `𝓗`.
  have hcont : ContinuousOn (fun p : (Fin r → Fin (N + 1) → ℝ) × ((Fin r → Fin (r + 1)) → ℝ) =>
      caseBh a p.1) (Hocolim r N dd) := by
    have hg : ContinuousOn
        (fun p : (Fin r → Fin (N + 1) → ℝ) × ((Fin r → Fin (r + 1)) → ℝ) =>
          pr (a fun w => Theta p.1 w / omega1 p.1))
        {p | p ∈ Hocolim r N dd ∧ 0 < omega1 p.1} := by
      refine continuous_pr.comp_continuousOn (ha.1.comp ?_ ?_)
      · exact continuousOn_pi.2 fun w =>
          ((continuous_Theta w).comp continuous_fst).continuousOn.div
            (continuous_omega1.comp continuous_fst).continuousOn fun p hp => hp.2.ne'
      · intro p hp
        obtain ⟨x, hx, hq⟩ := Hocolim.exists_Theta_div_eq hr1 hp.1 hp.2
        have := hreal x hx
        rw [← hq] at this
        exact this
    have hb : ∀ p ∈ Hocolim r N dd, 0 < omega1 p.1 →
        ‖pr (a fun w => Theta p.1 w / omega1 p.1)‖ ≤ C := by
      intro p hp hpos
      obtain ⟨x, hx, hq⟩ := Hocolim.exists_Theta_div_eq hr1 hp hpos
      have := hC x hx
      rw [← hq] at this
      exact this
    have h := continuousOn_ite_pos_smul (X := Hocolim r N dd) (φ := fun p => omega1 p.1)
      (continuous_omega1.comp continuous_fst).continuousOn
      (fun p hp => Hocolim.omega1_nonneg hr1 hp) hg hb
    refine h.congr fun p _ => ?_
    simp only [caseBh]
  refine ⟨caseBMap hd a, ?_, ?_, ?_⟩
  · -- Continuity.
    exact ((continuous_blockEmbed _).comp_continuousOn hcont).add
      ((continuous_blockEmbed _).comp (continuous_caseBg.comp continuous_snd)).continuousOn
  · -- Step 5: no zeros.
    intro p hp
    refine ⟨add_mem_W (blockEmbed_mem_W _ (caseBh_mem_W a p.1))
      (blockEmbed_mem_W _ (caseBg_mem_W p.2)), fun h0 => ?_⟩
    obtain ⟨hh, hg⟩ := (blockEmbed_add_eq_zero_iff _ _ (embSecondThird_ne_embFirst hd)).1 h0
    rcases (Hocolim.omega1_nonneg hr1 hp).lt_or_eq with hpos | hzero
    · -- `ω₁(A) > 0`: the first summand is nonzero.
      unfold caseBh at hh
      rw [ite_eq_left hpos] at hh
      rcases smul_eq_zero.1 hh with h | h
      · exact hpos.ne' h
      · obtain ⟨x, hx, hq⟩ := Hocolim.exists_Theta_div_eq hr1 hp hpos
        have hmem := hreal x hx
        rw [← hq] at hmem
        exact ha.2.1 hmem (pr_eq_zero_iff.1 h)
    · -- `ω₁(A) = 0`: then `t = 1`, `B ∈ Y`, and the second summand is nonzero (Lemma 6.4(b)).
      obtain ⟨-, -, -, -, hB, -⟩ := Hocolim.coords hr1 hp
      have hsum : omega1 p.1 + omega2 p.2 = 1 := hp.2.2
      have ht : omega2 p.2 = 1 := by linarith
      obtain ⟨y, hy, hpy⟩ := hB (by rw [ht]; exact one_pos)
      rw [ht, one_smul] at hpy
      refine sum_smul_gvert_ne_zero_of_mem_Y hr0 hy (funext fun i => ?_)
      have := congrFun (congrFun hg i) 0
      rw [hpy] at this
      simpa [caseBg, Finset.sum_apply] using this
  · -- Step 4: equivariance.
    intro π p hp
    have hh : caseBh a (tupAct π p.1) = tupAct π (caseBh a p.1) := by
      unfold caseBh
      rw [omega1_tupAct]
      split_ifs with hpos
      · obtain ⟨x, hx, hq⟩ := Hocolim.exists_Theta_div_eq hr1 hp hpos
        have hmem := hreal x hx
        rw [← hq] at hmem
        have key : (fun w => Theta (tupAct π p.1) w / omega1 p.1) =
            (fun π q u => q (π⁻¹ • u)) π (fun w => Theta p.1 w / omega1 p.1) := by
          funext u
          show Theta (tupAct π p.1) u / omega1 p.1 = Theta p.1 (tupAct π⁻¹ u) / omega1 p.1
          rw [Theta_tupAct_apply]
        rw [key, ha.2.2 π _ hmem, pr_tupAct, tupAct_smul]
      · rfl
    simp only [caseBMap, hAct]
    rw [hh, caseBg_qAct, blockEmbed_tupAct, blockEmbed_tupAct, tupAct_add]

end AdmissiblePrescribable

end

module

public import AdmissiblePrescribable.If.ToHocolim
public import TopComb.Spaces.JoinLift
public import TopComb.Spaces.Constraint
public import TopComb.Basic.Average
public import AdmissiblePrescribable.Spaces.Model

@[expose] public section

/-!
# The "if" direction (Blueprint Prop. 8.5)

If `r` is a prime power and `∑ d̂_i ≥ (r - 1)d`, then (OZ) rules out an `𝔖_r`-map
`𝓗 → W_r^{⊕d} ∖ 0`. Given one, `F`, we build in turn:
1. `g = F ∘ Ψ : Π^{d'}_{N'} → W_r^{⊕d} ∖ 0` (Prop. 8.1);
2. `L : Σ^{d'}_{N'} → W_r^{⊕(d+1)} ∖ 0` (Prop. 8.2);
3. an equivariant extension `Ē : J_{N'} → W_r^{⊕(d+1)}` of `L` (Lemma 8.4);
4. the constraint map `Φ : J_{N'} → W_r` (Prop. 8.3);
5. `H = (Ē, Φ) : J_{N'} → W_r^{⊕(d+2)} ∖ 0`, contradicting (OZ) for `D = d + 1`.

`lemma_8_2` is [paper, Lemma 8.2] in full: the constraint map `Φ` of the library
(`exists_constraint_map`, `TopComb/Spaces/Constraint.lean`) has `Φ⁻¹(0) = Σ^{d'}_{N'}`.
-/

noncomputable section

open Finset

namespace AdmissiblePrescribable
open TopComb

variable {r : ℕ}

/-- Steps 2–5 of **Proposition 8.5**: if `r` is a prime power, (OZ_{r,d+1}) rules out an
`𝔖_r`-map `Π^{d'}_{N'} → W_r^{⊕d} ∖ 0`, where `N' = (r - 1)(d + 2)` and
`d' = lower r ((r - 1) d)` is the balanced tuple with sum `(r - 1)d`. This is the core of the
proof of the balanced AP-conjecture [paper, Thm. 8.1]. -/
theorem not_exists_srMap_PiSet_lower {d : ℕ} (hr : 2 ≤ r) (hpp : IsPrimePow r)
    (oz : OzaydinStatement r (d + 1)) :
    ¬ ∃ g, IsSrMap tupAct tupAct (PiSet r ((r - 1) * (d + 2)) (lower r ((r - 1) * d)))
      (Wne r d) g := by
  rintro ⟨g, hg⟩
  -- Step 2: the deleted-join lift (Prop. 8.2).
  obtain ⟨L, hL⟩ := exists_srMap_Sigma_of_Pi (by omega) hg
  -- Step 3: equivariant extension to `J_{N'}` (Lemma 8.4).
  obtain ⟨E, hEc, hEW, hEeq, hEL⟩ := exists_equivariant_extension isAct_tupAct continuous_tupAct
    (isClosed_SigmaSet _ _) (fun γ _ hz => tupAct_mem_SigmaSet γ hz)
    (hL.mono subset_rfl fun _ hy => hy.1)
  -- Step 4: the constraint map (Prop. 8.3).
  obtain ⟨Φ, hΦ, hΦ0⟩ := exists_constraint_map (d := d) hr
  -- Step 5: `H = (Ē, Φ)` contradicts (OZ_{r,d+1}).
  have oz' : ¬ ∃ H : (Fin r → Fin ((r - 1) * (d + 2) + 1) → ℝ) → Fin r → Fin (d + 1 + 1) → ℝ,
      IsSrMap tupAct tupAct (J r ((r - 1) * (d + 2))) (SW r (d + 1 + 1)) H := oz hpp
  refine oz' (exists_srMap_SW_iff.2 ⟨fun z => pairW (E z) (Φ z), ?_, ?_, ?_⟩)
  · exact continuous_pairW.comp_continuousOn (hEc.continuousOn.prodMk hΦ.continuousOn)
  · intro z hz
    refine ⟨pairW_mem_W (hEW z) (hΦ.mapsTo hz), fun h0 => ?_⟩
    obtain ⟨hE0, hΦz⟩ := pairW_eq_zero_iff.1 h0
    have hzS := hΦ0 z hz hΦz
    exact (hL.mapsTo hzS).2 ((hEL z hzS).symm.trans hE0)
  · intro π z hz
    change pairW (E (tupAct π z)) (Φ (tupAct π z)) = tupAct π (pairW (E z) (Φ z))
    rw [hEeq, hΦ.equivariant π hz, pairW_tupAct]

/-- **Proposition 8.5** ("if" direction). Let `r` be a prime power, `∑ d̂_i ≥ (r - 1)d`,
`N ≥ (r - 1)(d + 2)`, and assume (OZ_{r,d+1}). Then there is no `𝔖_r`-map
`𝓗 → W_r^{⊕d} ∖ 0`. -/
theorem not_exists_srMap_of_le_sum_dhat {d N : ℕ} (hr : 2 ≤ r) {dd : Fin r → ℕ}
    (hmono : Monotone dd) (hge : (r - 1) * d ≤ ∑ i, dhat dd i) (hN : (r - 1) * (d + 2) ≤ N)
    (hpp : IsPrimePow r) (oz : OzaydinStatement r (d + 1)) :
    ¬ ∃ F, IsSrMap hAct tupAct (Hocolim r N dd) (Wne r d) F := by
  rintro ⟨F, hF⟩
  -- Step 1: `g = F ∘ Ψ` (Prop. 8.1); then steps 2–5.
  obtain ⟨Ψ, hΨ⟩ := exists_srMap_Pi_to_Hocolim hr hmono hge hN
  exact not_exists_srMap_PiSet_lower hr hpp oz ⟨F ∘ Ψ, hF.comp hΨ⟩

/-- **Lemma 8.2** [paper], in full. With `N' = (r - 1)(d + 2)` and `d' = lower r ((r - 1) d)` (the
balanced tuple with sum `(r - 1)d`), there is an `𝔖_r`-map `Φ : J_{N'} → W_r` with
`Φ⁻¹(0) = Σ^{d'}_{N'}`. -/
theorem lemma_8_2 {r d : ℕ} (hr : 2 ≤ r) :
    ∃ Φ : (Fin r → Fin ((r - 1) * (d + 2) + 1) → ℝ) → Fin r → Fin 1 → ℝ,
      IsSrMap tupAct tupAct (J r ((r - 1) * (d + 2))) (W r 1) Φ ∧
      ∀ z ∈ J r ((r - 1) * (d + 2)),
        (Φ z = 0 ↔ z ∈ SigmaSet r ((r - 1) * (d + 2)) (lower r ((r - 1) * d))) :=
  ⟨_, Constraint.isSrMap_phi _ _, fun _ hz =>
    ⟨fun h0 => Constraint.mem_SigmaSet_of_phi_eq_zero hr hz h0,
      Constraint.phi_eq_zero_of_mem_SigmaSet⟩⟩

end AdmissiblePrescribable

end

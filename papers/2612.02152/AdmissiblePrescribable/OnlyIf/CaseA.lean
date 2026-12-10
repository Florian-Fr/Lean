module

public import AdmissiblePrescribable.OnlyIf.StaircaseComplex
public import AdmissiblePrescribable.LinAlg.GeneralPosition

@[expose] public section

/-!
# "Only if", Case A: `∑ d̂ᵢ < (r - 1) d` (Blueprint §6, Prop. 6.5)

We choose generic equivariant vertex values `f : U₀ → W_r^{⊕d}` on the staircase complex by
equivariant general position (Lemma 5.3) and put
`F(A, B) = ∑_w Θ(A)(w) f(w) + ∑_φ B_φ ĝ(φ)`, where `ĝ = ι₁ ∘ g` places the vertex values `g` of
Lemma 6.4 in the first coordinate. On `𝓗` the map `F` avoids `0` for dimension reasons.

* `ghatA d φ = ι₁ g(φ)` and its properties;
* `caseAMap f`: the map `F` of Prop. 6.5 (step 2);
* `Hocolim.supp_snd`: the support of the `Y`-part of a point of `𝓗` is a chain in `Q_{≺1̂}`;
* `exists_srMap_caseA`: **Prop. 6.5**.
-/

noncomputable section

open Finset

namespace AdmissiblePrescribable

variable {r d N : ℕ}

/-- `ĝ(φ) = ι₁ g(φ)`: the vertex value `g(φ) ∈ W_r` of Lemma 6.4, placed in the first coordinate
of `W_r^{⊕d}` (Blueprint Lemma 6.4). -/
def ghatA (d : ℕ) (φ : Fin r → Fin (r + 1)) : Fin r → Fin d → ℝ :=
  fun i j => if (j : ℕ) = 0 then gvert φ i else 0

theorem ghatA_tupAct (π : Equiv.Perm (Fin r)) (φ : Fin r → Fin (r + 1)) :
    ghatA d (tupAct π φ) = tupAct π (ghatA d φ) := by
  funext i j
  simp only [ghatA, gvert_tupAct, tupAct_apply]

theorem ghatA_mem_W (φ : Fin r → Fin (r + 1)) : ghatA d φ ∈ W r d := by
  rw [mem_W_iff_forall]
  intro j
  by_cases hj : (j : ℕ) = 0
  · simp only [ghatA, hj, ite_true]
    exact sum_gvert φ
  · simp [ghatA, hj]

/-- The map `F(A, B) = ∑_w Θ(A)(w) f(w) + ∑_φ B_φ ĝ(φ)` of Blueprint Prop. 6.5, step 2. -/
def caseAMap (f : (Fin r → Fin (N + 1)) → Fin r → Fin d → ℝ)
    (p : (Fin r → Fin (N + 1) → ℝ) × ((Fin r → Fin (r + 1)) → ℝ)) : Fin r → Fin d → ℝ :=
  ∑ w, Theta p.1 w • f w + ∑ φ, p.2 φ • ghatA d φ

theorem continuous_caseAMap (f : (Fin r → Fin (N + 1)) → Fin r → Fin d → ℝ) :
    Continuous (caseAMap f) :=
  (continuous_finsetSum _ fun w _ => ((continuous_Theta w).comp continuous_fst).smul
    continuous_const).add
    (continuous_finsetSum _ fun φ _ => ((continuous_apply φ).comp continuous_snd).smul
      continuous_const)

theorem caseAMap_hAct {f : (Fin r → Fin (N + 1)) → Fin r → Fin d → ℝ}
    (hf : ∀ π w, f (tupAct π w) = tupAct π (f w)) (π : Equiv.Perm (Fin r))
    (p : (Fin r → Fin (N + 1) → ℝ) × ((Fin r → Fin (r + 1)) → ℝ)) :
    caseAMap f (hAct π p) = tupAct π (caseAMap f p) := by
  simp only [caseAMap, hAct]
  rw [sum_Theta_tupAct_smul π p.1 (hf π), sum_qAct_smul π p.2 (ghatA_tupAct π), tupAct_add]

/-- For `(A, B) ∈ 𝓗`, the support of `B` is a chain in `Q_{≺1̂}` (it is empty if `B = 0`). -/
theorem Hocolim.supp_snd (hr : 1 ≤ r) {dd : Fin r → ℕ}
    {p : (Fin r → Fin (N + 1) → ℝ) × ((Fin r → Fin (r + 1)) → ℝ)} (hp : p ∈ Hocolim r N dd) :
    (∀ φ ∈ supp p.2, φ ∈ Qlt dd) ∧ ∀ φ ∈ supp p.2, ∀ ψ ∈ supp p.2, Pre φ ψ ∨ Pre ψ φ := by
  obtain ⟨ht0, -, -, -, hB, hB0⟩ := Hocolim.coords hr hp
  rcases ht0.lt_or_eq with ht | ht
  · obtain ⟨y, hy, hpy⟩ := hB ht
    have hs : supp p.2 = supp y := by
      rw [hpy, supp_smul ht.ne']
    rw [hs]
    exact ⟨fun φ hφ => hy.2.1 φ (mem_supp.1 hφ),
      fun φ hφ ψ hψ => hy.2.2.2 φ ψ (mem_supp.1 hφ) (mem_supp.1 hψ)⟩
  · rw [hB0 ht.symm, supp_zero]
    simp

/-- **Proposition 6.5 (Case A).** If `∑ᵢ d̂ᵢ < (r - 1) d`, there is an `𝔖_r`-map
`𝓗 → W_r^{⊕d} ∖ {0}`. Here `N` is arbitrary and `r ≥ 2`. -/
theorem exists_srMap_caseA {r d N : ℕ} (hr : 2 ≤ r) {dd : Fin r → ℕ}
    (hlt : ∑ i, dhat dd i < (r - 1) * d) :
    ∃ f : (Fin r → Fin (N + 1) → ℝ) × ((Fin r → Fin (r + 1)) → ℝ) → Fin r → Fin d → ℝ,
      IsSrMap hAct tupAct (Hocolim r N dd) (Wne r d) f := by
  classical
  have hr0 : 0 < r := by omega
  have hr1 : 1 ≤ r := by omega
  have hd : 0 < d := by
    rcases Nat.eq_zero_or_pos d with h | h
    · subst h
      simp at hlt
    · exact h
  rw [sum_dhat] at hlt
  -- Step 1: generic vertex values (Lemma 5.3) for the pairs `(c, L_τ)`.
  let ι := {q : Finset (Fin r → Fin (N + 1)) × Finset (Fin r → Fin (r + 1)) //
    IsStairFace (k1 dd) q.1 ∧ (∀ φ ∈ q.2, φ ∈ Qlt dd) ∧ ∀ φ ∈ q.2, ∀ ψ ∈ q.2, Pre φ ψ ∨ Pre ψ φ}
  let c : ι → Finset (Fin r → Fin (N + 1)) := fun q => q.1.1
  let L : ι → Submodule ℝ (Fin r → Fin d → ℝ) := fun q =>
    Submodule.span ℝ ((q.1.2.image (ghatA d) : Finset (Fin r → Fin d → ℝ)) :
      Set (Fin r → Fin d → ℝ))
  obtain ⟨f, hfeq, hfW, -, hfind⟩ := exists_perm_equivariant_linearIndepOn_mkQ (K := ℝ)
    (Wsub r d) (fun π y hy => mem_Wsub.2 (tupAct_mem_W π (mem_Wsub.1 hy))) (stairU0 r N)
    (fun π w hw => tupAct_mem_stairU0 π hw) (fun π w hw h => eq_one_of_tupAct_eq hw h) c L
    (fun q w hw => q.2.1.mem_stairU0 hw) (fun q w hw π h => q.2.1.tupAct_eq hw h)
    (fun q => by
      rw [finrank_Wsub hr1]
      have h1 : #(c q) ≤ r * k1 dd + 1 := q.2.1.card_le
      have h2 : Module.finrank ℝ (L q) ≤ #q.1.2 :=
        (finrank_span_finset_le_card _).trans card_image_le
      have h3 : #q.1.2 ≤ s dd := card_chain_le q.2.2.1 q.2.2.2
      omega)
  have hf : ∀ π w, f (tupAct π w) = tupAct π (f w) := fun π w => hfeq π w
  -- Step 2: the map.
  refine ⟨caseAMap f, IsSrMap.of_continuous (continuous_caseAMap f) ?_
    fun π p => caseAMap_hAct hf π p⟩
  -- Step 3: no zeros on `𝓗`.
  rintro ⟨A, B⟩ hp
  refine ⟨add_mem_W (sum_mem_W _ fun w _ => smul_mem_W _ (mem_Wsub.1 (hfW w)))
    (sum_mem_W _ fun φ _ => smul_mem_W _ (ghatA_mem_W φ)), fun h0 => ?_⟩
  have hτ := Hocolim.supp_snd hr1 hp
  obtain ⟨-, ht1, hA, hA1, hB, -⟩ := Hocolim.coords hr1 hp
  dsimp only at hτ ht1 hA hA1 hB h0
  rcases ht1.lt_or_eq with ht | ht
  · -- `t < 1`: the `Θ`-part is supported on a face `c`, the `Y`-part on a chain `τ`.
    obtain ⟨x, hx, rfl⟩ := hA ht
    have hc := Theta_mem_realization hr0 hx
    let q : ι := ⟨(supp (Theta x), supp B), hc.2.2, hτ.1, hτ.2⟩
    have hTheta : ∑ w, Theta ((1 - omega2 B) • x) w • f w =
        ∑ w ∈ supp (Theta x), ((1 - omega2 B) * Theta x w) • f w := by
      simp only [Theta_smul (sub_nonneg.2 ht.le)]
      exact (sum_subset (subset_univ _) fun w _ hw => by
        rw [notMem_supp.1 hw, mul_zero, zero_smul]).symm
    have hY : ∑ φ, B φ • ghatA d φ = ∑ φ ∈ supp B, B φ • ghatA d φ :=
      (sum_subset (subset_univ _) fun φ _ hφ => by rw [notMem_supp.1 hφ, zero_smul]).symm
    have hmem : ∑ w ∈ supp (Theta x), ((1 - omega2 B) * Theta x w) • f w ∈ L q := by
      have : ∑ w ∈ supp (Theta x), ((1 - omega2 B) * Theta x w) • f w =
          -∑ φ ∈ supp B, B φ • ghatA d φ := by
        rw [eq_neg_iff_add_eq_zero, ← hTheta, ← hY]
        exact h0
      rw [this]
      refine Submodule.neg_mem _ (Submodule.sum_mem _ fun φ hφ => Submodule.smul_mem _ _ ?_)
      exact Submodule.subset_span (mem_coe.2 (mem_image_of_mem _ hφ))
    have hzero := coeff_eq_zero_of_linearIndepOn_mkQ (hfind q)
      (a := fun w => (1 - omega2 B) * Theta x w) hmem
    obtain ⟨w, hw⟩ := hc.2.2.1
    rcases mul_eq_zero.1 (hzero w hw) with h | h
    · linarith
    · exact mem_supp.1 hw h
  · -- `t = 1`: `A = 0` and `B ∈ Y`, so `F(A, B) = ι₁ (∑ B_φ g(φ)) ≠ 0` by Lemma 6.4(b).
    have hA0 : A = 0 := hA1 ht
    obtain ⟨y, hy, hBy⟩ := hB (by rw [ht]; exact one_pos)
    rw [ht, one_smul] at hBy
    subst hA0 hBy
    refine sum_smul_gvert_ne_zero_of_mem_Y hr0 hy (funext fun i => ?_)
    have := congrFun (congrFun h0 i) ⟨0, hd⟩
    simpa [caseAMap, Theta_zero, ghatA, Finset.sum_apply] using this

end AdmissiblePrescribable

end

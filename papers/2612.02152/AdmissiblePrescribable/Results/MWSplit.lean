module

public import AdmissiblePrescribable.Results.Codim2
public import AdmissiblePrescribable.PLTop.Finger
public import AdmissiblePrescribable.PLTop.Disjunction

@[expose] public section

/-!
# Splitting `MWInput` by the dimension of the `r`-fold intersections

`MWInput r d` is the "if" direction of [paper, Thm. 4.3], which the paper cites from Skopenkov
[arXiv:1704.00143v5, Thm. 4.1]. Let `w = ∑ dᵢ - (r - 1)d`, the dimension of a generic `r`-fold
intersection `f(σ₁) ∩ ⋯ ∩ f(σ_r)`. Only the case `w > 0` needs that citation:

* `w < 0`: `exists_noCoincidence_of_sum_lt`. A general-position map (`PLApproxInput`) has no
  `r`-fold coincidences at all; the `𝔖_r`-map is not used.
* `w = 0`: `exists_noCoincidence_of_sum_eq`. In the range of `MWInput` every factor then has
  codimension `≥ 3` and `d ≥ 3r` (`mwRange_of_sum_eq`), so the statement is a case of the paper's
  own Theorem 1.6 (b) (`theorem_1_6_b`), after sorting `dd`.
* `w > 0`: `MWPosInput`, taken as a hypothesis.

`mwInput_of_parts` assembles `MWInput` from `PLApproxInput`, `ObstructionInput`,
`DifferenceCochainInput`, `GlobalDisjunctionStmt3` (the paper's Theorem 6.1 in codimension `≥ 3`)
and `MWPosInput`. So `MWInput` is a theorem from `MWPosInput`, the one input that stays a
hypothesis.

The paper's two explicit counterexamples to the topological AP-conjecture have `w = 0` and lie in
codimension `≥ 3`; `not_topAPConjecture_of_codim2_3_20` and `not_topAPConjecture_of_codim2_AKS_6_18`
prove them without `MWInput`, from `theorem_1_4_b_codim3`.

`GlobalDisjunctionStmt3` is a special case of Theorem 6.1 (`GlobalDisjunctionStmt.codim3`), which
is proved from the PL inputs C1♭, C4′, C5; `Results/Codim2Cited.lean` combines them
(`mwInput_of_codim2Inputs`, `not_topAPConjecture_3_20_cited`, `not_topAPConjecture_AKS_6_18_cited`).
All these inputs are proved; the final form is `Final.mwInput`, whose only hypothesis is
`MWPosInput`.
-/

noncomputable section

open Finset

namespace AdmissiblePrescribable

variable {r d N : ℕ}

/-! ### Permuting the dimension vector -/

/-- `Π_r^{dd}(K)` does not depend on the order of `dd`. -/
theorem PiK_tupAct_right (K : Cx N) (π : Equiv.Perm (Fin r)) (dd : Fin r → ℕ) :
    PiK K (tupAct π dd) = PiK K dd := by
  ext x
  simp only [PiK, PiSet, Set.mem_ofPred_eq, fits_tupAct_right_iff]

/-- Having no `r`-fold coincidences on faces of dimensions `≤ dᵢ` does not depend on the order
of `dd`. -/
theorem NoCoincidence.of_tupAct {K : Cx N} {dd : Fin r → ℕ}
    {f : (Fin (N + 1) → ℝ) → Fin d → ℝ} (π : Equiv.Perm (Fin r))
    (h : NoCoincidence K (tupAct π dd) f) : NoCoincidence K dd f := by
  intro σ hσ hK hm
  refine h (tupAct π σ)
    ⟨fun i => hσ.1 (π.symm i), fun i j hij => hσ.2 _ _ (π.symm.injective.ne hij)⟩
    (fun i => hK _) ?_
  obtain ⟨y, hy⟩ := hm
  exact ⟨y, fun i => hy _⟩

/-! ### Arithmetic of the range -/

/-- In the range of `MWInput`, `dᵢ ≤ d`. -/
theorem le_of_mwRange {a : ℕ} (h : (r + 1) * a + 3 ≤ r * d) : a ≤ d := by
  nlinarith

/-- **The case `w = 0` lies in codimension `≥ 3`.** If `(r+1)dᵢ + 3 ≤ rd` for all `i` and
`∑ dᵢ = (r-1)d`, then `d ≥ 3r` and `dᵢ ≤ d - 3`. Proof: `(r+1)(d - dᵢ) ≥ d + 3`, and
`∑ (d - dᵢ) = d`, so `(r+1)d ≥ r(d + 3)`. -/
theorem mwRange_of_sum_eq {dd : Fin r → ℕ} (hr : 2 ≤ r)
    (hdd : ∀ i, (r + 1) * dd i + 3 ≤ r * d) (hsum : ∑ i, dd i = (r - 1) * d) :
    3 * r ≤ d ∧ ∀ i, dd i + 3 ≤ d := by
  have hsumZ : (∑ i, (dd i : ℤ)) = ((r : ℤ) - 1) * d := by
    have := congrArg (fun n : ℕ => (n : ℤ)) hsum
    push_cast [Nat.cast_sub (show 1 ≤ r by omega)] at this
    exact this
  have hi : ∀ i, ((r : ℤ) + 1) * dd i + 3 ≤ r * d := fun i => by exact_mod_cast hdd i
  have htot := Finset.sum_le_sum fun i (_ : i ∈ (univ : Finset (Fin r))) => hi i
  simp only [sum_add_distrib, ← mul_sum, hsumZ, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul] at htot
  have h3r : (3 : ℤ) * r ≤ d := by nlinarith
  refine ⟨by exact_mod_cast h3r, fun i => ?_⟩
  have hrZ : (2 : ℤ) ≤ r := by exact_mod_cast hr
  have h1 := hi i
  have : (dd i : ℤ) + 3 ≤ d := by
    by_contra hc
    push Not at hc
    have h2 : ((r : ℤ) + 1) * (d - 2) ≤ ((r : ℤ) + 1) * dd i :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    nlinarith
  exact_mod_cast this

/-! ### The three cases -/

/-- **`w < 0`.** If `∑ dᵢ < (r-1)d`, a general-position map has no `r`-fold coincidences on
faces of dimensions `≤ dᵢ`: every cell of `Π_r^{dd}(K)` has dimension `< (r-1)d`. -/
theorem exists_noCoincidence_of_sum_lt (pl : PLApproxInput r d) (hr : 2 ≤ r) {dd : Fin r → ℕ}
    (hdd : ∀ i, dd i ≤ d) (hlt : ∑ i, dd i < (r - 1) * d) (K : Cx N) :
    ∃ f : (Fin (N + 1) → ℝ) → Fin d → ℝ, ContinuousOn f K.space ∧ NoCoincidence K dd f := by
  obtain ⟨g, hg, -, -⟩ := pl dd hr hdd N K (fun _ => 0) continuousOn_const 1 one_pos
  refine ⟨g, hg.continuousOn, fun σ hσ hK hm => ?_⟩
  have hc := hσ.isPiCell hK
  rw [imagesMeet_iff_interPts_nonempty,
    hg.interPts_eq_empty hc (hc.prodDim_le.trans_lt hlt)] at hm
  exact Set.not_nonempty_empty hm

/-- **`w = 0`: `MWInput` is a case of the paper's Theorem 1.6 (b).** If `∑ dᵢ = (r-1)d` and
`2 ≤ dᵢ ≤ (rd-3)/(r+1)`, an `𝔖_r`-map `Π_r^{dd}(K) → S(W_r^{⊕d})` yields a map without `r`-fold
coincidences on faces of dimensions `≤ dᵢ`, given the codimension-2 inputs and the paper's
Theorem 6.1 in codimension `≥ 3`. -/
theorem exists_noCoincidence_of_sum_eq (pl : PLApproxInput r d) (ob : ObstructionInput r d)
    (dc : DifferenceCochainInput r d) (gd : GlobalDisjunctionStmt3 r d) (hr : 2 ≤ r)
    {dd : Fin r → ℕ} (hdd : ∀ i, 2 ≤ dd i ∧ (r + 1) * dd i + 3 ≤ r * d)
    (hsum : ∑ i, dd i = (r - 1) * d) (K : Cx N)
    (hg : ∃ g : (Fin r → Fin (N + 1) → ℝ) → Fin r → Fin d → ℝ,
      IsSrMap tupAct tupAct (PiK K dd) (SW r d) g) :
    ∃ f : (Fin (N + 1) → ℝ) → Fin d → ℝ, ContinuousOn f K.space ∧ NoCoincidence K dd f := by
  obtain ⟨h3r, hcodim⟩ := mwRange_of_sum_eq hr (fun i => (hdd i).2) hsum
  -- sort `dd`
  set π : Equiv.Perm (Fin r) := (Tuple.sort dd).symm with hπ
  have hmono : Monotone (tupAct π dd) := by
    have := Tuple.monotone_sort dd
    intro i j hij
    simpa [hπ] using this hij
  have hsum' : ∑ i, tupAct π dd i = (r - 1) * d := by
    simp only [tupAct_apply]
    rw [Equiv.sum_comp π.symm dd]
    exact hsum
  have hdd' : ∀ i, tupAct π dd i + 3 ≤ d := fun i => hcodim (π.symm i)
  have hdd2 : ∀ i, tupAct π dd i + 2 ≤ d := fun i => by have := hdd' i; omega
  have h3 := (five_le_iff_exists_three_le hr hdd2 hsum').1 (by omega)
  have hg' : ∃ g : (Fin r → Fin (N + 1) → ℝ) → Fin r → Fin d → ℝ,
      IsSrMap tupAct tupAct (PiK K (tupAct π dd)) (SW r d) g := by
    rw [PiK_tupAct_right]
    exact hg
  obtain ⟨f, hf, hno⟩ := exists_noCoincidence_of_srMap_at pl ob (fingerMove_of_dc_pl dc pl)
    (globalDisjunctionAt_of_stmtAt hsum' (gd _ hr (by omega) hmono hdd' h3 hsum')) hr hmono hdd2
    hsum' K hg'
  exact ⟨f, hf, hno.of_tupAct π⟩

/-- **`MWInput` from its parts.** The cases `∑ dᵢ < (r-1)d` and `∑ dᵢ = (r-1)d` need only the
codimension-2 inputs and the paper's Theorem 6.1 in codimension `≥ 3`; the
Mabillard–Wagner/Skopenkov theorem is needed only for `∑ dᵢ > (r-1)d` (`MWPosInput`).

Superseded by `Final.mwInput` (`Results/Final.lean`), the final form. -/
theorem mwInput_of_parts (pl : PLApproxInput r d) (ob : ObstructionInput r d)
    (dc : DifferenceCochainInput r d) (gd : GlobalDisjunctionStmt3 r d)
    (mwp : MWPosInput r d) : MWInput r d := by
  intro dd hr hd hdd N K hg
  rcases lt_trichotomy (∑ i, dd i) ((r - 1) * d) with hlt | heq | hgt
  · exact exists_noCoincidence_of_sum_lt pl hr (fun i => le_of_mwRange (hdd i).2) hlt K
  · exact exists_noCoincidence_of_sum_eq pl ob dc gd hr hdd heq K hg
  · exact mwp dd hr hd hdd hgt N K hg

/-! ### The explicit counterexamples without `MWInput` -/

/-- **Theorem 1.4 (b) in codimension `≥ 3`** [paper]: as `theorem_1_4_b`, for `dᵢ ≤ d - 3`, from
Theorem 6.1 in codimension `≥ 3` (`GlobalDisjunctionStmt3`) and the inputs `PLApproxInput`,
`ObstructionInput`, `DifferenceCochainInput`, `AKSInput`.

Superseded by `Final.theorem_1_4_b` (`Results/Final.lean`), the final form. -/
theorem theorem_1_4_b_codim3 (pl : PLApproxInput r d) (ob : ObstructionInput r d)
    (dc : DifferenceCochainInput r d) (gd : GlobalDisjunctionStmt3 r d) (aks : AKSInput r)
    (hr : 2 ≤ r) (hd : 5 ≤ d) {dd : Fin r → ℕ} (hadm : Admissible r d dd)
    (hrange : ∀ i, dd i + 3 ≤ d) (hsum : ∑ i, dd i = (r - 1) * d)
    (h : ¬ IsPrimePow r ∨ ¬ Admissible r d (dhat dd)) :
    ¬ TopPrescribable r d dd := by
  have hrange2 : ∀ i, dd i + 2 ≤ d := fun i => by have := hrange i; omega
  exact theorem_1_4_b_at pl ob (fingerMove_of_dc_pl dc pl)
    (globalDisjunctionAt_of_stmtAt hsum (gd dd hr hd hadm.1 hrange
      ((five_le_iff_exists_three_le hr hrange2 hsum).1 hd) hsum)) aks hr (by omega) hadm hrange2
    hsum h

/-- The paper's first unbalanced instance `r = 3`, `d = 20`, `(12, 14, 14)`
(`not_topAPConjecture_of_MW_3_20`) without `MWInput`: it has `∑ dᵢ = 40 = (r-1)d` and
`dᵢ ≤ d - 3`, so the codimension-2 inputs and the paper's Theorem 6.1 in codimension `≥ 3`
suffice.

Superseded by `Final.not_topAPConjecture_3_20` (`Results/Final.lean`), the final form. -/
theorem not_topAPConjecture_of_codim2_3_20 (pl : PLApproxInput 3 20)
    (ob : ObstructionInput 3 20) (dc : DifferenceCochainInput 3 20)
    (gd : GlobalDisjunctionStmt3 3 20) : ¬ TopAPConjecture := by
  intro hconj
  have hmono : Monotone (![12, 14, 14] : Fin 3 → ℕ) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  have hadm : Admissible 3 20 ![12, 14, 14] :=
    ⟨hmono, by decide, by simp [Fin.sum_univ_three]⟩
  have hk1 : k1 (![12, 14, 14] : Fin 3 → ℕ) = 12 :=
    (k1_eq_of_monotone hmono (by norm_num)).trans rfl
  have hnot : ¬ Admissible 3 20 (dhat ![12, 14, 14]) := fun h => by
    have := h.2.2
    simp [Fin.sum_univ_three, dhat, hk1] at this
  have aks : AKSInput 3 := fun _ h => absurd Nat.prime_three.isPrimePow h
  exact theorem_1_4_b_codim3 pl ob dc gd aks (by norm_num) (by norm_num) hadm (by decide)
    (by simp [Fin.sum_univ_three]) (Or.inr hnot) (hconj 3 20 _ (by norm_num) (by norm_num) hadm)

/-- The non-prime-power instance `r = 6`, `d = 18`, `(15, …, 15)`
(`not_topAPConjecture_of_MW_AKS_6_18`) without `MWInput`: it has `∑ dᵢ = 90 = (r-1)d` and
`dᵢ = d - 3`.

Superseded by `Final.not_topAPConjecture_6_18` (`Results/Final.lean`), the final form. -/
theorem not_topAPConjecture_of_codim2_AKS_6_18 (pl : PLApproxInput 6 18)
    (ob : ObstructionInput 6 18) (dc : DifferenceCochainInput 6 18)
    (gd : GlobalDisjunctionStmt3 6 18) (aks : AKSInput 6) : ¬ TopAPConjecture := by
  intro hconj
  have hadm : Admissible 6 18 (fun _ => 15) :=
    ⟨monotone_const, by decide, by simp⟩
  have hnpp : ¬ IsPrimePow 6 := fun h => by
    have := (Nat.Coprime.isPrimePow_dvd_mul (by norm_num : Nat.Coprime 2 3) h).1 (by norm_num)
    omega
  exact theorem_1_4_b_codim3 pl ob dc gd aks (by norm_num) (by norm_num) hadm (by decide)
    (by simp) (Or.inl hnpp) (hconj 6 18 _ (by norm_num) (by norm_num) hadm)

end AdmissiblePrescribable

end

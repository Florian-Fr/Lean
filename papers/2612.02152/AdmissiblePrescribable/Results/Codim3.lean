module

public import AdmissiblePrescribable.Results.Existence
public import AdmissiblePrescribable.Prescribable.TestMap
public import AdmissiblePrescribable.Prescribable.Inputs

@[expose] public section

/-!
# General counterexamples in the `r`-metastable range ([paper, §4])

* `exists_srMap_of_noCoincidence`: the "only if" direction of Theorem 4.3 / 1.6, proved with the
  test map: a map `f : |K| → ℝ^d` without `r`-fold coincidences of disjoint faces of dimensions
  `≤ dᵢ` gives an `𝔖_r`-map `Π_r^{dd}(K) → S(W_r^{⊕d})`.
* `theorem_4_3`, `theorem_1_6_a`: the iff, with the "if" direction from `MWInput`.
* `theorem_4_2`: if `∑ d̂ᵢ < (r-1)d`, some `f : Δ_N → ℝ^d` has no such coincidences (Theorem 3.1
  plus `MWInput`).
* `theorem_1_4_a`, `theorem_1_2_ii_a`: failure of the topological AP-conjecture in this range when
  `r` is not a prime power or the balanced replacement is not admissible.
* `not_topAPConjecture_of_MW_3_20`, `not_topAPConjecture_of_MW_AKS_6_18`: two explicit instances.

`MWInput` is the statement of [paper, Thm. 4.3, "if" direction]. It is a theorem from
`MWPosInput`: `mwInput_of_parts` (`Results/MWSplit.lean`) proves it from `MWPosInput`, the
codimension-2 inputs and the paper's Theorem 6.1 in codimension `≥ 3` (`GlobalDisjunctionStmt3`),
`mwInput_of_codim2Inputs` (`Results/Codim2Cited.lean`) from `MWPosInput` and `Codim2Inputs`, and
`Final.mwInput` from `MWPosInput` alone.
-/

noncomputable section

open Finset

namespace AdmissiblePrescribable

variable {r d : ℕ}

/-! ### The test map on a complex -/

/-- A point of `Π_r^{dd}(K)` has all its entries in `|K|`. -/
theorem mem_space_of_mem_PiK {N : ℕ} {K : Cx N} {dd : Fin r → ℕ} {x : Fin r → Fin (N + 1) → ℝ}
    (hx : x ∈ PiK K dd) (i : Fin r) : x i ∈ K.space :=
  ⟨(hx.1.1 i).1, (hx.1.1 i).2, hx.2 i⟩

/-- The test map is continuous on `Π_r^{dd}(K)` if `f` is continuous on `|K|`. -/
theorem continuousOn_testPi_PiK {N : ℕ} {K : Cx N} {dd : Fin r → ℕ}
    {f : (Fin (N + 1) → ℝ) → Fin d → ℝ} (hf : ContinuousOn f K.space) :
    ContinuousOn (testPi f) (PiK K dd) :=
  continuous_pr.comp_continuousOn (continuousOn_pi.2 fun i =>
    hf.comp (continuous_apply i).continuousOn fun _ hx => mem_space_of_mem_PiK hx i)

/-- A zero of the test map on `Π_r^{dd}(K)` gives `r` pairwise disjoint faces of `K` of
dimensions `≤ dᵢ` whose images meet: the supports of the `xᵢ`, reindexed along the permutation
that witnesses the fitting. -/
theorem exists_disjFaces_of_testPi_eq_zero_PiK {N : ℕ} {K : Cx N} {dd : Fin r → ℕ}
    {f : (Fin (N + 1) → ℝ) → Fin d → ℝ} {x : Fin r → Fin (N + 1) → ℝ} (hx : x ∈ PiK K dd)
    (h0 : testPi f x = 0) :
    ∃ σ : Fin r → Finset (Fin (N + 1)), DisjFaces dd σ ∧ (∀ i, σ i ∈ K.faces) ∧
      ImagesMeet f σ := by
  obtain ⟨⟨hS, hdisj, π, hπ⟩, hK⟩ := hx
  have heq := testPi_eq_zero_iff.1 h0
  refine ⟨fun j => supp (x (π.symm j)), ⟨fun j => ⟨supp_nonempty_of_mem_Simplex (hS _), ?_⟩,
    fun i j hij => hdisj _ _ (π.symm.injective.ne hij)⟩, fun j => hK _, ?_⟩
  · have := hπ (π.symm j)
    rw [Equiv.apply_symm_apply] at this
    exact this
  · rcases isEmpty_or_nonempty (Fin r) with hr | ⟨⟨i₀⟩⟩
    · exact ⟨0, fun i => hr.elim i⟩
    · exact ⟨f (x i₀), fun j => ⟨x (π.symm j), mem_face_supp (hS _), heq _ _⟩⟩

/-- If `f` has no `r`-fold coincidences on `K`, the test map is an `𝔖_r`-map
`Π_r^{dd}(K) → W_r^{⊕d} ∖ 0`. -/
theorem isSrMap_testPi_PiK {N : ℕ} {K : Cx N} {dd : Fin r → ℕ}
    {f : (Fin (N + 1) → ℝ) → Fin d → ℝ} (hf : ContinuousOn f K.space)
    (hno : NoCoincidence K dd f) :
    IsSrMap tupAct tupAct (PiK K dd) (Wne r d) (testPi f) :=
  ⟨continuousOn_testPi_PiK hf,
    fun x hx => ⟨testPi_mem_W f x, fun h0 => by
      obtain ⟨σ, hσ, hK, hm⟩ := exists_disjFaces_of_testPi_eq_zero_PiK hx h0
      exact hno σ hσ hK hm⟩,
    fun π x _ => testPi_tupAct f π x⟩

/-! ### The full simplex as a complex -/

/-- `|Δ_N| = Δ_N`: every point of the simplex has nonempty support. -/
theorem Cx.full_space (N : ℕ) : (Cx.full N).space = Simplex N := by
  ext x
  exact ⟨fun hx => ⟨hx.1, hx.2.1⟩, fun hx => ⟨hx.1, hx.2, supp_nonempty_of_mem_Simplex hx⟩⟩

/-- `MWInput` for the full simplex: an `𝔖_r`-map `Π_r^{dd}(Δ_N) → S(W_r^{⊕d})` yields
`f : Δ_N → ℝ^d` mapping no `r` pairwise disjoint faces of dimensions `≤ dᵢ` to sets with a common
point. -/
theorem exists_noCoincidence_simplex (mw : MWInput r d) (hr : 2 ≤ r) (hd : 2 ≤ d)
    {dd : Fin r → ℕ} (hdd : ∀ i, 2 ≤ dd i ∧ (r + 1) * dd i + 3 ≤ r * d) {N : ℕ}
    (hg : ∃ g : (Fin r → Fin (N + 1) → ℝ) → Fin r → Fin d → ℝ,
      IsSrMap tupAct tupAct (PiSet r N dd) (SW r d) g) :
    ∃ f : (Fin (N + 1) → ℝ) → Fin d → ℝ, ContinuousOn f (Simplex N) ∧
      ∀ σ : Fin r → Finset (Fin (N + 1)), DisjFaces dd σ → ¬ ImagesMeet f σ := by
  rw [← PiK_full] at hg
  obtain ⟨f, hf, hno⟩ := mw dd hr hd hdd N (Cx.full N) hg
  rw [Cx.full_space] at hf
  exact ⟨f, hf, fun σ hσ => hno σ hσ fun i => (hσ.1 i).1⟩

/-- If `𝔖_r`-maps `Π_r^{dd}(Δ_N) → S(W_r^{⊕d})` exist for all `N`, then (given `MWInput`) `dd`
is not topologically Tverberg prescribable. -/
theorem not_topPrescribable_of_srMap (mw : MWInput r d) (hr : 2 ≤ r) (hd : 2 ≤ d)
    {dd : Fin r → ℕ} (hdd : ∀ i, 2 ≤ dd i ∧ (r + 1) * dd i + 3 ≤ r * d)
    (hg : ∀ N : ℕ, ∃ g : (Fin r → Fin (N + 1) → ℝ) → Fin r → Fin d → ℝ,
      IsSrMap tupAct tupAct (PiSet r N dd) (SW r d) g) :
    ¬ TopPrescribable r d dd := by
  rintro ⟨N, hN⟩
  obtain ⟨f, hf, hno⟩ := exists_noCoincidence_simplex mw hr hd hdd (hg N)
  obtain ⟨σ, hσ, hm⟩ := hN f hf
  exact hno σ hσ hm

/-! ### The balanced replacement of an admissible tuple -/

/-- For an admissible tuple `dd`, the balanced replacement `d̂` satisfies all admissibility
inequalities except possibly `(r - 1)d ≤ ∑ d̂ᵢ`. So `d̂` fails to be admissible iff
`∑ d̂ᵢ < (r - 1)d`. -/
theorem sum_dhat_lt_of_not_admissible {dd : Fin r → ℕ} (hadm : Admissible r d dd)
    (h : ¬ Admissible r d (dhat dd)) : ∑ i, dhat dd i < (r - 1) * d := by
  obtain ⟨hmono, hbd, -⟩ := hadm
  refine lt_of_not_ge fun hsum => h ⟨fun i j hij => ?_, fun i => ⟨?_, ?_⟩, hsum⟩
  · exact min_le_min_right _ (hmono hij)
  · obtain ⟨j, hj⟩ := exists_eq_k1 (Fin.pos i) dd
    have h1 := (hbd i).1
    have h2 := (hbd j).1
    simp only [dhat]
    omega
  · exact (dhat_le dd i).trans (hbd i).2

/-- **Theorem 4.3 / 1.6, "only if"**: if `f : |K| → ℝ^d` maps no `r` pairwise disjoint faces of
`K` of dimensions `≤ dᵢ` to sets with a common point, then there is an `𝔖_r`-map
`Π_r^{dd}(K) → S(W_r^{⊕d})` (the normalized test map). No dimension assumptions are needed. -/
theorem exists_srMap_of_noCoincidence {N : ℕ} (K : Cx N) (dd : Fin r → ℕ)
    {f : (Fin (N + 1) → ℝ) → Fin d → ℝ} (hf : ContinuousOn f K.space)
    (hno : NoCoincidence K dd f) :
    ∃ g : (Fin r → Fin (N + 1) → ℝ) → Fin r → Fin d → ℝ,
      IsSrMap tupAct tupAct (PiK K dd) (SW r d) g := by
  exact exists_srMap_SW_iff.2 ⟨testPi f, isSrMap_testPi_PiK hf hno⟩

/-- **Theorem 4.3** (Mabillard–Wagner): for `r, d ≥ 2` and `2 ≤ dᵢ ≤ (rd-3)/(r+1)`, a finite
simplicial complex `K` admits `f : |K| → ℝ^d` with `f(σ₁) ∩ ⋯ ∩ f(σ_r) = ∅` for all pairwise
disjoint faces with `dim σᵢ ≤ dᵢ` iff there is an `𝔖_r`-map `Π_r^{dd}(K) → S(W_r^{⊕d})`.

Superseded by `Final.theorem_4_3` (`Results/Final.lean`), the final form. -/
theorem theorem_4_3 (mw : MWInput r d) (hr : 2 ≤ r) (hd : 2 ≤ d) {dd : Fin r → ℕ}
    (hdd : ∀ i, 2 ≤ dd i ∧ (r + 1) * dd i + 3 ≤ r * d) {N : ℕ} (K : Cx N) :
    (∃ g : (Fin r → Fin (N + 1) → ℝ) → Fin r → Fin d → ℝ,
        IsSrMap tupAct tupAct (PiK K dd) (SW r d) g) ↔
      ∃ f : (Fin (N + 1) → ℝ) → Fin d → ℝ, ContinuousOn f K.space ∧ NoCoincidence K dd f := by
  refine ⟨mw dd hr hd hdd N K, ?_⟩
  rintro ⟨f, hf, hno⟩
  exact exists_srMap_of_noCoincidence K dd hf hno

/-- **Theorem 1.6 (a)**: the sufficiency of the deleted product criterion for `d ≥ 5` and
`2 ≤ d₁ ≤ ⋯ ≤ d_r ≤ (rd-3)/(r+1)`.

Superseded by `Final.theorem_1_6_a` (`Results/Final.lean`), the final form. -/
theorem theorem_1_6_a (mw : MWInput r d) (hr : 2 ≤ r) (hd : 5 ≤ d) {dd : Fin r → ℕ}
    (hdd : ∀ i, 2 ≤ dd i ∧ (r + 1) * dd i + 3 ≤ r * d) {N : ℕ} (K : Cx N) :
    (∃ g : (Fin r → Fin (N + 1) → ℝ) → Fin r → Fin d → ℝ,
        IsSrMap tupAct tupAct (PiK K dd) (SW r d) g) ↔
      ∃ f : (Fin (N + 1) → ℝ) → Fin d → ℝ, ContinuousOn f K.space ∧ NoCoincidence K dd f := by
  exact theorem_4_3 mw hr (by omega) hdd K

/-- **Theorem 4.2**: for `r, d ≥ 2`, every `N` and `2 ≤ dᵢ ≤ (rd-3)/(r+1)` with
`∑ d̂ᵢ < (r-1)d`, there is a continuous `f : Δ_N → ℝ^d` with `f(σ₁) ∩ ⋯ ∩ f(σ_r) = ∅` for all
pairwise disjoint faces with `dim σᵢ ≤ dᵢ`. (The paper also assumes `dd` sorted and admissible;
neither is needed.)

Superseded by `Final.theorem_4_2` (`Results/Final.lean`), the final form. -/
theorem theorem_4_2 (mw : MWInput r d) (hr : 2 ≤ r) (hd : 2 ≤ d) {dd : Fin r → ℕ}
    (hdd : ∀ i, 2 ≤ dd i ∧ (r + 1) * dd i + 3 ≤ r * d) (hhat : ∑ i, dhat dd i < (r - 1) * d)
    (N : ℕ) :
    ∃ f : (Fin (N + 1) → ℝ) → Fin d → ℝ, ContinuousOn f (Simplex N) ∧
      ∀ σ : Fin r → Finset (Fin (N + 1)), DisjFaces dd σ → ¬ ImagesMeet f σ := by
  exact exists_noCoincidence_simplex mw hr hd hdd (theorem_3_1 hr hhat)

/-- **Theorem 1.4 (a)**: let `r ≥ 2`, `d ≥ 5` and let `dd` be admissible with
`⌊d/2⌋ ≤ d₁ ≤ ⋯ ≤ d_r ≤ (rd-3)/(r+1)`. If `r` is not a prime power or the balanced replacement
`d̂` is not admissible, then `dd` is not topologically Tverberg prescribable.

Superseded by `Final.theorem_1_4_a` (`Results/Final.lean`), the final form. -/
theorem theorem_1_4_a (mw : MWInput r d) (aks : AKSInput r) (hr : 2 ≤ r) (hd : 5 ≤ d)
    {dd : Fin r → ℕ} (hadm : Admissible r d dd) (hrange : ∀ i, (r + 1) * dd i + 3 ≤ r * d)
    (h : ¬ IsPrimePow r ∨ ¬ Admissible r d (dhat dd)) :
    ¬ TopPrescribable r d dd := by
  have hdd : ∀ i, 2 ≤ dd i ∧ (r + 1) * dd i + 3 ≤ r * d := fun i =>
    ⟨le_trans (by omega) (hadm.2.1 i).1, hrange i⟩
  have h' : ∑ i, dhat dd i < (r - 1) * d ∨ ¬ IsPrimePow r :=
    h.symm.imp_left (sum_dhat_lt_of_not_admissible hadm)
  exact not_topPrescribable_of_srMap mw hr (by omega) hdd fun N =>
    exists_srMap_PiSet_SW (N := N) hr (by omega) h' aks

/-- **Theorem 1.2 (ii.a)**: for an admissible tuple with `2 ≤ dᵢ ≤ (rd-3)/(r+1)`, the
topological AP-conjecture fails if the balanced replacement is not admissible or `r` is not a
prime power.

Superseded by `Final.theorem_1_2_ii_a` (`Results/Final.lean`), the final form. -/
theorem theorem_1_2_ii_a (mw : MWInput r d) (aks : AKSInput r) (hr : 2 ≤ r) {dd : Fin r → ℕ}
    (hadm : Admissible r d dd) (hrange : ∀ i, 2 ≤ dd i ∧ (r + 1) * dd i + 3 ≤ r * d)
    (h : ¬ Admissible r d (dhat dd) ∨ ¬ IsPrimePow r) :
    ¬ TopPrescribable r d dd := by
  have hd : 3 ≤ d := by
    by_contra hd
    have h1 := (hrange ⟨0, by omega⟩).2
    have h2 := (hrange ⟨0, by omega⟩).1
    have h3 : r * d ≤ r * 2 := Nat.mul_le_mul_left r (by omega)
    have h4 : (r + 1) * 2 ≤ (r + 1) * dd ⟨0, by omega⟩ := Nat.mul_le_mul_left (r + 1) h2
    omega
  have h' : ∑ i, dhat dd i < (r - 1) * d ∨ ¬ IsPrimePow r :=
    h.imp_left (sum_dhat_lt_of_not_admissible hadm)
  exact not_topPrescribable_of_srMap mw hr (by omega) hrange fun N =>
    exists_srMap_PiSet_SW (N := N) hr hd h' aks

/-- The paper's first unbalanced instance: `r = 3`, `d = 20`, `(12, 14, 14)` is admissible but not
topologically prescribable (its balanced replacement `(12, 13, 13)` has sum `38 < 40`), given
Mabillard–Wagner. So the topological AP-conjecture fails.

Superseded by `Final.not_topAPConjecture_3_20` (`Results/Final.lean`), the final form. -/
theorem not_topAPConjecture_of_MW_3_20 (mw : MWInput 3 20) : ¬ TopAPConjecture := by
  intro hconj
  have hmono : Monotone (![12, 14, 14] : Fin 3 → ℕ) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  have hadm : Admissible 3 20 ![12, 14, 14] :=
    ⟨hmono, by decide, by simp [Fin.sum_univ_three]⟩
  have hk1 : k1 (![12, 14, 14] : Fin 3 → ℕ) = 12 := (k1_eq_of_monotone hmono (by norm_num)).trans rfl
  have hnot : ¬ Admissible 3 20 (dhat ![12, 14, 14]) := fun h => by
    have := h.2.2
    simp [Fin.sum_univ_three, dhat, hk1] at this
  have aks : AKSInput 3 := fun _ h => absurd (Nat.prime_three.isPrimePow) h
  exact theorem_1_2_ii_a mw aks (by norm_num) hadm (by decide) (Or.inl hnot)
    (hconj 3 20 _ (by norm_num) (by norm_num) hadm)

/-- The non-prime-power instance `r = 6`, `d = 18`, `(15, …, 15)`, given Mabillard–Wagner and
Avvakumov–Karasev–Skopenkov.

Superseded by `Final.not_topAPConjecture_6_18` (`Results/Final.lean`), the final form. -/
theorem not_topAPConjecture_of_MW_AKS_6_18 (mw : MWInput 6 18) (aks : AKSInput 6) :
    ¬ TopAPConjecture := by
  intro hconj
  have hadm : Admissible 6 18 (fun _ => 15) :=
    ⟨monotone_const, by decide, by simp⟩
  have hnpp : ¬ IsPrimePow 6 := fun h => by
    have := (Nat.Coprime.isPrimePow_dvd_mul (by norm_num : Nat.Coprime 2 3) h).1 (by norm_num)
    omega
  exact theorem_1_2_ii_a mw aks (by norm_num) hadm (by decide) (Or.inr hnpp)
    (hconj 6 18 _ (by norm_num) (by norm_num) hadm)

end AdmissiblePrescribable

end

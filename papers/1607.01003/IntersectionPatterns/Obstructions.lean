module

public import TopComb.Kneser.Greedy
public import TopComb.PLApprox.Unconditional
public import TverbergCounterexamples.Defs
public import AdmissiblePrescribable.MWPos.LMLFinal
public import AdmissiblePrescribable.Results.MWSplit

/-!
# Deleted-product maps and non-prime-power examples

Theorem 4.14 of arXiv:1607.01003 follows from the Mabillard–Wagner criterion in the
metastable range; for complexes of dimension at most one, general position suffices.
Example 4.11 combines an almost embedding of a skeleton with the cardinality obstruction
to a hyperedge in its generalized Kneser hypergraph.
-/

@[expose] public section

noncomputable section

open Finset TopComb

namespace IntersectionPatterns

variable {r d N m k : ℕ}

private theorem mul_lt_of_small_mwRange (hr : 2 ≤ r) (hd : 1 ≤ d)
    (hm : (r + 1) * m + 3 ≤ r * d) (hm1 : m ≤ 1) :
    r * m < (r - 1) * d := by
  have hrs : r - 1 + 1 = r := Nat.sub_add_cancel (by omega)
  interval_cases m
  · simpa using Nat.mul_pos (show 0 < r - 1 by omega) (show 0 < d by omega)
  · have hd2 : 2 ≤ d := by nlinarith
    by_cases hr2 : r = 2
    · subst r
      simp only [Nat.add_one_sub_one, Nat.mul_one] at *
      omega
    · have hr3 : 3 ≤ r := by omega
      nlinarith

/-- Theorem 4.14 of arXiv:1607.01003 (Mabillard–Wagner): a deleted-product equivariant map
in the metastable range yields a continuous map whose images of disjoint faces do not meet. -/
theorem theorem_4_14 (hr : 2 ≤ r) (hd : 1 ≤ d) (K : Cx N)
    (hK : ∀ σ ∈ K.faces, #σ ≤ m + 1) (hm : (r + 1) * m + 3 ≤ r * d)
    (hg : ∃ g : (Fin r → Fin (N + 1) → ℝ) → Fin r → Fin d → ℝ,
      IsSrMap tupAct tupAct (TverbergCounterexamples.deletedProduct K) (SW r d) g) :
    ∃ f : (Fin (N + 1) → ℝ) → Fin d → ℝ, ContinuousOn f K.space ∧
      ∀ σ : Fin r → Finset (Fin (N + 1)), (∀ i, σ i ∈ K.faces) →
        (∀ i j, i ≠ j → Disjoint (σ i) (σ j)) → ¬ ImagesMeet f σ := by
  have hex : ∃ f : (Fin (N + 1) → ℝ) → Fin d → ℝ,
      ContinuousOn f K.space ∧ NoCoincidence K (fun _ : Fin r => m) f := by
    by_cases hm2 : 2 ≤ m
    · have hd2 : 2 ≤ d := hm2.trans (AdmissiblePrescribable.le_of_mwRange hm)
      apply AdmissiblePrescribable.Final.mwInput r d (fun _ => m) hr hd2
        (fun _ => ⟨hm2, hm⟩) N K
      rwa [TverbergCounterexamples.PiK_eq_deletedProduct K hK]
    · have hm1 : m ≤ 1 := by omega
      apply AdmissiblePrescribable.exists_noCoincidence_of_sum_lt
        (exists_isGP_isStrongGP_approx r d) hr
        (fun _ => show m ≤ d by omega) _ K
      simpa using mul_lt_of_small_mwRange hr hd hm hm1
  obtain ⟨f, hf, hno⟩ := hex
  exact ⟨f, hf, (TverbergCounterexamples.noCoincidence_iff K hK f).mp hno⟩

/-- The simplex skeleton in Example 4.11 of arXiv:1607.01003. -/
def counterexampleComplex (r k : ℕ) : Cx ((r - 1) * (r * k + 2)) :=
  (Cx.full ((r - 1) * (r * k + 2))).skel ((r - 1) * k)

/-- The cardinality argument of Example 4.11 of arXiv:1607.01003 gives a one-coloring of
the missing-face hypergraph of its skeleton. -/
theorem counterexampleComplex_colorable (hr : 2 ≤ r) :
    FamilyColorable r 1 ((counterexampleComplex r k).minNonfaces
      (Cx.full ((r - 1) * (r * k + 2)))) := by
  apply familyColorable_one_iff.mpr
  rw [counterexampleComplex, Cx.minNonfaces_skel]
  apply noDisjointFamily_card
  have hrs : r - 1 + 1 = r := Nat.sub_add_cancel (by omega)
  nlinarith

/-- The chromatic value in Example 4.11 of arXiv:1607.01003 is exactly one: its missing-face
family is nonempty and has no hyperedge. -/
theorem counterexampleComplex_chromatic (hr : 2 ≤ r) :
    familyChromatic r ((counterexampleComplex r k).minNonfaces
      (Cx.full ((r - 1) * (r * k + 2)))) = 1 := by
  classical
  let K := counterexampleComplex r k
  let L := Cx.full ((r - 1) * (r * k + 2))
  have hcolor : FamilyColorable r 1 (K.minNonfaces L) := counterexampleComplex_colorable hr
  have hkr : k ≤ r * k := by
    simpa using Nat.mul_le_mul_right k (show 1 ≤ r by omega)
  have hmul := Nat.mul_le_mul_left (r - 1) (show k + 1 ≤ r * k + 2 by omega)
  have hs : (r - 1) * k + 2 ≤
      (univ : Finset (Fin ((r - 1) * (r * k + 2) + 1))).card := by
    simp only [card_univ, Fintype.card_fin]
    have hrs : r - 1 + 1 = r := Nat.sub_add_cancel (by omega)
    nlinarith
  obtain ⟨σ, _, hσ⟩ := exists_subset_card_eq hs
  have hσF : σ ∈ K.minNonfaces L := by
    change σ ∈ ((Cx.full _).skel ((r - 1) * k)).minNonfaces (Cx.full _)
    rw [Cx.minNonfaces_skel]
    exact hσ
  have hnot : ¬ FamilyColorable r 0 (K.minNonfaces L) := by
    rintro ⟨c, hc, _⟩
    exact Nat.not_lt_zero _ (hc σ hσF)
  have hlo := (lt_familyChromatic_iff hr (Cx.empty_not_mem_minNonfaces K L)).mpr hnot
  have hhi := familyChromatic_le hcolor
  exact Nat.le_antisymm hhi (Nat.succ_le_of_lt hlo)

/-- Example 4.11 of arXiv:1607.01003: for non-prime-power `r`, the skeleton has an almost
`r`-embedding and a one-coloring, whereas the numerical expression in Corollary 4.7 is two. -/
theorem example_4_11 (hr : 6 ≤ r) (hnpp : ¬ IsPrimePow r) (hk : 2 ≤ k) :
    (∃ f : (Fin ((r - 1) * (r * k + 2) + 1) → ℝ) → Fin (r * k) → ℝ,
      ContinuousOn f (counterexampleComplex r k).space ∧
        ∀ σ : Fin r → Finset (Fin ((r - 1) * (r * k + 2) + 1)),
          (∀ i, σ i ∈ (counterexampleComplex r k).faces) →
          (∀ i j, i ≠ j → Disjoint (σ i) (σ j)) → ¬ ImagesMeet f σ) ∧
    FamilyColorable r 1 ((counterexampleComplex r k).minNonfaces
      (Cx.full ((r - 1) * (r * k + 2)))) ∧
    (r - 1) * (r * k + 2) / (r - 1) - r * k = 2 := by
  refine ⟨?_, counterexampleComplex_colorable (by omega), ?_⟩
  · have hex := TverbergCounterexamples.amsw_almost_embedding (r := r) (k := k)
      (by omega) hnpp hk (counterexampleComplex r k)
    rw [Nat.mul_comm k r, Nat.mul_comm k (r - 1)] at hex
    obtain ⟨f, hf, hno⟩ := hex
    have hK : ∀ σ ∈ (counterexampleComplex r k).faces, #σ ≤ (r - 1) * k + 1 :=
      fun _ hσ => hσ.2
    exact ⟨f, hf, (TverbergCounterexamples.noCoincidence_iff _ hK f).mp hno⟩
  · rw [Nat.mul_div_cancel_left _ (show 0 < r - 1 by omega)]
    omega

/-- The conclusion drawn from Example 4.11 in arXiv:1607.01003: the bound of Corollary 4.7
does not hold for all complexes when `r ≥ 6` is not a prime power. -/
theorem not_corollary_4_7_colorability (hr : 6 ≤ r) (hnpp : ¬ IsPrimePow r) :
    ¬ ∀ (d N : ℕ) (K : Cx N) (f : (Fin (N + 1) → ℝ) → Fin d → ℝ),
      (r - 1) * (d + 1) ≤ N → ContinuousOn f K.space →
      (∀ σ : Fin r → Finset (Fin (N + 1)), (∀ i, σ i ∈ K.faces) →
        (∀ i j, i ≠ j → Disjoint (σ i) (σ j)) → ¬ ImagesMeet f σ) →
      ¬ FamilyColorable r (N / (r - 1) - d - 1) (K.minNonfaces (Cx.full N)) := by
  intro h
  obtain ⟨⟨f, hf, hno⟩, hc, hgap⟩ := example_4_11 hr hnpp (by decide : 2 ≤ 2)
  have hn : (r - 1) * (r * 2 + 1) ≤ (r - 1) * (r * 2 + 2) :=
    Nat.mul_le_mul_left _ (by omega)
  have hnot := h (r * 2) ((r - 1) * (r * 2 + 2)) (counterexampleComplex r 2) f hn hf hno
  rw [hgap] at hnot
  exact hnot hc

/-- Example 4.11 of arXiv:1607.01003 contradicts the numerical chromatic bound of
Corollary 4.7 when `r ≥ 6` is not a prime power. -/
theorem not_corollary_4_7 (hr : 6 ≤ r) (hnpp : ¬ IsPrimePow r) :
    ¬ ∀ (d N : ℕ) (K : Cx N) (f : (Fin (N + 1) → ℝ) → Fin d → ℝ),
      (r - 1) * (d + 1) ≤ N → ContinuousOn f K.space →
      (∀ σ : Fin r → Finset (Fin (N + 1)), (∀ i, σ i ∈ K.faces) →
        (∀ i j, i ≠ j → Disjoint (σ i) (σ j)) → ¬ ImagesMeet f σ) →
      N / (r - 1) - d ≤ familyChromatic r (K.minNonfaces (Cx.full N)) := by
  intro h
  obtain ⟨⟨f, hf, hno⟩, _, hgap⟩ := example_4_11 hr hnpp (by decide : 2 ≤ 2)
  have hn : (r - 1) * (r * 2 + 1) ≤ (r - 1) * (r * 2 + 2) :=
    Nat.mul_le_mul_left _ (by omega)
  have hbound := h (r * 2) ((r - 1) * (r * 2 + 2))
    (counterexampleComplex r 2) f hn hf hno
  rw [hgap, counterexampleComplex_chromatic (by omega)] at hbound
  omega

end IntersectionPatterns

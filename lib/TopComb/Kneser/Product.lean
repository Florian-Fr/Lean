module

public import TopComb.Kneser.DefectRestriction
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section

/-!
# The product step for Kneser colorability bounds

For `r = p q`, a coloring of a family induces a coloring of the subsets whose restricted
`q`-colorability defect is too large. A monochromatic disjoint `p`-tuple of those subsets
then supplies a monochromatic disjoint `p q`-tuple of members of the original family.
This is the induction in the proof of Theorem 4.2 of arXiv:1710.09434, also used for the
Kříž bound in Theorem 4.1.
-/

noncomputable section

open Finset

namespace TopComb

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The defect estimate for the auxiliary family in the product argument of Theorem 4.2
of arXiv:1710.09434. -/
theorem colorabilityDefect_mul_le {p q b : ℕ} {F : Set (Finset α)} (hF : ∅ ∉ F) :
    colorabilityDefect (p*q) F ≤
      colorabilityDefect p {E | b < colorabilityDefectOn q E F} + p*b := by
  classical
  let Γ : Set (Finset α) := {E | b < colorabilityDefectOn q E F}
  have hΓ : ∅ ∉ Γ := by
    intro h
    have h₀ := colorabilityDefectOn_le_card q (∅ : Finset α) F
    change b < colorabilityDefectOn q ∅ F at h
    simp only [card_empty] at h₀
    omega
  obtain ⟨A, hAd, hAΓ, hAcard⟩ :=
    (colorabilityDefect_le_iff hΓ).mp (le_refl (colorabilityDefect p Γ))
  have hblocks : ∀ i : Fin p, ∃ B : Fin q → Finset α,
      (∀ j, B j ⊆ A i) ∧ (∀ j k, j ≠ k → Disjoint (B j) (B k)) ∧
      (∀ j, ∀ σ ∈ F, ¬ σ ⊆ B j) ∧ (A i).card ≤ (∑ j, (B j).card) + b := by
    intro i
    apply (colorabilityDefectOn_le_iff hF).mp
    apply le_of_not_gt
    intro h
    exact hAΓ i (A i) h subset_rfl
  choose B hBA hBd hBF hBcard using hblocks
  let D : Fin (p*q) → Finset α := fun x =>
    B (finProdFinEquiv.symm x).1 (finProdFinEquiv.symm x).2
  have hD : ∀ x y, x ≠ y → Disjoint (D x) (D y) := by
    intro x y hxy
    by_cases hi : (finProdFinEquiv.symm x).1 = (finProdFinEquiv.symm y).1
    · have hj : (finProdFinEquiv.symm x).2 ≠ (finProdFinEquiv.symm y).2 := by
        intro hj
        exact hxy (finProdFinEquiv.symm.injective (Prod.ext hi hj))
      have h := hBd (finProdFinEquiv.symm x).1 _ _ hj
      simpa only [D, ← hi] using h
    · exact (hAd _ _ hi).mono (hBA _ _) (hBA _ _)
  have hsum : ∑ x, (D x).card = ∑ i, ∑ j, (B i j).card := by
    calc
      ∑ x, (D x).card = ∑ z : Fin p × Fin q, (B z.1 z.2).card :=
        finProdFinEquiv.symm.sum_comp (fun z : Fin p × Fin q => (B z.1 z.2).card)
      _ = ∑ i, ∑ j, (B i j).card := Fintype.sum_prod_type _
  have hcover : ∑ i, (A i).card ≤ (∑ i, ∑ j, (B i j).card) + p*b := by
    calc
      ∑ i, (A i).card ≤ ∑ i, ((∑ j, (B i j).card) + b) :=
        sum_le_sum (fun i _ => hBcard i)
      _ = (∑ i, ∑ j, (B i j).card) + p*b := by rw [sum_add_distrib]; simp
  apply (colorabilityDefect_le_iff hF).mpr
  refine ⟨D, hD, fun x => hBF _ _, ?_⟩
  change Fintype.card α ≤ (∑ x, (D x).card) + (colorabilityDefect p Γ + p*b)
  omega

private theorem product_color_budget {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (c : ℕ) :
    (p-1)*c + p*((q-1)*c) = (p*q-1)*c := by
  have hprod : p*q = 1 + ((p-1) + p*(q-1)) := by
    calc
      p*q = p*((q-1)+1) := by congr 1; omega
      _ = p*(q-1) + ((p-1)+1) := by rw [Nat.mul_add, Nat.mul_one]; congr 1; omega
      _ = 1 + ((p-1) + p*(q-1)) := by omega
  have heq : p*q-1 = (p-1) + p*(q-1) := by omega
  rw [heq]
  ring

/-- Kříž's product step, with a subfamily `S` whose restricted `q`-bound is given.
The induction step in the proof of Theorem 4.2 of arXiv:1710.09434. -/
theorem not_familyColorable_mul {p q c : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q)
    {F S : Set (Finset α)} (hF : ∅ ∉ F)
    (hP : ∀ G : Set (Finset α), ∅ ∉ G →
      (p-1)*c < colorabilityDefect p G → ¬ FamilyColorable p c G)
    (hQ : ∀ E : Finset α, (q-1)*c < colorabilityDefectOn q E F →
      ¬ FamilyColorable q c {σ ∈ S | σ ⊆ E})
    (hc : (p*q-1)*c < colorabilityDefect (p*q) F) : ¬ FamilyColorable (p*q) c S := by
  classical
  intro hcolor
  let Γ : Set (Finset α) := {E | (q-1)*c < colorabilityDefectOn q E F}
  have hΓempty : ∅ ∉ Γ := by
    intro h
    have h₀ := colorabilityDefectOn_le_card q (∅ : Finset α) F
    change (q-1)*c < colorabilityDefectOn q ∅ F at h
    simp only [card_empty] at h₀
    omega
  have hΓcd : (p-1)*c < colorabilityDefect p Γ := by
    have hle := colorabilityDefect_mul_le (p := p) (q := q) (b := (q-1)*c) hF
    have heq := product_color_budget (by omega : 1 ≤ p) (by omega : 1 ≤ q) c
    change colorabilityDefect (p*q) F ≤ colorabilityDefect p Γ + p*((q-1)*c) at hle
    omega
  obtain ⟨col, hcol, hproper⟩ := hcolor
  have hlocal : ∀ E ∈ Γ, ∃ τ : Fin q → Finset α,
      (∀ j, τ j ∈ S) ∧ (∀ j, τ j ⊆ E) ∧
      (∀ i j, i ≠ j → Disjoint (τ i) (τ j)) ∧ ∀ i j, col (τ i) = col (τ j) := by
    intro E hE
    obtain ⟨τ, hτ, hd, hm⟩ := not_familyColorable_iff.mp (hQ E hE) col
      (fun σ hσ => hcol σ hσ.1)
    exact ⟨τ, fun j => (hτ j).1, fun j => (hτ j).2, hd, hm⟩
  choose! τ hτS hτE hτd hτc using hlocal
  let i₀ : Fin p := ⟨0, by omega⟩
  let j₀ : Fin q := ⟨0, by omega⟩
  obtain ⟨A, hA, hAd, hAc⟩ := not_familyColorable_iff.mp (hP Γ hΓempty hΓcd)
    (fun E => col (τ E j₀)) (fun E hE => hcol _ (hτS E hE j₀))
  let D : Fin (p*q) → Finset α := fun x =>
    τ (A (finProdFinEquiv.symm x).1) (finProdFinEquiv.symm x).2
  have hD : ∀ x y, x ≠ y → Disjoint (D x) (D y) := by
    intro x y hxy
    by_cases hi : (finProdFinEquiv.symm x).1 = (finProdFinEquiv.symm y).1
    · have hj : (finProdFinEquiv.symm x).2 ≠ (finProdFinEquiv.symm y).2 := by
        intro hj
        exact hxy (finProdFinEquiv.symm.injective (Prod.ext hi hj))
      have h := hτd _ (hA (finProdFinEquiv.symm x).1) _ _ hj
      simpa only [D, ← hi] using h
    · exact (hAd _ _ hi).mono (hτE _ (hA _) _) (hτE _ (hA _) _)
  have hmono (x : Fin (p*q)) : col (D x) = col (τ (A i₀) j₀) :=
    (hτc _ (hA _) _ j₀).trans (hAc _ i₀)
  obtain ⟨x, y, hxy⟩ := hproper D (fun x => hτS _ (hA _) _) hD
  exact hxy ((hmono x).trans (hmono y).symm)

/-- Theorem 4.1 of arXiv:1710.09434: Kříž's colorability-defect bound for every
uniformity `r ≥ 2`, obtained by the product step from the prime-power case. -/
theorem not_familyColorable_of_colorabilityDefect {n r c : ℕ} (hr : 2 ≤ r)
    {F : Set (Finset (Fin n))} (hF : ∅ ∉ F)
    (hc : (r-1)*c < colorabilityDefect r F) : ¬ FamilyColorable r c F := by
  induction r using Nat.strong_induction_on generalizing n c with
  | ind r ih =>
    by_cases hpp : IsPrimePow r
    · exact not_familyColorable_of_colorabilityDefect_primePow hpp hF hc
    obtain ⟨p, hpr, hp, hplt⟩ := Nat.exists_dvd_of_not_prime2 hr
      (fun hprime => hpp hprime.isPrimePow)
    obtain ⟨q, hpq⟩ := hpr
    have hq0 : 0 < q := by
      by_contra h
      have hq : q = 0 := by omega
      rw [hq, Nat.mul_zero] at hpq
      omega
    have hq1 : q ≠ 1 := by
      intro hq
      rw [hq, Nat.mul_one] at hpq
      omega
    have hq : 2 ≤ q := by omega
    have hqlt : q < r := by nlinarith
    rw [hpq] at hc ⊢
    apply not_familyColorable_mul hp hq hF
      (fun G hG hGc => ih p hplt hp hG hGc) ?_ hc
    intro E hE hcolor
    apply ih q hqlt hq (empty_not_mem_restrictFamily hF E)
      (by rwa [colorabilityDefect_restrictFamily hF E])
    exact (familyColorable_restrict_iff F E).mpr hcolor

/-- The chromatic-number form of Kříž's bound, Theorem 4.1 of arXiv:1710.09434. -/
theorem colorabilityDefect_le_familyChromatic {n r : ℕ} (hr : 2 ≤ r)
    {F : Set (Finset (Fin n))} (hF : ∅ ∉ F) :
    colorabilityDefect r F ≤ (r-1)*familyChromatic r F := by
  by_contra h
  exact not_familyColorable_of_colorabilityDefect hr hF (Nat.lt_of_not_ge h)
    (familyColorable_familyChromatic hr hF)

/-- The stable-family product step with the restriction hypothesis stated on renumbered
families. This is the composite case of Theorem 4.2 of arXiv:1710.09434. -/
theorem not_familyColorable_stable_mul {n p q s c : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q)
    {F : Set (Finset (Fin n))} (hF : ∅ ∉ F)
    (hQ : ∀ m (G : Set (Finset (Fin m))), ∅ ∉ G →
      (q-1)*c < colorabilityDefect q G → ¬ FamilyColorable q c {σ ∈ G | IsStable s σ})
    (hc : (p*q-1)*c < colorabilityDefect (p*q) F) :
    ¬ FamilyColorable (p*q) c {σ ∈ F | IsStable s σ} := by
  apply not_familyColorable_mul hp hq hF
    (fun G hG hGc => not_familyColorable_of_colorabilityDefect hp hG hGc) ?_ hc
  intro E hE hcolor
  apply hQ E.card (restrictFamily F E) (empty_not_mem_restrictFamily hF E)
    (by rwa [colorabilityDefect_restrictFamily hF E])
  apply (hcolor.restrict E).mono
  intro σ hσ
  exact ⟨⟨hσ.1, hσ.2.map_orderEmbedding (E.orderEmbOfFin rfl)⟩,
    map_orderEmbOfFin_subset E σ⟩

end TopComb

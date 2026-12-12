module

public import TopComb.Kneser.ColorabilityDefect
public import TopComb.Kneser.AFL

/-!
# Colorability defect of uniform families

For the family of all `k`-element subsets of `Fin n`, the `r`-colorability defect is
`n - r * (k - 1)`, with natural-number subtraction. This is the calculation used in
Theorems 2.2 and 3.6 of arXiv:1710.09434 and its prime-factor reduction.
-/

@[expose] public section

noncomputable section

open Finset

namespace TopComb

/-- The colorability defect of the `k`-element subsets of `Fin n`
(Section 4 of arXiv:1710.09434). The formula holds for every ground-set size. -/
theorem colorabilityDefect_kSets (r n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    colorabilityDefect r (kSets n k) = n - r * (k - 1) := by
  classical
  let b := k - 1
  have hmax_le : maxAvoidingCardOn r univ (kSets n k) ≤ r * b := by
    unfold maxAvoidingCardOn
    apply Finset.sup_le
    intro A hA
    have hA' := (mem_filter.mp hA).2
    have hcard (i : Fin r) : (A i).card ≤ b := by
      by_contra h
      obtain ⟨σ, hσ, hcard⟩ := exists_subset_card_eq (s := A i) (n := k) (by dsimp [b] at h; omega)
      exact hA'.2.2 i σ hcard hσ
    calc ∑ i, (A i).card ≤ ∑ _i : Fin r, b := sum_le_sum fun i _ => hcard i
      _ = r * b := by simp
  let A : Fin r → Finset (Fin n) := fun i =>
    univ.filter fun v => i.val * b ≤ v.val ∧ v.val < (i.val + 1) * b
  have hAd : ∀ i j, i ≠ j → Disjoint (A i) (A j) := by
    intro i j hij
    apply disjoint_left.mpr
    intro v hvi hvj
    have hi := (mem_filter.mp hvi).2
    have hj := (mem_filter.mp hvj).2
    have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h := Nat.mul_le_mul_right b (show i.val + 1 ≤ j.val by omega)
      omega
    · have h := Nat.mul_le_mul_right b (show j.val + 1 ≤ i.val by omega)
      omega
  have hcard (i : Fin r) : (A i).card ≤ b := by
    have hsub : (A i).image Fin.val ⊆ Ico (i.val * b) ((i.val + 1) * b) := by
      intro v hv
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hv
      exact mem_Ico.mpr (mem_filter.mp ha).2
    have h := card_le_card hsub
    rw [card_image_of_injective _ Fin.val_injective, Nat.card_Ico] at h
    have heq : (i.val + 1) * b = i.val * b + b := by ring
    omega
  have hAF : ∀ i, ∀ σ ∈ kSets n k, ¬ σ ⊆ A i := by
    intro i σ hσ hsub
    have h₁ := card_le_card hsub
    have h₂ := hcard i
    change σ.card = k at hσ
    dsimp [b] at h₂
    omega
  have hA : AvoidingTupleOn r univ (kSets n k) A :=
    ⟨fun _ => subset_univ _, hAd, hAF⟩
  have hunion : univ.biUnion A = univ.filter fun v : Fin n => v.val < r * b := by
    ext v
    simp only [A, mem_biUnion, mem_univ, true_and, mem_filter]
    constructor
    · rintro ⟨i, hi⟩
      have h := Nat.mul_le_mul_right b (show i.val + 1 ≤ r from i.isLt)
      exact lt_of_lt_of_le hi.2 h
    · intro hv
      have hb : 0 < b := by
        by_contra h
        have : b = 0 := by omega
        simp [this] at hv
      have hdiv : v.val / b < r := (Nat.div_lt_iff_lt_mul hb).mpr (by simpa [Nat.mul_comm] using hv)
      refine ⟨⟨v.val / b, hdiv⟩, ?_⟩
      change v.val / b * b ≤ v.val ∧ v.val < (v.val / b + 1) * b
      refine ⟨Nat.div_mul_le_self _ _, ?_⟩
      have h₁ := Nat.mod_lt v.val hb
      have h₂ := Nat.div_add_mod v.val b
      rw [Nat.add_mul, one_mul]
      rw [Nat.mul_comm b] at h₂
      omega
  have hsum : ∑ i, (A i).card = min n (r * b) := by
    rw [← card_biUnion (fun i _ j _ hij => hAd i j hij), hunion, Fin.card_filter_val_lt]
  have hge := hA.sum_card_le_max
  rw [hsum] at hge
  have hle := maxAvoidingCardOn_le r (univ : Finset (Fin n)) (kSets n k)
  rw [card_univ, Fintype.card_fin] at hle
  have heq : maxAvoidingCardOn r univ (kSets n k) = min n (r * b) := by omega
  simp only [colorabilityDefect, colorabilityDefectOn, card_univ, Fintype.card_fin, heq]
  dsimp [b] at *
  omega

end TopComb

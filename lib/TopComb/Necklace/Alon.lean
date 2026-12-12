module

public import TopComb.Necklace.PrimePower
public import TopComb.Necklace.Gluing

/-!
# Continuous necklace splitting

Theorem 2.2 of arXiv:1806.02484 for every positive number of classes. Prime-factor induction
combines the prime-power case with the multiplication theorem.

See N. Alon, *Splitting necklaces*, Adv. Math. 63 (1987), 247–253, for the
measure-splitting theorem.
-/

@[expose] public section

noncomputable section
open Set Finset
namespace TopComb.Necklace

/-- The one-class case accompanying Theorem 2.2 of arXiv:1806.02484 requires no cuts. -/
theorem splits_one : Splits 1 := by
  intro m f hf
  refine ⟨fun j ↦ (j.val : ℝ), ⟨?_, by norm_num, by norm_num⟩, fun _ ↦ 0, ?_⟩
  · intro i j hij
    change (i.val : ℝ) ≤ (j.val : ℝ)
    exact Nat.cast_le.mpr (Fin.le_def.mp hij)
  · intro k i j
    exact congrArg _ (Subsingleton.elim i j)

/-- Theorem 2.2 of arXiv:1806.02484: continuous necklace splitting with the prescribed
cut count, including the one-class case. -/
theorem splits {r : ℕ} (hr : 1 ≤ r) : Splits r := by
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    by_cases h1 : r = 1
    · simpa [h1] using splits_one
    obtain ⟨p, hp, hpr⟩ := Nat.exists_prime_and_dvd h1
    have hpos : 0 < r := by omega
    have hple : p ≤ r := Nat.le_of_dvd hpos hpr
    by_cases heq : p = r
    · subst p
      exact splits_of_isPrimePow hp.isPrimePow
    have hq : 1 ≤ r / p := Nat.div_pos hple hp.pos
    have hqlt : r / p < r := Nat.div_lt_self hpos hp.one_lt
    have hmul : p * (r / p) = r := Nat.mul_div_cancel' hpr
    rw [← hmul]
    exact Splits.mul hp.one_le hq (splits_of_isPrimePow hp.isPrimePow) (ih _ hqlt hq)

end TopComb.Necklace

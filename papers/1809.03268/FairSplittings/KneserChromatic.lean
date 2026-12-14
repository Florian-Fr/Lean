module

public import FairSplittings.Kneser
public import TopComb.Kneser.Schrijver

/-!
# The chromatic formula for path-stable pairs

Schrijver's lower bound and the Alon–Frankl–Lovász upper bound give the hypothesis of
Theorem 7.2 of arXiv:1809.03268 when `q = 2`.
-/

@[expose] public section

noncomputable section

open Finset TopComb

namespace FairSplittings

private theorem pathStable_of_cyclicallyStable {n s : ℕ} {σ : Finset (Fin n)}
    (hσ : IsStable s σ) : IsPathStable s σ := by
  have hordered (x y : Fin n) (hx : x ∈ σ) (hy : y ∈ σ) (hlt : x < y) :
      s ≤ Nat.dist x.val y.val := by
    have hxv : x.val < y.val := hlt
    have hyn := y.isLt
    have h := hσ x hx y hy (ne_of_lt hlt)
    have he : (y.val + n - x.val) % n = y.val - x.val := by
      rw [show y.val + n - x.val = (y.val - x.val) + n by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    rwa [he, ← Nat.dist_eq_sub_of_le (by omega)] at h
  intro x hx y hy hxy
  rcases lt_or_gt_of_ne hxy with hlt | hlt
  · exact hordered x y hx hy hlt
  · rw [Nat.dist_comm]
    exact hordered y x hy hx hlt

/-- The chromatic formula used for the two-set case of Theorem 7.2 of arXiv:1809.03268. -/
theorem chromatic_pathStable_two {n k : ℕ} (hk : 1 ≤ k) (hn : 2 * k ≤ n) :
    familyChromatic 2 {σ | σ ∈ kSets n k ∧ IsPathStable 2 σ} = n - 2 * k + 2 := by
  have hmain := familyChromatic_eq_of_subset_kSets (r := 2) (by omega) hk hn
    (S := {σ | σ ∈ kSets n k ∧ IsPathStable 2 σ}) (fun _ h => h.1) (fun c hc => by
      intro hcol
      apply not_familyColorable_two_stable hk hn
      have hsub : FamilyColorable 2 c {σ | σ ∈ kSets n k ∧ IsStable 2 σ} := by
        apply hcol.mono
        intro σ hσ
        exact ⟨hσ.1, pathStable_of_cyclicallyStable hσ.2⟩
      apply hsub.mono_colors
      omega)
  simpa only [show n - 2 * (k - 1) + 2 - 2 = n - 2 * k + 2 by omega,
    show 2 - 1 = 1 by omega, Nat.div_one] using hmain

/-- The hypothesis of Theorem 7.2 for two sets, from Schrijver and Alon–Frankl–Lovász. -/
theorem pathStableChromaticFormula_two : PathStableChromaticFormula 2 := by
  intro k n hk hn
  rw [chromatic_pathStable_two hk hn]
  omega

end FairSplittings

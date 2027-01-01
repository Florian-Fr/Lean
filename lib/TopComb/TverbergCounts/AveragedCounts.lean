module

public import TopComb.TverbergCounts.AveragedBound
public import TopComb.TverbergCounts.TranslatedCounts

/-!
# Partitions that cover the vertices and the averaged bound

The last step of the counting argument for Theorem 1.9 of arXiv:2610.32086. Let `N = (d + 1) (r -
1)` and let `f : Δ_N → ℝ^d` be a map for which every labeling with a common point of the images uses
every fixed label at most `d + 1` times, as for affine maps in general position. If the constraints
given by the matchings with `⌊(N + 1) / 2⌋` pairs and the translates of `{0, e_1, …, e_α}` are
satisfied by such labelings, then the number of unordered Tverberg partitions of `f` that cover all
vertices is at least the bound of Theorem 1.9.

* `TopComb.TverbergCounts.card_simplexDifferences`: the set `{0, e_1, …, e_α}` has `α + 1` elements;
* `TopComb.TverbergCounts.averagedBound_le_ncard`: the bound for the covering partitions.
-/

@[expose] public section

noncomputable section

open Finset
open scoped Pointwise

namespace TopComb.TverbergCounts

variable {n r d p α k s : ℕ}

/-- The set `{0, e_1, …, e_α}` has `α + 1` elements. -/
theorem card_simplexDifferences (hp : p.Prime) : #(simplexDifferences p α) = α + 1 := by
  have : Fact (1 < p) := ⟨hp.one_lt⟩
  have h1 : Function.Injective fun i : Fin α => (Pi.single i 1 : Fin α → ZMod p) := fun i j h => by
    by_contra hij
    have := congrFun h i
    simp [hij] at this
  rw [simplexDifferences, card_insert_of_notMem, card_image_of_injective _ h1, card_univ,
    Fintype.card_fin]
  simp only [mem_image, mem_univ, true_and, not_exists]
  intro i h
  have := congrFun h i
  simp at this

/-- **The averaged bound for partitions that cover the vertices** (proof of Theorem 1.9 of
arXiv:2610.32086). -/
theorem averagedBound_le_ncard (h : IsDecomposition r p α k s) (hn : n = (d + 1) * (r - 1))
    (f : (Fin (n + 1) → ℝ) → Fin d → ℝ)
    (hD : ∀ J : Fin (n + 1) → Label p α k s, HellCounting.IsGood f J →
      ∀ l : Fin s, #{v | J v = .inr l} ≤ d + 1)
    (hhit : ∀ M : Finset (Fin (n + 1) × Fin (n + 1)),
      IsOrientedMatching M → #M = (n + 1) / 2 → ∀ t : M → Fin α → ZMod p,
      ∃ J : Fin (n + 1) → Label p α k s, HellCounting.IsGood f J ∧
        Fits (translates (simplexDifferences p α : Set (Fin α → ZMod p)) t) J) :
    averagedBound r d p α k s ≤ (HellCounting.tverbergPartitions r n f).ncard := by
  classical
  have : NeZero p := ⟨h.prime.ne_zero⟩
  let T : Finset (Fin (n + 1) → Label p α k s) := {J | HellCounting.IsGood f J}
  have hT (J) : J ∈ T ↔ HellCounting.IsGood f J := by simp [T]
  have h1 := mul_choose_le_card_mul_coeff (T := T) (D := d + 1) (m := (n + 1) / 2)
    h.one_le_blocks (simplexDifferences p α)
    (fun J hJ c => by
      obtain ⟨v, hv⟩ := ((hT J).1 hJ).nonempty c
      exact ⟨v, (mem_filter.1 hv).2⟩)
    (fun J hJ x => (hT _).2 (((hT J).1 hJ).comp_equiv _)) (fun J hJ => hD J ((hT J).1 hJ))
    (Nat.mul_div_le _ _) fun M hM hm t => by
      obtain ⟨J, hJ, hfit⟩ := hhit M hM hm t
      exact ⟨J, (hT J).2 hJ, hfit⟩
  have h2 : #T ≤ r.factorial * (HellCounting.tverbergPartitions r n f).ncard := by
    have := HellCounting.card_good_le (G := Label p α k s) (card_label.trans h.eq.symm) f
    rwa [Fintype.card_subtype] at this
  have hs : s * (d + 1) ≤ n := hn ▸ h.mul_le
  rw [card_simplexDifferences h.prime, Nat.choose_symm (by omega), Nat.cast_add, Nat.cast_one]
    at h1
  have hc := h.coeff_pos (d := d)
  rw [← hn] at hc
  have hr : (0 : ℝ) < r.factorial := by exact_mod_cast r.factorial_pos
  rw [averagedBound, ← hn, ← div_eq_mul_inv, div_le_iff₀ hc, div_mul_eq_mul_div, div_le_iff₀ hr]
  refine h1.trans ?_
  calc _ ≤ ((r.factorial * (HellCounting.tverbergPartitions r n f).ncard : ℕ) : ℝ) * _ :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast h2) hc.le
    _ = _ := by push_cast; ring

end TopComb.TverbergCounts

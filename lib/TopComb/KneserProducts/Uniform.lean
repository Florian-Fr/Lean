module

public import TopComb.KneserProducts.Categorical
public import TopComb.Kneser.AlmostBounds

@[expose] public section

/-!
# Uniform Kneser hypergraphs

Clearing the ceiling in the colorability defect bound yields the equality
for a product of usual Kneser hypergraphs of arbitrary common rank.
-/

noncomputable section

namespace TopComb.KneserProducts

variable {ι : Type} [Fintype ι] [Nonempty ι] {X : ι → Type} [∀ i, Fintype (X i)]
variable {F : Families X} {r : ℕ}

/-- Theorem 1 with the ceiling written using natural division. -/
theorem rounded_defect (hr : 2 ≤ r) (ne : ∀ i, ∅ ∉ F i) :
    ((⨅ i, colorabilityDefect r (F i)) + r - 2) / (r - 1) ≤ chromatic r F :=
  ceiling_le hr (defect_bound hr ne)

/-- Theorem 2 with the ceiling written using natural division. -/
theorem rounded_alternation (hr : 2 ≤ r) (ne : ∀ i, ∅ ∉ F i) :
    ((⨅ i, Fintype.card (X i) - alternationNumber r 0 (F i)) + r - 2) / (r - 1) ≤
      chromatic r F :=
  ceiling_le hr (alternation_bound hr ne)

/-- Equality for factors attaining the colorability defect estimate. -/
theorem defect_tight (hr : 2 ≤ r) (ne : ∀ i, ∅ ∉ F i)
    (tight : ∀ i, familyChromatic r (F i) ≤ (colorabilityDefect r (F i) + r - 2) / (r - 1)) :
    chromatic r F = ⨅ i, familyChromatic r (F i) := by
  apply chromatic_eq_min hr ne
  intro i
  apply (tight i).trans
  exact Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.add_le_add_right
    (colorabilityDefect_le_card_sub_alternationNumber (by omega : 0 < r)) _) _)

/-- The families of all `kᵢ`-sets from ground sets of respective sizes `nᵢ`. -/
def usual (n k : ι → ℕ) : Families (fun i => Fin (n i)) := fun i => kSets (n i) (k i)

/-- Corollary 1 of arXiv:1410.3021. -/
theorem usual_chromatic {n k : ι → ℕ} (hr : 2 ≤ r) (hk : ∀ i, 1 ≤ k i)
    (hn : ∀ i, r * k i ≤ n i) :
    chromatic r (usual n k) = ⨅ i, familyChromatic r (kSets (n i) (k i)) := by
  apply defect_tight (F := usual n k) hr
  · intro i
    simp only [usual, mem_kSets, Finset.card_empty]
    have := hk i
    omega
  · intro i
    rw [usual, familyChromatic_kSets hr (hk i) (hn i), colorabilityDefect_kSets _ _ (hk i)]

/-- Explicit numerical form of Corollary 1. -/
theorem usual_value {n k : ι → ℕ} (hr : 2 ≤ r) (hk : ∀ i, 1 ≤ k i)
    (hn : ∀ i, r * k i ≤ n i) :
    chromatic r (usual n k) = ⨅ i, (n i - r * (k i - 1) + r - 2) / (r - 1) := by
  rw [usual_chromatic hr hk hn]
  exact iInf_congr fun i => familyChromatic_kSets hr (hk i) (hn i)

end TopComb.KneserProducts

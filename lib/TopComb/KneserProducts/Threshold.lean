module

public import TopComb.KneserProducts.Blocks

@[expose] public section

/-!
# Alternation on the factors of a composite rank

Within each of the disjoint outer parts take a longest alternating tuple
avoiding the original family. Concatenating the indices of these inner tuples
preserves alternation.
-/

noncomputable section

namespace TopComb.KneserProducts

open Finset

variable {p q c : ℕ} {X : Type}

/-- Reindex a rectangular array by a single finite type. -/
def flatten {Y : Type} (A : Fin p → Fin q → Y) (v : Fin (p * q)) : Y :=
  A (finProdFinEquiv.symm v).1 (finProdFinEquiv.symm v).2

lemma flatten_separate {A : Fin p → Finset X} {B : Fin p → Fin q → Finset X}
    (ha : Separate A) (sub : ∀ i j, B i j ⊆ A i) (hb : ∀ i, Separate (B i)) :
    Separate (flatten B) := by
  intro x y h
  obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective x
  obtain ⟨⟨k, l⟩, rfl⟩ := finProdFinEquiv.surjective y
  simp only [flatten, Equiv.symm_apply_apply]
  by_cases e : i = k
  · subst k
    exact hb i j l (fun eq => h (by rw [eq]))
  · exact (ha i k e).mono (sub i j) (sub k l)

lemma flatten_alt [LinearOrder X] {A : Fin p → Finset X} {B : Fin p → Fin q → Finset X}
    (ha : Separate A) (sub : ∀ i j, B i j ⊆ A i) (hb : ∀ i, IsAlternatingTuple (B i)) :
    IsAlternatingTuple (flatten B) := by
  refine ⟨flatten_separate ha sub (fun i => (hb i).1), ?_⟩
  intro x
  obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective x
  simp only [flatten, Equiv.symm_apply_apply]
  intro a ma b mb lt
  obtain ⟨k, ne, t, mt, u, v⟩ := (hb i).2 j a ma b mb lt
  exact ⟨finProdFinEquiv (i, k), fun he => ne (congrArg Prod.snd
    (finProdFinEquiv.injective he)), t, by simpa, u, v⟩

variable [Fintype X] [LinearOrder X] {F : Set (Finset X)}

/-- Subsets on which the inner factor forces a monochromatic matching. -/
def threshold (q c : ℕ) (F : Set (Finset X)) : Set (Finset X) :=
  {E | (q - 1) * c < E.card - alternationOn q 0 E F}

lemma threshold_empty : ∅ ∉ threshold q c F := by simp [threshold]

lemma threshold_gap (hp : 2 ≤ p) (hq : 2 ≤ q) (hne : ∅ ∉ F)
    (gap : (p * q - 1) * c < Fintype.card X - orderAlternation (p * q) 0 F) :
    (p - 1) * c < Fintype.card X - orderAlternation p 0 (threshold q c F) := by
  have h : (p - 1) * c < colorabilityDefect p (threshold q c F) := by
    by_contra! le
    obtain ⟨A, dis, avoid, card⟩ := (colorabilityDefect_le_iff threshold_empty).mp le
    choose B sub alt proper eq using fun i =>
      exists_eq_alternationOn (r := q) (m := 0) (by omega) hne (A i)
    have count (i) : (A i).card ≤ size (B i) + (q - 1) * c := by
      have ne : A i ∉ threshold q c F := fun m => avoid i (A i) m Subset.rfl
      rw [threshold, Set.mem_ofPred_eq] at ne
      rw [size, eq]
      omega
    have total : size A ≤ size (flatten B) + p * ((q - 1) * c) := by
      have e : size (flatten B) = ∑ i, size (B i) :=
        (finProdFinEquiv.symm.sum_comp fun z : Fin p × Fin q => (B z.1 z.2).card).trans
          (Fintype.sum_prod_type _)
      rw [e]
      exact (sum_le_sum fun i _ => count i).trans_eq (by simp [sum_add_distrib])
    have low : size (flatten B) ≤ orderAlternation (p * q) 0 F := by
      apply sum_card_le_orderAlternation (flatten_alt dis sub alt)
      apply (familyColorable_zero_iff_avoids (by positivity)).mpr
      intro v
      exact (familyColorable_zero_iff_avoids (by omega)).mp
        (proper (finProdFinEquiv.symm v).1) _
    have budget : p * ((q - 1) * c) + (p - 1) * c = (p * q - 1) * c := by
      rw [← mul_assoc, ← add_mul, Nat.mul_sub, Nat.mul_one]
      have : p ≤ p * q := by nlinarith
      congr 1
      omega
    change Fintype.card X ≤ size A + _ at card
    omega
  have u := orderAlternation_le_card_sub_colorabilityDefect
    (F := threshold q c F) (r := p) (by omega)
  have := colorabilityDefect_le_card p (threshold q c F)
  omega

end TopComb.KneserProducts

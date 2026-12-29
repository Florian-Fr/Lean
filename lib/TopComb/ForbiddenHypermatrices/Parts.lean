module

public import TopComb.ForbiddenHypermatrices.Rectangle
public import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv

@[expose] public section

/-!
# Summing the rectangular bounds

The possible lists of part lengths are weak compositions. To count
the cross-sectional areas perpendicular to one axis, split each of
the other parts in two. This gives weak compositions with twice as
many parts less one.
-/

noncomputable section

namespace TopComb.ForbiddenHypermatrices

open Finset
open scoped Classical

variable {ι P : Type} [Fintype ι] [Fintype P]

/-- Part lengths allowing empty parts. -/
def parts (ι : Type) [Fintype ι] (n : ℕ) :=
  piAntidiag (univ : Finset ι) n

variable {l x : ι → ℕ} {n d : ℕ}

lemma mem_parts : l ∈ parts ι n ↔ ∑ i, l i = n := by simp [parts, mem_piAntidiag]

lemma card_parts (dim : Fintype.card ι = d + 1) (n : ℕ) :
    #(parts ι n) = (n + d).choose n := by
  have h := card_finsuppAntidiag_nat_eq_choose (s := (univ : Finset ι)) n
  rw [card_univ, dim, show d + 1 + n - 1 = n + d by omega] at h
  rw [← h, finsuppAntidiag, card_map, card_attach]
  rfl

lemma parts_factorial (dim : Fintype.card ι = d + 1) (n : ℕ) :
    #(parts ι n) * n.factorial * d.factorial = (n + d).factorial := by
  rw [card_parts dim]
  simpa using Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right n d)

/-- Choices of split points on the axes other than j. -/
def cuts (j : ι) (l : ι → ℕ) :=
  Fintype.piFinset (fun i => if i ∈ univ.erase j then range (l i + 1) else {0})

lemma card_cuts (j : ι) (l : ι → ℕ) : #(cuts j l) = area l j := by
  rw [cuts, Fintype.card_piFinset]
  simp only [apply_ite Finset.card, card_range, card_singleton]
  rw [prod_ite_mem univ (univ.erase j) (fun i => l i + 1), univ_inter]
  rfl

lemma cut_spec {j : ι} (h : x ∈ cuts j l) : x ≤ l ∧ x j = 0 := by
  have u := Fintype.mem_piFinset.mp h
  have z : x j = 0 := by simpa using u j
  refine ⟨fun i => ?_, z⟩
  by_cases a : i = j
  · simp [a, z]
  · simpa [a, Nat.lt_succ_iff] using u i

/-- Encode a split composition by its remainders and the chosen initial pieces. -/
def splitParts (j : ι) (z : Σ _ : ι → ℕ, ι → ℕ) :
    ι ⊕ ↥(univ.erase j) → ℕ :=
  Sum.elim (fun i => z.1 i - z.2 i) (fun i => z.2 i)

lemma sum_area_axis (dim : Fintype.card ι = d + 1) (n : ℕ) (j : ι) :
    ∑ l ∈ parts ι n, area l j ≤ (n + 2 * d).choose n := by
  have sz : Fintype.card (ι ⊕ ↥(univ.erase j)) = 2 * d + 1 := by
    rw [Fintype.card_sum, Fintype.card_coe, card_erase_of_mem (mem_univ _), card_univ, dim]
    omega
  simp_rw [← card_cuts]
  rw [← card_sigma, ← card_parts sz]
  refine card_le_card_of_injOn (splitParts j) ?_ ?_
  · rintro ⟨l, x⟩ m
    obtain ⟨a, b⟩ := mem_sigma.mp m
    obtain ⟨le, z⟩ := cut_spec b
    have xx : ∑ i : ↥(univ.erase j), x i = ∑ i, x i := by
      change x j = 0 at z
      simpa [z] using (sum_attach (univ.erase j) x).trans
        (show ∑ i ∈ univ.erase j, x i = ∑ i, x i by
          simpa [z] using sum_erase_add univ x (mem_univ j))
    apply mem_parts.mpr
    rw [Fintype.sum_sum_type]
    change (∑ i, (l i - x i)) + (∑ i : ↥(univ.erase j), x i) = n
    rw [xx, sum_tsub_distrib _ (fun i _ => le i), Nat.sub_add_cancel (sum_le_sum
      (fun i _ => le i)), mem_parts.mp a]
  · rintro ⟨l, x⟩ m ⟨q, y⟩ v e
    obtain ⟨xl, xz⟩ := cut_spec (mem_sigma.mp m).2
    obtain ⟨yq, yz⟩ := cut_spec (mem_sigma.mp v).2
    have eq : x = y := by
      ext i
      by_cases h : i = j
      · exact h.symm ▸ (xz.trans yz.symm)
      · exact congrFun e (Sum.inr ⟨i, by simp [h]⟩)
    have eq' : l = q := by
      ext i
      have a : l i - x i = q i - y i := congrFun e (Sum.inl i)
      have b : x i ≤ l i := xl i
      have c : y i ≤ q i := yq i
      rw [eq] at a b
      omega
    rw [eq, eq']

lemma sum_area (dim : Fintype.card ι = d + 1) (n : ℕ) :
    ∑ l ∈ parts ι n, ∑ i, area l i ≤ (d + 1) * (n + 2 * d).choose n := by
  rw [sum_comm]
  simpa [dim] using sum_le_sum (s := univ) (fun i _ => sum_area_axis dim n i)

end TopComb.ForbiddenHypermatrices

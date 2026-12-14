module

public import FairSplittings.Defs
public import TopComb.Tverberg.Constraints.Ambient
public import TopComb.Kneser.Stretched

/-!
# The Tverberg criterion for fair splittings

Theorem 1.1 and Remark 4.1 of arXiv:1809.03268. A constraint for each part bounds the number
of vertices of a face in that part. Counting general position forces every bound to be an
equality, giving both fairness and equal cardinalities.
-/

@[expose] public section

noncomputable section

open Finset TopComb
open scoped BigOperators

namespace FairSplittings

variable {q m N d n : ℕ}

/-- A quota on one part of the partition. -/
def partCx (c : Fin (N + 1) → Fin m) (j : Fin m) (a : ℕ) : Cx N where
  faces := {σ | σ.Nonempty ∧ (σ ∩ part c j).card ≤ a}
  nonempty_of_mem _ h := h.1
  down_closed _ h _ hsub hne :=
    ⟨hne, (card_le_card (inter_subset_inter hsub subset_rfl)).trans h.2⟩

/-- The quota complex for a part of size `q * (a + 1) - 1` is unavoidable. -/
theorem partCx_unavoidable (K : Cx N)
    (c : Fin (N + 1) → Fin m) (j : Fin m) (a : ℕ)
    (hpart : (part c j).card < q * (a + 1)) :
    CxUnavoidable q K (partCx c j a) := by
  intro S hS hdisj
  by_contra h
  have hlarge (i : Fin q) : a + 1 ≤ (S i ∩ part c j).card := by
    have hi : ¬ S i ∈ (partCx c j a).faces := fun hi => h ⟨i, hi⟩
    change ¬ ((S i).Nonempty ∧ (S i ∩ part c j).card ≤ a) at hi
    have hne := K.nonempty_of_mem _ (hS i)
    have hnle : ¬ (S i ∩ part c j).card ≤ a := fun hle => hi ⟨hne, hle⟩
    omega
  have hsum : q * (a + 1) ≤ ∑ i, (S i ∩ part c j).card := by
    simpa using sum_le_sum (fun i (_ : i ∈ (univ : Finset (Fin q))) => hlarge i)
  have hupper : ∑ i, (S i ∩ part c j).card ≤ (part c j).card := by
    rw [← card_inter_biUnion S hdisj]
    exact card_le_card inter_subset_left
  omega

/-- The counting form of Theorem 1.1 of arXiv:1809.03268, for any ambient complex. -/
theorem exact_splitting_of_tverberg (hq : 2 ≤ q) (K : Cx N)
    (c : Fin (N + 1) → Fin m) (a : Fin m → ℕ)
    (hpart : ∀ j, (part c j).card = q * (a j + 1) - 1)
    (hN : N + 1 = (q - 1) * (d + m + 1) + 1)
    (hK : TverbergCx q (d + m) K) :
    ∃ S : Fin q → Finset (Fin (N + 1)), (∀ i, S i ∈ K.faces) ∧
      IsAlmostFairSplitting c S ∧ IsBalanced S ∧
      (∀ i j, (S i ∩ part c j).card = a j) ∧
      ImagesMeet (affMap (stretchedPts d (N + 1))) S := by
  have hpos (j : Fin m) : 1 ≤ q * (a j + 1) := by nlinarith
  have hsum : N + 1 + m = q * ((∑ j, a j) + m) := by
    calc
      N + 1 + m = (∑ j, (part c j).card) + ∑ _ : Fin m, 1 := by
        simp [sum_card_part]
      _ = ∑ j, ((part c j).card + 1) := (sum_add_distrib).symm
      _ = ∑ j, q * (a j + 1) := by
        apply sum_congr rfl
        intro j _
        rw [hpart j, Nat.sub_add_cancel (hpos j)]
      _ = q * ((∑ j, a j) + m) := by simp [sum_add_distrib, ← mul_sum]
  have hnum : q * (∑ j, a j) = (q - 1) * (d + 1) + 1 := by
    rw [hN] at hsum
    have hq' : q - 1 + 1 = q := by omega
    nlinarith
  obtain ⟨S, hS, hdisj, hmeet⟩ := exists_tverberg_of_unavoidable hK
    (fun j => partCx c j (a j))
    (fun j => partCx_unavoidable K c j (a j) (by
      rw [hpart j]
      exact Nat.sub_lt (lt_of_lt_of_le Nat.zero_lt_one (hpos j)) (by omega)))
    (affMap (stretchedPts d (N + 1))) (continuous_affMap _).continuousOn
  have hbound (i : Fin q) (j : Fin m) : (S i ∩ part c j).card ≤ a j :=
    ((hS i).2 j).2
  have hrow (i : Fin q) : (S i).card ≤ ∑ j, a j := by
    rw [← sum_card_inter_part c (S i)]
    exact sum_le_sum (fun j _ => hbound i j)
  have hlow : (q - 1) * (d + 1) + 1 ≤ ∑ i, (S i).card :=
    card_le_of_isTverbergTuple_stretchedPts (by omega)
      ((imagesMeet_affMap_stretched_iff hdisj).mp hmeet)
  have htotal : ∑ i, (S i).card = ∑ _ : Fin q, (∑ j, a j) := by
    apply Nat.le_antisymm (sum_le_sum (fun i _ => hrow i))
    simpa [hnum] using hlow
  have hroweq (i : Fin q) : (S i).card = ∑ j, a j :=
    (sum_eq_sum_iff_of_le (fun i _ => hrow i)).mp htotal i (mem_univ _)
  have hcounts (i : Fin q) (j : Fin m) : (S i ∩ part c j).card = a j := by
    apply (sum_eq_sum_iff_of_le (fun j _ => hbound i j)).mp
      ((sum_card_inter_part c (S i)).trans (hroweq i)) j (mem_univ _)
  obtain ⟨hfair, hbal⟩ := almostFair_balanced_of_exact (by omega) c a S hpart hdisj hcounts
  exact ⟨S, fun i => (hS i).1, hfair, hbal, hcounts, hmeet⟩

/-- Theorem 1.1 and Remark 4.1 of arXiv:1809.03268, with the ambient-complex
generality of Remark 8.1. -/
theorem theorem_1_1_complex (hq : 2 ≤ q) (hn : m + 1 ≤ n) (K : Cx N)
    (c : Fin (N + 1) → Fin m) (k : Fin m → ℕ) (hk : ∀ j, 1 ≤ k j)
    (hpart : ∀ j, (part c j).card = q * k j - 1)
    (hN : N + 1 = (q - 1) * n + 1) (hK : TverbergCx q (n - 1) K) :
    ∃ S : Fin q → Finset (Fin (N + 1)), (∀ i, S i ∈ K.faces) ∧
      IsAlmostFairSplitting c S ∧ IsBalanced S ∧
      ∀ i j, (S i ∩ part c j).card = k j - 1 := by
  have hd : n - m - 1 + m = n - 1 := by omega
  have hn' : n - m - 1 + m + 1 = n := by omega
  obtain ⟨S, hS, hfair, hbal, hcount, -⟩ := exact_splitting_of_tverberg
    (d := n - m - 1) hq K c (fun j => k j - 1)
    (by intro j; simpa [Nat.sub_add_cancel (hk j)] using hpart j)
    (by simpa [hn'] using hN) (by simpa [hd] using hK)
  exact ⟨S, hS, hfair, hbal, hcount⟩

/-- Theorem 1.1 of arXiv:1809.03268: the Tverberg criterion gives an almost fair
splitting into independent sets. The sets also satisfy the balance of Remark 4.1. -/
theorem theorem_1_1 (hq : 2 ≤ q) (hn : m + 1 ≤ n)
    (G : SimpleGraph (Fin (N + 1))) (c : Fin (N + 1) → Fin m)
    (k : Fin m → ℕ) (hk : ∀ j, 1 ≤ k j)
    (hpart : ∀ j, (part c j).card = q * k j - 1)
    (hN : N + 1 = (q - 1) * n + 1) (hK : TverbergCx q (n - 1) (indCx G)) :
    ∃ S : Fin q → Finset (Fin (N + 1)), (∀ i, IsIndep G (S i)) ∧
      IsAlmostFairSplitting c S ∧ IsBalanced S ∧
      ∀ i j, (S i ∩ part c j).card = k j - 1 := by
  obtain ⟨S, hS, hfair, hbal, hcount⟩ :=
    theorem_1_1_complex hq hn (indCx G) c k hk hpart hN hK
  exact ⟨S, fun i => (mem_indCx.mp (hS i)).2, hfair, hbal, hcount⟩

/-- Remark 4.1 of arXiv:1809.03268: the splitting has equal counts within every partition
block, and hence equal cardinalities. -/
theorem remark_4_1 (hq : 2 ≤ q) (hn : m + 1 ≤ n)
    (G : SimpleGraph (Fin (N + 1))) (c : Fin (N + 1) → Fin m)
    (k : Fin m → ℕ) (hk : ∀ j, 1 ≤ k j)
    (hpart : ∀ j, (part c j).card = q * k j - 1)
    (hN : N + 1 = (q - 1) * n + 1) (hK : TverbergCx q (n - 1) (indCx G)) :
    ∃ S : Fin q → Finset (Fin (N + 1)), (∀ i, IsIndep G (S i)) ∧
      IsAlmostFairSplitting c S ∧ (∀ i j, (S i ∩ part c j).card = k j - 1) ∧
      ∀ i, (S i).card = ∑ j, (k j - 1) := by
  obtain ⟨S, hS, hfair, -, hcount⟩ := theorem_1_1 hq hn G c k hk hpart hN hK
  refine ⟨S, hS, hfair, hcount, fun i => ?_⟩
  rw [← sum_card_inter_part c (S i)]
  simp only [hcount]

end FairSplittings

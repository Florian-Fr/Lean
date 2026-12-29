module

public import TopComb.EquitableKneser.Balance
public import Mathlib.Logic.Equiv.Fin.Basic

/-! # Equitable colorability defect under products -/

@[expose] public section

namespace TopComb.EquitableKneser

open Finset

variable {α : Type*} [DecidableEq α] {s : α → ℕ} {p q t : ℕ}
  {F : Set (Finset α)}

/-- Unit multiplicity on the vertices of an induced subhypergraph. -/
def unitOn (U : Finset α) (x : α) : ℕ := if x ∈ U then 1 else 0

/-- Concatenation of the inner tuples. -/
def combine (B : Fin p → Fin q → Finset α) (x : Fin (p*q)) : Finset α :=
  B (finProdFinEquiv.symm x).1 (finProdFinEquiv.symm x).2

theorem combine_admissible {A : Fin p → Finset α} {B : Fin p → Fin q → Finset α}
    (ha : Admissible s A) (hb : ∀ i, Admissible (unitOn (A i)) (B i)) :
    Admissible s (combine B) := by
  have h : Admissible s (fun ij : Fin p × Fin q => B ij.1 ij.2) := by
    intro x
    rw [card_filter, Fintype.sum_prod_type]
    apply le_trans _ (ha x)
    rw [card_filter]
    refine sum_le_sum fun i _ => ?_
    rw [← card_filter]
    exact hb i x
  exact h.reindex finProdFinEquiv.symm

variable [Fintype α]

theorem sum_unitOn (U : Finset α) : (∑ x, unitOn U x) = #U := by
  simp [unitOn]

/-- The auxiliary hypergraph of subsets whose induced equitable defect is too large. -/
def large (q t : ℕ) (F : Set (Finset α)) : Set (Finset α) :=
  {U | t < defect q (unitOn U) F}

theorem empty_not_large (q t : ℕ) (F : Set (Finset α)) : ∅ ∉ large q t F := by
  simp [large, defect, sum_unitOn]

/-- Trimming every block to its own required total keeps the totals within one. -/
theorem trim_block (hq : 2 ≤ q) (hF : ∅ ∉ F) {U : Finset α} (hu : U ∉ large q t F) :
    ∃ B : Fin q → Finset α, Avoids (unitOn U) F B ∧ (∑ j, #(B j)) = #U - t := by
  have : Nonempty (Fin q) := ⟨⟨0,by omega⟩⟩
  obtain ⟨A,ha,he⟩ := maximal q (unitOn U) hF
  have hle : #U - t ≤ ∑ j, #(A j) := by
    change ¬ t < (∑ x, unitOn U x) - covered q (unitOn U) F at hu
    rw [sum_unitOn] at hu
    omega
  obtain ⟨B,hB,hb,ht⟩ := ha.2.1.trim hle
  exact ⟨B,⟨ha.1.mono hB,hb,fun j E he' hs => ha.2.2 j E he' (hs.trans (hB j))⟩,ht⟩

/-- **Lemma 4.** The product estimate with a common budget `t` per outer part. -/
theorem defect_product (p : ℕ) (hq : 2 ≤ q) (s : α → ℕ) (t : ℕ) (hF : ∅ ∉ F) :
    defect (p*q) s F ≤ defect p s (large q t F) + p*t := by
  obtain ⟨A,ha,he⟩ := maximal p s (empty_not_large q t F)
  choose B hb ht using fun i => trim_block hq hF
    (show A i ∉ large q t F from fun hm => ha.2.2 i _ hm Subset.rfl)
  have hav : Avoids s F (combine B) := by
    refine ⟨combine_admissible ha.1 (fun i => (hb i).1), ?_, fun x => (hb _).2.2 _⟩
    intro x y
    let i := (finProdFinEquiv.symm x).1
    let j := (finProdFinEquiv.symm y).1
    have hle : (∑ k, #(B i k)) ≤ (∑ k, #(B j k)) + 1 := by
      rw [ht,ht]
      have := ha.2.1 i j
      omega
    exact (hb i).2.1.compare (hb j).2.1 hle _ _
  have hsum : (∑ x, #(combine B x)) = ∑ i, ∑ j, #(B i j) := by
    exact (finProdFinEquiv.symm.sum_comp (fun z : Fin p × Fin q => #(B z.1 z.2))).trans
      (Fintype.sum_prod_type _)
  have hle : (∑ i, #(A i)) ≤ (∑ x, #(combine B x)) + p*t := by
    rw [hsum]
    calc
      _ ≤ ∑ i, ((∑ j, #(B i j)) + t) :=
        sum_le_sum fun i _ => by rw [ht]; omega
      _ = _ := by rw [sum_add_distrib]; simp
  have := hav.le
  unfold defect
  omega

end TopComb.EquitableKneser

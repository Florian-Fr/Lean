module

public import TopComb.Combinatorics.DenseBoxes
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finding a box with logarithmically many vertices per part

For the lower bound of arXiv:1610.05053 count arrays on all but one of the parts,
then choose distinct common neighbours in the remaining part. This saves one
power of the side length in the exponent of the density.
-/

@[expose] public section
noncomputable section
namespace TopComb.TopologicalPach

open Finset

variable {d n s : ℕ} {δ : ℝ}

/-- A complete partite subhypergraph on equal sides. -/
def HasBox (A : Finset (Fin (d+1) → Fin n)) (s : ℕ) : Prop :=
  ∃ v : Fin (d+1) → Fin s → Fin n, (∀ i, Function.Injective (v i)) ∧ v ∈ boxArrays A s

private def slice (A : Finset (Fin (d+1) → Fin n)) (a : Fin n) : Finset (Fin d → Fin n) :=
  {w | (Fin.cons a w : Fin (d+1) → Fin n) ∈ A}

private theorem sum_slices (A : Finset (Fin (d+1) → Fin n)) :
    ∑ a, #(slice A a) = #A := by
  rw [← card_sigma]
  refine card_nbij' (fun p => Fin.cons p.1 p.2) (fun v => ⟨v 0, Fin.tail v⟩) ?_ ?_ ?_ ?_
  · rintro ⟨a, w⟩ h
    simpa [slice] using h
  · intro v hv
    simpa [slice] using hv
  · rintro ⟨a, w⟩ -
    simp
  · intro v _
    simp

private def neigh (A : Finset (Fin (d+1) → Fin n)) (v : Fin d → Fin s → Fin n) :=
  univ.filter fun a => v ∈ boxArrays (slice A a) s

private theorem extend_box {A : Finset (Fin (d+1) → Fin n)} {v : Fin d → Fin s → Fin n}
    (h : ∀ i, Function.Injective (v i)) (hc : s ≤ #(neigh A v)) : HasBox A s := by
  obtain ⟨e⟩ : Nonempty (Fin s ↪ ↥(neigh A v)) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hc)
  let w : Fin (d+1) → Fin s → Fin n := Fin.cons (fun j => (e j).val) v
  refine ⟨w, ?_, mem_boxArrays.mpr fun g => ?_⟩
  · intro i
    cases i using Fin.cases with
    | zero => simp only [w, Fin.cons_zero]; exact Subtype.val_injective.comp e.injective
    | succ i => simpa [w] using h i
  have hm := mem_boxArrays.mp (mem_filter.mp (e (g 0)).property).2 (Fin.tail g)
  rw [← Fin.cons_self_tail (fun i => w i (g i))]
  simpa [Fin.tail_def, w, slice] using hm

private theorem lower_sum [NeZero n] (A : Finset (Fin (d+1) → Fin n)) (s : ℕ)
    (hδ : 0 < δ) (ha : δ * (n:ℝ)^(d+1) ≤ #A) :
    δ ^ s ^ d * n * (n:ℝ)^(d*s) ≤ ∑ v : Fin d → Fin s → Fin n, (#(neigh A v):ℝ) := by
  let ρ (a : Fin n) : ℝ := #(slice A a) / (n:ℝ)^d
  have hn : 0 < (n:ℝ) := by exact_mod_cast (NeZero.pos n)
  have hA : δ * #(univ : Finset (Fin n)) ≤ ∑ a, ρ a := by
    unfold ρ
    rw [← sum_div, ← Nat.cast_sum, sum_slices, card_univ, Fintype.card_fin,
      le_div_iff₀ (by positivity), mul_assoc, mul_comm (n:ℝ), ← pow_succ]
    exact ha
  have hp := pow_mul_card_le_sum_pow univ (f := ρ)
    (fun _ _ => by unfold ρ; positivity) hδ.le hA (s^d)
  rw [card_univ, Fintype.card_fin] at hp
  have hb := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := (univ : Finset (Fin n))) (t := (univ : Finset (Fin d → Fin s → Fin n)))
    (fun a v => v ∈ boxArrays (slice A a) s)
  simp only [bipartiteAbove, bipartiteBelow, filter_mem_eq_inter, univ_inter] at hb
  unfold neigh
  rw [← Nat.cast_sum, ← hb, Nat.cast_sum]
  refine (mul_le_mul_of_nonneg_right hp (by positivity : 0 ≤ (n:ℝ)^(d*s))).trans ?_
  rw [sum_mul]
  refine sum_le_sum fun i _ => ?_
  have hc : ρ i * (Fintype.card (Fin n) : ℝ)^Fintype.card (Fin d) ≤ #(slice A i) := by
    simp [ρ, div_mul_cancel₀ _ (by positivity : (n:ℝ)^d ≠ 0)]
  simpa using pow_mul_le_card_boxArrays (slice A i) s (by unfold ρ; positivity) hc

private theorem upper_sum (A : Finset (Fin (d+1) → Fin n))
    (h : ¬ HasBox A s) :
    ∑ v : Fin d → Fin s → Fin n, (#(neigh A v):ℝ) ≤
      ((d:ℝ) * s^2 + s) * (n:ℝ)^(d*s) := by
  let T := Fin d → Fin s → Fin n
  let B : Finset T := univ.filter fun v => ¬ ∀ i, Function.Injective (v i)
  have hh : ∑ v : T, #(neigh A v) ≤ ∑ v : T, ((if v ∈ B then n else 0) + s) := by
    refine sum_le_sum fun v _ => ?_
    split
    · exact le_add_right (by simpa using card_le_univ (neigh A v))
    · rename_i hv
      have hi : ∀ i, Function.Injective (v i) := by simpa [B] using hv
      exact (Nat.lt_of_not_ge fun hs => h (extend_box hi hs)).le.trans (Nat.le_add_left _ _)
  have hc : #B * n ≤ d * s^2 * n^(d*s) := by
    simpa [B] using card_filter_not_injective_mul_le (ι := Fin d) (V := Fin n) s
  have eq : Fintype.card T = n^(d*s) := by
    simp [T, ← pow_mul, Nat.mul_comm]
  rw [sum_add_distrib, ← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, sum_const,
    card_univ, eq, smul_eq_mul, smul_eq_mul] at hh
  rw [← Nat.cast_sum, add_mul, mul_comm (s:ℝ)]
  exact_mod_cast hh.trans (Nat.add_le_add_right hc _)

/-- A sufficient side length estimate for the box in Theorem 4.2 of arXiv:1610.05053. -/
theorem hasBox_of_dense [NeZero n] {A : Finset (Fin (d+1) → Fin n)}
    (hδ : 0 < δ) (ha : δ * (n:ℝ)^(d+1) ≤ #A)
    (hs : (d:ℝ) * s^2 + s < δ ^ s ^ d * n) : HasBox A s := by
  by_contra h
  have hn : 0 < (n:ℝ) := by exact_mod_cast (NeZero.pos n)
  exact (mul_lt_mul_of_pos_right hs (by positivity : 0 < (n:ℝ)^(d*s))).not_ge
    ((lower_sum A s hδ ha).trans (upper_sum A h))

end TopComb.TopologicalPach

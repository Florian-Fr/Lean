module

public import TopComb.TopologicalPach.Lattice
public import TopComb.TopologicalPach.Incidence
public import TopComb.TopologicalPach.Variance

/-! # Applying the incidence bound to linear forms, arXiv:1610.05053 -/

@[expose] public section
noncomputable section
namespace TopComb.TopologicalPach
open Finset
open scoped Classical

private theorem arithmetic {N b q h t m M : ℕ} (hN : 0 < N) (he : b * q = N)
    (hq : 2 * h ≤ q) (ht : t ≤ h) (hc : N ≤ t * b + h * M) (hm : M * m ≤ q * N) :
    m ≤ 2 * h * q := by
  have hhalf : 2 * (t * b) ≤ N := by
    rw [← he, ← mul_assoc, mul_comm b]
    exact Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left 2 ht).trans hq)
  have hle : N ≤ 2 * h * M := by rw [mul_assoc]; omega
  apply Nat.le_of_mul_le_mul_right _ hN
  rw [mul_comm m, mul_assoc]
  apply (Nat.mul_le_mul_right m hle).trans
  simpa only [mul_assoc] using Nat.mul_le_mul_left (2*h) hm

/-- A finite field with at least `2(d+1)` elements gives an upper bound for
`n` up to the size of the affine chart. -/
theorem field_bound (F : Type) [Field F] [Fintype F] {d n : ℕ} [NeZero n]
    (hq : 2 * (d+1) ≤ Fintype.card F) (hn : n ≤ Fintype.card F ^ d) :
    number d n ≤ 2 * (d+1) * Fintype.card F := by
  have : Finite (Form F d) := Finite.of_injective DFunLike.coe DFunLike.coe_injective
  let : Fintype (Form F d) := Fintype.ofFinite _
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Fin n) (β := Fin d → F)
    (by simpa [Fintype.card_fun] using hn)
  let a (w : Vert d n) := Submodule.span F {chart (e w.2)}
  let rk (L : Submodule F (Fin (d+1) → F)) := Module.finrank F L
  have hrk : StrictMono rk := fun _ _ h => Submodule.finrank_lt_finrank_of_lt h
  have ha (w) : a w ≠ ⊥ := by
    simp [a, chart_ne_zero]
  obtain ⟨v, T, hv, hT, h⟩ := pach_blocks hrk (by simp [rk]) (d := d)
    (by simp [rk]) a ha
  let U := insert (0,0) T
  have hU : #U ≤ d+1 :=
    (card_insert_le _ _).trans (Nat.succ_le_succ hT)
  let B (w : Vert d n) := through (e w.2)
  have hB (w) : #(B w) ≤ #(B (0,0)) := by
    apply Nat.le_of_mul_le_mul_right _ (Fintype.card_pos (α := F))
    simp only [B, through_card]
    exact le_rfl
  have hcover (ℓ : Form F d) (_ : ℓ ∈ univ) (hh : ∀ i, ∃ j, ℓ ∈ B (i, v i j)) :
      ∃ w ∈ U, ℓ ∈ B w := by
    by_cases hz : ℓ = 0
    · exact ⟨(0,0), mem_insert_self .., hz ▸ through_all _⟩
    have key (w) : ℓ ∈ B w ↔ a w ≤ ℓ.ker := by
      simp [B, a, Submodule.span_singleton_le_iff_mem]
    obtain ⟨w,hw,hw'⟩ := h ℓ.ker (mt LinearMap.ker_eq_top.mp hz)
      (fun i => (hh i).imp fun j hj => (key _).mp hj)
    exact ⟨w, mem_insert_of_mem hw, (key _).mpr hw'⟩
  obtain ⟨i, hi⟩ := blocking_count univ B v U hB hcover
  rw [card_univ] at hi
  apply arithmetic Fintype.card_pos (through_card (e 0)) hq hU hi
  apply card_missed_mul (fun j => through (e (v i j))) (fun j => through_card _)
  exact fun j k hjk => through_pair (mt (fun he => hv i (e.injective he)) hjk)

end TopComb.TopologicalPach

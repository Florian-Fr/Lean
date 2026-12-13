module

public import TopComb.Kneser.Box
public import Mathlib.Data.ZMod.Basic

/-!
# The example of Remark 3.5

The `3`-uniform hypergraph `H` on `V = {v_0, …, v_6}` (here `Fin 7`) whose hyperedges are the
`3`-element sets with exactly two vertices in `A = {v_1, v_2, v_3}` or exactly two vertices in
`B = {v_4, v_5, v_6}`. It has chromatic number `3` (`remark_3_5_chromatic`), and the coloring
`c(v_i) = 0` on `A`, `1` on `B`, `c(v_0) = 2` has no zero-sum hyperedge (`remark_3_5_zeroSum`).
-/

@[expose] public section

noncomputable section

open Finset TopComb

namespace ZeroSumRamsey

/-- The class `A = {v_1, v_2, v_3}` of Remark 3.5. -/
def remarkA : Finset (Fin 7) := {1, 2, 3}

/-- The class `B = {v_4, v_5, v_6}` of Remark 3.5. -/
def remarkB : Finset (Fin 7) := {4, 5, 6}

/-- The hypergraph of Remark 3.5: the `3`-sets with exactly two vertices in `A` or exactly two
vertices in `B`. -/
def remarkH : Set (Finset (Fin 7)) :=
  {e | e.card = 3 ∧ ((e ∩ remarkA).card = 2 ∨ (e ∩ remarkB).card = 2)}

/-- The coloring of Remark 3.5: `0` on `A`, `1` on `B`, `2` at `v_0`. -/
def remarkColoring : Fin 7 → ZMod 3 := ![2, 0, 0, 0, 1, 1, 1]

/-- Fifteen hyperedges of `H` that already admit no proper `2`-coloring: two vertices of `A`
with a third vertex outside `A`, and two vertices of `B` with `v_0`. -/
def remarkTriples : List (Fin 7 × Fin 7 × Fin 7) :=
  [(1, 2, 0), (1, 2, 4), (1, 2, 5), (1, 2, 6), (1, 3, 0), (1, 3, 4), (1, 3, 5), (1, 3, 6),
    (2, 3, 0), (2, 3, 4), (2, 3, 5), (2, 3, 6), (4, 5, 0), (4, 6, 0), (5, 6, 0)]

theorem remarkTriples_mem :
    ∀ t ∈ remarkTriples, ({t.1, t.2.1, t.2.2} : Finset (Fin 7)) ∈ remarkH := by
  simp only [remarkH, Set.mem_ofPred_eq]
  decide +kernel

theorem remarkTriples_mono : ∀ a0 a1 a2 a3 a4 a5 a6 : Fin 2, ∃ t ∈ remarkTriples,
    (![a0, a1, a2, a3, a4, a5, a6] : Fin 7 → Fin 2) t.1 = ![a0, a1, a2, a3, a4, a5, a6] t.2.1 ∧
    (![a0, a1, a2, a3, a4, a5, a6] : Fin 7 → Fin 2) t.2.1 =
      ![a0, a1, a2, a3, a4, a5, a6] t.2.2 := by
  decide +kernel

theorem remark_zeroSum_aux :
    ∀ e : Finset (Fin 7), e ∈ remarkH → ∑ v ∈ e, remarkColoring v ≠ 0 := by
  simp only [remarkH, Set.mem_ofPred_eq]
  decide +kernel

/-- `H` is not `2`-colorable. -/
theorem remarkH_not_two_colorable : ¬ HypergraphColorable remarkH 2 := by
  rintro ⟨col, hcol⟩
  obtain ⟨t, ht, h1, h2⟩ :=
    remarkTriples_mono (col 0) (col 1) (col 2) (col 3) (col 4) (col 5) (col 6)
  have hv : (![col 0, col 1, col 2, col 3, col 4, col 5, col 6] : Fin 7 → Fin 2) = col := by
    funext i
    fin_cases i <;> rfl
  rw [hv] at h1 h2
  obtain ⟨u, hu, v, hv', hne⟩ := hcol _ (remarkTriples_mem t ht)
  simp only [mem_insert, mem_singleton] at hu hv'
  rcases hu with rfl | rfl | rfl <;> rcases hv' with rfl | rfl | rfl <;> simp_all

/-- A proper `3`-coloring of `H`: the vertices of `A`, and those of `B`, get distinct colors. -/
def remarkProper : Fin 7 → Fin 3 := ![0, 0, 1, 2, 0, 1, 2]

theorem remarkProper_injOn :
    (∀ u ∈ remarkA, ∀ v ∈ remarkA, u ≠ v → remarkProper u ≠ remarkProper v) ∧
      ∀ u ∈ remarkB, ∀ v ∈ remarkB, u ≠ v → remarkProper u ≠ remarkProper v := by
  decide

/-- `H` is `3`-colorable. -/
theorem remarkH_three_colorable : HypergraphColorable remarkH 3 := by
  refine ⟨remarkProper, fun e he => ?_⟩
  have key : ∀ S : Finset (Fin 7), (∀ u ∈ S, ∀ v ∈ S, u ≠ v → remarkProper u ≠ remarkProper v) →
      (e ∩ S).card = 2 → ∃ u ∈ e, ∃ v ∈ e, remarkProper u ≠ remarkProper v := by
    intro S hS hcard
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < (e ∩ S).card)
    rw [mem_inter] at hu hv
    exact ⟨u, hu.1, v, hv.1, hS u hu.2 v hv.2 huv⟩
  rcases he.2 with h | h
  · exact key remarkA remarkProper_injOn.1 h
  · exact key remarkB remarkProper_injOn.2 h

/-- **Remark 3.5** (the example). The `3`-uniform hypergraph `H` has chromatic number `3`, and the
coloring `c` has no zero-sum hyperedge. -/
theorem remark_3_5 : (∀ e ∈ remarkH, e.card = 3) ∧ hypergraphChromatic remarkH = 3 ∧
    ∀ e ∈ remarkH, ∑ v ∈ e, remarkColoring v ≠ 0 := by
  refine ⟨fun e he => he.1, le_antisymm (hypergraphChromatic_le remarkH_three_colorable) ?_,
    remark_zeroSum_aux⟩
  exact lt_hypergraphChromatic_of_not_colorable remarkH (fun e he => by rw [he.1]; omega)
    remarkH_not_two_colorable

end ZeroSumRamsey

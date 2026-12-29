module

public import TopComb.TernaryGraphs.Construction

/-! # Reduced Betti numbers of ternary graphs (arXiv:2011.10939, Theorems 1.1 and 1.2) -/

@[expose] public section

namespace TopComb.TernaryGraphs
open Finset SetChain Leray

variable {V : Type*} [LinearOrder V] [Fintype V] {G : SimpleGraph V} {W : Finset V}
  {K : Type*} [Field K]

theorem empty_indep : Tag K (indep G ∅) 0 := by
  have he : indep G ∅ = {∅} := by
    ext s
    change (s ⊆ ∅ ∧ G.IsIndepSet s) ↔ s = ∅
    simp [SimpleGraph.isIndepSet_iff]
    rintro rfl
    simp
  rw [he]
  have h : weight ({∅} : Set (Finset V)) = 1 := by
    classical
    unfold weight
    simp [sum_filter]
  refine ⟨by omega, by simp [h], by simp [h], fun j hj => acyc_of_card_ne ?_⟩
  rintro _ (rfl : _ = ∅)
  rw [card_empty]
  omega

theorem Minimal.nonempty (h : Minimal K G W) : W.Nonempty := by
  rcases W.eq_empty_or_nonempty with rfl | h'
  · exact (h.1 ⟨_, empty_indep⟩).elim
  exact h'

/-- An obstruction to the one-degree statement contains a minimal obstruction. -/
theorem minimal_subset (h : ¬ Good K (indep G W)) : ∃ T ⊆ W, Minimal K G T := by
  induction W using Finset.strongInductionOn with
  | _ W ih =>
    by_cases he : ∀ T ⊂ W, Good K (indep G T)
    · exact ⟨W, Subset.refl _, h, he⟩
    push Not at he
    obtain ⟨T, ht, hn⟩ := he
    obtain ⟨U, hu, hm⟩ := ih T ht hn
    exact ⟨U, hu.trans ht.1, hm⟩

/-- A minimal obstruction contains an induced cycle of length divisible by three. -/
theorem Minimal.cycle (h : Minimal K G W) : HasCycle (G.induce (W : Set V)) := by
  obtain ⟨x, hx⟩ := h.nonempty
  have : Nonempty W := ⟨⟨x, hx⟩⟩
  exact (diagram h).hasCycle

omit [LinearOrder V] [Fintype V] in
theorem cycle_of_induce (h : HasCycle (G.induce (W : Set V))) : HasCycle G := by
  obtain ⟨n, hn, hd, x, he⟩ := h
  refine ⟨n, hn, hd, fun i => (x i).val, fun i j hij hj => ?_⟩
  obtain ⟨hne, ha⟩ := he i j hij hj
  exact ⟨fun h => hne (Subtype.ext h), ha⟩

variable (K)

/-- The one-degree statement holds on every induced subgraph of a ternary graph. -/
theorem good_of_ternary (h : ¬ HasCycle G) (W : Finset V) : Good K (indep G W) := by
  by_contra hn
  obtain ⟨T, -, hm⟩ := minimal_subset hn
  exact h (cycle_of_induce hm.cycle)

/-- Theorem 1.2 of arXiv:2011.10939 over an arbitrary field, with reduced homology
in the nonnegative degrees. The result holds for every induced subgraph. -/
theorem betti_le_one (h : ¬ HasCycle G) (W : Finset V) : betti K (indep G W) ≤ 1 := by
  obtain ⟨d, hd⟩ := good_of_ternary K h W
  exact hd.betti_le (lower_indep _ _)

/-- Theorem 1.2 with the numerical convention of §1 for the graph with no vertices. -/
theorem betti_printed (h : ¬ HasCycle G) :
    (if Fintype.card V = 0 then (-1 : ℤ) else betti K (indep G univ)) ≤ 1 := by
  split
  · omega
  exact_mod_cast betti_le_one K h univ

/-- Theorem 1.1 of arXiv:2011.10939, the alternating independent-set sum. -/
theorem alternating_sum [DecidableRel G.Adj] (h : ¬ HasCycle G) :
    |∑ s : Finset V with G.IsIndepSet (s : Finset V), (-1 : ℤ) ^ #s| ≤ 1 := by
  classical
  obtain ⟨d, hd⟩ := good_of_ternary ℚ h univ
  have he : weight (indep G univ) =
      ∑ s : Finset V with G.IsIndepSet (s : Finset V), (-1 : ℤ) ^ #s := by
    unfold weight
    congr 1
    ext s
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun hs => hs.2, fun hs => ⟨subset_univ _, hs⟩⟩
  rw [← he]
  exact hd.bound

end TopComb.TernaryGraphs

module

public import TopComb.RealChains.Minimum

/-!
# Maximal rank strata are open in the chain locus

The minors of a chart force lower bounds on the arrow ranks.
The optimality of the rank sum rules out any strict increase.
-/

@[expose] public section

noncomputable section

open Set Module TopComb.ChainOpt Filter MeasureTheory
open scoped Topology ENNReal Classical

namespace TopComb.RealChains

variable {n : ℕ} {a r : ℕ → ℕ}
variable (e : Axes n a r) (j : Columns n a r) (d : Ambient n a) (z : Param n a r)

theorem rank_le (hd : d ∈ regular e j) (hr : r (n+1) = 0) (i : Fin (n+1)) :
    r (i.val+1) ≤ finrank ℝ (boundary d i) := by
  refine Fin.lastCases ?_ (fun k => ?_) i
  · simp [hr]
  have hl : (graph (e k.castSucc) (slopes e j d k.castSucc)).toLinearMap.range ≤
      boundary d k.castSucc := by
    rw [boundary_eq]
    rintro _ ⟨u,rfl⟩
    exact ⟨_,(selected e j d hd k u).symm⟩
  have hh := Submodule.finrank_mono hl
  rw [graph_dim] at hh
  simpa [I,Vec] using hh

theorem pinned (h : Maximum n a r) (hd : d ∈ regular e j) (hc : d ∈ locus n a) :
    d ∈ stratum n a r := by
  have hs := feasible (mem_ranks hc)
  have hb : ∀ i ≤ n+1, r i ≤ ranks d i := by
    rintro (_|k) hk
    · rw [h.1.1]
      exact Nat.zero_le _
    exact (rank_le e j d hd h.1.2.1 ⟨k,hk⟩).trans_eq (rank_at d ⟨k,hk⟩).symm
  have hu := h.rank_sum hs
  refine ⟨hc,h.1.1,fun i => ?_⟩
  rw [← rank_at]
  apply le_antisymm _ (hb _ i.isLt)
  by_contra! ht
  have hi : i.val+1 < n+1 := by
    by_contra! hf
    have he : i.val+1 = n+1 := by omega
    rw [Nat.succ_eq_add_one,he,hs.2.1] at ht
    omega
  exact hu.not_gt (Finset.sum_lt_sum
    (fun k hk => hb k (Finset.mem_range.mp hk).le) ⟨_,Finset.mem_range.mpr hi,ht⟩)

theorem relative_open (h : Maximum n a r) :
    ∃ U : Set (Ambient n a), IsOpen U ∧ stratum n a r = locus n a ∩ U := by
  let U := ⋃ (g : Axes n a r) (s : Columns n a r), regular g s
  refine ⟨U,isOpen_iUnion fun g => isOpen_iUnion fun s => regular_open g s,?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨g,s,hs⟩ := chart_at x hx
    exact ⟨hx.1,mem_iUnion₂.mpr ⟨g,s,hs⟩⟩
  rintro ⟨hx,hy⟩
  obtain ⟨g,s,hs⟩ := mem_iUnion₂.mp hy
  exact pinned g s x h hs hx

end TopComb.RealChains

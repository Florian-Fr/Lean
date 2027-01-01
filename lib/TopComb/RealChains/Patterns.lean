module

public import TopComb.RealChains.Maximal

/-!
# Ties between top-dimensional rank strata

Every balanced even-degree distribution is attained with positive
probability for a density nonzero almost everywhere on the locus.
-/

@[expose] public section

noncomputable section

open Set Module TopComb.ChainOpt Filter MeasureTheory
open scoped Topology ENNReal Classical

namespace TopComb.RealChains

open scoped MeasureTheory NNReal
open MeasureTheory.Measure

variable {n : ℕ} {a r : ℕ → ℕ}

theorem rank_of_mem {d : Ambient n a} (h : d ∈ stratum n a r)
    {i : ℕ} (hi : i ≤ n+1) : ranks d i = r i := by
  cases i with
  | zero => exact h.2.1.symm
  | succ k => exact (rank_at d ⟨k,hi⟩).trans (h.2.2 _)

theorem betti_of_mem {d : Ambient n a} (h : d ∈ stratum n a r)
    {i : ℕ} (hi : i ≤ n) : betti a (ranks d) i = betti a r i := by
  rw [betti,rank_of_mem h (hi.trans (Nat.le_succ n)),rank_of_mem h (Nat.succ_le_succ hi)]
  rfl

variable [MeasurableSpace (Ambient n a)] [BorelSpace (Ambient n a)]

theorem positive_iff (f : Ambient n a → ℝ≥0∞) (hf : Measurable f)
    (hp : ∀ᵐ d ∂surface n a, f d ≠ 0) (ht : mass f ≠ ⊤) :
    0 < law f (stratum n a r) ↔ Maximum n a r := by
  refine ⟨fun hg => ?_,positive_probability f hf hp ht⟩
  by_contra hn
  apply hg.ne'
  apply dominated f
  rw [surface,restrict_apply' (closed n a).measurableSet,
    inter_eq_self_of_subset_left (show stratum n a r ⊆ locus n a from fun _ hx => hx.1)]
  by_cases hu : (stratum n a r).Nonempty
  · exact null_of_smaller (exists_iff.mp hu) hn
  rw [not_nonempty_iff_eq_empty.mp hu,measure_empty]

theorem two_choices
    [MeasurableSpace (Ambient 2 a)] [BorelSpace (Ambient 2 a)]
    (f : Ambient 2 a → ℝ≥0∞) (hf : Measurable f)
    (hp : ∀ᵐ d ∂surface 2 a, f d ≠ 0) (ht : mass f ≠ ⊤)
    (h : Triangle a) (ho : surplus a % 2 = 1) :
    ∃ r s, 0 < law f (stratum 2 a r) ∧ 0 < law f (stratum 2 a s) ∧
      betti a r 0 = surplus a / 2 ∧ betti a r 2 = (surplus a+1) / 2 ∧
      betti a s 0 = (surplus a+1) / 2 ∧ betti a s 2 = surplus a / 2 ∧
      betti a r 0 ≠ betti a s 0 := by
  obtain ⟨r,s,hr,hs,H⟩ := odd_options h ho
  exact ⟨r,s,positive_probability f hf hp ht hr,positive_probability f hf hp ht hs,H⟩

theorem even_choices {k m : ℕ}
    [MeasurableSpace (Ambient (2*k) a)] [BorelSpace (Ambient (2*k) a)]
    (f : Ambient (2*k) a → ℝ≥0∞) (hf : Measurable f)
    (hp : ∀ᵐ d ∂surface (2*k) a, f d ≠ 0) (ht : mass f ≠ ⊤)
    (ha : ∀ i ≤ 2*k, a i = m) {b : ℕ → ℕ}
    (hb : (∑ i ∈ Finset.range (k+1), b i) = m)
    (hc : ∀ i ≤ k, b i = m/(k+1) ∨ b i = (m+k)/(k+1)) :
    ∃ s, 0 < law f (stratum (2*k) a s) ∧
      (∀ i ≤ k, betti a s (2*i) = b i) ∧ (∀ i < k, betti a s (2*i+1) = 0) := by
  obtain ⟨s,hs,H⟩ := all_options ha hb hc
  exact ⟨s,positive_probability f hf hp ht hs,H⟩

end TopComb.RealChains

module

public import TopComb.RealChains.Results
public import TopComb.ChainOpt.Test

/-!
# The total homology and the local dimension test

The minimum can be computed from the dimensions by one pass.
The local dimension inequalities of Conjecture 5.1 suffice through
length six. A complex of length seven can fail the conclusion even
when the inequalities hold in every degree.
-/

@[expose] public section

noncomputable section

open Set Module TopComb.ChainOpt Filter MeasureTheory
open scoped Topology ENNReal Classical

namespace TopComb.RealChains

open scoped MeasureTheory NNReal
open MeasureTheory.Measure

variable {n : ℕ} {a r : ℕ → ℕ}
variable [MeasurableSpace (Ambient n a)] [BorelSpace (Ambient n a)]

theorem minimum (f : Ambient n a → ℝ≥0∞) :
    ∀ᵐ d ∂law f, d ∈ locus n a ∧
      total n a (ranks d) = total n a (fill n a) ∧
      ∀ x ∈ locus n a, total n a (ranks d) ≤ total n a (ranks x) :=
  (ae_maximal f).mono fun _ h => ⟨h.1,h.2.total_eq_fill,
    fun _ hx => h.2.le_total (feasible (mem_ranks hx))⟩

/-- The Euler bound is generic precisely when it can be attained at all. -/
theorem criterion (f : Ambient n a → ℝ≥0∞) :
    ∀ᵐ d ∂law f, total n a (ranks d) = (euler n a).natAbs ↔
      ∃ x ∈ locus n a, total n a (ranks x) = (euler n a).natAbs := by
  filter_upwards [ae_maximal f] with d hd
  refine ⟨fun h => ⟨d,hd.1,h⟩,?_⟩
  rintro ⟨x,hx,he⟩
  exact hd.2.euler_iff.mpr ⟨_,feasible (mem_ranks hx),he⟩

theorem through_six (f : Ambient n a → ℝ≥0∞) (h : LocalTest n a) (hn : n ≤ 6) :
    ∀ᵐ d ∂law f, total n a (ranks d) = (euler n a).natAbs :=
  (ae_maximal f).mono fun _ hd => small_test hd.2 h hn

/-- The local test holds and every differential tuple has total homology
strictly greater than the absolute Euler characteristic. -/
theorem counterexample :
    LocalTest 7 seven ∧ (locus 7 seven).Nonempty ∧ euler 7 seven = 0 ∧
      ∀ d ∈ locus 7 seven, 2 ≤ total 7 seven (ranks d) := by
  obtain ⟨s,hs⟩ := maximum_exists 7 seven
  obtain ⟨d,hd⟩ := exists_iff.mpr hs.1
  exact ⟨seven_test,⟨d,hd.1⟩,seven_euler,fun _ h => seven_bound (feasible (mem_ranks h))⟩

theorem seven_ae
    (f : Ambient 7 seven → ℝ≥0∞) :
    let _ := borel (Ambient 7 seven)
    let _ : BorelSpace (Ambient 7 seven) := ⟨rfl⟩
    ∀ᵐ d ∂law f, total 7 seven (ranks d) = 2 := by
  intro _ _
  exact (ae_maximal f).mono fun _ h => seven_minimum h.2

end TopComb.RealChains

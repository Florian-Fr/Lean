module

public import TopComb.RealChains.Data
public import TopComb.ChainOpt.Two

/-!
# The rank decomposition of the closed real locus

Consecutive arrows have zero composite. The strata are indexed by
a countable set of rank vectors, extended by zero.
-/

@[expose] public section

noncomputable section

open Set Module TopComb.ChainOpt Filter MeasureTheory
open scoped Topology ENNReal Classical

namespace TopComb.RealChains

variable {n : ℕ} {a r : ℕ → ℕ}

theorem closed (n : ℕ) (a : ℕ → ℕ) : IsClosed (locus n a) := by
  rw [locus,ofPred_forall]
  apply isClosed_iInter
  intro i
  by_cases h : i.val+1 < n
  · let j : Fin n := ⟨i.val+1,h⟩
    have H : {d : Ambient n a | boundary d i.succ ≤ (d i).toLinearMap.ker} =
        {d | (d i).comp (d j) = 0} := by
      ext d
      have hh : boundary d i.succ = (d j).toLinearMap.range := by
        simp [boundary,h,j]
      simp only [mem_ofPred_eq,hh]
      constructor
      · intro hl
        exact ContinuousLinearMap.ext fun x => hl (show d j x ∈ (d j).toLinearMap.range from
          ⟨x,rfl⟩)
      intro he x hx
      obtain ⟨y,rfl⟩ := hx
      exact DFunLike.congr_fun he y
    rw [H]
    exact isClosed_eq (by fun_prop) continuous_const
  simp [boundary,h]

theorem countable (n : ℕ) (a : ℕ → ℕ) :
    (ranks '' locus n a).Countable := by
  let f : (Fin (n+1) → ℕ) → ℕ → ℕ := fun g k =>
    match k with
    | 0 => 0
    | i+1 => if h : i ≤ n then g ⟨i,by omega⟩ else 0
  apply (countable_range f).mono
  rintro _ ⟨d,_,rfl⟩
  refine ⟨fun i => finrank ℝ (boundary d i),?_⟩
  funext i
  cases i <;> rfl

theorem cover (n : ℕ) (a : ℕ → ℕ) :
    locus n a = ⋃ r ∈ ranks '' locus n a, stratum n a r := by
  ext d
  exact ⟨fun h => mem_iUnion₂.mpr ⟨_,⟨d,h,rfl⟩, mem_ranks h⟩,fun h => by
    obtain ⟨_,_,hs⟩ := mem_iUnion₂.mp h
    exact hs.1⟩

/-- The largest rank-stratum dimension. -/
def top (n : ℕ) (a : ℕ → ℕ) :=
  TopComb.ChainOpt.dim n a (maximum_exists n a).choose

theorem top_eq (h : Maximum n a r) : top n a = TopComb.ChainOpt.dim n a r :=
  le_antisymm (h.2 _ (maximum_exists n a).choose_spec.1) ((maximum_exists n a).choose_spec.2 _ h.1)

end TopComb.RealChains

module

public import TopComb.ForestResolution.Output
public import TopComb.TowerBases.Greedy

/-!
# Greedy reduction of the second matrix

At each grade older columns are taken into account before testing the
fundamental cycles of that grade. Testing in the quotient by the radical
keeps exactly the independent columns in the chosen scan order. The
surviving columns have their original values.
-/

@[expose] public section

noncomputable section

open CategoryTheory Module TopComb.PersistenceModules TopComb.PosetTowers
open scoped Classical

universe u

namespace TopComb.ForestResolution

variable {P : Type u} [PartialOrder P] {k : Type} [Field k]
variable {X Y Z : Diagram P k}
open TopComb.TowerBases

namespace Forest

variable {B : Grading Y} {p : Y ⟶ X} (F : Forest B p)
variable {s t : P} {i : B.Labels}

variable [Finite P]

/-- List of unreduced columns born at a grade. -/
def cycleList (s : P) : List ((ker p).obj s) :=
  have := B.finite
  let _ := Fintype.ofFinite (F.chords s)
  Finset.univ.toList.map (F.cycle s)

theorem mem_cycleList (s : P) (x : (ker p).obj s) :
    x ∈ F.cycleList s ↔ x ∈ Set.range (F.cycle s) := by
  have := B.finite
  simp [cycleList,Set.mem_range]

theorem list_span (s : P) :
    rad (ker p) s ⊔ Submodule.span k {x | x ∈ F.cycleList s} = ⊤ := by
  rw [show {x | x ∈ F.cycleList s} = Set.range (F.cycle s) from
    Set.ext fun x => F.mem_cycleList s x]
  exact F.all_cycles s

/-- Scan the columns of RelRel relative to all older cycles. -/
def reduce := scan F.cycleList F.list_span

/-- Proposition 50. The surviving columns give a projective cover. -/
theorem reduce_cover : Cover F.reduce.aug := F.reduce.cover

theorem reduce_column (s : P) (i : F.reduce.index s) :
    ∃ e : F.chords s, (F.reduce.aug.app s).hom (F.reduce.unit s i) = F.cycle s e := by
  rw [F.reduce.aug_unit]
  obtain ⟨e,h⟩ := (F.mem_cycleList s _).mp (scan_mem F.cycleList F.list_span s i)
  exact ⟨e,h.symm⟩

end Forest

variable [Finite P]

/-- Resolution after column reduction. -/
def reducedOutput (R : Resolution X) (F : Forest R.rel R.p) :=
  replace R F.reduce.generators

/-- Theorem 51. Using the scan on the raw columns gives a minimal
resolution through the second term. -/
theorem reduced_minimal (R : Resolution X) (F : Forest R.rel R.p) (h : Minimal R) :
    Minimal (reducedOutput R F) :=
  replace_minimal _ _ h F.reduce_cover

end TopComb.ForestResolution

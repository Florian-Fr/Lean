module

public import TopComb.TowerAncestry.Principal
public import TopComb.StrassenProduct.Tower

/-!
# Fast reduction in the computed linear extension

The inherited columns are read from one common list by the ancestor
test. Their span is unchanged. The current block is left in its
original order to preserve the particular basis chosen by Reduce.
-/

@[expose] public section

noncomputable section

open CategoryTheory Module TopComb.PersistenceModules TopComb.PosetTowers
open TopComb.TowerBases TopComb.ForestResolution TopComb.TowerWork
open TopComb.TowerScatter TopComb.TowerTraversal TopComb.TowerEvents
open TopComb.TowerAlgorithm TopComb.TowerOrder
open scoped Classical

universe u v

namespace TopComb.TowerRuntime

variable {P : Type u} [PartialOrder P] {k : Type} [Field k] {X : Diagram P k}

variable [Fintype P] (D : Hasse P) (A : Presentation X) (s : P)
open FastReduction

/-- Tiled elimination applied to the ancestor-filtered stream. -/
def tiled :=
  have := A.R.rel.finite
  two (A.R.rel.columns.basis s) ((incl A.R.p).app s).hom (depth A)
    (TowerAncestry.inherited D A s) (A.F.cycleList s)

theorem retained :
    (tiled D A s).1 = Set.range (A.F.reduce.value s) := by
  have := A.R.rel.finite
  have hc := enough_columns A s
  rw [← (TowerAncestry.inherited_perm D A s).length_eq] at hc
  exact (two_eq (A.R.rel.columns.basis s) ((incl A.R.p).app s).hom (depth A)
    (TowerAncestry.inherited D A s) (A.F.cycleList s) (by omega) (by omega)
    (enough_rows A s)).trans (TowerAncestry.selected D A s)

theorem dyadic {b : ℕ} (hb : b ∈ (tiled D A s).2.calls) : ∃ d, b = 2^d := by
  have := A.R.rel.finite
  obtain ⟨d,_,hd⟩ := StrassenProduct.two_dyadic (A.R.rel.columns.basis s)
    ((incl A.R.p).app s).hom (depth A) (TowerAncestry.inherited D A s)
    (A.F.cycleList s) b hb
  exact ⟨d,hd⟩

/-- Expansion using the seven-product program. -/
def seven :=
  have := A.R.rel.finite
  StrassenProduct.passes (A.R.rel.columns.basis s) ((incl A.R.p).app s).hom (depth A)
    (TowerAncestry.inherited D A s) (A.F.cycleList s)

theorem seven_eq :
    seven D A s = ((tiled D A s).1,StrassenProduct.expense (tiled D A s).2) := by
  have := A.R.rel.finite
  exact StrassenProduct.passes_eq (A.R.rel.columns.basis s) ((incl A.R.p).app s).hom
    (depth A) (TowerAncestry.inherited D A s) (A.F.cycleList s)

theorem seven_selected : (seven D A s).1 = Set.range (A.F.reduce.value s) := by
  rw [seven_eq]
  exact retained D A s

theorem tiled_le {ω : ℝ} (hω : 2 < ω) :
    (tiled D A s).2.weight ω ≤ (2 * factor ω + 5) * ((2^depth A : ℕ) : ℝ)^ω := by
  have := A.R.rel.finite
  exact two_weight (A.R.rel.columns.basis s) ((incl A.R.p).app s).hom (depth A)
    (TowerAncestry.inherited D A s) (A.F.cycleList s) (enough_rows A s) hω

end TopComb.TowerRuntime

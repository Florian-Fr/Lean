module

public import TopComb.ForestResolution.Sparsity
public import TopComb.TowerBases.Generator
public import TopComb.TowerBases.Simplices

/-!
# The unreduced resolution in terms of the number of simplices born

The number of generator columns in the graded graph is the number of
simplex generators in Definition 2 of Dey–Russold. Replacing the second
term by the raw chord columns preserves the presentation. The bounds
in Theorem 25 use no reduction of the second matrix.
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
variable [Finite P]

/-- Simplex generators over the whole Hasse diagram in a fixed degree. -/
def generators (D : Coordinate X) := Nat.card (Σ s, {i // Fresh D s i})

theorem generators_eq {D : Coordinate X} {R : Resolution X} (h : Graphic D R) :
    generators D = Nat.card R.graded.Labels := by
  obtain ⟨L⟩ := representative D R.toGenerators h.2.1
  exact Nat.card_congr ((Equiv.sigmaCongrRight
    (L.generators ⟨R.onto,h.1.1⟩ h.2.1)).trans (Equiv.sigmaFiberEquiv R.graded.birth))

theorem simplex_bound {D : Coordinate X} {R : Resolution X} (h : Graphic D R) (s : P) :
    Nat.card (D.index s) ≤ generators D := by
  obtain ⟨L⟩ := representative D R.toGenerators h.2.1
  have := R.graded.finite
  rw [generators_eq h]
  exact Nat.card_le_card_of_injective (fun i => (L.rep s i).val)
    (fun _ _ he => L.rep_injective s (Subtype.ext he))

/-- Resolution through degree two produced without calling Reduce. -/
def output (R : Resolution X) (F : Forest R.rel R.p) := replace R F.raw

/-- Strengthening of both column estimates in Theorem 25. The bounds
already hold for the generators in the given degree, before adding the
other degrees or any of the edge events to the size parameter. -/
theorem column_bounds {D : Coordinate X} {R : Resolution X} (h : Graphic D R)
    (F : Forest R.rel R.p) :
    Nat.card (output R F).rel.Labels ≤ generators D * Nat.card P ∧
    Nat.card (output R F).syz.Labels ≤ generators D * TowerSize.edges P := by
  rw [generators_eq h]
  exact ⟨TowerSize.first_columns R h.1,F.relRel_bound R.graded h.1.2.1⟩

/-- Degreewise form of Theorem 25(1–2) with the graph presentation,
a spanning forest at every grade and the unreduced syzygies. -/
theorem tower_output [CharP k 2] {V : P → Type u} [∀ s, LinearOrder (V s)]
    [∀ s, Finite (V s)] (T : Tower V) (n : ℕ) :
    ∃ R : Resolution (T.chains k n), Graphic (simplices k T n) R ∧
      ∃ F : Forest R.rel R.p,
        Nat.card (output R F).rel.Labels ≤ generators (simplices k T n) * Nat.card P ∧
        Nat.card (output R F).syz.Labels ≤ generators (simplices k T n) * TowerSize.edges P := by
  obtain ⟨R,h⟩ := chain_resolution k T n
  exact ⟨R,h,select _ _,column_bounds h _⟩

end TopComb.ForestResolution

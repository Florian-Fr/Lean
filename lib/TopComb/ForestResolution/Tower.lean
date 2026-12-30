module

public import TopComb.ForestResolution.Computation

/-!
# PiRep on simplicial towers in all degrees

The representatives and relation lists for a given chain module are
shared by adjacent degrees. Degree zero uses the zero target of the
outgoing boundary, with its empty basis.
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
variable (k) [CharP k 2]
variable [Finite P] {V : P → Type u} [∀ s, LinearOrder (V s)] [∀ s, Finite (V s)]
variable (T : Tower V)

/-- The degreewise generator and relation data from the simplex bases. -/
def degree (n : ℕ) : Presentation (T.chains k n) :=
  (presentation_exists (T.chains_finite k n) (simplices k T n)).choose

theorem degree_basis (n : ℕ) : (degree k T n).basis = simplices k T n :=
  (presentation_exists (T.chains_finite k n) (simplices k T n)).choose_spec

/-- The left chain module in the segment of (1). -/
def target : ∀ n : ℕ, Presentation (T.segment k n).L
  | 0 =>
    let D : Coordinate (T.segment k 0).L := {
      index := fun _ => PEmpty
      basis := fun _ => Basis.empty PUnit
      transition := by intro s t h i; exact isEmptyElim i }
    (presentation_exists (X := (T.segment k 0).L) (by
      intro s
      change Module.Finite k PUnit
      infer_instance) D).choose
  | n+1 => degree k T n

/-- Data to the right of the middle chain module. -/
def right : ∀ n : ℕ, Presentation (T.segment k n).R
  | 0 => degree k T 1
  | n+1 => degree k T (n+2)

/-- Data for the middle chain module. -/
def middle : ∀ n : ℕ, Presentation (T.segment k n).C
  | 0 => degree k T 0
  | n+1 => degree k T (n+1)

/-- The block matrices of (16), using the unreduced second term. -/
def piRepSegment (n : ℕ) :=
  (corrected (T.segment k n) (right k T n) (middle k T n) (target k T n)).segment

/-- Theorem 25(4) on a finite poset, without restriction on the simplicial maps. -/
theorem piRep_spec (n : ℕ) : IsPiRep (T.segment k n) (piRepSegment k T n) :=
  piRep _ _ _ _

/-- The tower's persistence module is recovered naturally from the block matrices. -/
def towerIso (n : ℕ) : (piRepSegment k T n).homology ≅ T.homology k n :=
  homologyIso _ _ _ _

/-- The algebraic conclusions and column estimates of Theorem 25. -/
theorem tower_spec (n : ℕ) :
    let A := degree k T n
    Scanned (simplices k T n) A.R ∧
    Incidence A.raw.graded A.raw.rel A.raw.p ∧
    Cover A.raw.α ∧ (∀ s, LinearMap.ker (A.raw.p.app s).hom ≤ rad A.raw.R s) ∧
    Nat.card A.raw.rel.Labels ≤ generators (simplices k T n) * Nat.card P ∧
    Nat.card A.raw.syz.Labels ≤ generators (simplices k T n) * TowerSize.edges P ∧
    Minimal A.minimal ∧ IsPiRep (T.segment k n) (piRepSegment k T n) := by
  dsimp only
  rw [← degree_basis]
  let A := degree k T n
  exact ⟨⟨A.reps,A.coherent,A.order,A.candidates,A.scanned⟩, A.graphic.2.2,
    A.first_minimal.1,A.first_minimal.2,A.bounds.1,A.bounds.2,A.minimal_spec,piRep_spec k T n⟩

end TopComb.ForestResolution

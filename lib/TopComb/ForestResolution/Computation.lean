module

public import TopComb.ForestResolution.Reduce
public import TopComb.TowerBases.Scan
public import TopComb.TowerBases.Lift

/-!
# The five matrices and the projective implicit representation

The active representatives give the lifts on the generators. Solving on
the forest gives the lift on the relations and the correction term. The
unreduced second matrix of the left chain module supplies the last block
of equation (16) of arXiv:2505.08755.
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

/-- Data chosen in one chain degree. The list at a grade tests all
incoming collapses and identifications modulo the earlier relations. -/
structure Presentation (X : Diagram P k) where
  /-- Local simplex bases. -/
  basis : Coordinate X
  /-- Minimal resolution used for the presentation in degrees zero and one. -/
  R : Resolution X
  graphic : Graphic basis R
  /-- Chosen representative of every simplex. -/
  reps : Representative basis R.toGenerators
  coherent : reps.Coherent
  /-- Candidate columns, listed in reverse processing order. -/
  order : ∀ s, List ((ker R.α).obj s)
  candidates : ∀ s, {x | x ∈ order s} = reps.candidates s
  scanned : ∀ s, TowerBases.born R s = greedy (rad (ker R.α) s) (order s)
  /-- Forest retained at each step. -/
  F : Forest R.rel R.p

variable [Finite P]

theorem presentation_exists (hf : IsPointwiseFinite X) (D : Coordinate X) :
    ∃ A : Presentation X, A.basis = D := by
  obtain ⟨R,hG,C,hC,L,hL,h⟩ := TowerBases.scanned hf D
  exact ⟨⟨D,R,hG,C,hC,L,hL,h,select _ _⟩,rfl⟩

namespace Presentation

variable (A : Presentation X)

/-- The resolution before Reduce. Its graded second matrix is RelRel. -/
def raw := output A.R A.F

/-- The resolution after Reduce. -/
def minimal := reducedOutput A.R A.F

theorem minimal_spec : Minimal A.minimal := reduced_minimal A.R A.F A.graphic.1

theorem bounds :
    Nat.card A.raw.rel.Labels ≤ generators A.basis * Nat.card P ∧
    Nat.card A.raw.syz.Labels ≤ generators A.basis * TowerSize.edges P :=
  column_bounds A.graphic A.F

theorem first_minimal :
    Cover A.raw.α ∧ ∀ s, LinearMap.ker (A.raw.p.app s).hom ≤ rad A.raw.R s :=
  ⟨⟨A.R.onto,A.graphic.1.1⟩,A.graphic.1.2.1⟩

end Presentation

section Assembly

variable (S : Segment P k) (U : Presentation S.R) (V : Presentation S.C) (W : Presentation S.L)

/-- The two generator lifts and the lift on relations. -/
def lifts : Lifts S :=
  liftData U.R.toGenerators V.raw W.raw V.reps.sectionMap W.reps.sectionMap
    V.reps.section_spec W.reps.section_spec W.F.solve W.F.solved

/-- Correct for the failure of the generator lifts to be a chain complex. -/
def corrected : Correction (lifts S U V W) :=
  liftCorrection (lifts S U V W) W.F.solve W.F.solved

/-- Theorem 25(4), algebraic correctness for every such choice of
representatives, scans and spanning forests. -/
theorem piRep : IsPiRep S (corrected S U V W).segment :=
  (corrected S U V W).isPiRep

/-- The induced isomorphism is natural on the whole poset. -/
def homologyIso : (corrected S U V W).segment.homology ≅ S.homology :=
  (corrected S U V W).homologyIso

end Assembly

end TopComb.ForestResolution

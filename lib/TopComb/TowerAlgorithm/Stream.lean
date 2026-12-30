module

public import TopComb.TowerAlgorithm.Records

/-!
# Presentations computed from a supplied record order

Use the local greedy bases in the actual predecessor order.
The resulting first matrix has one graded column per accepted
vector. The depth-first traversal supplies the forests in RelRel.
-/

@[expose] public section

noncomputable section

open CategoryTheory Module TopComb.PersistenceModules TopComb.PosetTowers
open TopComb.TowerBases TopComb.ForestResolution TopComb.TowerWork
open TopComb.TowerScatter TopComb.TowerTraversal TopComb.TowerEvents
open scoped Classical

universe u

namespace TopComb.TowerAlgorithm

variable {P : Type u} [PartialOrder P] {k : Type} [Field k] {X : Diagram P k}

namespace Order

variable [Finite P] {A : Presentation X} (O : Order A)

theorem span (s : P) :
    rad (ker A.R.α) s ⊔ Submodule.span k {x | x ∈ O.columns s} = ⊤ := by
  rw [O.candidates]
  exact A.reps.candidates_span A.first_minimal.1 A.graphic.2.1 s

/-- First matrix selected in record order. The second term witnessing
minimality is replaced by the actual forest cycles in the output. -/
def selectRows : Presentation X := by
  let B := scan O.columns O.span
  let Q := reduce_cycles (A := A.R.toGenerators) (B := B.generators) A.first_minimal.1
    B.cover (fun _ => Set.univ) (by intro; rw [Submodule.span_univ,sup_top_eq])
  let R : Resolution X := ⟨A.R.toGenerators,B.source,Q.choose.G,B.grade,Q.choose.graded,
    B.aug ≫ incl A.R.α,Q.choose.α ≫ incl _,Generators.exact_ker _ B.generators,
    Generators.exact_ker _ Q.choose⟩
  refine ⟨A.basis,R,⟨Q.choose_spec.1,A.graphic.2.1,?_⟩,A.reps,A.coherent,O.columns,
    O.candidates,?_,ForestResolution.select _ _⟩
  · rintro ⟨s,i⟩
    change Edge (A.R.graded.columns.basis s) ((B.aug.app s).hom (B.unit s i)).val
    rw [B.aug_unit]
    apply A.reps.candidate_edge
    rw [← O.candidates]
    exact scan_mem O.columns O.span s i
  intro s
  ext x
  constructor
  · rintro ⟨⟨t,i⟩,he,hx⟩
    change t = s at he
    subst t
    rw [R.rel.columns.gen_of_mem (show R.rel.birth ⟨s,i⟩ ≤ s from le_rfl)] at hx
    change ((B.aug.app s).hom (B.unit s i)).val = x.val at hx
    rw [B.aug_unit] at hx
    exact (show B.value s i = x from Subtype.ext hx) ▸ i.property
  intro hx
  let i : B.index s := ⟨x,hx⟩
  refine ⟨⟨s,i⟩,rfl,?_⟩
  rw [R.rel.columns.gen_of_mem (show R.rel.birth ⟨s,i⟩ ≤ s from le_rfl)]
  exact congrArg Subtype.val (B.aug_unit s i)

/-- The output for this order, using graph search for both forests. -/
def run := rebuild O.selectRows

theorem walked : Walked O.run := walked_rebuild _

theorem minimal : Minimal O.run.minimal := O.run.minimal_spec

theorem run_columns (s : P) : O.run.order s = O.columns s := rfl

theorem run_basis : O.run.basis = A.basis := rfl

end Order

end TopComb.TowerAlgorithm

module

public import TopComb.ForestResolution.Cycles
public import TopComb.TowerBases.Cover

/-!
# Building the matrix of second relations

One column of the unreduced matrix is born for every nonforest edge
of the active graph. Its image on the relation module is that edge
minus the solution on the forest. Selecting columns modulo inherited
cycles gives the optional reduced matrix.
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

/-- A projective column for every chord of every active graph. -/
def source : Diagram P k :=
  barcodeModule k (fun i : Σ s, F.chords s => Set.Ici i.1)

/-- Birth grades of the fundamental cycles. -/
def grade : Grading F.source := by
  have := B.finite
  let _ := Fintype.ofFinite P
  let _ := fun s => Fintype.ofFinite (F.chords s)
  exact ⟨Σ s, F.chords s, inferInstance, Sigma.fst, barcodeDecomposition k _⟩

/-- The unreduced second matrix, with codomain restricted to the cycles. -/
def relRel : F.source ⟶ ker p := F.grade.extend (fun i => F.cycle i.1 i.2)

theorem relRel_column (s : P) (e : F.chords s) :
    (F.relRel.app s).hom (F.grade.columns.basis s ⟨⟨s,e⟩,le_rfl⟩) = F.cycle s e :=
  (F.grade.extend_basis (Y := ker p) _ s ⟨s,e⟩ le_rfl).trans (structureMap_refl _ _ _)

theorem onto : Onto F.relRel := by
  refine onto_of_local _ fun s => top_unique ?_
  rw [← F.all_cycles s]
  refine sup_le_sup_left (Submodule.span_le.mpr ?_) _
  rintro _ ⟨e,rfl⟩
  exact ⟨_,F.relRel_column s e⟩

/-- Generators of the kernel before reduction. -/
def raw : Generators (ker p) := ⟨F.source,F.grade,F.relRel,F.onto⟩

/-- Propositions 46 and 47. Each column is a cycle and all cycles are hit. -/
theorem exact_relRel : Exact (F.relRel ≫ incl p) p :=
  Generators.exact_ker p F.raw

theorem reduced : ∃ D : Generators (ker p), Cover D.α ∧
    ∀ i, ∃ e : F.chords (D.graded.birth i),
      (D.α.app (D.graded.birth i)).hom
        (D.graded.columns.basis (D.graded.birth i) ⟨i,le_rfl⟩) = F.cycle _ e := by
  obtain ⟨C,hC⟩ := select_columns (ker_finite p B.pointwise)
    (fun s => Set.range (F.cycle s)) F.all_cycles
  refine ⟨C.generators,C.cover,?_⟩
  rintro ⟨s,i⟩
  obtain ⟨j,hj⟩ := hC s i
  exact ⟨j,(C.aug_unit s i).trans hj.symm⟩

end Forest

/-- Replace the second term by a particular collection of cycle generators. -/
def replace (R : Resolution X) (D : Generators (ker R.p)) : Resolution X :=
  ⟨R.toGenerators,R.R,D.G,R.rel,D.graded,R.p,D.α ≫ incl R.p,R.first,
    Generators.exact_ker R.p D⟩

/-- Proposition 50 for a column selection giving a basis modulo older cycles. -/
theorem replace_minimal (R : Resolution X) (D : Generators (ker R.p))
    (h : Minimal R) (hd : Cover D.α) : Minimal (replace R D) := by
  refine ⟨h.1,h.2.1,?_⟩
  intro s x hx
  exact hd.2 s (LinearMap.mem_ker.mpr (Subtype.ext (LinearMap.mem_ker.mp hx)))

end TopComb.ForestResolution

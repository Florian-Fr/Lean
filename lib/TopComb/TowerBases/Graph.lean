module

public import TopComb.TowerBases.Simplices

/-!
# The filtered graph presentation

The vertices have the grades of simplex generators, and there is a single
graveyard vertex below all grades. Each edge has a birth grade at which
both endpoints are present. Edge labels distinguish parallel edges.
-/

@[expose] public section

noncomputable section

open CategoryTheory Module TopComb.PersistenceModules TopComb.PosetTowers
open scoped Classical

universe u

namespace TopComb.TowerBases

variable {P : Type u} [PartialOrder P] {k : Type} [Field k]
variable {X Y Z : Diagram P k}

/-- At grade `s` an edge joins two distinct generators or one generator
and the graveyard. The latter is denoted by `none`. -/
structure Ends (A : Grading X) (s : P) where
  /-- The positive endpoint. -/
  pos : {i // A.birth i ≤ s}
  /-- The negative endpoint. -/
  neg : Option {i // A.birth i ≤ s}
  distinct : neg ≠ some pos

/-- Oriented boundary after deleting the graveyard row. -/
def Ends.column {A : Grading X} {s : P} (e : Ends A s) : X.obj s :=
  A.columns.basis s e.pos - e.neg.elim 0 (A.columns.basis s)

theorem edge_iff (A : Grading X) (s : P) (v : X.obj s) :
    Edge (A.columns.basis s) v ↔ ∃ e : Ends A s, e.column = v := by
  constructor
  · rintro (⟨i,rfl⟩|⟨i,j,hij,rfl⟩)
    · exact ⟨⟨i,none,by simp⟩,sub_zero _⟩
    · exact ⟨⟨i,some j,mt Option.some.inj hij.symm⟩,rfl⟩
  · rintro ⟨⟨i,_|j,h⟩,rfl⟩
    · exact .inl ⟨i,sub_zero _⟩
    · exact .inr ⟨i,j,fun he => h (congrArg some he.symm),rfl⟩

/-- A filtered multigraph as in Definition 39. Vertex and edge birth grades
come from `A` and `B` respectively. -/
def FilteredGraph (A : Grading X) (B : Grading Y) :=
  ∀ i : B.Labels, Ends A (B.birth i)

/-- The graph boundary with the distinguished row removed. -/
def FilteredGraph.boundary {A : Grading X} {B : Grading Y} (G : FilteredGraph A B) :
    Y ⟶ X := B.extend (fun i => (G i).column)

theorem incidence_iff {A : Grading X} {B : Grading Y} (p : Y ⟶ X) :
    Incidence A B p ↔ ∃ G : FilteredGraph A B, G.boundary = p := by
  constructor
  · intro h
    choose G hG using fun i => (edge_iff A (B.birth i) _).mp (h i)
    refine ⟨G,?_⟩
    apply NatTrans.ext
    funext s
    apply ModuleCat.hom_ext
    apply (B.columns.basis s).ext
    rintro ⟨i,hi⟩
    refine (B.extend_basis (Y := X) (fun j => (G j).column) s i hi).trans ?_
    rw [hG, ← app_structureMap, B.columns.map_basis_of_mem hi i le_rfl hi]
  · rintro ⟨G,rfl⟩ i
    refine (edge_iff _ _ _).mpr ⟨G i,?_⟩
    rw [FilteredGraph.boundary, B.extend_basis, structureMap_refl]

/-- Theorem 24. The filtered incidence graph gives a minimal presentation
of the chain module in each degree. -/
theorem filtered_graph (k : Type) [Field k] [CharP k 2] [Finite P]
    {V : P → Type u} [∀ s, LinearOrder (V s)] [∀ s, Finite (V s)] (T : Tower V) (n : ℕ) :
    ∃ R : Resolution (T.chains k n), Minimal R ∧ Simplicial (simplices k T n) R.toGenerators ∧
      ∃ G : FilteredGraph R.graded R.rel, G.boundary = R.p := by
  obtain ⟨R,hm,hs,hi⟩ := chain_resolution k T n
  exact ⟨R,hm,hs,(incidence_iff _).mp hi⟩

end TopComb.TowerBases

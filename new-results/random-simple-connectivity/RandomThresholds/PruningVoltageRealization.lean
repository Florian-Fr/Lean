import RandomThresholds.PruningVoltageDeck
import RandomThresholds.TopologyRealization
import PaperLib.AlgebraicTopology.SimplicialComplex.FreeQuotientCovering

/-! The actual deck action on barycentrically subdivided cells of a
voltage cover, retaining original cell labels and flags. -/
set_option linter.unusedSectionVars false
namespace RandomThresholds.TriComplex

open Finset
variable {V E F G : Type*} [Group G]
variable (X : TriComplex V E F) (φ : E → G)
variable (hφ : ∀ f : F, wordValue φ (X.faceWord f) = 1)

abbrev LiftCell := Cell (G × V) (G × E) (G × F)

def cellProject : LiftCell (G := G) (V := V) (E := E) (F := F) → Cell V E F
  | .vertex v => .vertex v.2
  | .edge e => .edge e.2
  | .face f => .face f.2

def cellDeck (g : G) : LiftCell (G := G) (V := V) (E := E) (F := F) →
    LiftCell (G := G) (V := V) (E := E) (F := F)
  | .vertex v => .vertex (deckPerm g V v)
  | .edge e => .edge (deckPerm g E e)
  | .face f => .face (deckPerm g F f)

instance deckCellAction : MulAction G (LiftCell (G := G) (V := V) (E := E) (F := F)) where
  smul := cellDeck
  one_smul c := by
    change cellDeck 1 c = c
    cases c <;> simp [cellDeck,deckPerm_one]
  mul_smul g h c := by
    change cellDeck (g*h) c = cellDeck g (cellDeck h c)
    cases c <;> simp [cellDeck,deckPerm_mul]

@[simp] theorem cellProject_smul (g : G) (c : LiftCell (G := G) (V := V) (E := E) (F := F)) :
    cellProject (g • c) = cellProject c := by cases c <;> rfl

theorem cellDeck_regular {c d : LiftCell (G := G) (V := V) (E := E) (F := F)}
    (h : cellProject c = cellProject d) : ∃! g : G, g • c = d := by
  cases c <;> cases d <;> try cases h
  all_goals
    first
    | obtain ⟨g,hg,hu⟩ := deckPerm_regular _ (Cell.vertex.inj h)
      exact ⟨g,congrArg Cell.vertex hg,fun k hk => hu k (Cell.vertex.inj hk)⟩
    | obtain ⟨g,hg,hu⟩ := deckPerm_regular _ (Cell.edge.inj h)
      exact ⟨g,congrArg Cell.edge hg,fun k hk => hu k (Cell.edge.inj hk)⟩
    | obtain ⟨g,hg,hu⟩ := deckPerm_regular _ (Cell.face.inj h)
      exact ⟨g,congrArg Cell.face hg,fun k hk => hu k (Cell.face.inj hk)⟩

variable [DecidableEq V] [DecidableEq E] [DecidableEq F] [DecidableEq G]

theorem deck_flag (g : G) {s : Finset (LiftCell (G := G) (V := V) (E := E) (F := F))}
    (hs : (X.voltageCover φ hφ).flagGenerator s) :
    (X.voltageCover φ hφ).flagGenerator (s.map ⟨(g • ·),MulAction.injective g⟩) := by
  rcases hs with ⟨c,rfl⟩|⟨e,b,rfl⟩|⟨f,i,b,rfl⟩
  · exact Or.inl ⟨g • c,by simp⟩
  · right; left
    refine ⟨deckPerm g E e,b,?_⟩
    simp only [Finset.map_insert,Finset.map_singleton,Function.Embedding.coeFn_mk]
    change {Cell.vertex (deckPerm g V ((X.voltageCover φ hφ).endpoint e b)),
      Cell.edge (deckPerm g E e)} = _
    rw [← X.deck_endpoint φ hφ]
  · right; right
    refine ⟨deckPerm g F f,i,b,?_⟩
    simp only [Finset.map_insert,Finset.map_singleton,Function.Embedding.coeFn_mk]
    change {Cell.vertex (deckPerm g V ((X.voltageCover φ hφ).endpoint
      ((X.voltageCover φ hφ).boundary f i).1 b)),
      Cell.edge (deckPerm g E ((X.voltageCover φ hφ).boundary f i).1),
      Cell.face (deckPerm g F f)} = _
    rw [X.deck_boundary φ hφ]
    change _ = {Cell.vertex ((X.voltageCover φ hφ).endpoint
      (deckPerm g E ((X.voltageCover φ hφ).boundary f i).1) b),_,_}
    rw [X.deck_endpoint φ hφ]
    rfl

/-- The genuinely lifted deck action is simplicial on barycentric flags. -/
instance deck_isSimplicialAction :
    (X.voltageCover φ hφ).barycentric.IsSimplicialAction G where
  smul_mem g s hs := by
    obtain ⟨t,ht,hst⟩ := hs.2
    exact ⟨hs.1.map,⟨t.map ⟨_,MulAction.injective g⟩,X.deck_flag φ hφ g ht,
      Finset.map_subset_map.mpr hst⟩⟩

/-- Projection sends a complete lifted flag to a complete base flag. -/
theorem project_flag {s : Finset (LiftCell (G := G) (V := V) (E := E) (F := F))}
    (hs : (X.voltageCover φ hφ).flagGenerator s) : X.flagGenerator (s.image cellProject) := by
  rcases hs with ⟨c,rfl⟩|⟨e,b,rfl⟩|⟨f,i,b,rfl⟩
  · exact Or.inl ⟨cellProject c,by simp⟩
  · right; left
    refine ⟨e.2,b,?_⟩
    cases b <;> simp [cellProject,voltageCover,voltageEndpoint]
  · right; right
    refine ⟨f.2,i,b,?_⟩
    cases b <;> simp [cellProject,voltageCover,voltageEndpoint,voltageBoundary,liftDart]

#print axioms deckCellAction
#print axioms cellDeck_regular
#print axioms deck_isSimplicialAction
#print axioms project_flag

end RandomThresholds.TriComplex
